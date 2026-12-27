module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Overhead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Assembling flights: runway and request geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open _root_.CategoryTheory CategoryTheory Limits
open scoped _root_.Matrix



/-- The common prices and corresponding modulus fee. -/
structure Runway where
  c : ℝ
  nonneg : 0 ≤ c
  B : Pole
  le : c • Pole.H ≤ B
  arch (y : PlaceOver arch) : B y.lab = c

variable {R : Realization} [R.World] {C : SectorRep}

/-- Basis flights. -/
structure Fleet (R : Realization) [R.World] (C : SectorRep) (K : Runway) where
  u (b : C.ι) (t : Trial) : PlaceOver arch → C.ι → Notes R t
  flying (b) : Flying R C (fun a => if a = b then 1 else 0) ∅ K.c K.B (u b)

lemma fleet (h : ∀ v, Fly R C v ∅) : ∃ K, Nonempty (Fleet R C K) := by
  choose c _ B _ u hu using fun (b : C.ι) => h (fun a => if a = b then 1 else 0)
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  obtain ⟨P,hP⟩ := (Set.finite_range B).bddAbove
  obtain ⟨e,he⟩ := P.finite_range.bddAbove
  let r := max (max d e) 0
  have hr : 0 ≤ r := le_max_right ..
  refine ⟨⟨r,hr,P ⊔ r • Pole.H, le_sup_right, fun y => ?_⟩,⟨⟨u, fun b =>
    (hu b).mono ((hd (Set.mem_range_self b)).trans
      ((le_max_left ..).trans (le_max_left ..))) ((hP (Set.mem_range_self b)).trans le_sup_left)⟩⟩⟩
  have h : P y.lab ≤ r := (he (Set.mem_range_self _)).trans
    ((le_max_right ..).trans (le_max_left ..))
  simp [Pole.H, arch, h]

variable (K : Runway)

def Runway.d := max 1 (max K.c K.B.width)

lemma Runway.one_le : 1 ≤ K.d := le_max_left ..

lemma Runway.c_le : K.c ≤ K.d := (le_max_left ..).trans (le_max_right ..)

lemma Runway.width_le : K.B.width ≤ K.d := (le_max_right ..).trans (le_max_right ..)

/-- Request with validity data bundled. -/
structure Launch extends Request where
  valid : toRequest.Valid K.d

namespace Launch

variable {K} (L : Launch K)

def span := L.t - L.s

lemma span_nonneg : 0 ≤ L.span := sub_nonneg.mpr L.valid.le

lemma width : L.span + K.d * L.w ≤ L.Z.width := L.valid.width

/-- Target for trial scale (cap by span + 1). -/
def cap := min L.w (L.span + 1)

lemma cap_pos : 0 < L.cap := lt_min L.valid.pos (by linarith [L.span_nonneg])

lemma exists_q : ∃ q : ℚ, (q : ℝ) ≤ L.cap ∧ L.cap / 2 ≤ q :=
  let ⟨q,h₁,h₂⟩ := exists_rat_btwn (half_lt_self L.cap_pos)
  ⟨q,h₂.le,h₁.le⟩

def q : ℚ := L.exists_q.choose

lemma q_lo : L.cap / 2 ≤ L.q := L.exists_q.choose_spec.2

lemma q_hi : (L.q : ℝ) ≤ L.cap := L.exists_q.choose_spec.1

lemma q_pos : (0:ℝ) < L.q := (half_pos L.cap_pos).trans_le L.q_lo

lemma q_le : (L.q : ℝ) ≤ L.w := L.q_hi.trans (min_le_left ..)

def F := K.c * L.q

lemma F_nonneg : 0 ≤ L.F := mul_nonneg K.nonneg L.q_pos.le

def pre := L.s - L.F

lemma pre_le : L.pre ≤ L.s := sub_le_self _ L.F_nonneg

abbrev trial : Trial where
  x := L.x
  w := L.q
  pos := by exact_mod_cast L.q_pos
  h := L.t - L.pre
  nonneg := sub_nonneg.mpr (L.pre_le.trans L.valid.le)
  N := ⟨L.N,L.valid.N_pos⟩

abbrev α := L.trial.α K.c

abbrev β := L.trial.β K.c K.B

/-- Pole increment off arch. -/
def offset := (L.q : ℝ) • K.B - L.α

lemma offset_arch (y : PlaceOver arch) : L.offset y.lab = 0 := by
  rw [offset,Pole.sub_apply,Pole.smul_apply,K.arch,Trial.α_apply]
  exact sub_eq_zero.mpr (mul_comm ..)

/-- Available width not spent on B or duration. -/
def gap := L.Z.width - L.q * K.B.width - L.span

lemma gap_nonneg : 0 ≤ L.gap := by
  have hr : L.q * K.B.width ≤ K.d * L.w := by
    rw [mul_comm K.d]
    exact mul_le_mul_of_nonneg_left K.width_le L.q_pos.le |>.trans
      (mul_le_mul_of_nonneg_right L.q_le (K.nonneg.trans K.c_le))
  unfold gap
  linarith [L.width]

/-- Use only the width exactly equal to trial duration. -/
def slack := L.gap • Pole.atBase (.finite (default : Nat.Primes))

def P := L.Z - L.offset - L.slack

lemma high : High arch L.s L.P := by
  intro y
  simp [P,L.valid.aligned,L.offset_arch,slack,y.atBase_lab_of_ne (show arch ≠ .finite (default : Nat.Primes)
    from by simp [arch])]


def seat (U : Zone arch) : Seat arch L.s L.t where
  le := L.valid.le
  F := L.F
  nonneg := L.F_nonneg
  U := U
  P := L.P
  width := by
    simp [P,offset,α,Trial.α,Pole.H,slack,gap,span,F]
    abel
  high y _ := (L.high y).ge

lemma funds (U) : (L.seat U).Funds arch L.pre L.α := by
  intro y
  change (L.P + L.α) _ ≤ _
  rw [Pole.add_apply,L.high,Trial.α_apply,pre]
  exact le_of_eq (by change -L.s + L.F = _; abel)

lemma α_le (m) : L.α ≤ L.β m := by
  rw [α,Trial.α,mul_comm, ← smul_smul]
  exact smul_le_smul_of_nonneg_left
    (K.le.trans (le_add_of_nonneg_right (smul_nonneg K.nonneg (levy_nonneg m)))) L.trial.real_pos.le

def narrow (m) := L.Z + (K.d*L.w) • levy m

def wide (m) := L.narrow m + L.α

lemma narrow_pp (p n) : L.narrow (pp p n) = L.Z + fee K.d L.w p n := by
  rw [narrow,levy_pp,smul_smul, ← mul_assoc]
  rfl

lemma β_le (m) : L.P + L.β m ≤ L.wide m := by
  have e : L.P + L.β m =
      L.Z + (K.c*L.q) • levy m + L.α - L.slack := by
    rw [P,offset,β,Trial.β,smul_add,smul_smul]
    rw [mul_comm K.c]; dsimp [trial]
    abel
  rw [e,wide,narrow]
  refine (sub_le_self _ (smul_nonneg L.gap_nonneg (Pole.atBase_nonneg _))).trans ?_
  have hr : K.c*L.q ≤ K.d*L.w := mul_le_mul K.c_le L.q_le L.q_pos.le (K.nonneg.trans K.c_le)
  exact add_le_add (add_le_add le_rfl
    (smul_le_smul_of_nonneg_right hr (levy_nonneg _))) le_rfl

lemma narrow_width (m) : 0 ≤ (L.narrow m).width := by
  have hd := mul_nonneg (K.nonneg.trans K.c_le) L.valid.pos.le
  rw [narrow,Pole.width_add,Pole.width_smul]
  exact add_nonneg ((add_nonneg L.span_nonneg hd).trans L.width)
    (mul_nonneg hd (Pole.width_nonneg (levy_nonneg m)))

lemma narrow_high (m) : High arch L.s (L.narrow m) := by
  intro y
  simp [narrow,clear_arch m y,L.valid.aligned]

lemma wide_high (m) : High arch L.pre (L.wide m) := by
  intro y
  rw [wide,Pole.add_apply,L.narrow_high,Trial.α_apply,pre]
  change -L.s + L.F = _
  abel

lemma wide_eq (m) : L.wide m = L.narrow m + (L.s - L.pre) • Pole.atBase arch := by
  rw [pre, sub_sub_cancel]; rfl

end Launch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BAmbient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Compact

/-!
# Arithmetic row tests

Single thermal scale, arbitrary layout. A probe measures the row volume of a
Laurent matrix after evaluation. As the hub moves to the right, the normalized
cost decreases to that volume.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open Flat H Filter Topology
open scoped Classical

open scoped Kronecker

/-- Row test. -/
structure Probe where
  A : Type
  I : Type
  [finA : Fintype A]
  [finI : Fintype I]
  [neA : Nonempty A]
  [decA : DecidableEq A]
  R : Rack I
  G : Matrix A I Poly

attribute [instance] Probe.finA Probe.finI Probe.neA Probe.decA

namespace Probe

variable (X Y : Probe) {l : ℝ} (P : Price Base l) (g : GalAbs ℚ) (z : ℂ)

def matrix := X.G.map (ev g z)
def cost := P.cost X.R (X.matrix g z)
def vol := P.vol X.R (X.matrix g z)
def Full : Prop := ∃ N : Matrix X.I X.A ℂ, X.matrix g z * N = 1

def d : ℝ := Real.log (Nat.card X.A)
def D : ℝ := Real.log (Nat.card X.R.box.I)
def budget (l : ℝ) (a : Envelope) :=
  4 * (X.D - X.d) + l^2 / 2 * X.D + l * bill a
def crude (l : ℝ) (a : Envelope) :=
  l * (bill a + X.d / 2)

/-- Bookkeeping for finite tests. -/
structure Valid (K : SubNF) (a : Envelope) : Prop where
  over : DefinedOver K X.G
  trim : Trim X.G a
  size : Nat.card X.A ≤ Nat.card X.R.box.I

def Ready (K : SubNF) (l L : ℝ) : Prop :=
  ∃ a, X.Valid K a ∧ X.budget l a ≤ L

theorem d_nonneg : 0 ≤ X.d :=
  Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=X.A)))

@[instance_reducible]
def ten : Probe where
  A := X.A × Y.A
  I := X.I × Y.I
  R := X.R.prod Y.R
  G := X.G ⊗ₖ Y.G

theorem matrix_ten :
    (X.ten Y).matrix g z = X.matrix g z ⊗ₖ Y.matrix g z :=
  Matrix.ext fun _ _ => map_mul (ev g z) _ _

@[simp] theorem d_ten : (X.ten Y).d = X.d + Y.d := by
  change Real.log (Nat.card (X.A × Y.A)) = _
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')

variable {X Y P g z} {K : SubNF} {a b : Envelope}

namespace Valid

theorem pos (h : X.Valid K a) : 0 < (Nat.card X.R.box.I : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le Nat.card_pos h.size)

theorem d_le (h : X.Valid K a) : X.d ≤ X.D :=
  Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast h.size)

theorem budget_nonneg (h : X.Valid K a) (hl : 0 ≤ l) : 0 ≤ X.budget l a := by
  unfold budget
  have := sub_nonneg.mpr h.d_le
  have := X.d_nonneg.trans h.d_le
  have := bill_nonneg h.trim.nonneg
  positivity

theorem ten (h : X.Valid K a) (k : Y.Valid K b) :
    (X.ten Y).Valid K (a+b) := by
  refine ⟨h.over.kron k.over, h.trim.kron k.trim, ?_⟩
  change Nat.card (X.A × Y.A) ≤ Nat.card (X.R.box.I × Y.R.box.I)
  rw [Nat.card_prod,Nat.card_prod]; exact Nat.mul_le_mul h.size k.size

theorem budget_ten (h : X.Valid K a) (k : Y.Valid K b) (l) :
    (X.ten Y).budget l (a+b) = X.budget l a + Y.budget l b := by
  have e : (X.ten Y).D = X.D + Y.D := by
    change Real.log (Nat.card (X.R.box.I × Y.R.box.I)) = _
    rw [Nat.card_prod, Nat.cast_mul]
    exact Real.log_mul h.pos.ne' k.pos.ne'
  unfold budget
  rw [e,d_ten,bill_add]
  ring

end Valid

theorem Ready.ten {L M : ℝ} (h : X.Ready K l L) (k : Y.Ready K l M) :
    (X.ten Y).Ready K l (L+M) := by
  obtain ⟨_,h,hL⟩ := h
  obtain ⟨_,k,kM⟩ := k
  exact ⟨_, h.ten k, (h.budget_ten k l).trans_le (add_le_add hL kM)⟩

theorem crude_ten :
    (X.ten Y).crude l (a+b) = X.crude l a + Y.crude l b := by
  simp only [crude,d_ten,bill_add]; ring

theorem Full.ne (h : X.Full g z) : X.matrix g z ≠ 0 := by
  obtain ⟨N,e⟩ := h
  intro hh
  rw [hh, Matrix.zero_mul] at e
  exact zero_ne_one e

theorem Full.ten (h : X.Full g z) (k : Y.Full g z) :
    (X.ten Y).Full g z := by
  obtain ⟨N,h⟩ := h
  obtain ⟨M,k⟩ := k
  refine ⟨N ⊗ₖ M, ?_⟩
  rw [matrix_ten, ← Matrix.mul_kronecker_mul, h, k, Matrix.one_kronecker_one]

end Probe

section Rack
variable {A B I J K : Type}

theorem tensor_nz [Finite A] [Zero K] (R : Rack I) {M : Matrix A I K}
    (h : M ≠ 0) (q) : (R.tensor M q).NZ := by
  intro e
  refine h (Matrix.ext fun a i => ?_)
  simpa using congrFun e (a,R.code i)

theorem pad_kron [MulZeroClass K] (R : Rack I) (S : Rack J)
    (M : Matrix A I K) (N : Matrix B J K) :
    (R.prod S).pad (M ⊗ₖ N) = R.pad M ⊗ₖ S.pad N := by
  ext a ⟨i,j⟩
  change _ = R.pad M a.1 i * S.pad N a.2 j
  by_cases h : i ∈ Set.range R.code
  · obtain ⟨i,rfl⟩ := h
    by_cases k : j ∈ Set.range S.code
    · obtain ⟨j,rfl⟩ := k
      simpa using (R.prod S).pad_code (M ⊗ₖ N) a (i,j)
    · rw [S.pad_of_not N _ k, mul_zero]
      refine (R.prod S).pad_of_not _ _ ?_
      rintro ⟨v,e⟩
      exact k ⟨v.2, congrArg Prod.snd e⟩
  · rw [R.pad_of_not M _ h, zero_mul]
    refine (R.prod S).pad_of_not _ _ ?_
    rintro ⟨v,e⟩
    exact h ⟨v.1, congrArg Prod.fst e⟩

def kronIso [Finite A] [Finite B] (R : Rack I) (S : Rack J)
    (M : Matrix A I ℂ) (N : Matrix B J ℂ) (q : Base) :
    Ten.Iso ((R.prod S).tensor (M ⊗ₖ N) q) (R.tensor M q * S.tensor N q) where
  toFun v := ((v.1.1,v.2.1),(v.1.2,v.2.2))
  invFun v := ((v.1.1,v.2.1),(v.1.2,v.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  agrees_iff {p i j} := by
    constructor
    · rintro ⟨⟨a,s⟩,⟨b,t⟩⟩
      exact ⟨fun h => Prod.ext (a h) (b h), s, t⟩
    · rintro ⟨f,s,t⟩
      exact ⟨⟨fun h => (congrArg Prod.fst (f h) : i.1.1 = j.1.1),s⟩,
        ⟨fun h => (congrArg Prod.snd (f h) : i.1.2 = j.1.2), t⟩⟩
  val_eq i := by rw [Rack.tensor_val,pad_kron]; rfl

end Rack

namespace Probe

variable {l : ℝ} {P : Price Base l} {X Y : Probe} {g : GalAbs ℚ} {z : ℂ}

theorem Full.tendsto (h : X.Full g z) (hp : P.Sharp) :
    Tendsto (X.cost P g z) atTop (𝓝 (X.vol P g z)) :=
  hp.tendsto_cost _ _ h

theorem Full.cost_ten (h : X.Full g z) (k : Y.Full g z) (P : Price Base l) (r) :
    (X.ten Y).cost P g z r = X.cost P g z r + Y.cost P g z r := by
  unfold cost Price.cost
  rw [matrix_ten]
  erw [P.real_iso (kronIso X.R Y.R (X.matrix g z) (Y.matrix g z) (coord r 0)),
    P.real_mul (tensor_nz X.R h.ne _) (tensor_nz Y.R k.ne _)]
  rw [show Real.log (Nat.card (X.ten Y).A) = _ from X.d_ten Y]
  unfold d
  ring

theorem Full.vol_ten (h : X.Full g z) (k : Y.Full g z) (hp : P.Sharp) :
    (X.ten Y).vol P g z = X.vol P g z + Y.vol P g z :=
  tendsto_nhds_unique ((h.ten k).tendsto hp)
    (((h.tendsto hp).add (k.tendsto hp)).congr
      (fun r => (h.cost_ten k P r).symm))

/-- Joint continuity at full matrices, for fixed embedding and hub. -/
theorem Full.continuousAt (h : X.Full g z) (hz : z ≠ 0) (P : Price Base l) (r) :
    ContinuousAt (fun v : Price Base l × ℂ => X.cost v.1 g v.2 r) (P,z) := by
  unfold ContinuousAt cost Price.cost Rack.tensor
  refine Tendsto.sub (Price.tendsto_real_tensor continuous_fst.continuousAt ?_ ?_)
    tendsto_const_nhds
  · refine tendsto_pi_nhds.mpr ?_
    rintro ⟨a,i⟩
    by_cases hi : i ∈ Set.range X.R.code
    · obtain ⟨i,rfl⟩ := hi
      simp only [Rack.pad_code]
      exact ((continuousOn_ev g (X.G a i)).continuousAt (compl_singleton_mem_nhds hz)).tendsto.comp
        continuous_snd.continuousAt
    · simp only [X.R.pad_of_not _ _ hi]; exact tendsto_const_nhds
  · exact tensor_nz X.R h.ne _

end Probe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

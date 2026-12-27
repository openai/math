module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide.Compact

/-!
# Operator pricing

The possible register dimension blowup is suppressed by sparse support:
only pay dimensions of mode and finite group.

Also family steps over a slot. In particular:
* `Tray.flight`: family of steps from a tray of clean frames.
* In the hot/square case we get a basis change.
* In the compact case of target output multiplicity twice source,
  short same-branch displacement, negative-cost difference from identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Matrix Matrix H.Row Filter _root_.Topology Topology Cal

variable {R K : ℝ}

private lemma schur {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℂ)
    (h : 0 ≤ R) (hl : ∀ i, ∑ j, ‖M i j‖ ≤ R) (hr : ∀ j, ∑ i, ‖M i j‖ ≤ R) :
    M.opNorm ≤ R := by
  rw [opNorm_le_iff _ h]
  intro v
  rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg h (l2_nonneg _)), l2_sq, mul_pow,l2_sq]
  calc
    _ ≤ ∑ i, R * ∑ j, ‖M i j‖ * ‖v j‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (mul_le_mul_of_nonneg_right (hl i) (by positivity))
      rw [mulVec,dotProduct]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (by intros; positivity)
        (by intros; positivity) ?_
      intros
      rw [norm_mul]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_comm,pow_two,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ h
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hr j) (by positivity)

variable {m n b : ℕ}

private lemma sum_fin (hn : n ≤ b) (hK : 0 ≤ K) {f : Fin n → ℝ} (h : ∀ i, f i ≤ K) :
    ∑ i, f i ≤ b*K := by
  refine (Finset.sum_le_card_nsmul _ _ K (fun i _ => h i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hn) hK

lemma solo_op (hm : m ≤ b) (hn : n ≤ b) (hK : 0 ≤ K) {M : Duo m n}
    (h : ∀ i j, ‖M i j‖ ≤ K) :
    M.opNorm ≤ b*K :=
  schur M (by positivity) (fun i => sum_fin hn hK (h i))
    (fun j => sum_fin hm hK (fun i => h i j))

variable {G : Type} [Group G]

section
variable {Z : Type} {ρ : G →* Equiv.Perm Z}

lemma Kin.symm {a b} : Kin ρ a b → Kin ρ b a := by
  rintro ⟨g,rfl⟩
  exact ⟨g⁻¹,by simp⟩

variable [Fintype G] [Fintype Z]

private lemma row_bound (a : Z) {f : Fin n × Z → ℂ}
    (hn : n ≤ b) (hK : 0 ≤ K)
    (h : ∀ i, ‖f i‖ ≤ K) (hs : ∀ i, ¬Kin ρ a i.2 → f i = 0) :
    ∑ i, ‖f i‖ ≤ (b * (Fintype.card G : ℝ)) * K := by
  rw [Fintype.sum_prod_type,mul_assoc]
  refine sum_fin hn (by positivity) fun i => ?_
  apply (sum_kin (ρ:=ρ) a (fun _ => norm_nonneg _) (fun x e => by rw [hs _ e,norm_zero])).trans
  exact (Finset.sum_le_card_nsmul _ _ _ (fun _ _ => h _)).trans (by simp)

lemma Sparse.op {M : Dance Z m n} (hs : Sparse ρ M) {q}
    (hm : m ≤ 2*q) (hn : n ≤ 2*q) (hK : 0 ≤ K)
    (h : ∀ i j, ‖M i j‖ ≤ K) :
    M.opNorm ≤ (2*q * (Fintype.card G : ℝ)) * K := by
  rw [← Nat.cast_ofNat, ← Nat.cast_mul]
  exact schur M (by positivity) (fun i => row_bound i.2 hn hK (h i) (hs i))
    (fun j => row_bound (ρ:=ρ) j.2 hm hK (fun i => h i j)
      (fun i he => hs i j fun e => he e.symm))
end

/-! ## Scalar growth bounds -/

structure Rate (x : ℕ → ℝ) (c : ℝ) : Prop where
  nn (i) : 0 ≤ x i
  pays : spine.Pays x c

namespace Rate

variable {x y : ℕ → ℝ} {c : ℝ}

lemma const (hc : 0 ≤ c) : Rate (fun _ => c) 0 :=
  ⟨fun _ => hc, .const _⟩

lemma add (hx : Rate x c) (hy : Rate y c) : Rate (fun i => x i + y i) c :=
  ⟨fun i => add_nonneg (hx.nn i) (hy.nn i), hx.pays.add hy.pays⟩

lemma free (hx : Rate x 0) (hy : Rate y c) : Rate (fun i => x i * y i) c := by
  refine ⟨fun i => mul_nonneg (hx.nn i) (hy.nn i), ?_⟩
  simpa using hx.pays.mul hy.pays hy.nn

lemma of_log (h : ∀ i, 0 < x i)
    (hl : Tendsto (fun i => spine.lam i * Real.log (x i)) spine.u (𝓝 c)) :
    Rate x c := by
  refine ⟨fun i => (h i).le, fun d hd => ?_⟩
  filter_upwards [hl.eventually_le_const hd] with i hi
  exact (Real.log_le_iff_le_exp (h i)).mp ((le_div_iff₀' (spine.pos i)).mpr hi)

lemma exp (h : Tendsto (fun i => spine.lam i * x i) spine.u (𝓝 c)) :
    Rate (fun i => Real.exp (x i)) c :=
  of_log (fun _ => Real.exp_pos _) (by simpa)

lemma q (T : Tile) (j : ℕ) : Rate (fun i => (T.q j i : ℝ)) 0 :=
  of_log (fun _ => Nat.cast_pos.mpr (T.q_pos ..)) (T.tendsto_lam_log_q j)

lemma pow (T : Tile) (j : ℕ) {g : ℝ} (hg : 0 < g) :
    Rate (fun i => g ^ T.q j i) (T.d j * Real.log g) := by
  apply of_log fun _ => by positivity
  simpa only [Real.log_pow,← mul_assoc] using (T.tendsto_lam_q j).mul_const (Real.log g)
end Rate

/-! ## Registers of the right size -/

abbrev TrackSlot (N : ℕ → ℕ) : Slot := Shape.of fun i => Fin (N i)
abbrev Cage (Z : Slot) (N : ℕ → ℕ) : Slot := TrackSlot N * Z

def Fits (T : Tile) (j : ℕ) (N : ℕ → ℕ) : Prop := ∀ i, N i ≤ 2 * T.q j i

lemma fits_q (T : Tile) (j : ℕ) : Fits T j (T.q j) := fun _ => by omega

variable {Z : Slot} {T : Tile} {j : ℕ} {M N : ℕ → ℕ} {y : ℕ → ℝ} {c : ℝ}

lemma solo_cost (hm : Fits T j M) (hn : Fits T j N) (hy : Rate y c)
    {A : Op (TrackSlot M) (TrackSlot N)}
    (h : ∀ᶠ i in spine.u, ∀ a b, ‖A i a b‖ ≤ y i) :
    spine.Cost A c := by
  have hr := ((Rate.const (show (0:ℝ) ≤ 2 by norm_num)).free (.q T j)).free hy
  refine hr.pays.smaller (h.mono fun i hi => ?_)
  simpa using solo_op (hm i) (hn i) (hy.nn i) (M:=A i) hi

lemma sparse_cost [Fintype G] (ρ : ∀ i, G →* Equiv.Perm (Z i))
    (hm : Fits T j M) (hn : Fits T j N) (hy : Rate y c)
    {A : Op (Cage Z M) (Cage Z N)}
    (h : ∀ᶠ i in spine.u, Sparse (ρ i) (A i) ∧ ∀ a b, ‖A i a b‖ ≤ y i) :
    spine.Cost A c := by
  have hr : Rate (fun i => (2 * T.q j i * Fintype.card G) * y i) c :=
    (((Rate.const (by norm_num)).free (.q T j)).free (.const (by positivity))).free hy
  exact hr.pays.smaller (h.mono fun i hi =>
    hi.1.op (hm i) (hn i) (hy.nn i) hi.2)

/-! ## Family steps -/

open scoped Classical
open Common.TruncPath

variable (Z M N)

def shift (d : ℕ → ℂ) : Op (TrackSlot M) (TrackSlot N) :=
  fun i => lane (M i) (N i) (d i)

def slide (d : ℕ → ℂ) : Op (Cage Z M) (Cage Z N) :=
  shift M N d ⍟ 1

lemma slide_split (d e : ℕ → ℂ) :
    slide Z M N (d+e) = slide Z M N e ◆ slide Z N N d := by
  rw [slide,slide,slide, Mat.kron_mm, Mat.one_mm]
  congr 1
  exact funext fun i => (lane_mul (M i) (le_refl (N i)) (e i) (d i)).symm

variable {B : Latch} {t : Tip B.U} {S : Stock B t}

def distance (x y : ℕ → Univ t.base) (i : ℕ) := spanY (x i) (y i)

abbrev Castline (S : Stock B t) (Z : Slot) := ∀ i, S.G →* Equiv.Perm (Z i)
abbrev Panel (S : Stock B t) (Z : Slot) := ∀ i, Matrix (Z i) (Z i) S.X.S

variable {Z}

def enamel (F : Panel S Z) (x : ℕ → Univ t.base) : Op (Cage Z M) (Cage Z M) :=
  fun i => glaze (F i) (M i) (x i)

structure Tray (ρ : Castline S Z) where
  P : ∀ i, S.Paint (ρ i)
  clean (i) : (P i).Clean S.dyes

namespace Tray
variable {ρ : Castline S Z} (u : Tray ρ) (x w : ℕ → Univ t.base)

def F : Panel S Z := fun i => (u.P i).F
def H : Panel S Z := fun i => (u.P i).H

def core : Op (Cage Z M) (Cage Z N) :=
  enamel M u.F w ◆ slide Z M N (distance x w) ◆ enamel N u.H x

def flight : Op (Cage Z N) (Cage Z N) :=
  slide Z N M (distance w x) ◆ u.core M N x w

def rewind : Op (Cage Z N) (Cage Z N) :=
  u.core N N w x ◆ slide Z N N (distance x w)

lemma flight_apply (i : ℕ) :
    u.flight M N x w i = step (u.P i) (M i) (N i) (x i) (w i) := rfl

lemma rewind_apply (i : ℕ) :
    u.rewind N x w i = undo (u.P i) (N i) (x i) (w i) := rfl

private lemma cage_one (Z : Slot) (i : ℕ) :
    (1 : Op (Cage Z N) (Cage Z N)) i = (1 : Dance (Z i) (N i) (N i)) := by
  rw [Mat.one_apply]
  congr!

def hot : BasisChange (Cage Z N) (Cage Z N) where
  mat := u.flight N N x w
  inv := u.rewind N x w
  mi := by
    apply funext
    intro i
    rw [Mat.mm_apply,flight_apply,rewind_apply,cage_one]
    exact undo_right ..
  im := by
    apply funext
    intro i
    rw [Mat.mm_apply,flight_apply,rewind_apply,cage_one]
    exact mul_eq_one_comm.mp (undo_right (u.P i) (N i) (x i) (w i))

lemma cold (T : Tile) (j : ℕ) {x y : Univ t.base} (h : Nibble x y) :
    ∃ c < 0, spine.Cost
      (u.flight (fun i => 2*T.q j i) (T.q j) (fun _ => x) (fun _ => y) - 1) c := by
  obtain ⟨K,hK,h⟩ := compact S h
  have ht := Rate.q T j
  have hr : Rate (fun i => 1 + 2*(T.q j i : ℝ)) 0 :=
    (Rate.const (by norm_num)).add ((Rate.const (by norm_num)).free ht)
  refine ⟨_, ?_, sparse_cost ρ (fits_q T j) (fits_q T j)
    ((hr.free ((Rate.const hK).free ht)).free
      (Rate.pow T j (by norm_num : (0:ℝ) < 1/2))) ?_⟩
  · exact mul_neg_of_pos_of_neg (T.d_pos _) (Real.log_neg (by norm_num) (by norm_num))
  · apply Eventually.of_forall
    intro i
    rw [Mat.sub_apply,flight_apply,cage_one]
    exact ⟨(sparse_step (u.clean i) _ _ x y).sub (sparse_one _ _), h (u.clean i) _⟩
end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide

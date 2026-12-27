module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Dye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Binary

/-!
# Normalized-slot calculus

Mixtures here are integral. In estimates we divide their actions by powers
of the mesh. Through the discrepancy prefix d the normalized action
of a dim mixture is ultra-small. Through the longer prefix t it's tame in
polylog parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine

open P4 Hol XY _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Swatch Real

variable {p : Nat.Primes} {O : Ops p} {I J : Type*} {n : I → ℕ}

def divMesh (n a : ℕ) : ℝ := ((mesh n : ℝ)^a)⁻¹

lemma mesh_cast_pos (n : ℕ) : (0 : ℝ) < mesh n := by exact_mod_cast mesh_pos n

lemma div_mesh (n) : divMesh n 1 * mesh n = 1 := by
  simp [divMesh,(mesh_cast_pos _).ne']

variable {M : Type*} [Ring M] {s : Log.Shape} (S : Spine O M s)

abbrev peak (n a k l j) (f) :=
  divMesh n a • S.over k l j f

structure Pale (n : I → ℕ) (q a : ℕ) (f : I → Sec M) : Prop where
  mem (i) : f i ∈ S.allowed q
  atT {k l} (le : k+q ≤ l) :
    O.Tame (pc ∘ n) (fun i => S.peak (n i) a k l (t (n i)) (f i))
  atD {k l} (le : k+q ≤ l) :
    O.Tame (pc ∘ n) (fun i => S.peak (n i) a k l (d (n i)) (f i))

structure Dim (n : I → ℕ) (q a : ℕ) (f : I → Sec M) : Prop where
  mem (i) : f i ∈ S.allowed q
  atT {k l} (le : k+q ≤ l) :
    O.Tame (pc ∘ n) (fun i => S.peak (n i) a k l (t (n i)) (f i))
  atD {k l} (le : k+q ≤ l) :
    O.Ultra n (fun i => S.peak (n i) a k l (d (n i)) (f i))

variable {S} {q r a b k l : ℕ} {f g : I → Sec M}

lemma Dim.eqn (h : S.Dim n q a f) (e : ∀ i, f i = g i) :
    S.Dim n q a g :=
  funext e ▸ h

variable [S.Laws]

lemma peak_mul {u} {x y : Sec M} (hx : S.toll u l x) (hy : S.toll k u y) (n a b j) :
    S.peak n (a+b) k l j (x*y) =
      S.peak n a u l j x * S.peak n b k u j y := by
  rw [peak,peak,peak,over_mul hx hy,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [divMesh,pow_add,mul_inv]

lemma Pale.toll (h : S.Pale n q a f) (le : k+q ≤ l) (i) :
    S.toll k l (f i) :=
  .at le (h.mem i)

lemma Dim.toll (h : S.Dim n q a f) (le : k+q ≤ l) (i) :
    S.toll k l (f i) :=
  .at le (h.mem i)

lemma Dim.up (h : S.Dim n q a f) (le : q ≤ r) :
    S.Dim n r a f :=
  ⟨fun i => Laws.allow_mono le (h.mem i),
   fun _ => h.atT (by omega), fun _ => h.atD (by omega)⟩

variable [O.Laws] [O.Complete]

lemma Dim.zero : S.Dim n q a (fun _ => 0) := by
  refine ⟨fun _ => zero_mem _, fun {k l} _ => ?_, fun {k l} _ => ?_⟩ <;>
    simp only [peak,S.over_zero (show k ≤ l by omega),smul_zero] <;> exact .zero

lemma Dim.neg (h : S.Dim n q a f) :
    S.Dim n q a (fun i => -f i) := by
  refine ⟨fun i => neg_mem (h.mem i), fun le => ?_, fun le => ?_⟩ <;>
    simp only [peak,over_neg (h.toll le _),smul_neg]
  · exact (h.atT le).neg
  · exact (h.atD le).neg

lemma Dim.add (h : S.Dim n q a f) (h' : S.Dim n q a g) :
    S.Dim n q a (fun i => f i + g i) := by
  refine ⟨fun i => add_mem (h.mem i) (h'.mem i), fun le => ?_, fun le => ?_⟩ <;>
    simp only [peak,over_add (h.toll le _) (h'.toll le _),smul_add]
  · exact (h.atT le).add (h'.atT le)
  · exact (h.atD le).add (h'.atD le)

lemma Dim.sub (h : S.Dim n q a f) (h' : S.Dim n q a g) :
    S.Dim n q a (fun i => f i - g i) :=
  (h.add h'.neg).eqn fun _ => (sub_eq_add_neg ..).symm

lemma Dim.sum [Fintype J] {f : J → I → Sec M}
    (h : ∀ j, S.Dim n q a (f j)) :
    S.Dim n q a (fun i => ∑ j, f j i) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert j _ hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

lemma Dim.mul_pale (h : S.Dim n q a f) (h' : S.Pale n r b g) :
    S.Dim n (q+r) (a+b) (fun i => f i * g i) := by
  refine ⟨fun i => Laws.allow_mul (h.mem i) (h'.mem i), fun {k l} _ => ?_, fun {k l} _ => ?_⟩
  all_goals
    have hd : k+r+q ≤ l := by omega
    simp only [peak_mul (h.toll hd _) (h'.toll le_rfl _)]
  · exact (h.atT hd).tmul (h'.atT le_rfl)
  · exact (h.atD hd).mul_heavy ((h'.atD le_rfl).cheap n (.refl _)).heavy

lemma Pale.mul_dim (h : S.Pale n q a f) (h' : S.Dim n r b g) :
    S.Dim n (q+r) (a+b) (fun i => f i * g i) := by
  refine ⟨fun i => Laws.allow_mul (h.mem i) (h'.mem i), fun {k l} _ => ?_, fun {k l} _ => ?_⟩
  all_goals
    have hd : k+r+q ≤ l := by omega
    simp only [peak_mul (h.toll hd _) (h'.toll le_rfl _)]
  · exact (h.atT hd).tmul (h'.atT le_rfl)
  · exact ((h.atD hd).cheap n (.refl _)).heavy.mul_ultra (h'.atD le_rfl)

omit [O.Laws] [O.Complete] in
lemma over_zsmul {x : Sec M} (h : S.toll k l x) (j) (z : ℤ) :
    S.over k l j (z • x) = (z : ℝ) • S.over k l j x := by
  rw [Int.cast_smul_eq_zsmul]
  cases z with
  | ofNat v => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using over_nsmul h j v
  | negSucc v =>
    simp only [negSucc_zsmul]
    rw [over_neg ⟨h.1, nsmul_mem h.2 _⟩, over_nsmul h]

omit [O.Laws] [O.Complete] in
lemma peak_mesh {x : Sec M} (h : S.toll k l x) (n j) :
    S.peak n 1 k l j (mesh n • x) = S.over k l j x := by
  rw [peak,over_nsmul h,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mesh,one_smul]

variable {win : ℕ → ℕ}

omit [S.Laws] in
lemma Pace.pane (h : S.Pace (pc ∘ n) q f)
    (hj : Moderate pc (fun n => (win n : ℝ))) (le : k+q ≤ l) :
    O.Tame (pc ∘ n) (fun i => S.over k l (win (n i)) (f i)) :=
  ((h.tame k l le).reindex (fun i => (i,win (n i)))).mono
    (.add (.abs (.refl _)) (hj.ell.comp n))

omit [S.Laws] in
lemma Pace.pale (h : S.Pace (pc ∘ n) q f) :
    S.Pale n q 0 f := by
  refine ⟨h.mem, fun le => ?_, fun le => ?_⟩ <;>
    simp only [peak,divMesh,pow_zero,inv_one,one_smul]
  · exact h.pane moderate_t le
  · exact h.pane moderate_d le

lemma Dark.dim (h : S.Dark n q f) (hp : S.Pace (pc ∘ n) q f) :
    S.Dim n q 1 (fun i => mesh (n i) • f i) := by
  refine ⟨fun i => nsmul_mem (hp.mem i) _, fun le => ?_, fun le => ?_⟩ <;>
    simp only [peak_mesh (hp.toll le _)]
  · exact hp.pane moderate_t le
  · exact h.ultra _ _ le

lemma one_le_mesh (n) : (1:ℝ) ≤ mesh n := by exact_mod_cast mesh_pos n

open Filter in
lemma mesh_gain {A B : I → Type} [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    {X : ∀ i, Matrix (A i) (B i) O.R}
    (h : O.Tame (pc ∘ n) X) {z : I → ℝ}
    (hz : ∀ i, |z i| ≤ (mesh (n i) : ℝ)⁻¹) :
    O.Ultra n (fun i => z i • X i) := by
  refine (h.smul (v := fun i => - log (mesh (n i))) (fun i => (hz i).trans ?_)).ultra n
    (poly_pc.comp n) (fun k => ?_)
  · rw [exp_neg, exp_log (mesh_cast_pos _)]
  · have ht : Tendsto n (comap n atTop) atTop := tendsto_comap
    have hp : 0 < log 2 := log_pos (by norm_num)
    filter_upwards [ht.eventually (pow_le_mul_d k hp)] with i hi
    rw [add_zero, neg_le_neg_iff, log_mesh, mul_comm]
    exact hi.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by exact_mod_cast d_pos (n i)) (by decide)) hp.le)

lemma div_step (a n) :
    divMesh n (a+1) = (mesh n : ℝ)⁻¹ * divMesh n a := by
  rw [divMesh,divMesh,pow_succ,mul_inv,mul_comm]

omit [S.Laws] in
lemma Pale.dim (h : S.Pale n q a f) :
    S.Dim n q (a+1) f := by
  refine ⟨h.mem, fun le => ?_, fun le => ?_⟩ <;>
    simp only [peak,div_step,mul_smul]
  · refine (h.atT le).smul_moderate ((Moderate.const _ 1).of_le' fun i => ?_)
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_mesh _)
  · exact mesh_gain (h.atD le) (fun i => (abs_of_nonneg (by positivity)).le)

variable {A : I → Type*} [∀ i, Finite (A i)]
  {D : ∀ i, S.Dye (A i)} {x : ∀ i, Cards (A i) ℤ}

/-- Palette bound with polylog log-radius after normalization. -/
def Capped (n : I → ℕ) (a : ℕ) (x : ∀ i, Cards (A i) ℤ) : Prop :=
  ∃ w, Poly (pc ∘ n) w ∧
    ∀ i r γ, |(x i r γ : ℝ)| ≤ exp (w i) * (mesh (n i) : ℝ)^a

omit [∀ i, Finite (A i)] in
private lemma cap_log {w : I → ℝ}
    (h : ∀ i r γ, |(x i r γ : ℝ)| ≤ exp (w i) * (mesh (n i) : ℝ)^a) :
    ∀ i r γ, |(x i r γ : ℝ)| ≤ exp (w i + a * log (mesh (n i))) := by
  intro i r γ
  rw [exp_add,exp_nat_mul,exp_log (mesh_cast_pos _)]
  exact h ..

lemma Cool.base_cap (h : S.Cool q D) (hx : Capped n a x) :
    S.Base (d ∘ n) q (fun i => (D i).ink (x i)) := by
  obtain ⟨w,p,b⟩ := hx
  refine h.pace (cap_log b) ?_
  simp only [log_mesh]
  exact ((d_poly_pc.comp n).trans p).add
    (.mul (.const ..) (.mul ((Poly.refl _).pow 30) (.const ..)))

lemma Cool.pale (h : S.Cool q D) (hx : Capped n a x) :
    S.Pale n q a (fun i => (D i).ink (x i)) := by
  obtain ⟨w,p,b⟩ := hx
  have main (win : ℕ → ℕ) (hw : Moderate pc (fun n => (win n : ℝ)))
      {k l : ℕ} (le : k+q ≤ l) :
      O.Tame (pc ∘ n) (fun i => S.peak (n i) a k l (win (n i)) ((D i).ink (x i))) := by
    have H := ((h.slot_weight le (cap_log b) (pc ∘ n)).reindex
      (fun i => (i,win (n i)))).mono (.add (.abs (.refl _)) (hw.ell.comp n))
    refine (H.smul (v := fun i => -((a:ℝ) * log (mesh (n i)))) ?_).of_le_add p (fun i => ?_)
    · intro i; rw [exp_neg,exp_nat_mul,exp_log (mesh_cast_pos _)]
      exact (abs_of_nonneg (by unfold divMesh; positivity)).le
    · simp [add_comm]
  exact ⟨fun i => h.mem .., main t moderate_t, main d moderate_d⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine

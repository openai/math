module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window.Completion

/-!
# One-edge models and separated norm spectra

Used for the wider calculations with exact units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window

open AddMonoidAlgebra IsUltrametricDist

variable {K Λ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [AddCommMonoid Λ] [LinearOrder Λ]

def Radius.band (r : Radius Λ) : Band Λ := ⟨fun _ => r⟩

/-- Coefficient norm together with term norm identifies index, and vice versa. -/
def Radius.separated (r : Radius Λ) (K : Type) [NormedField K] : Prop :=
  ∀ {i j} {u v : K}, u ≠ 0 → ‖u‖ * r.w i = ‖v‖ * r.w j → i = j

namespace Model

variable {A : Type} [NormedCommRing A] [NormedAlgebra K A]
variable {b : Band Λ} (M : Model K b)

lemma ι_single (i : Λ) (x : K) :
    M.ι (single i x) = x • M.term i := by
  rw [term, ← map_smul, smul_single, smul_eq_mul, mul_one]


/-- Induction up to closure. -/
lemma induction {P : M.R → Prop} (z : M.R)
    (closed : IsClosed {x | P x}) (single : ∀ i, P (M.term i))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : K) x, P x → P (a • x)) : P z := by
  refine M.dense.induction_on z closed fun f => ?_
  induction f using AddMonoidAlgebra.induction_on with
  | of i => exact single i
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | smul a f hf => rw [map_smul]; exact smul _ _ hf

lemma hom_ext (f g : M.R →A[K] A) (h : ∀ i, f (M.term i) = g (M.term i)) : f = g := by
  apply ContinuousAlgHom.ext
  intro z
  refine M.induction z (isClosed_eq f.continuous g.continuous) h ?_ ?_
  · intro _ _ h1 h2; rw [map_add, map_add, h1,h2]
  · intro _ _ h1; rw [map_smul, map_smul, h1]

lemma ext_nat {b : Band ℕ} (M : Model K b) (f g : M.R →A[K] A)
    (h : f (M.term 1) = g (M.term 1)) : f = g := by
  apply M.hom_ext
  intro i
  rw [show i = i • 1 from (Nat.mul_one _).symm, ← term_pow, map_pow, map_pow, h]


lemma term_zero : M.term 0 = 1 := map_one _

lemma term_add (i j : Λ) : M.term (i + j) = M.term i * M.term j := by
  simp [term, ← map_mul]

def termZ {b : Band ℤ} (M : Model K b) : Multiplicative ℤ →* M.Rˣ where
  toFun i := ⟨M.term i.toAdd, M.term (-i.toAdd), M.term_inv (by simp), M.term_inv (by simp)⟩
  map_one' := Units.ext M.term_zero
  map_mul' _ _ := Units.ext (M.term_add _ _)

def w {b : Band ℤ} (M : Model K b) : M.Rˣ := M.termZ (.ofAdd 1)

lemma zpow_w {b : Band ℤ} (M : Model K b) (i : ℤ) :
    ((M.w ^ i : M.Rˣ) : M.R) = M.term i := by
  rw [w, ← map_zpow]
  simp [termZ]

lemma ext_int {b : Band ℤ} (M : Model K b) (f g : M.R →A[K] A)
    (h : f (M.term 1) = g (M.term 1)) : f = g := by
  apply M.hom_ext
  intro i
  rw [← zpow_w]
  have h' : Units.map f.toMonoidHom M.w = Units.map g.toMonoidHom M.w := Units.ext h
  exact congr_arg Units.val (show Units.map f.toMonoidHom (M.w ^ i) =
    Units.map g.toMonoidHom (M.w ^ i) by rw [map_zpow, map_zpow, h'])


variable {r : Radius Λ} (M : Model K r.band)

lemma gauss (f : K[Λ]) : ‖M.ι f‖ = r.gauss f := by
  rw [M.norm_ι]
  exact max_self _

lemma norm_term (i : Λ) : ‖M.term i‖ = r.w i := by
  rw [term, M.gauss, Radius.single_gauss, norm_one, one_mul]

instance [IsOrderedCancelAddMonoid Λ] : NormMulClass M.R where
  norm_mul x y := by
    refine M.dense.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq (continuous_fst.mul continuous_snd).norm
        (continuous_fst.norm.mul continuous_snd.norm)
    · intro f g
      rw [← map_mul, M.gauss,M.gauss,M.gauss, Radius.gauss_mul]

/-- Norm of every element achieved by monomial. -/
lemma hit (z : M.R) : ∃ (i : Λ) (a : K), ‖a‖ * r.w i = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0, 0, by simp [h]⟩
  obtain ⟨f, hf⟩ := M.dense.exists_dist_lt z (norm_pos_iff.mpr h)
  rw [dist_comm, dist_eq_norm] at hf
  obtain ⟨i,hi⟩ := r.hit f
  rw [← M.gauss, stable_norm hf] at hi
  exact ⟨i, _, hi⟩


lemma dominant (hs : r.separated K) {z : M.R} (hz : z ≠ 0) :
    ∃ (i : Λ) (a : K), ‖z - a • M.term i‖ < ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  obtain ⟨f, hf⟩ := M.dense.exists_dist_lt z hp
  rw [dist_eq_norm] at hf
  have he := stable_norm (norm_sub_rev _ _ |>.trans_lt hf)
  rw [M.gauss] at he
  obtain ⟨i,hi⟩ := r.hit f
  refine ⟨i, f.coeff i, ?_⟩
  rw [← sub_add_sub_cancel z (M.ι f)]
  refine (norm_add_le_max _ _).trans_lt (max_lt hf ?_)
  rw [← ι_single, ← map_sub, M.gauss]
  obtain ⟨j,hj⟩ := r.hit (f - single i (f.coeff i))
  rw [← hj]
  by_cases h : i = j
  · simpa [h]
  simp only [coeff_sub, coeff_single, Finsupp.sub_apply, Finsupp.single_apply, h, ite_false, sub_zero]
  rw [← he]
  refine (r.bound f j).lt_of_ne fun h' => h (hs ?_ (hi.trans h'.symm))
  intro hf
  rw [hf, norm_zero, zero_mul, he] at hi
  exact hp.ne hi


lemma norm_eval [CompleteSpace A] [IsUltrametricDist A]
    (hs : r.separated K) (x : Point A r.band)
    (hx : ∀ i, ‖x.val (.ofAdd i)‖ = r.w i) (z : M.R) :
    ‖M.eval x z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨i,a,hi⟩ := M.dominant hs hz
  have he := stable_norm (norm_sub_rev _ _ |>.trans_lt hi)
  rw [norm_smul, norm_term] at he
  have he' : ‖M.eval x (a • M.term i)‖ = ‖z‖ := by
    rw [map_smul, eval_term, norm_smul, hx, he]
  apply Eq.trans (stable_norm _) he'
  rw [← map_sub, he']
  exact (M.eval_le _ _).trans_lt hi

/-- Units read at full norm, even at smaller radii. -/
lemma norm_eval_unit [CompleteSpace A] [IsUltrametricDist A] [NormOneClass A]
    [IsOrderedCancelAddMonoid Λ]
    (x : Point A r.band) {z : M.R} (hz : IsUnit z) :
    ‖M.eval x z‖ = ‖z‖ := by
  obtain ⟨y,hy⟩ := hz.exists_right_inv
  refine sharp (norm_nonneg _) (M.eval_le x z) (M.eval_le x y) ?_ ?_
  · apply le_trans _ (norm_mul_le _ _)
    rw [← map_mul,hy,map_one,norm_one]
  · rw [← norm_mul,hy,norm_one]

lemma isUnit_center_near {B : Type} [NormedCommRing B] [NormOneClass B] [CompleteSpace B]
    [NormMulClass B] {u y : B} (hu : IsUnit u) (h : ‖y - u‖ < ‖u‖) : IsUnit y := by
  obtain ⟨v,rfl⟩ := hu
  have h' : ‖y - ↑v‖ < ‖((v⁻¹ : Bˣ) : B)‖⁻¹ := by
    apply h.trans_eq
    exact eq_inv_of_mul_eq_one_left (by rw [← norm_mul, Units.mul_inv, norm_one])
  exact ⟨v.ofNearby y h', rfl⟩

lemma isField {r : Radius ℤ} (M : Model K r.band) (hs : r.separated K) : IsField M.R := by
  have := M.nontrivial
  refine ⟨exists_pair_ne _, mul_comm, fun {z} hz => ?_⟩
  obtain ⟨i,a,hi⟩ := M.dominant hs hz
  have ha : IsUnit a := isUnit_iff_ne_zero.mpr (by rintro rfl; simp at hi)
  have he := stable_norm (norm_sub_rev _ _ |>.trans_lt hi)
  rw [← he] at hi
  exact (isUnit_center_near (by
    rw [Algebra.smul_def]
    exact (ha.map _).mul (M.termZ _).isUnit) hi).exists_right_inv

abbrev field {r : Radius ℤ} (M : Model K r.band) (hs : r.separated K) :
    NormedField M.R := { M.ring, (M.isField hs).toField with
      norm_mul := norm_mul }


end Model

structure Size where
  d : ℝ
  pos : 0 < d

namespace Size

instance : Inv Size := ⟨fun x => ⟨x.d⁻¹, inv_pos.mpr x.pos⟩⟩

def t (s : Size) : Radius ℤ where
  w i := s.d ^ i
  pos i := zpow_pos s.pos i
  zero := zpow_zero _
  add _ _ := zpow_add₀ s.pos.ne' _ _

def c (s : Size) : Radius ℕ where
  w i := s.d ^ i
  pos i := pow_pos s.pos i
  zero := pow_zero _
  add _ _ := pow_add _ _ _

abbrev Circle (s : Size) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  Model K s.t.band
abbrev Disc (s : Size) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  Model K s.c.band

end Size

namespace Model

variable {A : Type} [NormedCommRing A] [NormOneClass A] {s : Size}

def dot (s : Size) (x : A) (hx : ‖x‖ ≤ s.d) : Point A s.c.band where
  r := s.c
  within _ := ⟨true, le_rfl⟩
  val := {
    toFun := fun i => x ^ i.toAdd
    map_one' := pow_zero _
    map_mul' := fun _ _ => pow_add _ _ _ }
  bound i := (_root_.norm_pow_le _ i).trans (pow_le_pow_left₀ (norm_nonneg _) hx i)


section
variable {B : Type} [NormedField B]

def spot {b : Band ℤ} (x : B) (hx : x ≠ 0) (s : Size) (hs : ‖x‖ = s.d)
    (hw : b.within s.t) : Point B b where
  r := s.t
  within := hw
  val := {
    toFun := fun i => x ^ i.toAdd
    map_one' := zpow_zero _
    map_mul' := fun _ _ => zpow_add₀ hx _ _ }
  bound i := by
    change ‖x ^ i‖ ≤ s.d ^ i
    rw [norm_zpow, hs]

variable [NormedAlgebra K B] [CompleteSpace B] [IsUltrametricDist B]
variable (F : s.Circle K)

abbrev spin (x : B) (hx : ‖x‖ = s.d) : F.R →A[K] B :=
  F.eval (spot x (norm_pos_iff.mp (hx.symm ▸ s.pos)) s hx fun _ => ⟨true, le_rfl⟩)

lemma spin_term (x : B) (hx : ‖x‖ = s.d) :
    F.spin x hx (F.term 1) = x :=
  (F.eval_term _ _).trans (zpow_one x)
end

variable [NormedAlgebra K A] [CompleteSpace A] [IsUltrametricDist A]
variable (D : s.Disc K)

/-- Evaluation in disc. -/
abbrev see (x : A) (hx : ‖x‖ ≤ s.d) : D.R →A[K] A :=
  D.eval (dot s x hx)

lemma see_term (x : A) (hx : ‖x‖ ≤ s.d) :
    D.see x hx (D.term 1) = x :=
  (D.eval_term _ _).trans (pow_one x)


lemma norm_see [NormMulClass A] (hs : s.c.separated K)
    (x : A) (hx : ‖x‖ = s.d) (z : D.R) : ‖D.see x hx.le z‖ = ‖z‖ := by
  apply D.norm_eval hs
  intro i
  change ‖x ^ i‖ = s.d ^ i
  rw [norm_pow,hx]

lemma norm_X : ‖D.term 1‖ = s.d := (D.norm_term 1).trans (pow_one _)
lemma X_ne : D.term 1 ≠ 0 := norm_pos_iff.mp (D.norm_X.symm ▸ s.pos)

abbrev center [CompleteSpace K] : D.R →A[K] K := D.see 0 (by rw [norm_zero]; exact s.pos.le)
lemma center_X [CompleteSpace K] : D.center (D.term 1) = 0 := D.see_term _ _
lemma center_norm [CompleteSpace K] {u : D.R} (hu : IsUnit u) :
    ‖D.center u‖ = ‖u‖ := D.norm_eval_unit _ hu

lemma crit : Criterion K (D.term 1) := D.criterion 1 fun j => ⟨j, Or.inl (by simp)⟩

lemma center_ker [ProperSpace K] (y : D.R) : D.center y = 0 ↔ D.term 1 ∣ y := by
  rw [show D.term 1 = (1 : K) • D.term 1 by simp]
  exact D.crit.ker D.X_ne D.center.toAlgHom D.center_X one_ne_zero y

lemma norm_w (F : s.Circle K) : ‖(F.w : F.R)‖ = s.d :=
  (F.norm_term 1).trans (zpow_one _)
lemma norm_w_inv (F : s.Circle K) : ‖((F.w⁻¹ : F.Rˣ) : F.R)‖ = s.d⁻¹ :=
  (F.norm_term (-1)).trans (zpow_neg_one _)

end Model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window

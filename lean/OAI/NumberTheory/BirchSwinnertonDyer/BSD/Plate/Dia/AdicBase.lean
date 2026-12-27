module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti

/-!
# Adic naturality

Finite rings and p-adic coefficients.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
namespace BSD.Plate.Dia

/-- Family of transformations, finite coefficients. -/
structure AdicSeed (S T : Dia TopCat.{0}) where
  app (A : Type) [CommRing A] [Finite A] : (S.B A).Hom (T.B A)
  coeff : ∀ {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (u : A →+ B) (x), T.coeff u (app A x) = app B (S.coeff u x)

/-- Family of transformations, all adic coefficients. -/
structure AdicMap (S T : Dia TopCat.{0}) where
  app (A : Type) [CommRing A] [GalTag A] : (S.B A).Hom (T.B A)
  linear (A : Type) [CommRing A] [GalTag A] : (app A).Linear A
  extB : ∀ {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (u : A →+* B) (x), T.extB u (app A x) = app B (S.extB u x)

variable {S T : Dia TopCat.{0}} (p : ℕ) [Fact p.Prime]

abbrev red (S : Dia TopCat.{0}) (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  S.extB (PadicInt.toZModPow (p := p) n)

abbrev rational (S : Dia TopCat.{0}) (p : ℕ) [Fact p.Prime] :=
  S.extB (algebraMap ℤ_[p] ℚ_[p])

abbrev step (S : Dia TopCat.{0}) (p : ℕ) (n : ℕ) :=
  S.extB (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)))

lemma step_red (n : ℕ) (x : S.B ℤ_[p]) :
    S.step p n (S.red p (n+1) x) = S.red p n x := by
  unfold step red
  rw [extB_extB]
  exact congrArg (fun u => S.extB u x) (GalTag.probes ..)

lemma AdicSeed.linear (u : AdicSeed S T) (A : Type) [CommRing A] [Finite A] :
    (u.app A).Linear A := by
  intro r x
  rw [← S.coeff_scale, ← u.coeff, T.coeff_scale]
  rfl

def Grows (u : AdicMap S T) (s : AdicSeed S T) : Prop :=
  ∀ (A : Type) [CommRing A] [Finite A], u.app A = s.app A

/-- The p-adic lattice results used to grow transformations. -/
structure AdicFit (S : Dia TopCat.{0}) (p : ℕ) [Fact p.Prime] : Prop where
  finite : Module.Finite ℤ_[p] (S.B ℤ_[p])
  red_ext : ∀ x y, (∀ n, S.red p n x = S.red p n y) → x = y
  red_ker : ∀ n x, S.red p n x = 0 ↔ ∃ y, p ^ n • y = x
  red_lift : ∀ x : ∀ n, S.B (ZMod (p ^ n)), (∀ n, S.step p n (x (n+1)) = x n) → ∃ y, ∀ n, S.red p n y = x n
  rat_span : ∀ x, ∃ n : ℕ, ∃ y, S.rational p y = p ^ n • x
  rat_ker : ∀ x, S.rational p x = 0 → ∃ n : ℕ, p ^ n • x = 0

lemma p_pow_smul_injective (n : ℕ) :
    ∀ {x y : S.B ℚ_[p]}, p ^ n • x = p ^ n • y → x = y := by
  intro x y h
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  exact (smul_right_inj (show ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 by exact_mod_cast pow_ne_zero n hp)).mp
    (by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact h)

lemma AdicFit.two (h : AdicFit S p) (g : AdicFit T p)
    (x y) :
    ∃ n : ℕ, (∃ a, S.rational p a = p ^ n • x) ∧
      ∃ b, T.rational p b = p ^ n • y := by
  obtain ⟨n,a,ha⟩ := h.rat_span x
  obtain ⟨m,b,hb⟩ := g.rat_span y
  exact ⟨n+m, ⟨p ^ m • a, by rw [map_nsmul,ha,add_comm,pow_add,mul_smul]⟩,
    p ^ n • b, by rw [map_nsmul,hb,pow_add,mul_smul]⟩

namespace AdicSeed

private lemma lift_int (u : AdicSeed S T) (h : AdicFit T p) :
    ∃ f : (S.B ℤ_[p]).Hom (T.B ℤ_[p]), f.Linear ℤ_[p] ∧
      ∀ n x, T.red p n (f x) = u.app _ (S.red p n x) := by
  have k (x) := h.red_lift (fun n => u.app _ (S.red p n x)) (fun n => by
    unfold step extB
    rw [u.coeff]
    exact congrArg _ (step_red ..))
  choose f hf using k

  let r := AddMonoidHom.mk' f (by
    intro x y
    apply h.red_ext
    intro n
    rw [hf,map_add,map_add,map_add,hf,hf])
  refine ⟨.mkZero r (.of_part ?_) ?_, ?_, fun n x => hf x n⟩
  · intro i x
    change (T.B _).part i (f x) = f _
    apply h.red_ext
    intro n
    rw [← DG.Hom.part_apply₀, hf,hf, DG.Hom.part_apply₀, DG.Hom.part_apply₀]
  · intro x; rw [DG.d_H,DG.d_H,map_zero]
  · intro a x
    change f (a • x) = a • f x
    apply h.red_ext
    intro n
    rw [hf]
    unfold red
    rw [extB_smul,extB_smul,(u.linear _).map_smul]
    exact congrArg _ (hf x n).symm

private lemma lift_rat (h : AdicFit S p) (u : (S.B ℤ_[p]).Hom (T.B ℤ_[p]))
    (hu : u.Linear ℤ_[p]) :
    ∃ f : (S.B ℚ_[p]).Hom (T.B ℚ_[p]), f.Linear ℚ_[p] ∧
      ∀ x, f (S.rational p x) = T.rational p (u x) := by
  have respects (x y) (e : S.rational p x = S.rational p y) :
      T.rational p (u x) = T.rational p (u y) := by
    obtain ⟨n,d⟩ := h.rat_ker (x-y) (by rw [map_sub,e,sub_self])
    rw [smul_sub,sub_eq_zero] at d
    apply p_pow_smul_injective p n
    rw [← map_nsmul,← map_nsmul,← map_nsmul,← map_nsmul,d]
  have k (x) : ∃ y, ∀ n : ℕ, ∀ a, S.rational p a = p ^ n • x →
      T.rational p (u a) = p ^ n • y := by
    obtain ⟨m,b,hb⟩ := h.rat_span x
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    let r := ((p ^ m : ℕ) : ℚ_[p])
    use r⁻¹ • T.rational p (u b)
    intro n a ha
    apply p_pow_smul_injective p m
    rw [smul_comm (p ^ m) (p ^ n), ← Nat.cast_smul_eq_nsmul ℚ_[p] (p ^ m),
      ← Nat.cast_smul_eq_nsmul ℚ_[p] (p ^ m)]

    rw [smul_inv_smul₀ (show r ≠ 0 by unfold r; exact_mod_cast pow_ne_zero m hp),
      Nat.cast_smul_eq_nsmul,← map_nsmul,← map_nsmul,← map_nsmul,← map_nsmul]
    exact respects _ _ (by rw [map_nsmul,map_nsmul,ha,hb,smul_comm])
  choose f hf using k
  let g := AddMonoidHom.mk' f (by
    intro x y
    obtain ⟨n,⟨a,ha⟩,b,hb⟩ := AdicFit.two p h h x y
    apply p_pow_smul_injective p n
    rw [smul_add, ← hf x n a ha, ← hf y n b hb,← map_add,← map_add]
    exact (hf _ _ _ (by rw [map_add,ha,hb,smul_add])).symm)
  have r (a : ℤ_[p]) (x) :
      f (algebraMap _ ℚ_[p] a • x) = algebraMap ℤ_[p] ℚ_[p] a • f x := by
    obtain ⟨n,b,hb⟩ := h.rat_span x
    have e : S.rational p (a • b) = p ^ n • algebraMap ℤ_[p] ℚ_[p] a • x := by
      rw [smul_comm,← hb]
      exact extB_smul ..
    apply p_pow_smul_injective p n
    rw [← hf _ n _ e,smul_comm,← hf _ _ _ hb,hu.map_smul]
    exact extB_smul ..

  refine ⟨.mkZero g (.of_part ?_) ?_, ?_, ?_⟩
  · intro i x
    change (T.B _).part i (f x) = f _
    obtain ⟨n,b,hb⟩ := h.rat_span x
    apply p_pow_smul_injective p n
    rw [← map_nsmul,← hf x n b hb,DG.Hom.part_apply₀,DG.Hom.part_apply₀]
    exact hf _ n _ (by rw [← DG.Hom.part_apply₀,hb,map_nsmul])
  · intro x; rw [DG.d_H,DG.d_H,map_zero]
  · intro a x
    change f (a • x) = a • f x
    obtain ⟨⟨b,c⟩,e⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) a
    apply (smul_right_inj (IsLocalization.map_units ℚ_[p] c).ne_zero).mp
    rw [← r,← mul_smul,← mul_smul,mul_comm,e,r]
  · intro x
    change f _ = _
    simpa using (hf (S.rational p x) 0 x (by simp)).symm

private def compose (u : AdicSeed S T)
    (f : ∀ p, [Fact p.Prime] → (S.B ℤ_[p]).Hom (T.B ℤ_[p]))
    (g : ∀ p, [Fact p.Prime] → (S.B ℚ_[p]).Hom (T.B ℚ_[p])) :
    ∀ (A : Type) [CommRing A] [GalTag A], (S.B A).Hom (T.B A) :=
  fun _ _ tag => GalTag.rec (motive := fun A _ _ => (S.B A).Hom (T.B A)) u.app f g tag

lemma grow_of_fit (u : AdicSeed S T)
    (h : ∀ p, [Fact p.Prime] → AdicFit S p)
    (k : ∀ p, [Fact p.Prime] → AdicFit T p) :
    ∃ v, Grows v u := by
  choose f hf rf using fun (p) [Fact p.Prime] => lift_int p u (k p)
  choose g hg rg using fun (p) [Fact p.Prime] => lift_rat p (h p) (f p) (hf p)
  let a := u.compose f g
  refine ⟨⟨a,?_,?_⟩,fun _ => rfl⟩
  · intro A _ tag
    cases tag
    · exact u.linear _
    · exact hf _
    · exact hg _
  · refine fun {A B} _ _ _ _ => GalTag.maps
      (P := fun A B _ _ _ _ c => ∀ x, T.extB c (a A x) = a B (S.extB c x))
      ?_ ?_ ?_ ?_ ?_ ?_ A B
    · intro A B C _ _ _ _ _ _ c d hc hd x
      rw [← extB_extB,hc,hd,extB_extB]

    · intro A _ _ x; rw [extB_id,extB_id]; rfl
    · intro A B _ _ _ _ c; exact u.coeff c.toAddMonoidHom
    · exact rf
    · intro p _ x; exact (rg p x).symm
    · intro A B _ _ _ _ _ c x
      have z (y : T.B B) : y = 0 := by
        rw [← one_smul B y, Subsingleton.elim (1:B) 0, zero_smul]
      exact (z _).trans (z _).symm

/-- Allow picking extension data without mentioning finiteness. -/
private theorem zero_exists : Nonempty (AdicMap S T) :=
  ⟨⟨fun _ => 0, by intro A _ _ r x; exact (smul_zero r).symm,
    fun u _ => map_zero (T.extB u)⟩⟩

@[no_expose] def full (u : AdicSeed S T) : AdicMap S T :=
  have : Nonempty (AdicMap S T) := zero_exists
  Classical.epsilon (fun v => Grows v u)

def extend (u : AdicSeed S T) (A : Type) [CommRing A] [tag : GalTag A] :
    (S.B A).Hom (T.B A) :=
  GalTag.rec (motive := fun A _ _ => (S.B A).Hom (T.B A))
    u.app (fun _ => u.full.app _) (fun _ => u.full.app _) tag

lemma extend_eq (u : AdicSeed S T)
    (h : ∃ v, Grows v u)
    (A : Type) [CommRing A] [tag : GalTag A] :
    u.extend A = u.full.app A := by
  cases tag
  · have : Nonempty (AdicMap S T) := zero_exists
    exact (Classical.epsilon_spec h _).symm
  · rfl
  · rfl

lemma linear_extend (u : AdicSeed S T) (A : Type) [CommRing A] [tag : GalTag A] :
    (u.extend A).Linear A := by
  cases tag
  · exact u.linear _
  · exact u.full.linear _
  · exact u.full.linear _

lemma extend_fin (u : AdicSeed S T) (A : Type) [CommRing A] [Finite A] :
    u.extend A = u.app A := rfl

end AdicSeed

namespace AdicFit

open Topology

variable {p}

lemma bound (h : AdicFit S p) (l : S.B ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖l (S.rational p x)‖ ≤ C := by
  have := h.finite
  obtain ⟨n,a,e⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := S.B ℤ_[p])
  obtain ⟨c,b⟩ := (Set.finite_range (fun i => ‖l (S.rational p (a i))‖)).bddAbove
  have hp : 0 < max c 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨_,hp,fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ_[p] (Set.range a) := by rw [e]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact le_max_of_le_left (b (Set.mem_range_self i))
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add,map_add]
    exact (Padic.nonarchimedean ..).trans (max_le hy hz)
  | smul r y _ hy =>
    unfold rational
    rw [extB_smul,map_smul,smul_eq_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one r)).trans hy

lemma tendsto (h : AdicFit S p) {I : Type*} {f : Filter I}
    (y : I → S.B ℤ_[p]) (x)
    (e : ∀ n, ∀ᶠ i in f, S.red p n (y i) = S.red p n x)
    (l : S.B ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) :
    Tendsto (fun i => l (S.rational p (y i))) f (𝓝 (l (S.rational p x))) := by
  obtain ⟨C,c,b⟩ := h.bound l
  have hp : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,g⟩ := exists_pow_lt_of_lt_one (div_pos hε c) hp
  filter_upwards [e n] with i hi
  obtain ⟨a,ha⟩ := (h.red_ker n (y i - x)).mp (by rw [map_sub,hi,sub_self])
  rw [dist_eq_norm,← map_sub,← map_sub,← ha,map_nsmul,map_nsmul,nsmul_eq_mul,
    norm_mul,Nat.cast_pow,norm_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b a) (pow_nonneg (norm_nonneg _) n))
    ((lt_div_iff₀ c).mp g)

end AdicFit
end BSD.Plate.Dia

end OAI.NumberTheory.BirchSwinnertonDyer

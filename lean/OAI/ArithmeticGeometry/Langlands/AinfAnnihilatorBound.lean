module

public import OAI.ArithmeticGeometry.Langlands.BoxSmallModules

/-!
# Annihilator estimate

For pairings into a rectangle: the length lost on annihilators is
bounded by the length gained on the primal side. Add one element
killed mod the previous submodule by p. Its cyclic cost is the
infimum of valuations killing it, also bounding the length of the
corresponding torsion submodule in the rectangle.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

theorem boxLen_end_ker (f : M →ₗ[A] M) (h : boxLen p M ≠ ∞) :
    boxLen p f.ker = boxOut p ⊤ f.range := by
  rw [← boxLen_quotient]
  have hf : boxLen p f.range ≠ ∞ :=
    ne_top_of_le_ne_top h (boxLen_le_of_injective _ f.range.subtype_injective)
  apply (ENNReal.add_right_inj hf).mp
  rw [boxLen_range_add_ker, add_comm, boxLen_quotient_add]

private theorem residue_torsion (r : ℚ) (a : A) (U : Submodule A (A ⧸ boxRect p 1 r))
    (h : ∀ x ∈ U, a • x = 0) :
    boxOut p U ⊥ ≤ boxVal p a := by
  let I := boxRect p 1 r
  let f : (A ⧸ I) →ₗ[A] (A ⧸ I) := a • LinearMap.id
  have hk : U ≤ f.ker := fun x hx ↦ LinearMap.mem_ker.mpr (h x hx)
  apply le_trans (boxOut_mono hk le_rfl)
  rw [← boxLen_submodule, boxLen_end_ker f (boxSmall_rect ..).len_ne_top]
  rw [← boxOut_comap_surjective I.mkQ I.mkQ_surjective, comap_top, ← boxOut_pair_p]
  apply boxOut_mono le_rfl
  refine (boxPair_le _).mpr ⟨?_, ?_⟩
  · have hp : I.mkQ (p : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by unfold I; simpa using boxRect_pow p 1 r)
    rw [mem_comap, hp]; exact zero_mem _
  · rw [mem_comap]
    exact ⟨I.mkQ 1, show a • I.mkQ 1 = _ by rw [← map_smul, smul_eq_mul, mul_one]⟩

variable {n : ℕ} {r : ℚ}

theorem boxOut_rect_torsion (U : Submodule A (A ⧸ boxRect p n r)) (a : A)
    (hp : ∀ x ∈ U, (p : A) • x = 0) (ha : ∀ x ∈ U, a • x = 0) :
    boxOut p U ⊥ ≤ boxVal p a := by
  cases n with
  | zero =>
    apply le_trans (boxOut_le_boxLen ..)
    rw [boxLen_rect, Nat.cast_zero, zero_mul]
    exact zero_le
  | succ n =>
    let I := boxRect p 1 r
    let J := boxRect p (n+1) r
    let f : A ⧸ I →ₗ[A] A ⧸ J :=
      I.liftQ (J.mkQ.comp (LinearMap.mulLeft A ((p : A)^n))) (fun x hx ↦ LinearMap.mem_ker.mpr
        (Ideal.Quotient.eq_zero_iff_mem.mpr ((boxRect_mul_pow_mem _ n 1 _ _).mpr hx)))
    have fi : Injective f := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J ((p : A)^n * x) = 0 → _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
      exact (boxRect_mul_pow_mem _ n 1 _ _).mp
    have hr : U ≤ f.range := by
      intro y hy
      obtain ⟨x,rfl⟩ := J.mkQ_surjective y
      have e := hp _ hy
      rw [← map_smul, smul_eq_mul] at e
      have e' : (p : A)^1 * x ∈ boxRect p (1+n) r := by
        rw [pow_one, Nat.add_comm]
        exact Ideal.Quotient.eq_zero_iff_mem.mp e
      rw [boxRect_mul_pow_mem] at e'
      obtain ⟨b,c,rfl⟩ := mem_boxPair.mp e'
      refine ⟨I.mkQ b, ?_⟩
      change J.mkQ ((p : A)^n * b) = _
      have : J.mkQ (c * boxBracket p r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_left c (boxRect_bracket p _ r))
      rw [map_add, this, add_zero, mul_comm b]
    rw [← boxOut_comap_eq f bot_le (hr.trans le_sup_left), comap_bot, LinearMap.ker_eq_bot.mpr fi]
    apply residue_torsion
    intro x hx
    apply fi
    rw [map_smul, map_zero]
    exact ha _ hx

def boxPolar (b : M →ₗ[A] N →ₗ[A] P) (X : Submodule A M) : Submodule A N :=
  ⨅ x ∈ X, (b x).ker

theorem mem_boxPolar {b : M →ₗ[A] N →ₗ[A] P} {y : N} :
    y ∈ boxPolar b X ↔ ∀ x ∈ X, b x y = 0 := by
  simp only [boxPolar, mem_iInf, LinearMap.mem_ker]

theorem mem_boxPolar' {b : M →ₗ[A] N →ₗ[A] P} {y : N} :
    y ∈ boxPolar b X ↔ X ≤ (b.flip y).ker := by
  rw [mem_boxPolar]
  rfl

theorem boxPolar_anti (b : M →ₗ[A] N →ₗ[A] P) (h : X ≤ Y) :
    boxPolar b Y ≤ boxPolar b X :=
  fun _ hy ↦ mem_boxPolar'.mpr (h.trans (mem_boxPolar'.mp hy))

theorem boxPolar_bot (b : M →ₗ[A] N →ₗ[A] P) : boxPolar b ⊥ = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_boxPolar'.mpr bot_le

namespace boxPolar
-- hygiene variable
variable (b : M →ₗ[AinfC p] N →ₗ[AinfC p] AinfC p ⧸ boxRect p n r)

private def Good (X Y : Submodule A M) : Prop :=
  boxOut p (boxPolar b X) (boxPolar b Y) ≤ boxOut p Y X

private theorem refl (X : Submodule A M) : Good b X X := by simp [Good]

private theorem step1 (X : Submodule A M) (x : M) (hp : (p : A) • x ∈ X) :
    Good b X (X ⊔ A ∙ x) := by
  unfold Good
  have hEq : boxPolar b (X ⊔ A ∙ x) = boxPolar b X ⊓ (b x).ker := by
    ext y
    rw [mem_boxPolar', sup_le_iff, span_singleton_le_iff_mem, mem_inf, mem_boxPolar']
    rfl
  let f := LinearMap.toSpanSingleton A M x
  have hf : map f ⊤ ≤ X ⊔ A ∙ x := by
    rintro _ ⟨a,-,rfl⟩
    exact mem_sup_right ((A ∙ x).smul_mem a (mem_span_singleton_self x))
  apply le_trans _ (boxOut_mono hf le_rfl)
  rw [hEq, boxOut_inf_right, ← comap_bot, ← boxOut_map,
    boxOut_map f, boxOut_residue p _ hp]
  have aux (a : A) (ha : a ∈ X.comap f) : ∀ z ∈ (boxPolar b X).map (b x), a • z = 0 := by
    rintro _ ⟨y,hy,rfl⟩
    have e : b (a • x) y = 0 := mem_boxPolar.mp hy _ ha
    rwa [map_smul, LinearMap.smul_apply] at e
  exact le_iInf₂ fun a ha ↦ boxOut_rect_torsion _ a (aux p hp) (aux _ ha)

private theorem trans (h : X ≤ Y) (h' : Y ≤ Z)
    (hx : Good b X Y) (hy : Good b Y Z) : Good b X Z := by
  unfold Good
  rw [← boxOut_add h' h, add_comm]
  exact (boxOut_triangle _ (boxPolar b Y) _).trans (add_le_add hx hy)

private theorem step (k : ℕ) (X : Submodule A M) (x : M) (hp : (p : A)^k • x ∈ X) :
    Good b X (X ⊔ A ∙ x) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at hp
    rw [sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr hp)]
    exact refl ..
  | succ k ih =>
    rw [pow_succ, mul_smul] at hp
    have hl : A ∙ ((p : A) • x) ≤ A ∙ x :=
      (span_singleton_le_iff_mem ..).mpr ((A ∙ x).smul_mem _ (mem_span_singleton_self x))
    apply trans b le_sup_left (sup_le_sup le_rfl hl) (ih _ hp)
    simpa only [sup_assoc, sup_eq_right.mpr hl] using step1 b (X ⊔ A ∙ ((p : A) • x)) x
      (mem_sup_right (mem_span_singleton_self _))

theorem bound (k : ℕ) (hp : ∀ x : M, (p : A)^k • x = 0)
    (h : X ≤ Y) (hy : Y.FG) :
    boxOut p (boxPolar b X) (boxPolar b Y) ≤ boxOut p Y X := by
  classical
  have aux (s : Finset M) : Good b X (X ⊔ span A (s : Set M)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.coe_empty, span_empty, sup_bot_eq]; exact refl ..
    | @insert x s _ ih =>
      rw [Finset.coe_insert, span_insert, sup_comm (A ∙ x), ← sup_assoc]
      exact trans b le_sup_left le_sup_left ih (step b k _ x (by rw [hp]; exact zero_mem _))
  obtain ⟨s,rfl⟩ := hy
  exact (sup_eq_right.mpr h) ▸ aux s

end boxPolar
end OAI.ArithmeticGeometry.Langlands

/-!
# Separation into rectangles

This is the part of rectangular duality needed by clients. We use
the polar length bound twice: `len(polar(polar(X))) ≤ colen(polar(X)) ≤ len(X)`
in a nondegenerate pairing. This yields double orthogonality.
-/

namespace OAI.ArithmeticGeometry.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

theorem boxPolar_as_ker (b : M →ₗ[A] N →ₗ[A] P) (hx : X.FG) :
    ∃ k : ℕ, ∃ f : N →ₗ[A] (Fin k → P), boxPolar b X = f.ker := by
  obtain ⟨k,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hx
  refine ⟨k, LinearMap.pi (fun i ↦ b (v i)), ?_⟩
  ext y
  rw [mem_boxPolar', ← hv, span_le, LinearMap.mem_ker]
  exact ⟨fun h ↦ funext fun i ↦ h ⟨i,rfl⟩, fun h _ ⟨i,hi⟩ ↦ hi ▸ congrFun h i⟩

theorem boxPolar_fg (b : M →ₗ[A] N →ₗ[A] P) (hn : BoxSmall p N) (hp : BoxSmall p P)
    (hx : X.FG) : (boxPolar b X).FG := by
  obtain ⟨k,f,h⟩ := boxPolar_as_ker b hx
  rw [h]
  exact (hn.ker (BoxSmall.pi fun _ ↦ hp) f).fg

theorem BoxSmall.eq_of_len (hm : BoxSmall p M) (hle : X ≤ Y) (hx : X.FG) (hy : Y.FG)
    (h : boxLen p Y ≤ boxLen p X) : X = Y := by
  have hs := (hm.submodule hx).surjective_of_injective (hm.submodule hy)
    (inclusion hle) (inclusion_injective hle) h
  refine le_antisymm hle ?_
  intro y hy
  obtain ⟨x,hx⟩ := hs ⟨y,hy⟩
  have : x.val = y := congrArg Subtype.val hx
  exact this ▸ x.2

variable {n : ℕ} {r : ℚ}

theorem boxPolar_double (b : M →ₗ[A] N →ₗ[A] A ⧸ boxRect p n r)
    (hm : BoxSmall p M) (hn : BoxSmall p N)
    (hperf : boxPolar b.flip ⊤ = ⊥) (hx : X.FG) :
    boxPolar b.flip (boxPolar b X) = X := by
  have hQ := boxSmall_rect p n r
  have hfg := boxPolar_fg b.flip hm hQ (boxPolar_fg b hn hQ hx)
  refine (hm.eq_of_len ?_ hx hfg ?_).symm
  · intro x hx
    exact mem_boxPolar.mpr fun y hy ↦ mem_boxPolar.mp hy x hx
  · have := hn.finite
    obtain ⟨_,_,bm⟩ := hm.bound
    obtain ⟨_,_,bn⟩ := hn.bound
    rw [boxLen_submodule, boxLen_submodule]
    conv_lhs => rw [← hperf]
    apply (boxPolar.bound b.flip _ bn.pow le_top Module.Finite.fg_top).trans
    conv_lhs => rw [← boxPolar_bot b]
    exact boxPolar.bound b _ bm.pow bot_le hx

private theorem exists_pairing (R T ι : Type*) [CommRing R] [CommRing T] [Algebra R T] [Fintype ι] :
    ∃ b : (ι → T) →ₗ[R] (ι → T) →ₗ[R] T, ∀ x, (∀ y, b x y = 0) → x = 0 := by
  classical
  let e := LinearMap.lsum R (fun _ : ι ↦ T) R (M := T)
  let f := LinearMap.pi fun i : ι ↦ (LinearMap.mul R T).comp (LinearMap.proj i)
  refine ⟨e.toLinearMap.comp f, fun x hx ↦ ?_⟩
  funext i
  have h : e (f x) (Pi.single i 1) = 0 := hx _
  unfold e at h
  rw [LinearMap.lsum_piSingle] at h
  exact (mul_one (x i)).symm.trans h

/-- Any fg submodule of a finite sum of rectangles is the kernel of
a map to another such. -/
theorem boxRect_as_ker {ι : Type*} [Finite ι]
    {X : Submodule A (ι → A ⧸ boxRect p n r)} (hx : X.FG) :
    ∃ k : ℕ, ∃ f : (ι → A ⧸ boxRect p n r) →ₗ[A] (Fin k → A ⧸ boxRect p n r), X = f.ker := by
  let := Fintype.ofFinite ι
  obtain ⟨b,hb⟩ := exists_pairing A (A ⧸ boxRect p n r) ι
  have hp : boxPolar b.flip ⊤ = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ (mem_bot _).mpr (hb _ fun y ↦ mem_boxPolar.mp hx y trivial)
  have h := boxSmall_rect p n r
  have hm := BoxSmall.pi (fun _ : ι ↦ h)
  rw [← boxPolar_double b hm hm hp hx]
  exact boxPolar_as_ker b.flip (boxPolar_fg b hm h hx)

/-- Embedding for each fixed annihilating rectangle. -/
theorem BoxSmall.embed (h : BoxSmall p M) (b : BoxBound p M n r) :
    ∃ k : ℕ, ∃ f : M →ₗ[A] (Fin k → A ⧸ boxRect p n r), Injective f := by
  have := h.fp
  obtain ⟨i,g,hg⟩ := b.cover
  obtain ⟨k,f,hf⟩ := boxRect_as_ker (Module.FinitePresentation.fg_ker _ hg)
  obtain ⟨e⟩ : Nonempty (M ≃ₗ[A] f.range) := by
    refine ⟨(g.quotKerEquivOfSurjective hg).symm ≪≫ₗ ?_⟩
    rw [hf]
    exact f.quotKerEquivRange
  exact ⟨k, f.range.subtype.comp e.toLinearMap, f.range.subtype_injective.comp e.injective⟩

end OAI.ArithmeticGeometry.Langlands

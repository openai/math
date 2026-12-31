module

public import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Summands and indecomposables

We also prove the following convenient criterion: dimensions of Hom from
arbitrary tests determine isomorphism class. The dimension of the subspace
of maps from a test U extending across a second test U→V is determined,
using the cokernel as another test. Apply this with a universal map U→V
to copies of the second representation.
-/

@[expose] public section

noncomputable section

open Function Module

universe u

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {k : Type} {G : Type u} [Field k] [Group G]
  {X Y Z : FRep k G}
  {x y z : Class k G}

namespace Class

/-- Direct summand. -/
def Summand (x y : Class k G) : Prop := ∃ z, y = x + z

/-- Indecomposable. -/
def Indecomp (x : Class k G) : Prop :=
  x ≠ 0 ∧ ∀ ⦃y z⦄, x = y + z → y = 0 ∨ z = 0

@[refl]
lemma Summand.refl (x : Class k G) : x.Summand x := ⟨0, (add_zero x).symm⟩

lemma Summand.trans (h : x.Summand y) (h' : y.Summand z) : x.Summand z := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨_, add_assoc ..⟩

lemma Summand.dim_le (h : x.Summand y) : x.dim ≤ y.dim := by
  obtain ⟨_, rfl⟩ := h
  simp

@[simp]
lemma summand_zero_iff : x.Summand 0 ↔ x = 0 :=
  ⟨fun h ↦ x.dim_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using h.dim_le)),
   fun h ↦ by subst x; rfl⟩

lemma Indecomp.dim_pos (h : x.Indecomp) : 0 < x.dim :=
  Nat.pos_of_ne_zero (mt x.dim_eq_zero.mp h.1)

lemma Indecomp.eq_of_summand (hx : x.Indecomp) (h : y.Summand x) (hy : y ≠ 0) : x = y := by
  obtain ⟨z, hz⟩ := h
  rw [hz, (hx.2 hz).resolve_left hy, add_zero]

lemma exists_indecomp_summand (x : Class k G) (hn : x ≠ 0) :
    ∃ y : Class k G, y.Indecomp ∧ y.Summand x := by
  induction h : x.dim using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : x.Indecomp
    · exact ⟨x, hx, .refl _⟩
    unfold Indecomp at hx
    push Not at hx
    obtain ⟨a, b, rfl, ha, hb⟩ := hx hn
    rw [dim_add] at h
    have : b.dim ≠ 0 := mt b.dim_eq_zero.mp hb
    obtain ⟨y, hy, hya⟩ := ih a.dim (by omega) a ha rfl
    exact ⟨y, hy, hya.trans ⟨b, rfl⟩⟩

@[elab_as_elim]
lemma indecomp_induction {P : Class k G → Prop}
    (zero : P 0) (add : ∀ x y : Class k G, x.Indecomp → P y → P (x + y))
    (x : Class k G) : P x := by
  induction h : x.dim using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : x = 0
    · rwa [hx]
    obtain ⟨a, ha, b, rfl⟩ := x.exists_indecomp_summand hx
    rw [dim_add] at h
    exact add a b ha (ih b.dim (by have := ha.dim_pos; omega) b rfl)

end Class

/-- Summand. -/
abbrev Summand (X Y : FRep k G) := X.cl.Summand Y.cl

/-- Indecomposable. -/
abbrev Indecomp (X : FRep k G) := X.cl.Indecomp

lemma summand_iff_exists_retraction : X.Summand Y ↔
    ∃ (i : X.Hom Y) (r : Y.Hom X), LeftInverse r i := by
  constructor
  · rintro ⟨z, hz⟩
    induction z with
    | cl Z =>
      obtain ⟨e⟩ : Y.Iso (X.prod Z) := cl_eq_iff.mp (by rw [hz, cl_prod])
      exact ⟨e.symm.toIntertwiningMap.comp (X.inl Z), (X.fst Z).comp e.toIntertwiningMap,
        fun v ↦ congrArg (X.fst Z) (e.toLinearEquiv.apply_symm_apply (X.inl Z v))⟩
  · rintro ⟨i, r, h⟩
    have h' : Y.Iso (X.prod (Y.quot i.range)) :=
      ⟨(i.shortExact_range h.injective).splitLeft r h⟩
    exact ⟨_, h'.cl.trans (cl_prod ..)⟩

lemma summand_of_bijective (i : X.Hom Y) (r : Y.Hom X) (h : Bijective (r.comp i)) :
    X.Summand Y :=
  let e := (r.comp i).ofBijective h
  summand_iff_exists_retraction.mpr ⟨i, e.symm.toIntertwiningMap.comp r,
    fun v ↦ e.toLinearEquiv.symm_apply_apply v⟩

lemma iso_prod_of_isCompl {S T : X.Subrep} (h : IsCompl S T) :
    X.Iso ((X.sub S).prod (X.sub T)) := by
  have hz := Subrepresentation.isCompl_iff_isCompl.mp h
  apply Iso.symm
  exact ⟨((X.subtype S).coprod (X.subtype T)).ofBijective
    (Submodule.prodEquivOfIsCompl _ _ hz).bijective⟩

lemma Indecomp.of_isCompl (hx : X.Indecomp) {S T : X.Subrep} (h : IsCompl S T) :
    S = ⊥ ∨ T = ⊥ := by
  have he := (iso_prod_of_isCompl h).cl
  rw [cl_prod] at he
  simpa only [← Class.dim_eq_zero, Class.dim_cl, dim_sub_eq_zero] using hx.2 he

open Filter in
lemma Indecomp.bijective_or_nilpotent (hx : X.Indecomp) (f : X.Hom X) :
    Bijective f ∨ IsNilpotent (f.toLinearMap : End k X) := by
  let F : End k X := f.toLinearMap
  have hc (g : G) : Commute F (X.ρ g) := f.isIntertwining' g
  obtain ⟨n, h, hn⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow F).and
    (eventually_gt_atTop 0)).exists
  let p : X.Hom X := ⟨F ^ n, fun g ↦ ((hc g).pow_left n).eq⟩
  have hp : IsCompl p.ker p.range := Subrepresentation.isCompl_iff_isCompl.mpr h
  rcases hx.of_isCompl hp with hk | hr
  · have hu : IsUnit (F ^ n) := (End.isUnit_iff _).mpr
      (p.bijective_of_injective_of_dim (p.ker_eq_bot.mp hk) rfl)
    exact .inl ((End.isUnit_iff F).mp ((isUnit_pow_iff hn.ne').mp hu))
  · exact .inr ⟨n, congrArg Representation.IntertwiningMap.toLinearMap
      (p.range_eq_bot.mp hr)⟩

lemma Indecomp.bijective_or (hx : X.Indecomp) (f g : X.Hom X)
    (h : ∀ x : X, f x + g x = x) : Bijective f ∨ Bijective g := by
  rcases hx.bijective_or_nilpotent f with hf | hf
  · exact .inl hf
  right
  apply (End.isUnit_iff g.toLinearMap).mp
  have he : (g.toLinearMap : End k X) = 1 - f.toLinearMap :=
    LinearMap.ext fun v ↦ eq_sub_of_add_eq' (h v)
  rw [he]
  exact hf.isUnit_one_sub

lemma Indecomp.summand_of_prod (hx : X.Indecomp) (h : X.Summand (Y.prod Z)) :
    X.Summand Y ∨ X.Summand Z := by
  obtain ⟨i, r, hr⟩ := summand_iff_exists_retraction.mp h
  let i₁ := (Y.fst Z).comp i
  let i₂ := (Y.snd Z).comp i
  let r₁ := r.comp (Y.inl Z)
  let r₂ := r.comp (Y.inr Z)
  exact (hx.bijective_or (r₁.comp i₁) (r₂.comp i₂) fun v ↦ by
    change r ((i v).1, 0) + r (0, (i v).2) = v
    have e : ((i v).1, 0) + (0, (i v).2) = i v := by
      exact Prod.ext (add_zero _) (zero_add _)
    rw [← map_add, e, hr]).imp (summand_of_bijective i₁ r₁) (summand_of_bijective i₂ r₂)

namespace Class

lemma Indecomp.summand_of_add (hx : x.Indecomp) (h : x.Summand (y + z)) :
    x.Summand y ∨ x.Summand z := by
  induction x; induction y; induction z
  rw [← cl_prod] at h
  exact FRep.Indecomp.summand_of_prod hx h

lemma Indecomp.summand_of_nsmul (hx : x.Indecomp) {n : ℕ} (h : x.Summand (n • y)) :
    x.Summand y := by
  induction n with
  | zero =>
    rw [zero_smul, summand_zero_iff] at h
    exact (hx.1 h).elim
  | succ n ih =>
    rw [succ_nsmul] at h
    exact (hx.summand_of_add h).elim ih id

end Class

/-! ## Testing isomorphism by Hom dimension -/

namespace Hom

variable (f : X.Hom Y) (Z)

/-- Precomposition on intertwiners. -/
def pullMap : Y.Hom Z →ₗ[k] X.Hom Z where
  toFun g := g.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pullMap_injective (hf : Surjective f) : Injective (pullMap Z f) := by
  intro g h he
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun m : X.Hom Z ↦ m x) he

lemma pullMap_ker : (pullMap Z f).ker = (pullMap Z (Y.mkQ f.range)).range := by
  apply le_antisymm
  · intro g hg
    have he : pullMap Z f g = 0 := hg
    have h : f.range ≤ g.ker := by
      rintro _ ⟨x, rfl⟩
      exact congrArg (fun m : X.Hom Z ↦ m x) he
    exact ⟨g.liftQ _ h, by ext; rfl⟩
  · rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext x
    change g (Y.mkQ f.range (f x)) = 0
    rw [(Y.mkQ_eq_zero f.range (x := f x)).mpr ⟨x, rfl⟩, map_zero]

lemma pullMap_surjective_iff :
    Surjective (pullMap Z f) ↔ X.homDim Z + (Y.quot f.range).homDim Z = Y.homDim Z := by
  rw [← LinearMap.range_eq_top]
  have h := (pullMap Z f).finrank_range_add_finrank_ker
  rw [pullMap_ker, LinearMap.finrank_range_of_inj
    (pullMap_injective Z _ (Y.mkQ_surjective _))] at h
  rw [homDim, homDim, homDim, ← h, add_left_inj]
  exact ⟨fun e ↦ by rw [e, finrank_top], fun e ↦ Submodule.eq_top_of_finrank_eq e.symm⟩

end Hom

private lemma exists_test_map (X Y : FRep k G) :
    ∃ i : X.Hom (Y.copies (X.homDim Y)), Surjective (Hom.pullMap Y i) := by
  let b : Basis (Fin (X.homDim Y)) k (X.Hom Y) := finBasis k (X.Hom Y)
  let i : X.Hom (Y.copies (X.homDim Y)) := piMk (fun j ↦ b j)
  refine ⟨i, LinearMap.range_eq_top.mp ?_⟩
  refine top_unique ?_
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact ⟨proj (fun _ ↦ Y) j, by ext; rfl⟩

namespace Class

lemma summand_nsmul_of_homDim (h : ∀ u : Class k G, u.homDim x = u.homDim y) :
    x.Summand (x.homDim y • y) := by
  induction x with
  | cl X =>
    induction y with
    | cl Y =>
      have hd (U : FRep k G) : U.homDim X = U.homDim Y := by simpa using h U.cl
      obtain ⟨i, hi⟩ := exists_test_map X Y
      have hi' : Surjective (Hom.pullMap X i) := by
        rw [Hom.pullMap_surjective_iff, hd, hd, hd, ← Hom.pullMap_surjective_iff]
        exact hi
      obtain ⟨p, hp⟩ := hi' X.idHom
      rw [homDim_cl, ← cl_copies]
      exact summand_iff_exists_retraction.mpr ⟨i, p, fun v ↦
        congrArg (fun m : X.Hom X ↦ m v) hp⟩

lemma eq_of_homDim (h : ∀ u : Class k G, u.homDim x = u.homDim y) : x = y := by
  induction x using indecomp_induction generalizing y with
  | zero =>
    have he : y.Summand (y.homDim 0 • 0) := summand_nsmul_of_homDim fun u ↦ (h u).symm
    exact (show y = 0 by simpa using he).symm
  | add a b ha ih =>
    have hs := summand_nsmul_of_homDim h
    obtain ⟨c, rfl⟩ := ha.summand_of_nsmul ((show a.Summand (a + b) from ⟨_, rfl⟩).trans hs)
    exact congrArg (a + ·) (ih fun u ↦ by simpa only [homDim_add_right, add_right_inj] using h u)

instance : IsCancelAdd (Class k G) where
  add_left_cancel a x y h :=
    eq_of_homDim fun u ↦ by simpa using congrArg u.homDim h
  add_right_cancel a x y h :=
    eq_of_homDim fun u ↦ by simpa using congrArg u.homDim h

instance : IsAddTorsionFree (Class k G) where
  nsmul_right_injective n hn x y h :=
    eq_of_homDim fun u ↦ nsmul_right_injective hn (by
      simpa only [homDim_nsmul_right] using congrArg u.homDim h)

end Class

lemma iso_of_homDim (h : ∀ U : FRep k G, U.homDim X = U.homDim Y) : X.Iso Y := by
  apply cl_eq_iff.mp
  apply Class.eq_of_homDim
  intro u; cases u; simpa using h _

lemma iso_prod_cancel_left : (X.prod Y).Iso (X.prod Z) ↔ Y.Iso Z := by
  simp only [← cl_eq_iff, cl_prod, add_right_inj]

lemma iso_prod_cancel_right : (X.prod Z).Iso (Y.prod Z) ↔ X.Iso Y := by
  simp only [← cl_eq_iff, cl_prod, add_left_inj]

lemma iso_copies_iff {n : ℕ} (hn : n ≠ 0) : (X.copies n).Iso (Y.copies n) ↔ X.Iso Y := by
  simp only [← cl_eq_iff, cl_copies, (nsmul_right_injective hn).eq_iff]

namespace Class

variable (k G) in
/-- Type of indecomposable classes. -/
abbrev Atoms := {x : Class k G // x.Indecomp}

variable {s t : Multiset (Atoms k G)}

variable (k G) in
/-- Assemble indecomposable parts. -/
def assemble : Multiset (Atoms k G) →+ Class k G where
  toFun s := (s.map Subtype.val).sum
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp]
lemma assemble_cons (a : Atoms k G) (s) :
    assemble k G (a ::ₘ s) = a.val + assemble k G s := by
  simp [assemble]

lemma summand_assemble (a : Atoms k G) :
    a.val.Summand (assemble k G s) ↔ a ∈ s := by
  constructor
  · induction s using Multiset.induction with
    | empty => simp [a.property.1]
    | cons b s ih =>
      rw [assemble_cons, Multiset.mem_cons]
      intro h
      rcases a.property.summand_of_add h with h' | h'
      · exact .inl (Subtype.ext (b.property.eq_of_summand h' a.property.1).symm)
      · exact .inr (ih h')
  · intro h
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
    exact ⟨_, assemble_cons _ _⟩

lemma bijective_assemble : Bijective (assemble k G) := by
  classical
  constructor
  · intro s t h
    induction s using Multiset.induction generalizing t with
    | empty =>
      ext a
      have : a ∉ t := by rw [← summand_assemble, ← h, summand_assemble]; simp
      simp [Multiset.count_eq_zero.mpr this]
    | cons a s ih =>
      have : a ∈ t := by rw [← summand_assemble, ← h, summand_assemble]; simp
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem this
      rw [assemble_cons, assemble_cons, add_right_inj] at h
      rw [ih h]
  · intro x
    induction x using indecomp_induction with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha ih =>
      obtain ⟨s, rfl⟩ := ih
      exact ⟨⟨a, ha⟩ ::ₘ s, assemble_cons _ _⟩

variable (k G) in
/-- Krull–Schmidt decomposition. -/
def decomposition : Class k G ≃+ Multiset (Atoms k G) :=
  (AddEquiv.ofBijective (assemble k G) bijective_assemble).symm

@[simp]
lemma assemble_decomposition (x : Class k G) : assemble k G (decomposition k G x) = x :=
  (decomposition k G).symm_apply_apply x

lemma mem_decomposition (x : Class k G) (a : Atoms k G) :
    a ∈ decomposition k G x ↔ a.val.Summand x := by
  rw [← summand_assemble, assemble_decomposition]

end Class

end OAI.NumberTheory.Langlands.FRep

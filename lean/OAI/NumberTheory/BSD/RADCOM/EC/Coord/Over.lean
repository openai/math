module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Galois
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fix
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Group

/-!
# Morphisms and fields of definition

A morphism (including global point) defined over F has Galois invariance
like that of functions. We use this for morphisms from, to and between
powers of curves. Supposing a line over F, we can also descend a section
of it by evaluating at points over F.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

namespace Space.Hom

section
variable {A : Type} [CommRing A] {X X' Y Y' Z Z' : Space A}
variable (σ : A →+* A)

def castBase (e : X.base σ = X') (d : Y.base σ = Y') (f : X ⟶ Y) : X' ⟶ Y' :=
  d ▸ e ▸ f.base σ

lemma castBase_id (e : X.base σ = X') :
    castBase σ e e (𝟙 X) = 𝟙 X' := by
  cases e; rfl

lemma castBase_comp (e : X.base σ = X') (d : Y.base σ = Y') (c : Z.base σ = Z')
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    castBase σ e c (f ≫ g) = castBase σ e d f ≫ castBase σ d c g := by
  cases e; cases d; cases c; rfl

lemma castExtend_comap (e : X.base σ = X') (d : Y.base σ = Y')
    (f : X ⟶ Y) (s : Y.Fn) :
    castExtend σ e (f.comap s) =
      (castBase σ e d f).comap (castExtend σ d s) := by
  cases e; cases d; rfl

lemma castBase_pull (e : X.base σ = X') (d : Y.base σ = Y')
    (f : X ⟶ Y) (L : Line Y) :
    Line.castBase σ e (L.pull f) =
      (Line.castBase σ d L).pull (castBase σ e d f) := by
  cases e; cases d; rfl

lemma castBase_castBase (τ : A →+* A)
    (e : X.base τ = Y) (d : Y.base σ = Z) (h : X.base (σ.comp τ) = Z)
    (e' : X'.base τ = Y') (d' : Y'.base σ = Z') (h' : X'.base (σ.comp τ) = Z')
    (f : X ⟶ X') :
    castBase σ d d' (castBase τ e e' f) =
      castBase (σ.comp τ) h h' f := by
  cases e; cases e'; cases d; cases d'; rfl

lemma castBase_proj {ι : Type} {G G' : ι → Space A}
    (e : (fun i => (G i).base σ) = G') (i : ι) :
    castBase (X := Space.pi G) σ (congrArg Space.pi e) (congrFun e i) (proj G i) = proj G' i := by
  cases e; rfl

lemma castBase_add [Space.Group Y] (e : X.base σ = X')
    (f g : X ⟶ Y) :
    castBase σ e rfl (f + g) = castBase σ e rfl f + castBase σ e rfl g := by
  cases e; exact base_add f g σ

end
end Space.Hom

variable {X Y Z : Space KB} [X.GalStable] [Y.GalStable] [Z.GalStable]
variable {ι : Type} {G : ι → Space KB} [∀ i, (G i).GalStable]
variable {F F' : NF}

namespace Space

instance : (pt KB).GalStable := ⟨fun _ => rfl⟩

instance : (pi G).GalStable :=
  ⟨fun σ => (congrArg pi (funext fun i =>
    GalStable.base_eq (X := G i) σ) : _)⟩

namespace Hom
variable (σ τ : Gal(KB/ℚ))

/-- Twist of a morphism. -/
def twist (f : X ⟶ Y) : X ⟶ Y :=
  castBase σ.toRingHom (GalStable.base_eq σ) (GalStable.base_eq σ) f

@[simp] lemma twist_id : twist σ (𝟙 X) = 𝟙 X :=
  castBase_id _ _

lemma twist_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    twist σ (f ≫ g) = twist σ f ≫ twist σ g :=
  castBase_comp _ _ _ _ f g

@[simp] lemma twist_one (f : X ⟶ Y) : twist 1 f = f := rfl

lemma twist_mul (f : X ⟶ Y) :
    twist (σ * τ) f = twist σ (twist τ f) :=
  (castBase_castBase σ.toRingHom τ.toRingHom _ _ _ _ _ _ f).symm

@[simp] lemma twist_inv_twist (f : X ⟶ Y) : twist σ⁻¹ (twist σ f) = f := by
  rw [← twist_mul, inv_mul_cancel, twist_one]

@[simp] lemma twist_twist_inv (f : X ⟶ Y) : twist σ (twist σ⁻¹ f) = f := by
  rw [← twist_mul, mul_inv_cancel, twist_one]

@[simp] lemma twist_toPt : twist σ X.toPt = X.toPt :=
  Subsingleton.elim ..

@[simp] lemma twist_proj (i : ι) : twist σ (proj G i) = proj G i :=
  castBase_proj σ.toRingHom (funext fun _ => GalStable.base_eq σ) i

omit [X.GalStable] [∀ i, (G i).GalStable] in
lemma eq_of_proj {f g : X ⟶ Space.pi G}
    (h : ∀ i, f ≫ proj G i = g ≫ proj G i) : f = g :=
  ext _ _ fun x => funext fun i =>
    congrArg (fun m : X ⟶ G i => m x) (h i)

lemma twist_pi (f : ∀ i, X ⟶ G i) :
    twist σ (pi f) = pi fun i => twist σ (f i) := by
  refine eq_of_proj fun i => ?_
  calc
    _ = twist σ (pi f ≫ proj G i) := by rw [twist_comp, twist_proj]
    _ = _ := rfl

end Hom

/-- Group law on X is defined over ℚ. -/
class GalStableGroup (X : Space KB) [X.GalStable] [X.Group] : Prop where
  twist_add (σ : Gal(KB/ℚ)) {Y : Space KB} [Y.GalStable] (f g : Y ⟶ X) :
    (f + g).twist σ = f.twist σ + g.twist σ

instance [∀ i, (G i).Group] [∀ i, (G i).GalStableGroup] :
    (pi G).GalStableGroup where
  twist_add σ {Y} _ f g := by
    refine Hom.eq_of_proj fun i => ?_
    have h (u : Y ⟶ pi G) :
        u.twist σ ≫ proj G i = (u ≫ proj G i).twist σ := by
      rw [Hom.twist_comp, Hom.twist_proj]

    rw [h, Hom.Additive.proj.add_comp, Hom.Additive.proj.add_comp,
        h, h, GalStableGroup.twist_add]

namespace Hom

export _root_.OAI.NumberTheory.BSD.RADCOM.AG.Space.GalStableGroup (twist_add)

section
variable [Y.Group] [Y.GalStableGroup] (σ : Gal(KB/ℚ))

def twistAdd : (X ⟶ Y) →+ (X ⟶ Y) :=
  .mk' (twist σ) (twist_add σ)

@[simp] lemma twist_zero : twist σ (0 : X ⟶ Y) = 0 :=
  map_zero (twistAdd σ)

lemma twist_neg (f : X ⟶ Y) :
    twist σ (-f) = -twist σ f :=
  map_neg (twistAdd σ) f

lemma twist_sub (f g : X ⟶ Y) :
    twist σ (f - g) = twist σ f - twist σ g :=
  map_sub (twistAdd σ) f g

lemma twist_nsmul (n : ℕ) (f : X ⟶ Y) :
    twist σ (n • f) = n • twist σ f :=
  map_nsmul (twistAdd σ) n f

lemma twist_zsmul (n : ℤ) (f : X ⟶ Y) :
    twist σ (n • f) = n • twist σ f :=
  map_zsmul (twistAdd σ) n f

lemma twist_translate (p : pt KB ⟶ Y) :
    twist σ (translate p) = translate (twist σ p) := by
  unfold translate
  rw [twist_add, twist_comp, twist_id, twist_toPt]

end

/-- A morphism defined over F. -/
def Over (F : NF) (f : X ⟶ Y) : Prop :=
  ∀ σ ∈ F.fix, twist σ f = f

namespace Over
variable {f g : X ⟶ Y}

lemma mono (hf : Over F f) (h : F ≤ F') : Over F' f :=
  fun σ hσ => hf σ (NF.fix_antitone h hσ)

lemma id : Over F (𝟙 X) := fun σ _ => twist_id σ

lemma toPt : Over F X.toPt := fun σ _ => twist_toPt σ

lemma comp {g : Y ⟶ Z} (hf : Over F f) (hg : Over F g) :
    Over F (f ≫ g) :=
  fun σ h => by rw [twist_comp, hf σ h, hg σ h]

lemma proj (i : ι) : Over F (proj G i) :=
  fun σ _ => twist_proj σ i

lemma of_proj {u : X ⟶ Space.pi G}
    (h : ∀ i, Over F (u ≫ Space.proj G i)) : Over F u := by
  intro σ hσ
  refine eq_of_proj fun i => ?_
  simpa only [twist_comp, twist_proj] using h i σ hσ

lemma pi {u : ∀ i, X ⟶ G i} (h : ∀ i, Over F (u i)) : Over F (Hom.pi u) :=
  of_proj h

variable [Y.Group] [Y.GalStableGroup]

lemma zero : Over F (0 : X ⟶ Y) :=
  fun σ _ => twist_zero σ

lemma add (hf : Over F f) (hg : Over F g) : Over F (f + g) :=
  fun σ h => by rw [twist_add, hf σ h, hg σ h]

lemma neg (hf : Over F f) : Over F (-f) :=
  fun σ h => by rw [twist_neg, hf σ h]

lemma sub (hf : Over F f) (hg : Over F g) : Over F (f - g) :=
  fun σ h => by rw [twist_sub, hf σ h, hg σ h]

lemma nsmul (hf : Over F f) (n : ℕ) : Over F (n • f) :=
  fun σ h => by rw [twist_nsmul, hf σ h]

lemma zsmul (hf : Over F f) (n : ℤ) : Over F (n • f) :=
  fun σ h => by rw [twist_zsmul, hf σ h]

lemma translate {p : pt KB ⟶ Y} (hp : Over F p) : Over F (Space.translate p) :=
  fun σ h => by rw [twist_translate, hp σ h]

end Over
end Hom

lemma twist_comap (σ : Gal(KB/ℚ)) (f : X ⟶ Y) (s : Y.Fn) :
    X.twist σ (f.comap s) = (f.twist σ).comap (Y.twist σ s) :=
  Hom.castExtend_comap _ _ _ _ _

lemma Fn.Over.comap {s : Y.Fn} {f : X ⟶ Y} (hs : Over F s)
    (hf : f.Over F) : Over F (f.comap s) :=
  fun σ h => by rw [twist_comap, hf σ h, hs σ h]

end Space

namespace Line

lemma twist_pull (σ : Gal(KB/ℚ)) (L : Line Y) (f : X ⟶ Y) :
    twist σ (L.pull f) = (twist σ L).pull (f.twist σ) :=
  Hom.castBase_pull _ _ _ _ _

lemma Over.pull {L : Line Y} {f : X ⟶ Y} (hL : Over F L)
    (hf : f.Over F) : Over F (L.pull f) :=
  fun σ h => by rw [twist_pull, hf σ h, hL σ h]

end Line

namespace Space

omit [X.GalStable] in
private lemma value_eq {s : X.Fn} {L : Line X} (hs : s ∈ L.sects)
    {p : pt KB ⟶ X} (hz : L.pull p = 0) :
    p.comap s = algebraMap KB _ (s (value p)) := by
  have h : p.comap s ∈ (pt KB).Reg :=
    Line.mem_zero.mp (hz ▸ L.comap_mem p hs)
  ext R o
  let g : Grid (fun _ : Unit => LR.self KB) R := .one (Algebra.ofId KB R)
  exact mem_Reg.mp h g (fun _ => ())

/-- Value of the twisted section at a twisted point. -/
lemma twist_value {s : X.Fn} {L : Line X} (hs : s ∈ L.sects)
    {p : pt KB ⟶ X} (hz : L.pull p = 0) (σ : Gal(KB/ℚ)) :
    X.twist σ s (value (p.twist σ)) = σ (s (value p)) := by
  have h := congrArg ((pt KB).twist σ) (value_eq hs hz)
  rw [twist_comap, twist_algebraMap] at h
  exact congrArg (Fn.eval (() : pt KB (LR.self KB))) h

lemma Fn.Over.value {s : X.Fn} {L : Line X} {p : pt KB ⟶ X}
    (hs : Over F s) (hp : p.Over F) (h : s ∈ L.sects) (hz : L.pull p = 0) :
    (s (Space.value p) : KB) ∈ F :=
  F.mem_iff_fix.mpr (fun σ hσ => by
    rw [← twist_value h hz σ, hs σ hσ, hp σ hσ])

end Space


private lemma finitely_test {M : Type*} [AddCommGroup M] [Module KB M]
    [FiniteDimensional KB M] {κ : Type*} (tests : κ → Submodule KB M) :
    ∃ s : Finset κ, ∀ x : M, (∀ i ∈ s, x ∈ tests i) → ∀ i, x ∈ tests i := by
  classical
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := WellFoundedLT.exists_minimal inferInstance
    (Set.range (fun s : Finset κ => s.inf tests)) ⟨_, ∅, rfl⟩
  refine ⟨s, fun x hx i => ?_⟩
  have le : s.inf tests ≤ (insert i s).inf tests :=
    h ⟨_, rfl⟩ (by rw [Finset.inf_insert]; exact inf_le_right)
  rw [Finset.inf_insert] at le
  apply (le.trans inf_le_left)
  simpa only [Finset.inf_eq_iInf, Submodule.mem_iInf] using hx

/-- If evaluation on points over varying number fields detects sections,
each section is over some number field. -/
lemma Line.exists_over {L : Line X} [FiniteDimensional KB L.sects]
    (hL : L.Over F)
    (detect : ∀ t ∈ L.sects, (∀ K (p : pt KB ⟶ X), L.pull p = 0 →
      p.Over K → t (value p) = 0) → t = 0)
    {s : X.Fn} (hs : s ∈ L.sects) : ∃ K, s.Over K := by
  let ι := {p : pt KB ⟶ X // L.pull p = 0 ∧ ∃ K, p.Over K}
  let ev (i : ι) : L.sects →ₗ[KB] KB :=
    (Fn.eval (value i.val)).toLinearMap.comp (L.sects.restrictScalars KB).subtype

  obtain ⟨u, hu⟩ := finitely_test (fun i => (ev i).ker)
  have ex (i : ι) : ∃ K : NF, i.val.Over K ∧ (s (value i.val) : KB) ∈ K := by
    obtain ⟨K, hK⟩ := i.property.2
    obtain ⟨K', hK'⟩ := NF.exists_mem (s (value i.val))
    exact ⟨K ⊔ K', hK.mono le_sup_left, (le_sup_right (a := K)) hK'⟩
  choose K hK using ex
  let B := F ⊔ u.sup K
  refine ⟨B, fun σ hσ => ?_⟩
  apply sub_eq_zero.mp
  have hm : X.twist σ s - s ∈ L.sects := L.sects.sub_mem
    ((hL.mono (show F ≤ B from le_sup_left)).twist_mem hσ hs) hs
  apply detect _ hm
  intro K' p hz hp
  refine hu ⟨_, hm⟩ ?_ ⟨p, hz, K', hp⟩
  intro i hi
  change X.twist σ s (value i.val) - s (value i.val) = 0
  have hk : σ ∈ (K i).fix := NF.fix_antitone
    ((Finset.le_sup (f := K) hi).trans le_sup_right) hσ
  have h := twist_value hs i.property.1 σ
  rw [(hK i).1 σ hk, (K i).mem_fix.mp hk _ (hK i).2] at h
  exact sub_eq_zero.mpr h

end OAI.NumberTheory.BSD.RADCOM.AG

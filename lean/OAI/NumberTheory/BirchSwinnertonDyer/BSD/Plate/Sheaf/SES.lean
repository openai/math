module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# Short exact sequences of sheaves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B C : Sheaf X} {f : CMap Y X}

/-- Stalkwise exactness, allowing shifts. -/
def ExactHom (u : A.Hom B i) (v : B.Hom C j) : Prop :=
  ∀ x, Function.Exact (u x) (v x)

/-- Stalkwise short exact sequence. -/
structure SES (u : A.Hom B) (v : B.Hom C) : Prop where
  injective : u.Injective
  exact : ExactHom u v
  surjective : v.Surjective

namespace ExactHom
variable {u : A.Hom B i} {v : B.Hom C j}

theorem stalk (h : ExactHom u v) (x) : Function.Exact (u x) (v x) := h x

theorem zero (h : ExactHom u v) (x a) : v x (u x a) = 0 :=
  (h x _).mpr ⟨_,rfl⟩

theorem compose_eq_zero (h : ExactHom u v) : v.compose u = 0 := by
  ext; exact h.zero ..

theorem pull (h : ExactHom u v) (f : CMap Y X) : ExactHom (u.pull f) (v.pull f) :=
  fun _ => h _

theorem iff_range : ExactHom u v ↔ u.range = v.ker :=
  ⟨fun h => Sub.ext fun x => DG.exact_iff_range.mp (h x),
   fun e x => DG.exact_iff_range.mpr (DFunLike.congr_fun e x)⟩

theorem range (h : ExactHom u v) : u.range = v.ker := iff_range.mp h

theorem Γ (h : ExactHom u v) (hu : u.Injective) : Function.Exact u.Γ v.Γ := by
  intro s
  constructor
  · intro e
    have pt (x) : v x (s x) = 0 := DFunLike.congr_fun e x
    exact hu.lift_Γ s (fun x => (h x _).mp (pt x))
  · rintro ⟨t,rfl⟩; exact Sheaf.Γ.ext fun _ => h.zero ..

theorem on (h : ExactHom u v) (hu : u.Injective) (U) :
    Function.Exact (u.on U) (v.on U) :=
  (h.pull (.subtype U)).Γ (fun _ => hu _)

end ExactHom

theorem surjective_iff_exactHom_zero (u : A.Hom B i) :
    u.Surjective ↔ ExactHom u (0 : B.Hom B) :=
  ⟨fun h x b => ⟨fun _ => h x b, fun _ => rfl⟩, fun h x b => (h x b).mp rfl⟩

theorem injective_iff_exactHom_zero (u : A.Hom B i) :
    u.Injective ↔ ExactHom (0 : A.Hom A) u := by
  constructor
  · intro h x a
    exact ⟨fun e => ⟨0,h x ((map_zero _).trans e.symm)⟩, by rintro ⟨_,rfl⟩; exact map_zero _⟩
  · intro h x
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro a e
    obtain ⟨_,rfl⟩ := (h x a).mp e
    rfl

namespace SES

variable {u : A.Hom B} {v : B.Hom C} (s : SES u v)

theorem of_stalk (h : ∀ x, DG.SES (u x) (v x)) : SES u v :=
  ⟨fun x => (h x).injective,fun x => (h x).exact,fun x => (h x).surjective⟩

include s

theorem stalk (x) : DG.SES (u x) (v x) :=
  ⟨s.injective x, s.exact x, s.surjective x⟩

theorem pull (f : CMap Y X) : SES (u.pull f) (v.pull f) :=
  of_stalk fun _ => s.stalk _

theorem exact_Γ : Function.Exact u.Γ v.Γ := s.exact.Γ s.injective

theorem exact_on (U) : Function.Exact (u.on U) (v.on U) := s.exact.on s.injective U

theorem Γ_of_surjective (h : Function.Surjective v.Γ) : DG.SES u.Γ v.Γ :=
  ⟨s.injective.Γ, s.exact_Γ,h⟩

theorem on_of_surjective (U) (h : Function.Surjective (v.on U)) : DG.SES (u.on U) (v.on U) :=
  (s.pull _).Γ_of_surjective h

end SES

theorem Map.exists_good_lift (u : A.Hom B i) {t} (g : B.Good x t)
    (h : ∀ z, ∃ a, u z a = t z) :
    ∃ w, A.Good x w ∧ ∀ z, u z (w z) = t z := by
  classical
  obtain ⟨s,hs,_,e⟩ := u.realize_lift g (h x).choose_spec
  let w z := if u z (s z) = t z then s z else (h z).choose
  refine ⟨w,hs.congr (e.mono fun z hz => (_root_.ite_eq_left hz).symm),fun z => ?_⟩
  unfold w
  split
  · assumption
  · exact (h z).choose_spec

namespace SES

variable {u : A.Hom B} {v : B.Hom C} (s : SES u v)
include s

theorem zero (x a) : v x (u x a) = 0 := s.exact.zero x a

theorem range : u.range = v.ker := s.exact.range

def δ : C.H.Hom A.H 1 where
  at_ x := (s.stalk x).δ
  good' {x w} hw := by
    obtain ⟨c,hc,g,e⟩ := H_good.mp hw
    obtain ⟨b,hb,d⟩ := v.exists_good_lift hc (fun z => s.surjective z _)
    obtain ⟨a,ha,m⟩ := u.exists_good_lift hb.d (fun z => (s.exact z _).mp (by
      rw [← (v z).d_apply₀,d,(g z).eq]))
    have k z := (s.stalk z).cycle_lift_d (m z)
    refine (ha.cl k).congr (e.mono fun z hz => ?_)
    rw [← hz]
    exact ((s.stalk z).δ_eq _ _ (d z) (m z)).symm

theorem δ_stalk (x) : s.δ x = (s.stalk x).δ := rfl

theorem δ_eq {x a c} (g : (C.stalk x).Cycle c) (b) (e : v x b = c)
    (h : u x a = (B.stalk x).d b) :
    s.δ x ((C.stalk x).cl c g) = (A.stalk x).cl a ((s.stalk x).cycle_lift_d h) :=
  (s.stalk x).δ_eq g b e h

theorem δ_linear [∀ x, Module K (A.stalk x)] [A.Linear K]
    [∀ x, Module K (B.stalk x)] [B.Linear K]
    [∀ x, Module K (C.stalk x)] [C.Linear K]
    (hu : u.Linear K) (hv : v.Linear K) : s.δ.Linear K :=
  fun x => (s.stalk x).triangle.δ_linear (hu x) (hv x)

theorem les_left : ExactHom s.δ u.H := fun x => (s.stalk x).les.left
theorem les_middle : ExactHom u.H v.H := fun x => (s.stalk x).les.middle
theorem les_right : ExactHom v.H s.δ := fun x => (s.stalk x).les.right

theorem qi_left_iff_acyclic : u.QI ↔ C.Acyclic :=
  forall_congr' fun x => (s.stalk x).triangle.qi_left_iff_acyclic
theorem qi_right_iff_acyclic : v.QI ↔ A.Acyclic :=
  forall_congr' fun x => (s.stalk x).triangle.qi_right_iff_acyclic
theorem δ_bijective_iff_acyclic : s.δ.Bijective ↔ B.Acyclic :=
  forall_congr' fun x => (s.stalk x).triangle.δ_bijective_iff_acyclic

theorem naturality {A' B' C' : Sheaf Y} {u' : A'.Hom B'} {v' : B'.Hom C'}
    (s' : SES u' v') (p : A.Map f A' i) (q : B.Map f B' i) (r : C.Map f C' i)
    (h : ∀ y a, u' y (p y a) = q y (u (f y) a))
    (k : ∀ y b, v' y (q y b) = r y (v (f y) b))
    (y c) : s'.δ y (r.H y c) = tw i (p.H y (s.δ (f y) c)) :=
  (s.stalk _).triangle.naturality (s'.stalk _).triangle (p y) (q y) (r y) (h y) (k y) c

theorem edgeΓ_δ (t : DG.Triangle u.Γ v.Γ) (c) :
    A.edgeΓ (t.δ c) = s.δ.Γ (C.edgeΓ c) := by
  ext x
  have e := t.naturality (s.stalk x).triangle (A.eval x) (B.eval x) (C.eval x)
    (fun _ => rfl) (fun _ => rfl) c
  exact e.symm

end SES

namespace Map

theorem exact_ker (u : A.Hom B i) : ExactHom u.ker.ι u :=
  ExactHom.iff_range.mpr (Sub.range_ι _)

theorem exact_range (u : A.Hom B i) : ExactHom u u.range.mkQ :=
  ExactHom.iff_range.mpr (Sub.ker_mkQ _).symm

theorem ses_ker (u : A.Hom B) (h : u.Surjective) : SES u.ker.ι u :=
  ⟨Sub.injective_ι _, u.exact_ker, h⟩

theorem ses_range (u : A.Hom B) (h : u.Injective) : SES u u.range.mkQ :=
  ⟨h, u.exact_range, Sub.surjective_mkQ _⟩

theorem qi_iff_ker_acyclic (u : A.Hom B) (h : u.Surjective) :
    u.QI ↔ u.ker.sheaf.Acyclic :=
  (u.ses_ker h).qi_right_iff_acyclic

theorem qi_iff_quot_acyclic (u : A.Hom B) (h : u.Injective) :
    u.QI ↔ u.range.Quot.Acyclic :=
  (u.ses_range h).qi_left_iff_acyclic

end Map

namespace Sub

variable {s t u : A.Sub}

theorem ses (s : A.Sub) : SES s.ι s.mkQ :=
  SES.of_stalk fun x => (s x).ses

theorem ses_inclusion (h : t ≤ s) : SES (inclusion h) (s.π t) :=
  SES.of_stalk fun x => DG.Sub.ses_inclusion (h x)

theorem ses_factor (h : t ≤ s) : SES (s.layerι t) (factor h) :=
  SES.of_stalk fun x => DG.Sub.ses_factor (h x)

def layerIncl (h : t ≤ s) (u : A.Sub) : (t.layer u).Hom (s.layer u) :=
  A.id.layer t u s u (fun x _ ha => h x ha) (fun _ _ ha => ha.2)

def layerProj (s : A.Sub) (h : u ≤ t) : (s.layer u).Hom (s.layer t) :=
  A.id.layer s u s t (fun _ _ ha => ha) (fun x _ ha => h x ha.2)

@[simp] theorem layerIncl_π (h : t ≤ s) (u : A.Sub) (z a) :
    (layerIncl h u).here z ((t.π u).here z a) = s.π u z (inclusion h z a) :=
  DG.Sub.layerIncl_π (h z) (u z) a

@[simp] theorem layerProj_π (s : A.Sub) (h : u ≤ t) (z a) :
    (layerProj s h).here z ((s.π u).here z a) = s.π t z a :=
  DG.Sub.layerProj_π (s z) (h z) a

theorem injective_layerIncl (h : t ≤ s) (u : A.Sub) : (layerIncl h u).Injective :=
  fun x => DG.Sub.injective_layerIncl (h x) (u x)

theorem surjective_layerProj (s : A.Sub) (h : u ≤ t) : (layerProj s h).Surjective :=
  fun x => DG.Sub.surjective_layerProj (s x) (h x)

theorem ses_layer (h : t ≤ s) (k : u ≤ t) :
    SES (layerIncl h u) (layerProj s k) :=
  SES.of_stalk fun x => DG.Sub.ses_layer (h x) (k x)

variable (K) [∀ x, Module K (A.stalk x)]

theorem layerIncl_linear [s.Linear K] [t.Linear K] (h : t ≤ s)
    (u : A.Sub) [u.Linear K] :
    (layerIncl h u).Linear K :=
  (A.id_linear K).layer _ _ _ _ _ _

theorem layerProj_linear [t.Linear K] [u.Linear K] (s : A.Sub) [s.Linear K] (h : u ≤ t) :
    (layerProj s h).Linear K :=
  (A.id_linear K).layer _ _ _ _ _ _

end Sub

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

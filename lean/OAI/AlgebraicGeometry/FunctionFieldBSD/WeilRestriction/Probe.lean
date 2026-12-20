module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-! The functor of points for restriction of scalars. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits Opposite

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

universe u
variable {X Y Z T U : Scheme.{u}}

/-- An element of the functor on a test scheme T. -/
structure Probe (f : Y ⟶ X) (p : Z ⟶ Y) (T : Scheme.{u}) where
  t : T ⟶ X
  hom : pullback t f ⟶ Z
  over : hom ≫ p = pullback.snd t f

attribute [reassoc] Probe.over

variable {f : Y ⟶ X} {p : Z ⟶ Y}

namespace Probe

def ev (x : Probe f p T) (g : U ⟶ T) (u : U ⟶ Y) (e : g ≫ x.t = u ≫ f) : U ⟶ Z :=
  pullback.lift g u e ≫ x.hom

lemma ev_over (x : Probe f p T) (g : U ⟶ T) (u : U ⟶ Y) (e : g ≫ x.t = u ≫ f) :
    x.ev g u e ≫ p = u := by simp [ev, over, pullback.lift_snd]

lemma ev_fst (x : Probe f p T) :
    x.ev _ _ pullback.condition = x.hom := by simp [ev]

lemma comp_ev {V : Scheme.{u}} (x : Probe f p T) (g : U ⟶ T) (u : U ⟶ Y)
    (e : g ≫ x.t = u ≫ f) (a : V ⟶ U) {g' : V ⟶ T} {u' : V ⟶ Y}
    (hg : a ≫ g = g') (hu : a ≫ u = u') :
    a ≫ x.ev g u e =
      x.ev g' u' (by rw [← hg, ← hu, Category.assoc, e, Category.assoc]) := by
  subst g' u'
  rw [ev, ev, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]

lemma ev_congr (x : Probe f p T) {g g' : U ⟶ T} {u u' : U ⟶ Y}
    {e : g ≫ x.t = u ≫ f} (hg : g = g') (hu : u = u') :
    x.ev g u e = x.ev g' u' (by subst g' u'; exact e) := by subst g' u'; rfl

lemma ext {x y : Probe f p T} (ht : x.t = y.t)
    (h : ∀ {U : Scheme.{u}} (g : U ⟶ T) (u : U ⟶ Y) (e : g ≫ x.t = u ≫ f),
      x.ev g u e = y.ev g u (by rwa [← ht])) :
    x = y := by
  obtain ⟨t, a, _⟩ := x; obtain ⟨t', b, _⟩ := y
  change t = t' at ht
  subst t'
  specialize h _ _ pullback.condition
  rw [ev_fst, ev_fst] at h
  cases h; rfl

lemma ext_ev {x y : Probe f p T} (ht : x.t = y.t)
    {g : U ⟶ T} {u : U ⟶ Y} (sq : IsPullback g u x.t f)
    (h : x.ev g u sq.w = y.ev g u (by rw [← ht, sq.w])) :
    x = y := by
  apply ext ht
  intro V a b e
  rw [← x.comp_ev g u sq.w _ (sq.lift_fst _ _ e) (sq.lift_snd _ _ e),
    h, y.comp_ev _ _ _ _ (sq.lift_fst _ _ e) (sq.lift_snd _ _ e)]

lemma exists_ev {t : T ⟶ X} {g : U ⟶ T} {u : U ⟶ Y} (sq : IsPullback g u t f)
    (a : U ⟶ Z) (ha : a ≫ p = u) :
    ∃ (x : Probe f p T) (h : x.t = t), x.ev g u (by rw [h, sq.w]) = a := by
  refine ⟨⟨t, sq.isoPullback.inv ≫ a,
    by rw [Category.assoc, ha, sq.isoPullback_inv_snd]⟩, rfl, ?_⟩
  change sq.isoPullback.hom ≫ sq.isoPullback.inv ≫ a = _
  simp

def pull (x : Probe f p T) (a : U ⟶ T) : Probe f p U where
  t := a ≫ x.t
  hom := x.ev (pullback.fst _ _ ≫ a) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])
  over := x.ev_over ..

lemma pull_t (x : Probe f p T) (a : U ⟶ T) :
    (x.pull a).t = a ≫ x.t := rfl

lemma pull_ev {V : Scheme.{u}} (x : Probe f p T) (a : U ⟶ T)
    (g : V ⟶ U) (u : V ⟶ Y) (e : g ≫ (x.pull a).t = u ≫ f) :
    (x.pull a).ev g u e =
      x.ev (g ≫ a) u (by rwa [Category.assoc]) :=
  x.comp_ev _ _ _ (pullback.lift g u e)
    (pullback.lift_fst_assoc _ _ e _) (pullback.lift_snd _ _ e)

lemma pull_id (x : Probe f p T) : x.pull (𝟙 _) = x :=
  ext (Category.id_comp x.t) fun _ _ _ =>
    (x.pull_ev ..).trans (x.ev_congr (Category.comp_id _) rfl)

lemma pull_pull {V : Scheme.{u}} (x : Probe f p T) (a : U ⟶ T) (b : V ⟶ U) :
    (x.pull a).pull b = x.pull (b ≫ a) := by
  apply ext (by rw [pull_t, pull_t, pull_t, Category.assoc])
  intros; rw [pull_ev, pull_ev, pull_ev]
  exact x.ev_congr (Category.assoc ..) rfl

end Probe

def functor (f : Y ⟶ X) (p : Z ⟶ Y) : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Probe f p T.unop
  map a := ↾(fun x => x.pull a.unop)
  map_id _ := by ext; exact Probe.pull_id _
  map_comp _ _ := by ext; exact (Probe.pull_pull ..).symm

namespace Probe

lemma pull_ev_id (x : Probe f p T) (g : U ⟶ T) (u : U ⟶ Y)
    (e : 𝟙 _ ≫ (x.pull g).t = u ≫ f) :
    (x.pull g).ev (𝟙 _) u e = x.ev g u (by rwa [Category.id_comp, pull_t] at e) :=
  (x.pull_ev ..).trans (x.ev_congr (Category.id_comp _) rfl)

lemma congr_ev {x y : Probe f p T} (h : x = y)
    {g : U ⟶ T} {u : U ⟶ Y} {e : g ≫ x.t = u ≫ f} :
    x.ev g u e = y.ev g u (by rwa [← h]) := by subst y; rfl

lemma ev_comp {V : Scheme.{u}} (x : Probe f p T) (g : U ⟶ T) (u : U ⟶ Y)
    (e : g ≫ x.t = u ≫ f) (a : V ⟶ U) :
    a ≫ x.ev g u e = x.ev (a ≫ g) (a ≫ u) (by rw [Category.assoc, e, Category.assoc]) :=
  x.comp_ev g u e a rfl rfl

private lemma yon (Z : Scheme.{u}) :
    Presieve.IsSheaf Scheme.zariskiTopology (yoneda.obj Z) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (Scheme.zariskiTopology.yoneda.obj Z).property

variable {S : Sieve T} (h : S ∈ Scheme.zariskiTopology T)
include h

private lemma unique {x y : Probe f p T}
    (e : ∀ {U} (g : U ⟶ T), S.arrows g → x.pull g = y.pull g) : x = y := by
  have ht : x.t = y.t :=
    (yon X S h).isSeparatedFor.ext fun _ g hg => congrArg t (e g hg)
  apply ext ht
  intro U g u he
  apply (yon Z _ (Scheme.zariskiTopology.pullback_stable g h)).isSeparatedFor.ext
  intro V a ha
  change a ≫ _ = a ≫ _
  rw [ev_comp, ev_comp, ← pull_ev_id, ← pull_ev_id y]
  exact congr_ev (e _ ha)
  rw [Category.id_comp, pull_t, Category.assoc, he, Category.assoc]

private lemma glue (x : ∀ {U} (g : U ⟶ T), S.arrows g → Probe f p U)
    (c : ∀ {U V} (g : U ⟶ T) (a : V ⟶ U) (hg : S.arrows g),
      x (a ≫ g) (S.downward_closed hg a) = (x g hg).pull a) :
    ∃ w : Probe f p T, ∀ {U} (g : U ⟶ T) (hg : S.arrows g), w.pull g = x g hg := by
  obtain ⟨t, ht, -⟩ := yon X S h (fun _ g hg => (x g hg).t)
    ((Presieve.compatible_iff_sieveCompatible _).mpr (fun _ _ g a hg =>
      congrArg Probe.t (c g a hg)))
  change T ⟶ X at t
  change ∀ {U} (g : U ⟶ T) (hg : S.arrows g), g ≫ t = (x g hg).t at ht
  let j := pullback.fst t f
  let k := pullback.snd t f
  have hj : j ≫ t = k ≫ f := pullback.condition
  have h' := Scheme.zariskiTopology.pullback_stable j h
  let a {U} (b : U ⟶ pullback t f) (hb : S.arrows (b ≫ j)) :=
    (x (b ≫ j) hb).ev (𝟙 _) (b ≫ k)
      (by rw [Category.id_comp, ← ht, Category.assoc, hj, Category.assoc])
  have local_eq {U V} (b : U ⟶ pullback t f) {g : V ⟶ T} (hg : S.arrows g)
      (m : U ⟶ V) (hm : m ≫ g = b ≫ j) {u : U ⟶ Y} (hu : u = b ≫ k) :
      a b (hm ▸ S.downward_closed hg m) = (x g hg).ev m u
        (by rw [hu, ← ht, ← Category.assoc, hm, Category.assoc, hj, Category.assoc]) := by
    subst u
    exact (congr_ev (show x _ _ = (x g hg).pull m by rw [← c]; congr 1; exact hm.symm)).trans
      (pull_ev_id ..)
  obtain ⟨z, hz, -⟩ := yon Z _ h' (@a)
    ((Presieve.compatible_iff_sieveCompatible _).mpr (by
      intro U V b d hb
      exact (local_eq (d ≫ b) (g := b ≫ j) hb d
        (Category.assoc ..).symm (Category.assoc d b k).symm).trans
        ((x _ _).comp_ev (𝟙 _) (b ≫ k) _ d (Category.comp_id _) rfl).symm))
  change ∀ {U} (b : U ⟶ pullback t f) (hb : S.arrows (b ≫ j)), b ≫ z = a b hb at hz
  have over : z ≫ p = k :=
    (yon Y _ h').isSeparatedFor.ext (by
      intro U b hb
      change b ≫ z ≫ p = b ≫ k
      rw [← Category.assoc, hz b hb]
      exact ev_over ..)
  refine ⟨⟨t, z, over⟩, fun g hg => ext (ht g hg) ?_⟩
  intro U m u e
  rw [pull_ev]
  exact (hz _ _).trans (local_eq _ hg m
    (pullback.lift_fst _ _ _).symm (pullback.lift_snd _ _ _).symm)

end Probe

lemma isSheaf (f : Y ⟶ X) (p : Z ⟶ Y) :
    Presieve.IsSheaf Scheme.zariskiTopology (functor f p) := by
  intro T S h x hx
  obtain ⟨w, hw⟩ := Probe.glue (f := f) (p := p) h (fun g hg => x g hg)
    (fun g a hg => (Presieve.compatible_iff_sieveCompatible _).mp hx g a hg)
  exact ⟨w, @hw, fun _ hv => Probe.unique h fun g hg => (hv g hg).trans (hw g hg).symm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res

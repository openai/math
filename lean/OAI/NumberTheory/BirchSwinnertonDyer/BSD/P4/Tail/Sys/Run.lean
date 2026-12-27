module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation

/-!
# From systems to pro objects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys

open _root_.CategoryTheory CategoryTheory Limits Opposite Filter
open BSD.SharedCat

universe v u

variable {C : Type u} [Category.{v} C]
variable {X Y Z : Sys C}

/-- Pro object associated to a system. -/
def obj (X : Sys C) : Pro C := limit (X.tw ⋙ Pro.const)

/-- Projections. -/
def π (X : Sys C) (h : ℝ) : obj X ⟶ Pro.const.obj (X.level h) :=
  limit.π (X.tw ⋙ Pro.const) (op h)

@[reassoc]
lemma π_trans (X : Sys C) {h k : ℝ} (p : h ≤ k) :
    π X k ≫ Pro.const.map (X.trans p) = π X h :=
  limit.w (X.tw ⋙ Pro.const) (homOfLE p).op

variable {P : Pro C}

lemma ext_π {f g : P ⟶ obj X}
    (e : ∀ᶠ h in atTop, f ≫ π X h = g ≫ π X h) : f = g := by
  apply limit.hom_ext
  rintro ⟨h⟩
  change f ≫ π X h = g ≫ π X h
  obtain ⟨k, t, p⟩ := (e.and (eventually_ge_atTop h)).exists
  rw [← π_trans X p, reassoc_of% t]

lemma lift (f : ∀ h, P ⟶ Pro.const.obj (X.level h))
    (hf : ∀ᶠ h in atTop, ∀ k (p : h ≤ k),
      f k ≫ Pro.const.map (X.trans p) = f h) :
    ∃ g : P ⟶ obj X, ∀ᶠ h in atTop, g ≫ π X h = f h := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hf
  let c : Cone (X.tw ⋙ Pro.const) :=
    Cone.mk P {
      app i := f (max a i.unop) ≫ Pro.const.map (X.trans (le_max_right _ _))
      naturality i j b := by
        obtain ⟨k⟩ := i
        obtain ⟨h⟩ := j
        let p : h ≤ k := b.unop.le
        change 𝟙 P ≫ f (max a h) ≫ Pro.const.map (X.trans (le_max_right _ _)) =
          (f (max a k) ≫ Pro.const.map (X.trans (le_max_right _ _))) ≫
          Pro.const.map (X.trans p)
        rw [Category.id_comp, ← ha _ (le_max_left a h) _ (max_le_max le_rfl p),
          Category.assoc, Category.assoc, ← Pro.const.map_comp, ← Pro.const.map_comp,
          trans_trans, trans_trans] }
  refine ⟨limit.lift _ c, ?_⟩
  filter_upwards [eventually_ge_atTop a] with h p
  exact (limit.lift_π c (op h)).trans (ha h p _ _)

lemma exists_map (f : X ⟶ Y) :
    ∃ g : obj X ⟶ obj Y, ∀ᶠ h in atTop,
      g ≫ π Y h = π X h ≫ Pro.const.map (rep f h) := lift _ (by
  filter_upwards [natural f] with h hf k p
  rw [Category.assoc, ← Pro.const.map_comp, ← hf k p, Pro.const.map_comp,
    π_trans_assoc])

/-- Induced morphism. -/
def map (f : X ⟶ Y) : obj X ⟶ obj Y := (exists_map f).choose

lemma map_π (f : X ⟶ Y) : ∀ᶠ h in atTop,
    map f ≫ π Y h = π X h ≫ Pro.const.map (rep f h) :=
  (exists_map f).choose_spec

/-- From systems to pro objects. -/
@[instance_reducible]
def run : Sys C ⥤ Pro C where
  obj := obj
  map := map
  map_id X := ext_π (by
    filter_upwards [map_π (𝟙 X), rep_id X] with h a b
    rw [a, b, Pro.const.map_id, Category.comp_id, Category.id_comp])
  map_comp f g := ext_π (by
    filter_upwards [map_π (f ≫ g), rep_comp f g, map_π f, map_π g] with h a b u v
    rw [a, b, Category.assoc, v, reassoc_of% u, Pro.const.map_comp])

lemma run_π (f : X ⟶ Y) : ∀ᶠ h in atTop,
    run.map f ≫ π Y h = π X h ≫ Pro.const.map (rep f h) :=
  map_π f

abbrev towerRun : Tower C ⥤ Pro C :=
  (Functor.whiskeringRight ..).obj Pro.const ⋙ lim

lemma run_q_map {X Y : Tower C} (f : X ⟶ Y) :
    run.map (q.map f) = towerRun.map f :=
  ext_π (by
    filter_upwards [run_π (q.map f), rep_q f] with h a b
    rw [a, b]
    exact (limMap_π (Functor.whiskerRight f Pro.const) (op h)).symm)

/-- Compatibility with towers. -/
def runQ : q ⋙ run ≅ towerRun (C := C) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    change run.map (q.map f) ≫ 𝟙 _ = 𝟙 _ ≫ towerRun.map f
    erw [Category.comp_id, Category.id_comp, run_q_map]

section
variable [Abelian C]

instance : PreservesFiniteLimits (run (C := C)) :=
  letI : PreservesFiniteLimits (towerRun (C := C)) := ⟨fun _ _ _ => inferInstance⟩
  leftExact _ _ runQ

instance : PreservesFiniteColimits (run (C := C)) :=
  letI : PreservesFiniteColimits (towerRun (C := C)) := ⟨fun _ _ _ => inferInstance⟩
  rightExact _ _ runQ

instance : (run (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

end

instance (d : ℝ) : (slide d).IsEquivalence :=
  inferInstanceAs ((OrderIso.addRight d).equivalence.functor.IsEquivalence)

/-- Shifting a system doesn't change its pro object. -/
def runShift (d : ℝ) (X : Sys C) :
    run.obj ((shift d).obj X) ≅ run.obj X :=
  Functor.Initial.limitIso (slide d).op (X.tw ⋙ Pro.const)

lemma runShift_inv_π (d : ℝ) (X : Sys C) (h : ℝ) :
    (runShift d X).inv ≫ π ((shift d).obj X) h = π X (h+d) :=
  limit.pre_π (X.tw ⋙ Pro.const) (slide d).op (op h)

@[reassoc]
lemma runShift_naturality (d : ℝ) (f : X ⟶ Y) :
    run.map ((shift d).map f) ≫ (runShift d Y).hom =
      (runShift d X).hom ≫ run.map f := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  apply ext_π
  filter_upwards [run_π ((shift d).map f), eventually_slide d (run_π f), rep_shift d f]
    with h a b c
  erw [Category.assoc, a, c, Category.assoc, runShift_inv_π, b,
    ← Category.assoc, runShift_inv_π]

lemma run_tr {d : ℝ} (hd : 0 ≤ d) (X : Sys C) :
    run.map (tr hd X) = (runShift d X).hom := by
  rw [← cancel_epi (runShift d X).inv, Iso.inv_hom_id]
  apply ext_π
  filter_upwards [run_π (tr hd X), rep_tr hd X] with h a b
  erw [Category.assoc, a, b, Category.id_comp, ← Category.assoc,
    runShift_inv_π, π_trans]

instance {d : ℝ} (hd : 0 ≤ d) (X : Sys C) :
    IsIso (run.map (tr hd X)) := by rw [run_tr]; infer_instance

lemma eq_stage {A : C} {h : ℝ} (f g : X.level h ⟶ A)
    (e : π X h ≫ Pro.const.map f = π X h ≫ Pro.const.map g) :
    ∃ k, ∃ p : h ≤ k, X.trans p ≫ f = X.trans p ≫ g := by
  obtain ⟨j, a, t⟩ := (Pro.stage_eq_iff' (limit.isLimit (X.tw ⋙ Pro.const))
    (i := op h) (Pro.const.map f) (Pro.const.map g)).mp e
  refine ⟨_, a.unop.le, Pro.const.map_injective ?_⟩
  rw [Pro.const.map_comp, Pro.const.map_comp]
  exact t

lemma Strict.run_ext [Abelian C] (s : Strict Y) {f g : X ⟶ Y}
    (e : run.map f = run.map g) : f = g := by
  obtain ⟨h, a, b, nf, ng, p⟩ :=
    ((run_π f).and ((run_π g).and ((natural f).and ((natural g).and ((strict_iff Y).mp s))))).exists
  rw [e, b] at a
  obtain ⟨k, r, t⟩ := eq_stage _ _ a.symm
  apply ext
  filter_upwards [eventually_ge_atTop k] with l q
  have := p _ (r.trans q)
  rw [← cancel_mono (Y.trans (r.trans q)), ← nf, ← ng,
    ← trans_trans X r q, Category.assoc, t, Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys

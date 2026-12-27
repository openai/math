module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Meter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.RIso

/-!
# Domains and poles of rational maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

lemma Rational.push_r {S : Cut X} (h : Rational S) (f : RHom X Y) :
    Rational (f.push S) := by
  obtain ⟨W,p,q,hp,hq⟩ := f.span
  rw [RHom.push, ← pushCut_pullCut_of_epi p S, pushCut,
    ← Subobject.push_comp, ← hq]
  exact (h.pull p).push q

lemma Rational.pull_r {S : Cut Y} (h : Rational S) (f : RHom X Y) :
    Rational (f.pull S) := by
  obtain ⟨W,p,q,hp,hq⟩ := f.span
  rw [← rational_pull_iff p, RHom.pull, pullCut, ← Subobject.pull_comp, ← hq]
  exact h.pull q

namespace RHom

variable (f : RHom X Y)

def graph : Cut (X⊞Y) :=
  ((map biprod.fst ≫ᵣ f) - map biprod.snd).pull ⊥

lemma rational_graph : Rational f.graph := (rational_bot Y).pull_r _

lemma image_le_sat_graph (g : W ⟶ X⊞Y) :
    imageSubobject g ≤ sat f.graph ↔ map (g ≫ biprod.snd) = map (g ≫ biprod.fst) ≫ᵣ f := by
  rw [f.rational_graph.le_sat_iff, liftCut_image, graph, RHom.pull, Subobject.pull_bot,
    Subobject.image_le_kernel_iff, ← gen_injective.eq_iff]
  simp [Preadditive.comp_sub, sub_eq_zero]
  exact eq_comm

def source : (sat f.graph : A.C) ⟶ X :=
  (sat f.graph).arrow ≫ biprod.fst

def target : (sat f.graph : A.C) ⟶ Y :=
  (sat f.graph).arrow ≫ biprod.snd

lemma map_target : map f.target = map f.source ≫ᵣ f :=
  (f.image_le_sat_graph _).mp (by rw [imageSubobject_mono,Subobject.mk_arrow])

instance [Bundle Y] : Mono f.source where
  right_cancellation := by
    intro W p q h
    rw [← cancel_mono (sat f.graph).arrow]
    ext
    · simpa [source] using h
    · simp only [Category.assoc]
      change p ≫ f.target = q ≫ f.target
      apply map_injective
      rw [map_comp, map_comp, map_target, ← assoc, ← assoc, ← map_comp, h, map_comp]

/-- Maximal domain (when Y is a bundle). -/
def dom : Subobject X := imageSubobject f.source

lemma image_le_dom {p : W ⟶ X} {q : W ⟶ Y}
    (h : map q = map p ≫ᵣ f) : imageSubobject p ≤ f.dom := by
  have le : imageSubobject (biprod.lift p q) ≤ sat f.graph :=
    (f.image_le_sat_graph _).mpr (by simpa)
  have := Subobject.push_mono biprod.fst le
  rw [← Subobject.image_comp, biprod.lift_fst] at this
  exact this

@[simp] lemma lift_dom : liftCut f.dom = ⊤ := by
  obtain ⟨W,p,q,hp,hq⟩ := f.span
  have := liftCut_mono (f.image_le_dom (p := p) (q := q) (RHom.ext hq))
  rwa [liftCut_image, Subobject.image_eq_top_iff.mpr hp, top_le_iff] at this

instance : Torsion f.dom.quot := (liftCut_eq_top _).mp f.lift_dom

instance : IsIso (A.η.map f.dom.arrow) := by
  have := f.lift_dom
  rw [← pushCut_arrow_top, pushCut, Subobject.push_top, Subobject.image_eq_top_iff] at this
  exact isIso_of_mono_of_epi _

open scoped Classical in
/-- Action on maximal domain (for Y a bundle). -/
def forth : (f.dom : A.C) ⟶ Y :=
  if h : ∃ q, map q = map f.dom.arrow ≫ᵣ f then h.choose else 0

lemma map_forth [Bundle Y] :
    map f.forth = map f.dom.arrow ≫ᵣ f := by
  let p : (sat f.graph : A.C) ⟶ (f.dom : A.C) := factorThruImageSubobject f.source
  have eq : p ≫ f.dom.arrow = f.source := by simp [p, dom]
  have : Epi p := inferInstanceAs (Epi (factorThruImageSubobject f.source))
  have : Mono (p ≫ f.dom.arrow) := by rw [eq]; infer_instance
  have : Mono p := mono_of_mono _ f.dom.arrow
  have := isIso_of_mono_of_epi p
  have e : inv p ≫ f.source = f.dom.arrow := by rw [← eq, IsIso.inv_hom_id_assoc]
  have h : ∃ q, map q = map f.dom.arrow ≫ᵣ f :=
    ⟨inv p ≫ f.target, by rw [map_comp, map_target, ← assoc, ← map_comp, e]⟩
  rw [forth, _root_.dite_eq_left h]
  exact h.choose_spec

lemma gen_forth [Bundle Y] :
    A.η.map f.forth = A.η.map f.dom.arrow ≫ f.gen :=
  congrArg gen f.map_forth

/-- Pole charge: degree of the denominator quotient, at meter m. -/
def pole (m : Meter A) : ℝ :=
  m.fee f.dom.quot

/-- No pole at this meter. -/
def Valid (m : Meter A) : Prop := f.pole m = 0

lemma pole_nonneg (m : Meter A) : 0 ≤ f.pole m := m.nonneg _

lemma pole_mono {m n : Meter A} (h : m ≤ n) : f.pole m ≤ f.pole n :=
  Meter.fee_mono h _

lemma Valid.mono {f : RHom X Y} {m n : Meter A} (h : f.Valid n) (le : m ≤ n) :
    f.Valid m := le_antisymm ((f.pole_mono le).trans_eq h) (pole_nonneg ..)

lemma Valid.zone {f : RHom X Y} {v : Shift A} (h : f.Valid v.zone) (t : ℝ) :
    f.Valid (v t).zone := h.mono (v.zone_le t)

open scoped Classical

/-- Specialization at a depth. Intended for bundles under validity at d.zone. -/
def red (d : Depth A) : d.red X ⟶ d.red Y :=
  if _h : IsIso (d.redMap f.dom.arrow) then inv (d.redMap f.dom.arrow) ≫ d.redMap f.forth
  else 0

def redEnd (f : RHom X X) (d : Depth A) : End (d.red X) :=
  End.coeEnd (f.red d)

/-- Action next to a torsion object. Intended when X,Y are bundles,
C killed by d and f valid at d.zone. -/
def feed (C : A.C) : C ⊗ X ⟶ C ⊗ Y :=
  if _h : IsIso (C ◁ f.dom.arrow) then inv (C ◁ f.dom.arrow) ≫ (C ◁ f.forth)
  else 0

end RHom

/-- A depth shift induces a rational isomorphism. -/
def Depth.turn (d : Depth A) (X : A.C) : RIso (X ⊗ d.obj) X :=
  RIso.mkIso (d.tr X)

@[simp] lemma Depth.turn_hom (d : Depth A) (X : A.C) :
    (d.turn X).hom = RHom.map (d.tr X) := rfl

namespace RHom

/-- Rational map between shifted lattices. -/
def shift (f : RHom X Y) (d d' : Depth A) : RHom (X ⊗ d.obj) (Y ⊗ d'.obj) :=
  (d.turn X).hom ≫ᵣ f ≫ᵣ (d'.turn Y).inv

/-- Pole with depth shifts on source and target. -/
def debt (f : RHom X Y) (m : Meter A) (d d' : Depth A) : ℝ :=
  (f.shift d d').pole m

end RHom

namespace RIso

/-- Pole-free with pole-free inverse. -/
structure Valid (e : RIso X Y) (m : Meter A) : Prop where
  hom : e.hom.Valid m
  inv : e.inv.Valid m

lemma Valid.mono {e : RIso X Y} {m n : Meter A} (h : e.Valid n) (le : m ≤ n) :
    e.Valid m := ⟨h.hom.mono le, h.inv.mono le⟩

lemma Valid.zone {e : RIso X Y} {v : Shift A} (h : e.Valid v.zone) (t : ℝ) :
    e.Valid (v t).zone := h.mono (v.zone_le t)

/-- Inclusion of a full-rank lattice. -/
def lattice (S : Subobject X) (h : liftCut S = ⊤) : RIso (S : A.C) X := by
  have e : Epi (A.η.map S.arrow) := by
    rwa [← pushCut_arrow_top, pushCut, Subobject.push_top, Subobject.image_eq_top_iff] at h
  have := isIso_of_mono_of_epi (A.η.map S.arrow)
  exact mkIso S.arrow

@[simp] lemma lattice_hom (S : Subobject X) (h : liftCut S = ⊤) :
    (lattice S h).hom = RHom.map S.arrow := rfl

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer

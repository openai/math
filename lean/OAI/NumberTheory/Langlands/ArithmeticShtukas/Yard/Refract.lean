module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Dye
public import OAI.NumberTheory.Langlands.Cloud.Widen

/-! # Films for every specialization of a dye -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open LatticeModifications Coat Cloud
open scoped Ac

variable {A B : Cloud} {F : AF A.N B.N}

section
variable (s : A.Spree B F)

def spot (w : Height) {X Y : A.N} (f : A.W.Mat X Y) :
    Mor (B.W.aperture w (F X)) (B.W.aperture w (F Y)) :=
  open Classical in if p : s.Print w (A.W.coeff f w) then p.choose else 0

lemma spot_rel {w : Height} {X Y : A.N} {f : A.W.Mat X Y} (h : s.Print w (A.W.coeff f w)) :
    s.Rel w (A.W.coeff f w) (long (spot s w f)) := by
  erw [spot, dite_eq_left h]; exact h.choose_spec

lemma spot_eq {w : Height} {X Y : A.N} {f : A.W.Mat X Y}
    {g : Mor (B.W.aperture w (F X)) (B.W.aperture w (F Y))}
    (h : s.Rel w (A.W.coeff f w) (long g)) :
    spot s w f = g :=
  (spot_rel s h.print).unique h

end

variable [Wires.ExtensionKit.{0,0}]

namespace Dye

variable (D : Dye A) {s : A.Spree B F}

structure Shines (s : A.Spree B F) : Prop where
  print {w} {X Y : A.N} {f : A.W.Mat X Y} : D.ok w f → s.Print w (A.W.coeff f w)
  covers {w} {X Y : A.N} {f : A.W.Mat X Y} : D.pays w f → s.Covers w (A.W.coeff f w)

lemma tested (i) : D.Shines (D.test i) :=
  ⟨fun h => h i, fun h => h i⟩

variable {D} [QLinear A.C] [QLinear B.C]

def Shines.film (h : D.Shines s) (w : Height) :
    Film (A.armor.eye w) (D.medium w) (B.armorSocket w).H where
  v X := B.W.aperture w (F X)
  wash X := s.tintWash w X
  sp := spot s w
  follows g := Spree.follows_tintWash (spot_rel s (h.print g))
  add g g' := spot_eq s ((spot_rel s (h.print g)).add (spot_rel s (h.print g')))
  seq g g' := spot_eq s ((spot_rel s (h.print g)).seq (spot_rel s (h.print g')))
  id X := spot_eq s (s.rel_aid w X)

lemma Shines.solid_iff (h : D.Shines s) (w : Height)
    {X Y : A.N} {f : A.W.Mat X Y} (o : D.ok w f) :
    (h.film w).Solid f ↔ s.Covers w (A.W.coeff f w) :=
  (Spree.covers_tintWash (spot_rel s (h.print o))).symm

lemma Shines.redeems (h : D.Shines s) (w : Height) :
    (h.film w).Redeems (D.stock w) :=
  fun {_ _ _} g => (h.solid_iff w (pays.ok g)).mpr (h.covers g)


variable (D) [QLinear D.B.C]

theorem full (w : Height) (a : (D.medium w).Clear)
    (b : ∀ (X : A.N) (p : Sb (A.W.eval w X)), ∃ f : A.W.Mat X X,
      D.pays w f ∧ (A.W.coeff f w).range = p) :
    (D.stock w).Full where
  toClear := a
  deep := D.deep w
  ok := pays.ok
  move_paid := pays.move
  wr_paid := pays.wr
  pre h i j := by
    have o := pays.ok h
    have g := (D.tested j).solid_iff w (ok.seq i.1 o)
    exact g.mp ((((D.tested j).solid_iff w o).mpr (h j)).pre o i)
  post h i j := by
    have o := pays.ok h
    have g := (D.tested j).solid_iff w (ok.seq o i.1)
    exact g.mp ((((D.tested j).solid_iff w o).mpr (h j)).post o i)
  generate {X} p := by
    obtain ⟨f,g,h⟩ := b X (A.spread w X p)
    refine ⟨f, g, (A.spread w X).injective ?_⟩
    exact (spread_range _).trans h

end Dye

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

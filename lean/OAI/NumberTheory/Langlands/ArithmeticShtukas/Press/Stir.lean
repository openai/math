module

public import OAI.NumberTheory.Langlands.WireDb
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture.Dilute

/-!
# Enhancing recipes

Applied to era layers with coefficients Db of the active category.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open _root_.CategoryTheory DG
open scoped Ac

variable {K K' K'' : Ac} [Tensor K] [Tensor K'] [Tensor K''] {S S' S'' : Store}

@[instance_reducible]
def soak (W : Stock K S) : Tincture W (Db W.C) :=
  ⟨W.realize.seq (Db.embed _)⟩

namespace Recipe
variable {W : Stock K S} {V : Stock K' S'} {U : Stock K'' S''}

@[instance_reducible] def seq (a : Recipe W V) (b : Recipe V U) : Recipe W U where
  obj X := b.obj (a.obj X)
  map f := b.map (a.map f)

structure Lawful (a : Recipe W V) : Prop where
  aid (X) : a.map (Langlands.aid (W.F X)) = Langlands.aid _
  seq' {X Y Z} (f : W.arr X Y) (g : W.arr Y Z) :
    a.map (f ≫ₐ g) = a.map f ≫ₐ a.map g
  add {X Y} (f g : W.arr X Y) : a.map (f + g) = a.map f + a.map g

def Measures (a : Recipe W V) (r : ℝ) : Prop :=
  ∀ X, V.rank (a.obj X) = r * W.rank X

theorem lawful_id : (id (W := W)).Lawful := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Lawful.seq {a : Recipe W V} {b : Recipe V U}
    (h : a.Lawful) (k : b.Lawful) : (a.seq b).Lawful where
  aid _ := (congrArg _ (h.aid _)).trans (k.aid _)
  seq' _ _ := (congrArg _ (h.seq' ..)).trans (k.seq' ..)
  add _ _ := (congrArg _ (h.add ..)).trans (k.add ..)

theorem lawful_fuse {V : Stock K S'} (g : W.Fuse V) :
    (fuse g).Lawful :=
  ⟨g.map_aid, g.map_seq, g.map_add⟩

theorem measures_fuse {V : Stock K S'} (g : W.Fuse V) :
    (fuse g).Measures 1 :=
  fun X => (g.rank X).symm.trans (one_mul _).symm

/-- Interpretation on wires. -/
@[instance_reducible] def run {a : Recipe W V} (h : a.Lawful) : W.wired ⥤ V.wired where
  obj X := V.on (a.obj (W.off X))
  map f := a.map (W.realize.map f)
  map_id _ := h.aid _
  map_comp f g := h.seq' (W.realize.map f) (W.realize.map g)

instance {a : Recipe W V} (h : a.Lawful) : (run h).Additive where
  map_add {_ _ f g} := h.add (W.realize.map f) (W.realize.map g)

/-- A footprint of a recipe. -/
abbrev Fit (a : Recipe W V) (F : Enh (Db W.C) (Db V.C)) :=
  Tincture.Dilute (soak W) (soak V) a F

variable {a : Recipe W V}

theorem Lawful.works [Db.Law] [W.Sound] (h : a.Lawful) :
    ∃ F, Nonempty (a.Fit F) := by
  obtain ⟨F, ⟨i⟩⟩ := W.extend_wires (run h ⋙ V.wires) (fun _ _ => V.noNeg_wires _ _)
  exact ⟨F, ⟨{
    cmp := fun X => i.symm.app (W.on X)
    comm := fun {X Y} f => i.symm.hom.naturality (f : W.on X ⟶ W.on Y)
  }⟩⟩

theorem inhabited : Nonempty (Enh (Db W.C) (Db V.C)) :=
  (Stable.zero (C := (Db W.C ⇉ Db V.C))).nonempty

/-- Canonical stir. -/
def stir (a : Recipe W V) : Enh (Db W.C) (Db V.C) :=
  have := inhabited (W := W) (V := V)
  Classical.epsilon fun F => Nonempty (a.Fit F)

def dye [Db.Law] [W.Sound] (a : Recipe W V) (h : a.Lawful) : a.Fit a.stir :=
  have := inhabited (W := W) (V := V)
  (Classical.epsilon_spec h.works).some

variable {F : Enh (Db W.C) (Db V.C)}

theorem Fit.shows [Db.Law] [W.Sound] [V.Sound] (d : a.Fit F)
    {r} (hr : 0 < r) (m : a.Measures r) :
    (DMap.mk F).Shows (Db.price W.C) (Db.price V.C) r := by
  let j (X) : V.wearing (a.obj X) ≅ F.ob (W.wearing X) := d.cmp X
  apply W.shows_wearing hr
  · intro X
    have i := V.wearing_pure (a.obj X)
    exact ⟨fun _ h => Cuts.high_iso _ (i.1 h) (j X),
      Cuts.low_iso _ i.2 (j X)⟩
  · intro X
    rw [← (Db.price V.C).Z_iso (j X), V.wearing_Z, m, Complex.ofReal_mul]

@[instance_reducible] def Fit.seq {b : Recipe V U} {G : Enh (Db V.C) (Db U.C)}
    (d : a.Fit F) (e : b.Fit G) : (a.seq b).Fit (G.comp F) where
  cmp X := e.cmp _ ≪≫ G.h.mapIso (d.cmp X)
  comm := by
    intro X Y f
    simp only [Recipe.seq, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, e.comm, Category.assoc, ← G.h.map_comp, d.comm, G.h.map_comp,
      Category.assoc, DGCat.Obj.comp_h_map]

@[instance_reducible] def Fit.unit : (id W).Fit (Db W.C).eta where
  cmp X := Iso.refl _
  comm := by
    intro X Y f
    simp only [Recipe.id, Iso.refl_hom, Category.id_comp, Category.comp_id, DGCat.eta_h_map]

variable {b : Recipe W V} {G : Enh (Db W.C) (Db V.C)}

/-- A rebase between recipes. -/
structure Swirl (a b : Recipe W V) where
  iso (X) : IsoA (V.F (a.obj X)) (V.F (b.obj X))
  natural {X Y} (f : W.arr X Y) :
    a.map f ≫ₐ (iso Y).hom = (iso X).hom ≫ₐ b.map f

variable (d : a.Fit F) (e : b.Fit G)

include d e in
theorem Fit.cross_noNeg [Db.Law] :
    ∀ X Y, (Db V.C).NoNeg (F.ob (W.wires.obj X)) (G.ob (W.wires.obj Y)) :=
  fun X Y => (V.noNeg_wires _ _).of_iso (d.cmp (W.off X)) (e.cmp (W.off Y))

def Swirl.wear (s : Swirl a b) (X) :
    (soak V).coat (a.obj X) ≅ (soak V).coat (b.obj X) :=
  V.wires.mapIso (show V.on (a.obj X) ≅ V.on (b.obj X) from
    ⟨(s.iso X).hom, (s.iso X).inv, (s.iso X).hom_inv, (s.iso X).inv_hom⟩)

theorem Swirl.wear_natural (s : Swirl a b) {X Y} (f : W.arr X Y) :
    (soak V).dye (a.map f) ≫ (s.wear Y).hom = (s.wear X).hom ≫ (soak V).dye (b.map f) := by
  have h := congrArg (V.wires.map (X := V.on (a.obj X)) (Y := V.on (b.obj Y))) (s.natural f)
  erw [V.wires.map_comp, V.wires.map_comp] at h
  exact h

def Swirl.turn (s : Swirl a b) (X) :
    F.ob ((soak W).coat X) ≅ G.ob ((soak W).coat X) :=
  (d.cmp X).symm ≪≫ s.wear X ≪≫ e.cmp X

theorem Swirl.turn_natural (s : Swirl a b) {X Y} (f : W.arr X Y) :
    F.h.map ((soak W).dye f) ≫ (s.turn d e Y).hom =
      (s.turn d e X).hom ≫ G.h.map ((soak W).dye f) := by
  simp only [turn, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (d.cmp X).hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← d.comm,
    Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, s.wear_natural, Category.assoc,
    e.comm]

theorem Swirl.lift [Db.Law] [W.Sound] (s : Swirl a b) :
    ∃ i : F ≅ G, ∀ X,
      (d.cmp X).hom ≫ atV i.hom ((soak W).coat X) =
        (soak V).dye (s.iso X).hom ≫ (e.cmp X).hom := by
  let j : W.wires ⋙ F.h ≅ W.wires ⋙ G.h :=
    NatIso.ofComponents (fun X => s.turn d e (W.off X)) (fun {X Y} f =>
      s.turn_natural d e (X := W.off X) (Y := W.off Y) f)
  obtain ⟨i, h⟩ := W.control_wires.lift_iso (d.cross_noNeg e) j
  refine ⟨i, fun X => ?_⟩
  have eq : atV i.hom ((soak W).coat X) = (s.turn d e X).hom := h (W.on X)
  rw [eq]
  exact (d.cmp X).hom_inv_id_assoc _

end Recipe

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press


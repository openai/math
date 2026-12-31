module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Luff

/-!
# Comparing luffs

A horizontal square computes on wires with respect to any cover.
To cross two comparisons with common endpoint we use a little
calculus of forks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

section
open _root_.CategoryTheory

variable {C : Type*} [Category* C]

/-- Two identifications into the same object. -/
structure Fork (X Y : C) where
  t : C
  a : X ⟶ t
  b : Y ⟶ t
  left : IsIso a
  right : IsIso b

namespace Fork

attribute [instance] left right

variable {X Y X' Y' : C} (μ : Fork X Y)

@[instance_reducible] def iso : X ≅ Y := asIso μ.a ≪≫ (asIso μ.b).symm

theorem commute : μ.iso.hom ≫ μ.b = μ.a :=
  (Category.assoc ..).trans ((congrArg (μ.a ≫ ·) (asIso μ.b).inv_hom_id).trans
    (Category.comp_id _))

theorem natural (ν : Fork X' Y') {f : X ⟶ X'} {g : Y ⟶ Y'} (h : μ.t ⟶ ν.t)
    (l : f ≫ ν.a = μ.a ≫ h) (r : g ≫ ν.b = μ.b ≫ h) :
    f ≫ ν.iso.hom = μ.iso.hom ≫ g := by
  rw [← cancel_mono ν.b, Category.assoc, Category.assoc, commute, l, r,
    ← Category.assoc, commute]

end Fork
end

set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η)

theorem Flight.moves (H : Flight z w b g) (m : S.Move) :
    g.Moves (U.std m) (V.std m) := H.carries (fun _ => m)

namespace Luff

variable [Db.Law] (l : Luff z F L) {V' : y.Spool} (c : Cover g l.V V')
    {X Y : x.Spool} {X' Y' : y.Spool}

@[instance_reducible] def shadow (V' : y.Spool) : Luff w F L :=
  ⟨W.echo l.v, V', l.μ⟩

structure Runs (t : Brand (Enh x.C B.D)) : Prop where
  left : l.Tight A
  right : (l.shadow W V').Tight B
  fits : t.Fits (η.comp (l.send A)) (((l.shadow W V').send B).comp g.pour)
  step {X : x.Spool} {X' : y.Spool} (e : Cover g X X') :
    atV fits.iso.hom (wearing X) ≫
        ((l.shadow W V').send B).h.map e.step.hom ≫ (l.shadow W V').line B X' =
      η.h.map (l.line A X) ≫ W.start l.v (c.zip e)

def tag := Classical.epsilon (l.Runs W c)

/-- The paired luff. -/
@[instance_reducible] def leg : Hall.Leg g.inlet W.pier :=
  ⟨l.send A, (l.shadow W V').send B, l.tag W c⟩

abbrev Ready := l.Runs W c (l.tag W c)

variable {l W c}

theorem Ready.leg_fits (h : l.Ready W c) : (l.leg W c).Fits := h.fits

variable (W c) [WakeLaw] [U.CI] [V.CI] [S.Pulls]
    (s : l.Tight A) (t : (l.shadow W V').Tight B)

include s t in
@[instance_reducible] def fork (e : Cover g X X') :
    Fork ((η.comp (l.send A)).ob (wearing X))
      ((((l.shadow W V').send B).comp g.pour).ob (wearing X)) where
  t := (l.shadow W V').load B X'
  a := η.h.map (l.line A X) ≫ W.start l.v (c.zip e)
  b := ((l.shadow W V').send B).h.map e.step.hom ≫ (l.shadow W V').line B X'
  left := by
    have := s.iso X
    have := W.iso l.v (c.zip e)
    infer_instance
  right := by have := t.iso X'; infer_instance

omit [Db.Law] [WakeLaw] [U.CI] [V.CI] [S.Pulls] in
theorem pass_take (e : Cover g X X') (d : Cover g Y Y') (f : x.Ws.arr X Y) :
    (c.zip e).pass (c.zip d) (l.take f) = (l.shadow W V').take (e.pass d f) := by
  rw [take, Cover.pass_wl, Cover.pass_move _ _ (H.moves l.μ)]; rfl

theorem natural (e : Cover g X X') (d : Cover g Y Y') (f : x.Ws.arr X Y) :
    (η.comp (l.send A)).h.map (dye f) ≫ (fork W c s t d).iso.hom =
      (fork W c s t e).iso.hom ≫ (((l.shadow W V').send B).comp g.pour).h.map (dye f) := by
  refine Fork.natural _ _ (B.parcel _ ((l.shadow W V').take (e.pass d f))) ?_ ?_
  · have h := W.parcel l.v (c.zip e) (c.zip d) (s.small.take f)
    rw [pass_take W c] at h
    dsimp only [fork]
    rw [DGCat.Obj.comp_h_map, ← Category.assoc, ← Functor.map_comp, s.takes,
      Functor.map_comp, Category.assoc, h, Category.assoc]
    rfl
  · dsimp only [fork]
    rw [DGCat.Obj.comp_h_map, ← Category.assoc, ← Functor.map_comp, e.step_pass d,
      Functor.map_comp, Category.assoc, t.takes, Category.assoc]

theorem agree (e : Cover g X X') (d : Cover g X Y') :
    (fork W c s t d).iso.hom = (fork W c s t e).iso.hom := by
  have h := natural W c s t e d (aid _)
  erw [dye_aid, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at h
  exact h

variable [InkLaw] [PricingAPI]
open Brand

include s t in
theorem ready_of_tight : l.Ready W c := by
  let P := η.comp (l.send A)
  let Q := ((l.shadow W V').send B).comp g.pour
  choose R e using H.k.exists_cover
  let u (X) := fork W c s t (e X).some
  have n (X Y) : B.D.NoNeg (P.ob (wearing X)) (Q.ob (wearing Y)) :=
    (W.right.noNeg _ _ _ _).of_iso (asIso (u X).a).symm (asIso (u Y).b).symm
  obtain ⟨i, b⟩ := x.Ws.control_wires.lift_iso (F := P) (G := Q) (fun _ _ => n _ _)
    (NatIso.ofComponents (fun X => (u (x.Ws.off X)).iso)
      (fun f => natural W c s t _ _ f))
  refine Classical.epsilon_spec (p := l.Runs W c) ⟨_, s, t, fits i, ?_⟩
  intro X X' d
  have k : (fits i).iso = i := injective (fits i).sig_iso
  have g : atV i.hom (wearing X) = (fork W c s t d).iso.hom :=
    (b (x.Ws.on X)).trans (agree W c s t d (e X).some)
  rw [k, g]
  exact (fork W c s t d).commute

theorem Small.ready [PrismLaw] [Rollout.Tools] (hl : l.Small) : l.Ready W c :=
  ready_of_tight W c (hl.tight W.left) (Luff.Small.tight hl W.right)

end Luff
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

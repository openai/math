module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Triad.TriadExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr

/-!
Positive resolution on slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat


open WX P2

variable {C : Context} {W : WX C} {ι : Type} [LinearOrder ι] {J : Finset ι}

theorem trait (d : W.PitDeck (Subsets J)) (x : Triad J → W.Box)
    (r : ∀ ⦃s t⦄, s ≤ t → (x s).Refines (x t))
    (ok : ∀ t, (x t).Sound)
    (eq : ∀ s, x (Triad.primal s) = d.box s)
    (line : ∀ ⦃i a b c⦄, Triad.Line i a b c → (x a).Segment (x b) (x c))
    (n : ℤ) (hn : 0 < n) :
    AbsoluteExactAt ((cubeFr J).cochain d.vp) n := by
  let z : Triad J ⥤ Obj W.vp := {
    obj t := (x t).sec
    map f := (r f.le).hom
    map_id _ := Box.Refines.hom_id _
    map_comp _ _ := (Box.Refines.hom_comp ..).symm }
  refine .of_map (reps _) (reflectsGInv_of_fully_faithful _) ?_
  have h : ∀ ⦃i a b c⦄ (l : Triad.Line i a b c),
      AbsSES (z.map (homOfLE l.fst)) (z.map (homOfLE l.snd)) := by
    intro i a b c l
    have p := (line l).ses (ok a) (ok b).blank (ok c).blank
    exact AbsSES.of_splitting (@ShortComplex.ShortExact.splittingOfProjective
      _ _ _ _ p.shortExact
      (Obj.projective (ok c).repr) _)
  let := HasFiniteBiproducts.of_hasFiniteProducts (C := Obj W.vp)
  refine (Triad.primal_absolute z h n hn).onIso
    ((cubeFr J).cochainFunctor.mapIso ?_ ≪≫ ((cubeFr J).cochainIso _ _).symm)
  have l (s) : (x (Triad.primal s)).Refines (d.box s) := by rw [eq]; exact .refl _
  have b (s) : (d.box s).Refines (x (Triad.primal s)) := by rw [eq]; exact .refl _
  refine NatIso.ofComponents (fun s =>
    ⟨(l s).hom,(b s).hom, by erw [Box.Refines.hom_comp,Box.Refines.hom_id]; rfl,
      by erw [Box.Refines.hom_comp,Box.Refines.hom_id]⟩ ≪≫ (d.tile s).rep.iso) ?_
  intro s t f
  change (r (Triad.primal_mono f.le)).hom ≫ (l t).hom ≫ (d.tile t).rep.iso.hom =
    ((l s).hom ≫ (d.tile s).rep.iso.hom) ≫
    (reps _).map ((d.tile s).rep.send _ (d.refines f.le).hom)
  rw [Category.assoc, ← ((d.tile s).rep.rel_send (d.tile t).rep (d.refines f.le).hom).hom,
    ← Category.assoc, ← Category.assoc, Box.Refines.hom_comp,Box.Refines.hom_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

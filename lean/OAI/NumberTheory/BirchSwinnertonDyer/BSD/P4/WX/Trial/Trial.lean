module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Cancel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Along

/-!
# The auxiliary bead array

Cancel the bead, over any realization carrying the packing kit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Trial
open _root_.CategoryTheory CategoryTheory Log Pack

variable {C : Context} {W : WX C}
    (P : W.α → Pool C) (hp : ∀ k, Disjoint (W.support k) (P k).supp)

abbrev grow (W : WX C) := W.pull (Prod.fst (β := ℕ)) (W.b.comp Prod.fst)

abbrev enlarge (W : WX C) : W.Step (grow W) :=
  W.pullStep Prod.fst _ .rfl

abbrev trial : (grow W).Along where
  loc j := (P j.1).root j.2
  disjoint j := (hp j.1).mono_right ((P j.1).root_subset j.2)

variable (l : W.b.Light) (s : Bead.Spec) (g : Glass C.R)

/-- Bead tensor test over the trials. -/
abbrev test :=
  (enlarge W).pullG g ⋙ (trial P hp).beadTensor (l.comp Prod.fst) s g

/-- Add pool support. -/
abbrev widen :
    W.vpG g ⥤ VP g.plot W.b (fun i => g.live (W.support i ∪ (P i).supp)) :=
  VP.enlarge fun _ => g.live.mono Set.subset_union_left

private abbrev targetUnit :=
  (g.map.vp (fun i => g.mem_live (P i).supp)).obj (vunit (VP _ W.b _))

variable {s}

/-- Trial cancellation: all arrows on the tensor images descend
on adding pool support. -/
lemma descends (k : Pool.Kit C s)
    (armed : Armed g.plot g.live (fun P => (k.win P).map g.f)) :
    Nonempty (Descends (test P hp l s g) (widen P g)) := by
  have align := (k.align.baseChange g.map g.mem_live).atPools P l
  have a := armed.side P W.support hp
  let d := a.descends (armed.readyLeft P W.support hp) l.ordinary (align.fits a.source_le)
  have hx : ((trial P hp).beadCoef (l.comp Prod.fst) s g).IsConcrete :=
    (trial P hp).right.wx.beadVP_concrete ..
  let i := (VP.tidy_concrete align.loc.concrete hx (fun _ => .refl _)).iso
  have hy : (targetUnit P g).IsConcrete :=
    g.map.isConcrete _ VP.unit_isConcrete
  let j := (VP.tidy_concrete align.glob.concrete hy (fun _ => .refl _)).iso ≪≫
    (Vec.pushIso _).symm
  exact ⟨(d.pre (Functor.isoWhiskerLeft _
    ((VP.tensor a.loc).flip.toFunctor.mapIso i))).transport
      (((VP.tensor a.glob).flip.toFunctor.mapIso j) ≪≫ VP.runit a.glob)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Trial

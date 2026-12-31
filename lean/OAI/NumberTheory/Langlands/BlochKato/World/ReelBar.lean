module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ReelFilm
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.FilmBadge
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetMap
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetGen
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Grammar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Marking a trajectory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

variable (b : W.Booth T) (i : Bool)

local notation "G" => C.G k
local notation "J" => Chart G Early
local notation "X" => Cut W.fresh.space

omit [HaveMarker] in
lemma _root_.OAI.NumberTheory.Langlands.BlochKato.World.high_badge (W : World C k B E r s) (P : J) (x y) :
    W.high ((W.slots.obj P).badge x y) =
      (W.stage.slots.obj (P.reindex Subtype.val)).badge (W.high x) (W.high y) := by
  rw [← W.high_obj, Ivl.badge, Ivl.badge, high_sup, high, Cut.map_tensor]; rfl

local notation "cyl" => Cut.place (Frame.single 0)

namespace ReelFilm

variable {b i} {u : Set Wire} {d c : ℝ} {x : b.F}
  {v : Chart (C.G k) Early → Cut W.fresh.space} {a : W.mega.space.pred Mat.one}
  (f : b.ReelFilm i u d c x v a)
include f

theorem supports {P : J} (p : Sky u d P) : Supports (insert P.wire u) (v P) :=
  W.fresh.emb.supports_cut_map.mp ((f.gen p p).fst b.stagePayload.toSeams).supports

variable {m : W.fresh.space.pred Mat.one} {w : Set Wire}
  (l : Local w) (sm : Supports w m) (di : Disjoint w u)
include l sm di

omit f l di [HaveMarker] in
lemma scope : Supports w (cyl m) :=
  Supports.place (fun _ _ => by simp) sm

theorem apart_badge {P : J} (p : Sky (u ∪ w) d P) : Apart (cyl m) (v P) := by
  have z := f.supports (FilmPath.restrict Set.subset_union_left le_rfl p)
  exact ⟨_, _, l, f.near.insert _, scope sm, z, Set.disjoint_insert_right.mpr
    ⟨fun h => p.1 (.inr h), di⟩⟩

theorem bar (sa : Supports u (cyl a)) :
    b.ReelFilm i (u ∪ w) d (c * (cyl m).rk)
      (x ⊔ b.viewer.bar m) (fun P => (W.slots.obj P).badge (v P) (cyl m))
      (a ⊓ W.fresh.emb m) := by
  have am : cyl m ≤ Cut.unit := Cut.place_le_place.mpr le_top
  have hm : cyl (W.fresh.emb m) = W.high (cyl m) := (Cut.map_place ..).symm
  have them : W.high (cyl m) ≤ Cut.unit := by rw [← hm]; exact Cut.place_le_place.mpr le_top
  have sc := W.fresh.emb.supports_cut_map.mpr (scope sm)
  have prod : cyl (a ⊓ W.fresh.emb m) = cyl a ⊗ᵤ W.high (cyl m) := by
    rw [Cut.tensor_eq_inf_subunit (Cut.place_le_place.mpr le_top) them, ← hm, Cut.place_inf]
  have n := f.near.union l
  have shrink {P : J} {h} : Sky (u ∪ w) h P → Sky u h P :=
    FilmPath.restrict Set.subset_union_left le_rfl
  have miss {P : J} {h} (p : Sky (u ∪ w) h P) : P.wire ∉ w := fun j => p.1 (.inr j)
  refine ⟨f.near.union l, f.nonneg, sup_le f.integral ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inf_le_left.trans_eq (val_free _)
  · intro P p q
    exact (f.eval (shrink p) (shrink q)).bar b.payload.toSeams
      (FilmPath.apart (miss p) (miss q) l sm)
  · intro P p
    have z := ((apart_u l (miss p)).symm.of_support l (scope sm)).symm
    have e := (b.payload.mobile.apart_obj z).prod (f.apart_badge l sm di p)
    have r : W.mega.space.len (a ⊓ W.fresh.emb m) = W.mega.space.len a * (cyl m).rk := by
      rw [← Cut.rk_place (Frame.single 0), prod, Cut.rk_tensor (Cut.bare_unit.of_le them)
          ⟨_, _, l, f.near, sc, sa, di⟩, Cut.rk_place, high, MobilePP.NomEmb.rk_cut_map]
    rw [Ivl.size_badge (f.has (shrink p)) am e, f.size (shrink p), r, add_mul, mul_assoc]
  · intro P Q R p q e t
    have r := (t.symm.of_support n ((scope sm).mono Set.subset_union_right)).symm
    exact Inset.image_badge_low am r (f.apart_badge l sm di p) _ _ e.horizontal.hom.image_lo.ge
      (f.epi (shrink p) (shrink q) e
        (t.symm.of_support n ((supports_self u).mono Set.subset_union_left)).symm)
  · intro P Q p q
    rw [high_badge, high_badge]
    exact Inset.gen_badge b.stagePayload.mds _ _ (W.high_has _ (f.has (shrink p)))
      (W.high_has _ (f.has (shrink q)))
      ((f.gen (shrink p) (shrink q)).mono Set.subset_union_left) _ them
      (sc.mono Set.subset_union_right)
  · intro P p
    have z := ((apart_u l (miss p)).symm.of_support l sc).symm
    rw [high_badge, prod]
    exact ((f.spark (shrink p)).badge them (Chart.apart_right.mp z)
      (DirectKeys.singleton_right _ _).symm
      (Cut.le_unit.mp (Cut.place_le_place.mpr le_top))).mono le_sup_left

end ReelFilm
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato

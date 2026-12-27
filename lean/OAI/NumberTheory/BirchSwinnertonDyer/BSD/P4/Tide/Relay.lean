module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Uncoil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelRes

/-!
# Peeling coupons

A spectator splits out on coupons by peeling the scalar dress. Its action
on matrices is by an external tensor; we check changing spectator literally
peels as well.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Tide

open Motion Log SharedCat

namespace Torch

section Matrix
variable {R : Type*} [Ring R] {S T U : Subring R} (h : Cross S T U)

abbrev tensor : MatP T ⥤ MatP S ⥤ MatP U :=
  toO T ⋙ h.kron.biAdd.flip.toFunctor ⋙
  (Functor.whiskeringLeft _ _ _).obj (toO S) ⋙
  (Functor.whiskeringRight _ _ _).obj (toM U)

instance : (tensor h).Additive := by unfold tensor; infer_instance

instance (Y) : ((tensor h).obj Y).Additive :=
  inferInstanceAs ((toO S ⋙ h.kron.biAdd.flip.toFunctor.obj ((toO T).obj Y)) ⋙ toM U).Additive

structure One (X : Raw R) where
  unique : Unique X.shape
  proj : ∀ i j, X.proj i j = 1

variable {Y : RawOver T} (q : One Y.raw)

def single : (toM T).obj Y ≅ MatP.unit _ :=
  let l : Proj.Relabel Y ((toO T).obj (MatP.unit _)) :=
    ⟨fun _ => ⟨fun _ => (), fun _ => q.unique.default, fun x => (q.unique.uniq x).symm,
      fun _ => rfl⟩, fun _ i j => by
        change (((1 : Matrix Unit Unit T) () () : T) : R) = Y.raw.proj i j
        rw [q.proj, Matrix.one_apply_eq]
        rfl⟩
  (toM T).mapIso l.iso

def dec (X : RawOver S) : Proj.Relabel (h.kron.obj X Y) ((RawOver.enlarge h.left).obj X) :=
  ⟨fun _ => ⟨Prod.fst, (·, q.unique.default), fun x => Prod.ext rfl (q.unique.uniq x.2).symm,
    fun _ => rfl⟩, fun _ i j => by
      change _ = _ * Y.raw.proj i.2 j.2
      rw [q.proj, mul_one]
      rfl⟩

lemma decl {X X' : RawOver S} (f : X ⟶ X') :
    h.kron.map f (𝟙 Y) ≫ (dec h q X').hom =
      (dec h q X).hom ≫ (RawOver.enlarge h.left).map f := by
  induction f using Proj.Hom.induction
  rename_i a
  rw [Proj.id_eq, Kronecker.map_arrow]
  erw [(RawOver.enlargeReindex h.left).map_arrow]
  apply Proj.Relabel.square
  intro _ i j
  change _ = _ * Y.raw.proj i.2 j.2
  rw [q.proj, mul_one]
  rfl

def unitor : toM S ⋙ (tensor h).obj ((toM T).obj Y) ≅ RawOver.enlarge h.left ⋙ toM U :=
  NatIso.ofComponents (fun X => (toM U).mapIso (dec h q X).iso) (fun {X X'} f => by
    change (toM U).map (h.kron.map f (𝟙 Y)) ≫ (toM U).map (dec h q X').hom =
      (toM U).map (dec h q X).hom ≫ (toM U).map _
    rw [← Functor.map_comp, decl, Functor.map_comp])

lemma unit_eq (X : RawOver S) (i j) :
    ((forgetM _).map ((unitor h q).hom.app X)).matrix i j = X.raw.proj i j.1 := by
  change (dec h q X).hom.mat () i j = _
  rw [Proj.Relabel.mat_hom]
  rfl

end Matrix

section Dress

variable {C : Context}
abbrev raw (X : Dress C) : Raw C.R.AQ := X.rawG (Glass.rat C.R)

local notation "π" => C.R.W.aAQ

abbrev pack (X Y Z : Dress C) : Knot (raw X) (raw Y) (raw Z) :=
  (Dress.peel X Y Z).push π

variable {X Y Z Y' Z' : Dress C}

def one (q : Y = C.bare) : One (raw Y) := by
  subst Y
  exact ⟨C.specs_base_unique, fun i j =>
    (congrArg π (C.specs_base_proj i j)).trans (map_one _)⟩

structure Gift (A : Set ℝ) (X Y Z : Dress C) : Prop where
  peel : X.Peel Y Z
  x : X.support ⊆ A
  y : Y.support ⊆ A
  z : Z.support ⊆ A

namespace Gift

variable {A : Set ℝ} (p : Gift A X Y Z) (p' : Gift A X Y' Z')

local notation "U" => C.inBlockQ A

include p

lemma tight : (pack X Y Z).Tight := p.peel.tight.push π

lemma over : (pack X Y Z).Over U :=
  (p.peel.over_of p.x p.y p.z).push π (fun _ => id)

open Coupon

include p' in
lemma res (hy : Y.cell.Refines Y'.cell) :
    changeDress Z Z' = (pack X Y Z).map (pack X Y' Z') (𝟙 _) (changeDress Y Y') := by
  rw [changeDress, p.peel.res_right p'.peel hy]
  exact Knot.push_map π _ _ _ _

variable {S T : Subring C.R.AQ} (h : Cross S T (C.inBlockQ A))
    (x : (raw X).over S) (y : (raw Y).over T) (z : (raw Z).over (C.inBlockQ A))
    (y' : (raw Y').over T) (z' : (raw Z').over (C.inBlockQ A))

def give : ((tensor h).obj (framed y)).obj (framed x) ⟶ framed z :=
  (toM _).map <| RawOver.liftHom p.tight.iso.hom p.over.hom

lemma natural (f : framed y ⟶ framed y') (g : framed z ⟶ framed z')
    (c : Y.cell.Refines Y'.cell)
    (hf : (forgetM _).map f = changeDress Y Y')
    (hg : (forgetM _).map g = changeDress Z Z') :
    ((tensor h).map f).app _ ≫ p'.give h x y' z' = p.give h x y z ≫ g := by
  apply (forgetM _).map_injective
  rw [Functor.map_comp, Functor.map_comp, hg, p.res p' c, ← hf]
  apply Proj.Hom.ext_matrix
  have hv := p.tight.hom_map (pack X Y' Z') h x (𝟙 _) ((toO _).map f).raw_over
  let mat := congrArg Proj.Hom.matrix hv.symm
  rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_comp]
  exact mat

omit p in
lemma bare (b : Gift A X Y X) (w : (raw X).over U) (q : Y = C.bare) :
    b.give h x y w =
      (unitor h (Y := RawOver.lift _ y) (one q)).hom.app (RawOver.lift _ x) := by
  subst Y
  apply (forgetM _).map_injective
  apply Proj.Hom.ext_matrix
  ext i j
  refine Eq.trans ?_ (unit_eq h (Y := RawOver.lift _ y) (one rfl) (RawOver.lift _ x) i j).symm
  exact (b.peel.x.bareLabel.push π).hom i j

end Gift
end Dress
end Torch

namespace Gala

open Torch

variable {B : Basin} {A : B.toContext.AxisRegion} {d I L : Type}
    [Fintype d] [LinearOrder d] [Fintype L] [LinearOrder L]
    {g : Gala B A.axes d I} {r : g.Rest} (s : Stage B.toContext L I)

local notation "J" => Stage.Pages I
local notation "N" => nominal B I

structure Lantern (r : g.Rest) (s : Stage B.toContext L I) where
  lamp : J → Dress B.toContext
  slot : Coupon s.plot lamp
  nom : lamp N = B.toContext.bare
  cross : Cross r.part.ring s.R A.ring

namespace Lantern

variable {s} (l : Lantern r s)

abbrev wick := RawOver.lift _ (l.slot.over N)

abbrev kit : Kit r s.R where
  lamp := l.slot.mat s
  b := l.slot.binder s
  τ := tensor l.cross
  unit := unitor l.cross (Y := l.wick) (one l.nom)

def unit : l.kit.lamp N ≅ MatP.unit _ :=
  single (Y := l.wick) (one l.nom)

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

lemma answer {X : J → Dress B.toContext} (x : Coupon g.stage.plot X)
    (p : ∀ j, Gift (B.toContext.halo A.axes) (X N) (l.lamp j) (X j)) :
    l.kit.Answer (x.touch g.stage.pen) := by
  intro h
  refine ⟨fun j => (p j).give l.cross h (l.slot.over j) (x.over j), ?_, ?_⟩
  · intro i j e
    exact (p i).natural (p j) l.cross h (l.slot.over _) (x.over _) (l.slot.over _) (x.over _)
      ((l.slot.binder s).go e)
      ((x.binder _).go e)
      (l.slot.cmp s e) (l.slot.binder_maps s e) (x.binder_maps _ e)
  · exact Gift.bare l.cross h _ (p N) _ l.nom

end Lantern
end Gala
end BSD.P4.Tide
end


@[expose] public noncomputable section

namespace BSD.P4.Tide.Gala
open _root_.CategoryTheory CategoryTheory Motion

variable {B : Basin} {d I : Type} [Fintype d] [LinearOrder d]
local notation "J" => Stage.Pages I
local notation "N" => nominal B I

section
variable {Ω : Set ℝ} (g : Gala B Ω d I)

abbrev paper := g.e.lamp

omit [LinearOrder d] in
lemma bare : g.paper N = B.toContext.bare := by
  change B.toContext.plain (g.e.D N).box = _
  rw [g.nom_eq]
  rfl

abbrev posn (j : J) := (g.e.z.l.posn j).trans (g.e.z.W.stamp ())

variable {X : Stage.Pages I → Dress B.toContext} (x : Coupon g.stage.plot X)

lemma twist (j) :
    (X j).cell.d = (g.paper j).cell.d + (g.posn N).lin x.D := by
  rw [← x.addr j, ← g.e.blank.addr j]
  have h := (g.posn j).add 0 x.D
  rw [zero_add] at h
  exact h

include x in
lemma cell (j) : (X j).cell = (X N).cell.attach B.R.ref (g.paper j).cell := by
  refine TCell.ext ?_ ?_ ?_
  · rw [← x.addr j, ← x.addr N]
    rfl
  · rw [← x.addr j, ← x.addr N]
    exact (add_zero _).symm
  · rw [TCell.attach_d, LegTwist.boxplus_eq, g.twist x j, g.twist x N, g.bare]
    change _ = LegTwist.base B.R.ref + _ + _
    abel

omit [Fintype d] [LinearOrder d] in
lemma away : Disjoint g.e.focus (Set.range g.spec) :=
  Set.disjoint_left.mpr (by
    rintro _ ⟨i,h,rfl⟩ ⟨j,eq⟩
    exact h ⟨j,g.k.injective eq⟩)

include x in
lemma zone (j) : (X j).support ⊆ B.toContext.halo Ω :=
  (x.subset j).trans (g.e.axes_s.trans (B.toContext.subset_halo _))

include x in
lemma gift (h : (X N).support ⊆ g.e.focus) (j) :
    Torch.Gift (B.toContext.halo Ω) (X N) (g.paper j) (X j) :=
  ⟨⟨x.valid N, g.e.blank.valid _, x.valid j, g.away.mono h (g.live_spec j), rfl, g.cell x _⟩,
    g.zone x _, g.zone g.e.blank _, g.zone x _⟩

omit [LinearOrder d] in
lemma paper_small : (g.paper N).support ⊆ g.e.focus := by
  rw [g.bare, Context.bare_support]
  exact Set.empty_subset _

omit [LinearOrder d] in
lemma high_small {p : Rect.Site} {s : p.cfg.Plays} (h : g.e.Has s) (Y c a) :
    (cargo B.toContext ((g.e.D N).play Y s c) a).support ⊆ g.e.focus := by
  change (s.val.face : Set ℝ) ∪ (g.e.D N).live ⊆ _
  refine Set.union_subset h ?_
  rw [g.nom_eq]
  simp

end

open Rect Canvas

namespace Lantern

variable {L : Type} [Fintype L] [LinearOrder L]
  {A : B.toContext.AxisRegion} {g : Gala B A.axes d I}
  {r : g.Rest} {s : Stage B.toContext L I}
  (l : Lantern r s) (e : l.lamp = g.paper)
  {p : Site} {M : Type} (w : Swatch p M)

include e

lemma relay {X : Stage.Pages I → Dress B.toContext}
    (x : Coupon g.stage.plot X) (h : (X N).support ⊆ g.e.focus) :
    l.kit.Answer (x.touch g.stage.pen) :=
  l.answer x (fun j => by rw [e]; exact g.gift x h j)

lemma result [Fintype I] (j : J) :
    Nonempty (l.kit.target (w := w) j ≅ g.ink w j) :=
  l.kit.result
    (l.relay e g.e.blank g.paper_small)
    (fun t _ _ _ hs hu =>
      l.relay e (g.e.car (w.admits t) hs hu).toCoupon (g.high_small hs _ _ _))
    j

variable [Fintype I]

lemma print (j : J) {u} (hu : g.e.focus = u) (sml : Fits (g.e.D N) r.part u)
    {D} (hd : g.e.D j = D) (std : D.Standard) (fit : Fits D A u) :
    Nonempty ((((w.palette B).panel (g.e.std N) sml).ink).post (l.kit.τ.obj (l.kit.lamp j)) ≅
      ((w.palette B).panel std fit).ink) := by
  subst u D
  exact l.result e w j

lemma exhibit (x : Warp B A I)
    {c : Finset ℝ} (large : Fintype.card I + 4 ≤ c.card)
    (h : (c : Set ℝ) ⊆ A.axes \ Set.range x.k) (focus : g.e.focus = (c : Set ℝ))
    (back : ∀ j, g.e.D j = x.D j) :
    Nonempty (x.External w) := by
  have inc := Set.Subset.trans h Set.sdiff_subset
  have sml : Fits (g.e.D N) r.part (c : Set ℝ) := focus ▸ r.fits
  exact ⟨{
    C := c
    large := large
    incl := inc
    disjoint := Set.disjoint_left.mpr fun _ hi => (h hi).2
    R := r.part.ring
    S := s.R
    X := (w.palette B).panel (g.e.std N) sml
    lamp := l.kit.lamp
    binder := l.kit.b
    unit := l.unit
    tensor := Torch.tensor l.cross
    iso j := (l.print e w j focus sml (back j) (x.std _) (x.fitsSub _ inc)).some }⟩

end Lantern
end BSD.P4.Tide.Gala

namespace BSD.P4.Tide.Warp

open Gala Rect Canvas

variable {B : Basin} {A : B.toContext.AxisRegion} {I : Type}
    [Fintype I] [LinearOrder I] {p : Site} {M : Type}
    (x : Warp B A I) (w : Swatch p M)

lemma out (r : B.toContext.AxisRegion) (e : r.axes = A.axes \ Set.range x.k)
    (cr : Log.Cross r.ring x.little.stage.R A.ring) :
    Nonempty (x.External w) := by
  obtain ⟨c, large, h⟩ := x.spare (Fintype.card I + 4)
  let k : (x.big h).Rest :=
    ⟨r, e.symm ▸ Set.sdiff_subset, by rw [x.focus h, e]; exact h⟩
  let l : Lantern k x.little.stage :=
    ⟨_, x.little.e.blank, x.little.bare, cr⟩
  have q : l.lamp = (x.big h).paper := funext fun j =>
    congrArg (fun D => B.toContext.plain D.box) (x.agrees h j).symm
  exact l.exhibit q w x large h (x.focus h) (x.agrees h)

theorem outer (h : A.Separate) : Nonempty (x.External w) := by
  let r : B.toContext.AxisRegion :=
    { axes := A.axes \ Set.range x.k
      incl := Set.sdiff_subset.trans A.incl
      inf := A.inf.sdiff (Set.finite_range _) }
  have sub : r.axes ⊆ A.axes := Set.sdiff_subset
  have dj : Disjoint r.axes (Set.range x.k) :=
    Set.disjoint_left.mpr fun _ hx => hx.2
  have dj' : Disjoint (B.toContext.halo r.axes) (B.toContext.halo (Set.range x.k)) :=
    h sub x.incl dj
  exact x.out w r rfl
    ⟨B.toContext.inBlockQ_mono (B.toContext.halo_mono sub),
     B.toContext.inBlockQ_mono (B.toContext.halo_mono x.incl),
     B.R.paletteAQ.live.commute (B.model.spread_disjoint
       (B.toContext.halo_axes_of r.incl)
       (B.toContext.halo_axes_of (x.incl.trans A.incl)) dj')⟩

end BSD.P4.Tide.Warp

end
end OAI.NumberTheory.BirchSwinnertonDyer

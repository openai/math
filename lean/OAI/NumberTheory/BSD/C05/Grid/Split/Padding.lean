module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Image
public import OAI.NumberTheory.BSD.C05.Grid.Pad.JoinLift
public import OAI.NumberTheory.BSD.C05.Grid.Split.Descent
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Splitting and padding

Two uses of splitting with padded families.

## Conditioning on tiers

* Freezing a family at a right point (leaving a family on
  the left, padding on the left).
* For a left point on either side of a padding edge,
  isomorphism of the right grids, tensoring with a padding
  factor. Thus pencil conditioning behaves correctly under
  padding (test at points).
* Transferring pad matching backwards along an arrow,
  an ingredient to go beyond points.

## Padding via row

Identification of bare cells; see details below.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {M : MarkAlg} {κ : Bool → Type} [∀ j, Finite (κ j)]
variable {b α β α' β' : Type} [Finite b] [Finite α] [Finite β] [Finite α'] [Finite β']
variable {C : Stage} [C.Tensor] {Y : Pad b C}
variable (D : GFam M α' β' Y)
variable (s : DSplit (DPair α β) κ (DPair α' β'))
variable {q : DFace κ} (hq : q.Point) (V : DWidth κ)

local notation "L" => famShape M b α β (fun _ => DFace.Tiny)
local notation "N" => famShape M b α' β' (fun _ => DFace.Tiny)

namespace DIso

theorem tier_factor (b : Type) [Finite b] (t : Tier) (q) :
    (s.tier b t).factor q = s.factor q := by
  rw [factor, factor, tier_scale]

-- Vertex joined with a right face
@[implicit_reducible] def jv (t : Tier) (x : FVtx (t.axes b α β) DFace.Tiny)
    (r : DFace κ) (W : DWidth κ)
    (hx : ((s.tier b t).joinFace x.face.val r).Tiny) :
    FVtx (t.axes b α' β') DFace.Tiny :=
  ⟨⟨_,hx⟩, (s.tier b t).joinWidth x.width W⟩

theorem vsplit_jv (e : Edge) {x y z} (h : (L).VSplit e x y z) (r W hx hz) :
    (N).VSplit e (s.jv _ x r W hx) y (s.jv _ z r W hz) := by
  constructor
  · change (s.tier b _).joinFace z.face.val r = _
    rw [h.1, tier_joinFace]
    rfl
  · change (s.tier b _).joinWidth z.width W = _
    rw [h.2, tier_joinWidth]
    rfl

variable (M b)

/-- Freezing respects splits for the padded family. -/
@[implicit_reducible] def famFreeze : (L).Hom N where
  tier t := ((s.tier b t).freeze hq V).shape M
  vsplit e {x y z} h := s.vsplit_jv e h q V
    ((s.tier b _).joinFace_tiny x.face.2 hq) ((s.tier b _).joinFace_tiny z.face.2 hq)
  lsplit e {a c j} h := by
    change j.lift (s.tier b e.dst).left =
      (e.pad b α' β').joinLbl (a.lift (s.tier b e.src).left) c
    rw [← joinLbl_one_right, ← joinLbl_one_right,
      show j = (e.pad b α β).joinLbl a c from h, tier_joinLbl]

end DIso

namespace Family

/-- Frozen family. -/
@[implicit_reducible] def freeze : GFam M α β Y :=
  D.pre (s.famFreeze M b hq V)

theorem freeze_tier (t) :
    (D.freeze s hq V).tier t = (D.tier t).freeze (s.tier b t) hq V :=
  rfl

/-! ## Freezing in the other direction -/

-- shorthand for right diagram
@[implicit_reducible] def onRight {t : Tier} (x : ((L).shape t).Vtx)
    (hx : x.face.val.Point) : GDiag M κ C :=
  (D.tier t).freezeR (s.tier b t) hx x.width

variable (e : Edge)
variable {x : FVtx (e.src.axes b α β) DFace.Tiny} {y : PVtx (e.layer.axes b)}
variable {z : FVtx (e.dst.axes b α β) DFace.Tiny}
variable (h : (e.pad b α β).VSplit x y z)
variable (hx : x.face.val.Point) (hz : z.face.val.Point)

local notation "sx" => Reframe.shape (DIso.freezeR (s.tier b e.src) hx x.width) M
local notation "sz" => Reframe.shape (DIso.freezeR (s.tier b e.dst) hz z.width) M
local notation "dx" => D.onRight s x hx
local notation "dz" => D.onRight s z hz
local notation "F" => Obj.tensRight (Rep.obj (Y.layer e.layer) y)

include h in
theorem right_vsplit (i) :
    (N).VSplit e ((sx).vtx i) y ((sz).vtx i) :=
  s.vsplit_jv (M := M) e h i.face.val i.width
    ((s.tier b _).tinyR hx i.face.2) ((s.tier b _).tinyR hz i.face.2)

/-- Comparison at corresponding points for a padding edge. -/
def rightPad : dz ≅ᵣ (dx).post F where
  app i := D.pads.split e (right_vsplit s e h hx hz i)
  naturality {i j} a u := by
    have l : (N).LSplit e ((sx).lbl a) 1 ((sz).lbl a) := by
      change a.lift (s.tier b e.dst).right =
        (e.pad b α' β').joinLbl (a.lift (s.tier b e.src).right) 1
      rw [PadEdge.joinLbl_one, FLbl.lift_lift, s.tier_edge₃]
    have w := D.pads.naturality e
      (right_vsplit s e h hx hz i) (right_vsplit s e h hx hz j)
      l ((sx).has u) ((pShape _).has_one y) ((sz).has u)
    rw [Rep.map_one] at w
    exact w

theorem rightPad_app :
    (D.rightPad s e h hx hz).app ⟨⟨q,hq.tiny⟩,V⟩ =
      (D.freeze s hq V).pads.split e h :=
  rfl

/-! ## Conditioning at point splits -/

variable {V}

/-- Condition compatibility at those points. -/
theorem split_evalCut [C.TensorFlat] (t : PairTest M V)
    (h₁ : (dz).HasSections) (h₂ : ((dx).post F).HasSections)
    (hs : ((dx).postSect F h₂).Bijective) :
    ((D.freeze s hq V).pads.split e h).hom.map (t.evalCut dz ⟨q,hq.tiny⟩) =
      (F).cut (t.evalCut dx ⟨q,hq.tiny⟩) := by
  rw [← D.rightPad_app s hq V e h hx hz]
  exact (t.map_evalCut h₁ h₂ (D.rightPad s e h hx hz) _).trans
    (t.evalCut_post dx F h₂ (hs _).surjective _).symm

end Family

end OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {C : Stage} [C.Tensor]

/-! ## A lemma about cuts and padding splits -/

variable {B A L P Q N : C.Obj}

private theorem descend
    {r : P ⟶ₒ Q} {f : A ⟶ₒ B} {g : L ⟶ₒ N}
    {i : P ≅ₒ (A ⊗ₒ L)} {j : Q ≅ₒ (B ⊗ₒ N)}
    (sq : Sq r (f ⊗ₕ g) i.hom j.hom)
    {U : A.Cut} {V : B.Cut} {X : P.Cut} {Z : Q.Cut}
    (hf : f.map U ≤ V) (hr : r.comap Z ≤ X)
    (h : j.hom.map Z = N.tensRight.cut V) :
    L.tensRight.cut U ≤ i.hom.map X := by
  have hg : (f ⊗ₕ g).map (L.tensRight.cut U) ≤ j.hom.map Z := by
    rw [h, Obj.tensRight_cut, Obj.tensRight_cut, Obj.Hom.map_tens]
    exact Obj.Cut.tens_mono hf le_top
  have hx : i.symm.hom.map (L.tensRight.cut U) ≤ r.comap Z := by
    rw [← r.gc, sq.hinv.w_map]
    exact (j.symm.hom.map_mono hg).trans_eq (j.symm_hom_map _)
  simpa using i.hom.map_mono (hx.trans hr)

omit [C.Tensor] in
private theorem reflect_cut {R : Shape} {d : Rep R C} (U : d.Cut)
    {x x' a} (h : R.Has x a x')
    (hi : Function.Injective (U.quot.map a h)) :
    (d.map a h).comap (U.app x') ≤ U.app x := by
  intro v hv
  rw [Obj.Hom.mem_comap, ← (U.app x').ker_proj,
    ← Rep.Cut.proj_app, Obj.Hom.mem_ker,
    U.proj.naturality_apply a h] at hv
  rw [← (U.app x).ker_proj, ← Rep.Cut.proj_app, Obj.Hom.mem_ker]
  apply hi
  rw [hv, map_zero]

namespace Family

variable {Λ : PadShape} {F : FamShape Λ} {Y : Padding Λ C}
    {D : Family F Y} (U : ∀ t, (D.tier t).Cut)

/-- Transfer the pad matching condition backwards along an arrow. -/
theorem pull_cut (e : Edge) {x y z x' y' z' a b c}
    (s : F.VSplit e x y z) (s' : F.VSplit e x' y' z')
    (h : F.LSplit e a b c)
    (ha : (F.shape e.src).Has x a x')
    (hb : (Λ.shape e.layer).Has y b y')
    (hc : (F.shape e.dst).Has z c z')
    (hi : Function.Injective ((U e.dst).quot.map c hc))
    (hs : (D.pads.split e s').hom.map ((U e.dst).app z') =
      ((Y.layer e.layer).obj y').tensRight.cut ((U e.src).app x')) :
    ((Y.layer e.layer).obj y).tensRight.cut ((U e.src).app x) ≤
      (D.pads.split e s).hom.map ((U e.dst).app z) :=
  descend ⟨(D.pads.naturality e s s' h ha hb hc).symm⟩
    ((U _).closed _ _) (reflect_cut _ _ hi) hs

end Family

end OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.C05.Bare

open PadEdge

set_option maxSynthPendingDepth 2

theorem asFace_point {a : Type} {q : Face a ℝ} (h : q.dim = 0) :
    (asFace q).Point :=
  (dim_asFace _).trans h

theorem asFace_self {a : Type} (q : DFace (DPair a Empty)) :
    asFace (q false) = q := by
  refine dpair_ext rfl (Face.eq_bottom (Finset.card_eq_zero.mp ?_)).symm
  have h : (q true).support.card ≤ Nat.card Empty := (q true).card_le
  simpa using h

/-! ## Edge map -/

variable {C : Stage} [C.Tensor] {M : MarkAlg}
variable {b α β : Type} [Finite b] [Finite α] [Finite β] {Y : Pad b C}
variable (D : GFam M α β Y) (e : Edge) (V : Herm (e.layer.axes b) ℝ)

local notation "ι" => e.src.axes b α β
local notation "κ" => DPair (e.layer.axes b) Empty
local notation "σ" => e.dst.axes b α β
local notation "d" => D.tier e.src
local notation "d'" => D.tier e.dst
local notation "S" => PadEdge.iso (e.pad b α β)
local notation "W" => asWidth V

local notation "X" => FVtx ι DFace.Tiny

/-- Candidate for the row. -/
@[implicit_reducible] def target : GDiag M ι C :=
  (d).post (Y.cell e.layer ⊥ V).tensRight

@[implicit_reducible] def vtx (x : X) (r : DFace κ)
    (h : ((S).joinFace x.face.val r).Tiny) :
    FVtx σ DFace.Tiny :=
  ⟨⟨_,h⟩, (S).joinWidth x.width W⟩

theorem vsplit (x : X) (r : DFace κ) (h) :
    (e.pad b α β).VSplit x ⟨r false,V⟩ (vtx e V x r h) :=
  ⟨show (S).joinFace x.face.val r = _ by rw [joinFace_iso, asFace_self], rfl⟩

/-- Arrow into a tiny cell of upper tier. -/
def arrow (x : X) (r : DFace κ) (h) :
    (target D e V).obj x ⟶ₒ (d').obj (vtx e V x r h) :=
  (D.pads.split e (vsplit e V x r h)).symm.hom ∘ₒ
    ((d).obj x).id ⊗ₕ Y.res _ bot_le V

private theorem naturality {x x' : X} {r r' : DFace κ} (h : r ≤ r')
    {a c} (g : (e.pad b α β).LSplit a 1 c)
    (ha : (FShape M _ _).Has x a x') {hx hx'}
    (hc : (FShape M _ _).Has (vtx e V x r hx) c (vtx e V x' r' hx')) :
    Sq (arrow D e V x r hx) (arrow D e V x' r' hx')
      ((target D e V).map a ha) ((d').map c hc) := by
  have rSq : Sq (Y.res _ bot_le V) (Y.res _ bot_le V)
      (Y.cell e.layer ⊥ V).id (Y.res _ (h false) V) := by
    constructor
    rw [Padding.res, Padding.res, Padding.res, ← Rep.map_mul]
    exact (Rep.map_eq _ (one_mul _)).symm
  exact ((Sq.vid ((d).map a ha)).tens rSq).vert (Sq.vinv
    ⟨D.pads.naturality e (vsplit e V x r hx) (vsplit e V x' r' hx') g ha _ hc⟩)

/-- Diagram hom at each padding point. -/
def test {q : DFace κ} (hq : q.Point) :
    target D e V ⟶ᵣ (d').freeze S hq W where
  app x := arrow D e V x q ((S).joinFace_tiny x.face.2 hq)
  naturality {x x'} a ha := by
    have g : (e.pad b α β).LSplit a 1 (a.lift (S).left) := by
      unfold LSplit
      rw [joinLbl_one, iso_left]
    exact (naturality D e V (le_refl q) g ha (hx := (S).joinFace_tiny x.face.2 hq)
      (hx' := (S).joinFace_tiny x'.face.2 hq)
      ((((S).freeze hq W).shape M).has ha)).w

theorem exists_injective [C.TensorFlat] (hY : Y.OK) :
    ∃ q : DFace κ, ∃ hq : q.Point, (test D e V hq).Injective := by
  obtain ⟨q,hq,iq⟩ := hY.detect e.layer V
  refine ⟨_,asFace_point hq,fun x => ?_⟩
  intro v w h
  have id : Function.Injective ((d).obj x).id := fun _ _ h => h
  exact Obj.Hom.tens_injective id iq
    ((D.pads.split e (vsplit e V x _ ((S).joinFace_tiny x.face.2 (asFace_point hq)))).symm.injective h)

/-! ## One-point comparison -/

private theorem compat (x : X) (hp : x.face.val.Point) :
    ((d').freezeR S hp x.width).Compatible (f := ⊥) («W» := W)
      (fun r _ => arrow D e V x r.val ((S).tinyR hp r.2)) := by
  intro r r' _ h
  refine Eq.trans (congrArg (· ∘ₒ _) ((d').res_reframe ((S).freezeR hp x.width) h W)) ?_
  let u := (S).freezeR hp x.width
  have g : (e.pad b α β).LSplit (M := M) 1 1 1 := (joinLbl_one_one _).symm
  have sq := naturality D e V (show r.val ≤ r'.val from h) g ((FShape M _ _).has_one x)
    (hx := (S).tinyR hp r.2) (hx' := (S).tinyR hp r'.2)
    ⟨u.mono h, show u.width W + (1 : FLbl M σ).deg = u.width W by simp⟩
  rw [Rep.map_one] at sq
  exact sq.w.symm

-- spell out arguments in variable declarations.
variable (hd : (D.tier e.dst).HasSections)
variable (R : ((D.tier e.dst).bi (e.pad b α β).iso).Ready)

/-- Lift to the row at a left point. -/
theorem one (x : X) (hp : x.face.val.Point) :
    ∃ i : (target D e V).obj x ⟶ₒ (R.row W).obj x, ∀ {q : DFace κ} (hq : q.Point),
      (R.spot hd hq W).app x ∘ₒ i = (test D e V hq).app x := by
  let iso := hd.rightIso S hp x.width
  obtain ⟨i,hi⟩ := (R x).exists_assemble _ ((compat D e V x hp).comp iso.symm.hom)
  refine ⟨i, fun {q} hq => ?_⟩
  have eq : (R.eval ⟨q,hq.tiny⟩ W).app x ∘ₒ i =
      (iso.app ⟨⟨q,hq.tiny⟩,W⟩).symm.hom ∘ₒ (test D e V hq).app x :=
    hi ⟨q,hq.tiny⟩ bot_le
  have r : (R.spot hd hq W).app x =
      (iso.app ⟨⟨q,hq.tiny⟩,W⟩).hom ∘ₒ (R.eval ⟨q,hq.tiny⟩ W).app x :=
    R.spot_right hd hq W hp x.width
  rw [r, Obj.Hom.assoc, eq]
  exact Obj.Hom.ext fun _ => Obj.Iso.apply_symm_apply _ _

/-- The target grid matches the row compatibly with evaluations. -/
def Match : Prop :=
  ∃ i : target D e V ≅ᵣ R.row W, ∀ {q : DFace κ} (hq : q.Point),
      (R.spot hd hq W).comp i.hom = test D e V hq

/-- Fire one-point test to obtain comparison, given an upper
bound on row volume at the point. -/
theorem matches_row [C.Strict] [C.TensorFlat] [GridMassAPI] (hY : Y.OK)
    (x : X) (hp : x.face.val.Point) (hx : x.face.val.cap x.width ≠ 0)
    {k : C.Scalars Kalg} {m n}
    (ht : (target D e V).Grid k m)
    (hr : (R.row W).Grid k n)
    (hf : ∀ {q : DFace κ} (hq : q.Point), ∃ l, ((d').freeze S hq W).Grid k l)
    {q : DFace κ} {hq : q.Point} (hi : (R.spot hd hq W).Injective)
    (hv : ((R.row W).obj x).vol ≤ ((target D e V).obj x).vol) :
    Match D e V hd R := by
  obtain ⟨f,hf₀⟩ := one D e V hd R x hp
  have inj : Function.Injective f := by
    obtain ⟨q₁,hq₁,j⟩ := exists_injective D e V hY
    have j₁ := j x
    rw [← hf₀ hq₁] at j₁
    exact fun _ _ h => j₁ (congrArg ((R.spot hd hq₁ W).app x) h)
  have surj := Obj.Hom.rk_eq_tgt.mp
    (f.rk_le_tgt.antisymm (hv.trans_eq (Obj.Hom.rk_of_injective inj).symm))
  obtain ⟨_, hg⟩ := hf hq
  obtain ⟨i, _, e₀⟩ := ht.iso_at hr (i := x) hx hg hi (test D e V hq)
    ⟨f,inj,surj⟩ (hf₀ hq)
  refine ⟨i, fun {q₁} hq₁ => ?_⟩
  obtain ⟨_, hg₁⟩ := hf hq₁
  apply ht.eq_at hg₁ (i := x) hx
  rw [Rep.Hom.comp_app, Rep.Iso.hom_app, e₀]
  exact hf₀ hq₁

/-! ## Passing to sections -/

local notation "F" => Obj.tensRight (Y.cell e.layer ⊥ V)

omit [C.Tensor] in
private theorem invert {Z B Z' B' : C.Obj} {f : B ⟶ₒ B'} {g : Z ⟶ₒ Z'}
    {i : Z ≅ₒ B} {j : B' ≅ₒ Z'} (h : Sq g f i.hom j.symm.hom) :
    Sq f g i.symm.hom j.hom := by
  simpa using h.hinv

/-- Given the section split theorem and preservation of sections
under tensor, row matching gives padding iso on bare cells. -/
theorem atEdge (h : Match D e V hd R) (J : R.Again)
    (ht : (target D e V).HasSections) (U)
    (hj : Function.Bijective (J.split U W))
    (hp : Function.Bijective (((d).postSect F ht).app ⟨⟨⊥,trivial⟩, U⟩)) :
    AtEdge D e U V := by
  obtain ⟨i,hi⟩ := h
  let j := (ht.iso (J W) i).app ⟨⟨⊥,trivial⟩, U⟩
  let t : ((d).sect ⊥ U ⊗ₒ Y.cell e.layer ⊥ V) ≅ₒ (target D e V).sect ⊥ U := ⟨_,hp⟩
  let s := Obj.Iso.mk _ hj
  refine ⟨((t.trans j).trans s.symm).symm, ?_⟩
  intro p q hpt hq
  have hq' := asFace_point hq
  let P : PCFace ι := ⟨p,hpt.tiny⟩
  let x : X := ⟨P,U⟩
  let spot := (R.spot hd hq' W).app x
  let ev := (d).seval P bot_le U ⊗ₕ (Y.cell e.layer ⊥ V).id
  let evT := (target D e V).seval P bot_le U
  let evR := (R.row W).seval P bot_le U
  let ev' := (d').seval ⟨_,(S).joinFace_tiny hpt.tiny hq'⟩ bot_le ((S).joinWidth U W)
  have a : Sq ev evT t.hom ((target D e V).obj x).id :=
    ⟨(d).eval_postSect F ht ⊥ U P bot_le⟩
  have b' : Sq evT evR j.hom (i.hom.app x) :=
    ⟨(J W).eval_map i.hom ⊥ U P bot_le⟩
  have c : Sq evR ev' s.symm.hom spot := by
    have e' : spot ∘ₒ evR ∘ₒ s.hom = ev' := R.spot_split hd hq' J P U W
    rw [← e']
    constructor
    rw [Obj.Hom.assoc, Obj.Hom.assoc]
    simp
  have w : ev' ∘ₒ ((t.trans j).trans s.symm).hom =
      (spot ∘ₒ i.hom.app x) ∘ₒ ev :=
    (((a.horiz b').horiz c).w)
  let cell := D.pads.split e (vsplit e V x _ ((S).joinFace_tiny hpt.tiny hq'))
  have z : spot ∘ₒ i.hom.app x = cell.symm.hom ∘ₒ
      ((d).cell P U).id ⊗ₕ Y.res _ (bot_le (a := q)) V :=
    congrArg (fun f => Rep.Hom.app f x) (hi hq')
  rw [z, Obj.Hom.assoc] at w
  unfold ev at w
  erw [← Obj.Hom.tens_comp] at w
  apply invert
  exact ⟨w⟩

end OAI.NumberTheory.BSD.C05.Bare

module
public import OAI.NumberTheory.BSD.C05.Var.Term
public import OAI.NumberTheory.BSD.MRP.Stencil
import OAI.NumberTheory.BSD.C05.Var.Action
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Wall-face shard stencils as PP cuts

A *shard* prescribes a negative step (-wall offset), then a positive
step (restrict to a face). A *patch* has a shard per combination of
record and sector. This gives a stencil of spans.

In the term calculus, shifting by fixed offsets, the stencil formula
for grading any coefficient cut is PP, with the record layer itself
a sum of lane bundles. In particular, exactly this term evaluates
to the graded cut when we vary widths.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Initial

open ShaFiniteness Stage Obj Term MRP

variable {ι : Bool → Type} {M : MarkAlg} {C : Stage}
variable {S R : Type} {ok : R → S → Prop}

/-- Shape of one span (width-independent data). -/
structure Shard (ι : Bool → Type) where
  neg : DWallPos ι
  face : DFace ι

structure Patch (ι : Bool → Type) (ok : R → S → Prop) where
  shard (r : R) (i : {s // ok r s}) : Shard ι

/-- Data specifying one span into an ambient vertex. -/
@[ext] structure Chip (ι : Bool → Type) where
  src : Vtx ι
  tgt : Vtx ι
  neg : DWallPos ι
  pos : DWallPos ι

@[ext] structure Pattern (ι : Bool → Type) (ok : R → S → Prop) where
  root : Vtx ι
  chip (r : R) (i : {s // ok r s}) : Chip ι

section

variable [∀ b, Finite (ι b)]
variable (W : Ground M C)

/-- Spans specified by a family of chips. -/
@[implicit_reducible]
def chipSpan (root : Vtx ι) (chip : R → Chip ι) : SpanFil ((W ι).obj root) R where
  pre r := (W ι).obj (chip r).src
  layer r := (W ι).obj (chip r).tgt
  incl r := groundAct W _ _ (.ofWalls (chip r).neg)
  proj r := groundAct W _ _ (.ofWalls (chip r).pos)

/-- Stencil specified by a pattern. -/
@[implicit_reducible]
def Pattern.stencil (p : Pattern ι ok) (W : Ground M C) :
    Stencil ((W ι).obj p.root) ok where
  sector s := chipSpan W p.root (fun r => p.chip r.val ⟨s, r.property⟩)

variable (z : Shard ι) (A : DWidth ι)

@[implicit_reducible]
def Shard.chip : Chip ι where
  src := vx ⊥ (A - z.neg.weight)
  tgt := vx z.face (A - z.neg.weight)
  neg := z.neg
  pos := 0

@[implicit_reducible]
def Patch.pattern (p : Patch ι ok) (A : DWidth ι) : Pattern ι ok where
  root := vx ⊥ A
  chip r i := (p.shard r i).chip A

variable (M) in
theorem Shard.incl_edge :
    Edge (z.chip A).src (FLbl.ofWalls (M := M) (z.chip A).neg) (vx ⊥ A) :=
  ⟨le_rfl, by rw [FLbl.deg_ofWalls]; exact sub_add_cancel ..⟩

variable (M) in
theorem Shard.proj_edge :
    Edge (z.chip A).src (FLbl.ofWalls (M := M) (z.chip A).pos) (z.chip A).tgt := by
  refine ⟨show (⊥ : DFace ι) ≤ z.face from bot_le, ?_⟩
  rw [FLbl.deg_ofWalls]
  change _ + (0 : DWallPos ι).weight = _
  rw [DWallPos.weight_zero, add_zero]
  rfl

end

/-! ## Terms -/

variable {s : Scope}

@[implicit_reducible]
def groundWorld (A : DWidth (idx s)) : World :=
  ⟨.own s, vx ⊥ A⟩

theorem groundWorld_shift (f : DFace (idx s)) (A B : DWidth (idx s)) :
    Term.shift (vx f B) (groundWorld A).site (groundWorld A).v = vx f (A + B) :=
  (Site.shift_own ..).trans (FVtx.ext (Subtype.ext (DFace.bot_merge _)) rfl)

@[implicit_reducible]
def seed (s : Scope) := vx (ι := idx s) ⊥ 0

namespace Shard

variable (z : Shard (idx s))

@[implicit_reducible] def foot := vx ⊥ (-z.neg.weight)
@[implicit_reducible] def leaf := vx z.face (-z.neg.weight)

@[implicit_reducible]
def printAt (w : World) : Chip w.site.ax where
  src := Term.shift z.foot w.site w.v
  tgt := Term.shift z.leaf w.site w.v
  neg := w.site.walls z.neg
  pos := w.site.walls (s := s) 0

theorem print_ground (A) : z.printAt (groundWorld A) = z.chip A := by
  refine Chip.ext ?_ ?_ (Site.walls_own _) (Site.walls_own _)
  · exact groundWorld_shift ⊥ A _
  · exact groundWorld_shift z.face A _

end Shard

section Helper

variable [C.Tensor] {W : Ground M C} {X : Bundle W} {I : Type} [Finite I]

private theorem copair {A : I → Bundle W}
    (hx : X.Good s) {f : ∀ i, (A i).Map X} (h : ∀ i, Arrow s (f i)) :
    Arrow s (X := Bundle.pi A) (fun w => Hom.descPi fun i => f i w) := by
  let := Fintype.ofFinite I
  have ha := fun i => (h i).src
  have H := Arrow.sum (S := Finset.univ) (.pi ha) hx (fun i _ =>
    (h i).comp (Arrow.eval ha i))
  refine (congrArg (Arrow s) ?_).mp H
  funext w
  rw [Finset.sum_apply, Hom.descPi_eq]
  rfl

variable [C.Full]

private theorem iSup_pp {u : I → X.Cut} (hx : X.Good s) (h : ∀ i, PP s (u i)) :
    PP s (X := X) (fun w => ⨆ i, u i w) := by
  let := Fintype.ofFinite I
  refine (PP.finset_sup (S := Finset.univ) hx (fun i _ => h i)).congr fun w _ => ?_
  simp [Finset.sup_eq_iSup]

private theorem walls_zero (τ : Site) : τ.walls (s := s) 0 = 0 := by
  unfold Site.walls
  split
  · exact DWallPos.lift_zero _
  · rfl

omit [C.Full] in
private theorem extend_pp (W : Ground M C) (L : Lane C s) (U : L.coeff.Cut) :
    PP s (X := L.bundle W) (fun w =>
      ((W w.site.ax).obj (Term.shift L.offset w.site w.v)).tensRight.cut U) := by
  let L' : Lane C s := ⟨U.sub, L.offset⟩
  have h := Lane.arrow_map (L := L') (L' := L) W U.incl (p := 0) le_rfl
    (by rw [DWallPos.weight_zero, add_zero])
  refine h.range.congr fun w _ => ?_
  rw [Bundle.Map.range_apply, Lane.map, walls_zero, FLbl.ofWalls_zero]
  dsimp only [L']
  rw [groundAct_one]
  rfl

end Helper

namespace Patch

variable (p : Patch (idx s) ok)

@[implicit_reducible]
def printAt (w : World) : Pattern w.site.ax ok where
  root := Term.shift (seed s) w.site w.v
  chip r i := (p.shard r i).printAt w

theorem print_ground (A) : p.printAt (groundWorld A) = p.pattern A := by
  refine Pattern.ext ((groundWorld_shift ⊥ A 0).trans (by rw [add_zero]; rfl)) ?_
  funext r i
  exact (p.shard r i).print_ground A

variable (W : Ground M C)

@[implicit_reducible]
def stencil (w : World) :=
  (p.printAt w).stencil W

variable (X : S → C.Obj)

/-- Lane of the layer. -/
@[implicit_reducible]
def lane (r : R) (i : {s // ok r s}) : Lane C s :=
  ⟨X i, (p.shard r i).leaf⟩

@[implicit_reducible]
private def source (r : R) (i : {s // ok r s}) : Lane C s :=
  ⟨X i, (p.shard r i).foot⟩

variable [Finite S]

@[implicit_reducible]
private def ambient (s : Scope) (X : S → C.Obj) : Lane C s :=
  ⟨C.pi X, seed s⟩

variable [C.Tensor]

@[implicit_reducible]
def bundle (r : R) : Bundle W :=
  Bundle.pi fun i => (p.lane X r i).bundle W

theorem bundle_obj (r) (w) :
    (p.bundle W X r).obj w = C.pi ((p.stencil W w).lanes X r) := rfl

@[implicit_reducible]
private def pre (r : R) : Bundle W :=
  Bundle.pi fun i => (p.source X r i).bundle W

private def incl (r : R) : (p.pre W X r).Map ((ambient s X).bundle W) :=
  fun w => ((p.stencil W w).span X).incl r

private def proj (r : R) : (p.pre W X r).Map (p.bundle W X r) :=
  fun w => ((p.stencil W w).span X).proj r

private theorem proj_arrow (r : R) : Arrow s (p.proj W X r) :=
  Arrow.piMap fun i =>
    Lane.arrow_map (L := p.source X r i) (L' := p.lane X r i)
      W (X i).id (p := 0) (show (⊥ : DFace (idx s)) ≤ _ from bot_le)
      (by rw [DWallPos.weight_zero, add_zero]; rfl)

open Classical in
private theorem incl_arrow (r : R) : Arrow s (p.incl W X r) :=
  copair ((ambient s X).good W) fun i =>
    Lane.arrow_map (L := p.source X r i) (L' := ambient s X) W
      (single X i.val) (p := (p.shard r i).neg) le_rfl (neg_add_cancel _)

variable [C.Full] [Preorder R]

/-- The term: the stencil grading on a fixed coefficient cut. -/
def cut (r : R) (U : (C.pi X).Cut) : (p.bundle W X r).Cut :=
  fun w => (p.stencil W w).gradeCut U r

theorem cut_apply (r U w) :
    p.cut W X r U w = (p.stencil W w).gradeCut U r := rfl

variable [Finite R]

private theorem prior_pp (r : R) :
    PP s (X := (ambient s X).bundle W) (fun w =>
      ((p.stencil W w).span X).prior r) := by
  refine (iSup_pp ((ambient s X).good W)
    (fun t : {t // t < r} => (p.incl_arrow W X t.val).range)).congr fun w _ => ?_
  rw [iSup_subtype]
  rfl

theorem pp (r U) : PP s (p.cut W X r U) :=
  (((extend_pp W (ambient s X) U).sup (p.prior_pp W X r)).comap (p.incl_arrow W X r)).map
    (p.proj_arrow W X r)

end Patch
end OAI.NumberTheory.BSD.C05.Initial

import OAI.Geometry.Skein.WeightedTangle.Crossing.Model
import OAI.Geometry.Skein.WeightedTangle.PortAction.PartialOperations
import OAI.Geometry.Skein.WeightedTangle.PortAction.Wiring

/-!
Partial operations record their boundary data and induced chamber families, including reversal of
the input ports.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open PortShape OAI.CategoryTheory.DG

def EnumeratedSiteFamily.shape (x : EnumeratedSiteFamily M P) : PortShape :=
  PortShape.site x.n (fun n => if h : n < x.n then x.side ⟨n, h⟩ else false)

lemma EnumeratedSiteFamily.not_strand (x : EnumeratedSiteFamily M P) : x.shape ≠ strand :=
  site_ne_strand _ _

lemma EnumeratedSiteFamily.outgoing_eq (x : EnumeratedSiteFamily M P) (n : Fin x.n) :
    x.shape.outgoing n = x.side n :=
  dite_eq_left n.isLt

lemma EnumeratedSiteFamily.shape_pin (x : EnumeratedSiteFamily M P) (n : Fin x.n) :
    x.shape.Pin n (x.side n) :=
  ⟨x.not_strand, n.isLt, x.outgoing_eq n⟩

variable {x : ∀ i, EnumeratedSiteFamily (L i) P} {s : EnumeratedSiteFamily M P} {A : PartialOp x s}

structure PartialOp.UsedPort (A : PartialOp x s) where
  arm : A.dom
  n : Fin (x arm).n

namespace PartialOp.UsedPort

variable (a b c : A.UsedPort)

def inputPort : InputPort I := ⟨a.arm, a.n⟩

abbrev equivariantModels := (x a.arm).pin a.n

abbrev side := (x a.arm).side a.n

abbrev weight := (x a.arm).weight a.n

theorem inputPort_injective : Injective (inputPort (A := A)) := by
  rintro ⟨i, m⟩ ⟨j, n⟩ e
  obtain rfl : i = j := Subtype.ext (congrArg InputPort.slot e)
  obtain rfl : m = n := Fin.ext (congrArg InputPort.num e)
  rfl

theorem runs : IsPortSection (x a.arm).s a.equivariantModels := (x a.arm).runs a.n

theorem wt (p) : (a.equivariantModels p).weight = a.weight := (x a.arm).wt_pin _ _

theorem out (p) : (a.equivariantModels p).out = a.side := (x a.arm).out_pin _ _

theorem inputPort_pin : a.inputPort.Pin (fun i => (x i).shape) a.side := (x a.arm).shape_pin a.n

theorem equivariantModels_ext (e : ∃ h : a.arm = b.arm, h ▸ a.equivariantModels =
      b.equivariantModels) :
    a = b := by
  rcases a with ⟨i, m⟩; rcases b with ⟨j, n⟩
  dsimp only [equivariantModels] at e
  obtain ⟨rfl, e⟩ := e
  cases (x _).pin_injective e
  rfl

def ConnectsToOutput (n : Fin s.n) : Prop :=
  ∀ p, JoinsOutput (A.admissibleOp p).toColoredOp a.arm (a.equivariantModels p) (s.pin n p)

def Joins : Prop :=
  ∀ p, JoinsInputs (A.admissibleOp p).toColoredOp a.arm (a.equivariantModels p) b.arm
    (b.equivariantModels p)

variable {a b c} {n : Fin s.n}

theorem Joins.symm (h : Joins a b) : Joins b a := fun p => (h p).symm

theorem Joins.side (h : Joins a b) : a.side ≠ b.side := by
  rw [← a.out P.point, ← b.out P.point]
  exact (h P.point).1

theorem Joins.other (h : Joins a b) (k : Joins a c) : b = c :=
  equivariantModels_ext _ _ (joinsInputs_unique A.plot a.runs b.runs c.runs (h P.point) (k P.point))

theorem Joins.weight (h : Joins a b) : a.weight = b.weight := by
  obtain ⟨_, _, _, w⟩ := seam_of_joinsInputs A.plot a.runs b.runs (h P.point)
  rw [← a.wt P.point, ← b.wt P.point]
  exact w.1.symm

theorem ConnectsToOutput.source (h : ConnectsToOutput a n) (k : ConnectsToOutput b n) : a = b :=
  equivariantModels_ext _ _ (joinsOutput_input_unique (A := fun p => (A.admissibleOp p).toColoredOp)
    (i := a.arm) (j := b.arm) a.runs b.runs (h P.point) (k P.point))

theorem ConnectsToOutput.target (h : ConnectsToOutput a n) {m} (k : ConnectsToOutput a m) : n = m :=
  s.pin_injective (joinsOutput_output_unique (A := fun p => (A.admissibleOp p).toColoredOp)
    (i := a.arm) (u := a.equivariantModels) (p := P.point) (s.runs _) (s.runs _) (h P.point) (k P.point))

variable [Finite I]

theorem ConnectsToOutput.carries (h : ConnectsToOutput a n) (p) :
    carries (fun p => (A.admissibleOp p).toColoredOp) p a.arm a.equivariantModels (s.pin n) :=
  carries_of_joinsOutput A.plot (A.finiteNonzeroFibers p) a.runs (s.runs n) (h p)

theorem ConnectsToOutput.weight (h : ConnectsToOutput a n) : a.weight = s.weight n := by
  rw [← a.wt P.point, ← s.wt_pin n P.point]
  exact (h.carries P.point).1

theorem ConnectsToOutput.side (h : ConnectsToOutput a n) : a.side = s.side n := by
  rw [← a.out P.point, ← s.out_pin n P.point]
  exact (h.carries P.point).2.1

theorem ConnectsToOutput.clash (h : ConnectsToOutput a n) (k : Joins a b) : False :=
  not_lands (h.carries P.point) (k P.point).2.choose_spec.1

theorem connectsToOutput_of {p}
    (h : JoinsOutput (A.admissibleOp p).toColoredOp a.arm (a.equivariantModels p) (s.pin n p)) :
      ConnectsToOutput a n :=
  fun q => (joinsOutput_through A.plot A.finiteNonzeroFibers a.runs (s.runs n) p q).mp h

theorem joins_of {p}
    (h : JoinsInputs (A.admissibleOp p).toColoredOp a.arm (a.equivariantModels p) b.arm
        (b.equivariantModels p)) : Joins a b :=
  fun q => (joinsInputs_through A.plot A.finiteNonzeroFibers a.runs b.runs p q).mp h

theorem dichotomy (a : A.UsedPort) : (∃ n, ConnectsToOutput a n) ∨ ∃ b, Joins a b := by
  rcases either A.plot (A.finiteNonzeroFibers P.point) a.runs with ⟨v,hv,k⟩|⟨i,v,hv,k⟩
  · obtain ⟨n, rfl⟩ := s.pins hv
    exact Or.inl ⟨n, connectsToOutput_of (joinsOutput_of_carries k)⟩
  · obtain ⟨n, rfl⟩ := (x i).pins hv
    exact Or.inr ⟨⟨i, n⟩, joins_of k⟩

end PartialOp.UsedPort

variable [Finite I] (A : PartialOp x s)

theorem PartialOp.exists_usedPort (n : Fin s.n) : ∃ a : A.UsedPort, a.ConnectsToOutput n := by
  obtain ⟨i, v, hv, k⟩ :=
    carries_of_finiteNonzeroFibers A.plot (A.finiteNonzeroFibers P.point) (s.runs n)
  obtain ⟨m, rfl⟩ := (x i).pins hv
  exact ⟨⟨i, m⟩, PartialOp.UsedPort.connectsToOutput_of (joinsOutput_of_carries k)⟩

def PartialOp.source (n : Fin s.n) : A.UsedPort := (A.exists_usedPort n).choose

theorem PartialOp.source_joinsOutput (n) : (A.source n).ConnectsToOutput n :=
  (A.exists_usedPort n).choose_spec

def PartialOp.outline : Wiring I where
  used := A.dom
  root n := if h : n < s.n then [(A.source ⟨n, h⟩).inputPort] else []
  joinsInputs := {l | ∃ a b : A.UsedPort, a.Joins b ∧ a.side = true ∧ [a.inputPort,b.inputPort] = l}

theorem PartialOp.outline_root (n : Fin s.n) :
    A.outline.root n = [(A.source n).inputPort] := dite_eq_left n.isLt

variable {A} {a b : A.UsedPort}

theorem PartialOp.UsedPort.ConnectsToOutput.root {n} (k : a.ConnectsToOutput n) :
    A.outline.root n.val = [a.inputPort] := by
  rw [k.source (A.source_joinsOutput n), A.outline_root]

theorem PartialOp.UsedPort.ConnectsToOutput.line {n} (k : a.ConnectsToOutput n) :
    A.outline.Line (some n.val) [a.inputPort] :=
  k.root.symm

theorem PartialOp.UsedPort.Joins.joinsInputs (k : a.Joins b) (h : a.side = true) :
    [a.inputPort, b.inputPort] ∈ A.outline.joinsInputs := ⟨a, b, k, h, rfl⟩

@[elab_as_elim] theorem PartialOp.lines {r : ∀ t l, A.outline.Line t l → Prop}
    {t l} (w : A.outline.Line t l)
    (loose : ∀ a : A.UsedPort, ∀ n (k : a.ConnectsToOutput n), r (some n.val) [a.inputPort] k.line)
    (past : ∀ n (h : ¬n < s.n), r (some n) [] (Eq.symm (dite_eq_right h)))
    (knot : ∀ (a b : A.UsedPort) (k : a.Joins b) (h : a.side = true), b.side = false →
      r none [a.inputPort, b.inputPort] (k.joinsInputs h)) :
    r t l w := by
  cases t with
  | none =>
    obtain ⟨a, b, k, h, rfl⟩ := w
    exact knot a b k h (Bool.eq_false_iff.mpr (fun p => k.side (h.trans p.symm)))
  | some n =>
    by_cases h : n < s.n
    · obtain rfl := Eq.trans w (A.outline_root ⟨n, h⟩)
      exact loose _ ⟨n, h⟩ (A.source_joinsOutput _)
    · obtain rfl : l = [] := Eq.trans w (dite_eq_right h)
      exact past n h

theorem PartialOp.UsedPort.ConnectsToOutput.only {n} (k : a.ConnectsToOutput n) {t l}
    (w : A.outline.Line t l) (p : a.inputPort ∈ l) : t = some n.val ∧ l = [a.inputPort] := by
  induction w using lines with
  | loose b m j =>
    obtain rfl := PartialOp.UsedPort.inputPort_injective (List.mem_singleton.mp p)
    cases k.target j
    exact ⟨rfl, rfl⟩
  | past => cases p
  | knot _ _ j =>
    simp [PartialOp.UsedPort.inputPort_injective.eq_iff] at p
    rcases p with rfl|rfl
    · exact (k.clash j).elim
    · exact (k.clash j.symm).elim

theorem PartialOp.UsedPort.Joins.only (k : a.Joins b) {t l}
    (w : A.outline.Line t l) (p : a.inputPort ∈ l) :
    t = none ∧ l = if a.side then [a.inputPort, b.inputPort] else [b.inputPort, a.inputPort] := by
  induction w using lines with
  | loose c n j =>
    obtain rfl := PartialOp.UsedPort.inputPort_injective (List.mem_singleton.mp p)
    exact (j.clash k).elim
  | past => cases p
  | knot c d j hc hd =>
    simp [PartialOp.UsedPort.inputPort_injective.eq_iff] at p
    rcases p with rfl|rfl
    · rw [k.other j, hc];simp
    · rw [k.other j.symm, hd];simp

theorem PartialOp.UsedPort.validPort (a : A.UsedPort) :
    A.outline.ValidPort (fun i => (x i).shape) a.inputPort :=
  ⟨a.arm.prop, a.n.isLt⟩

theorem PartialOp.valid_outline (A : PartialOp x s) :
    Wiring.Valid (fun i => (x i).shape) s.shape A.outline where
  pure h := (s.not_strand h).elim
  past h := dite_eq_right h
  validPort w := by induction w using lines <;> simp [PartialOp.UsedPort.validPort]
  locate := by
    rintro ⟨i, m⟩ ⟨u, c⟩
    let a : A.UsedPort := ⟨⟨i, u⟩, ⟨m, c⟩⟩
    change ∃ t l, A.outline.Line t l ∧ a.inputPort ∈ l
    rcases a.dichotomy with ⟨n,k⟩|⟨b,k⟩
    · exact ⟨_, _, k.line, List.mem_cons_self⟩
    by_cases h : a.side = true
    · exact ⟨_, _, Wiring.joinsInputs_line (k.joinsInputs h), List.mem_cons_self⟩
    have hb : b.side = true := by
      by_contra h'
      exact k.side ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr h').symm)
    exact ⟨_, _, Wiring.joinsInputs_line (k.symm.joinsInputs hb), by simp⟩
  nodup w := by
    induction w using lines with
    | knot a b k =>
      simp [PartialOp.UsedPort.inputPort_injective.eq_iff]
      exact fun e => k.side (congrArg _ e)
    | _ => simp
  «only» w := by
    intro t' l' w' α p q
    induction w' using lines with
    | loose a n k =>
      obtain rfl := List.mem_singleton.mp q
      exact k.only w p
    | past => cases q
    | knot a b k ha hb =>
      simp at q
      rcases q with rfl|rfl
      · simpa [ha] using k.only w p
      · simpa [hb] using k.symm.only w p
  order w := by
    induction w using lines with
    | knot a b k ha hb =>
      simp
      exact ⟨fun p => Bool.noConfusion ((p.unique a.inputPort_pin).trans ha),
        fun p => Bool.noConfusion ((p.unique b.inputPort_pin).trans hb)⟩
    | _ => simp
  bit w := by
    intro d
    induction w using lines with
    | past n h => exact iff_of_false (fun p => h p.2.1) (by simp)
    | loose a n k =>
      simp
      exact ⟨fun p => (k.side.trans ((s.shape_pin n).unique p)) ▸ a.inputPort_pin,
        fun p => (k.side.symm.trans (a.inputPort_pin.unique p)) ▸ s.shape_pin n⟩
    | knot a b k ha hb =>
      constructor
      · intro _
        cases d
        · exact ⟨_, by simp, hb ▸ b.inputPort_pin⟩
        · exact ⟨_, by simp, ha ▸ a.inputPort_pin⟩
      · exact fun _ => trivial

omit [Finite I] in
theorem Wiring.Valid.ext_lines
    {F G : Wiring I} {y : I → PortShape} {s}
    (v : F.Valid y s) (w : G.Valid y s) (u : F.used = G.used)
    (h : ∀ {t l}, F.Line t l → G.Line t l) : F = G := by
  refine Wiring.ext u (funext fun n => h (F.root_line n))
    (Set.ext fun l => ⟨fun k => h (Wiring.joinsInputs_line k), fun k => ?_⟩)
  obtain ⟨a, p⟩ := w.joinsInputs_mem k
  have z := w.validPort (Wiring.joinsInputs_line k) p
  obtain ⟨_, _, e, p'⟩ := v.locate (a := a) ⟨u.symm ▸ z.1, z.2⟩
  obtain ⟨rfl, rfl⟩ := w.only (h e) (Wiring.joinsInputs_line k) p' p
  exact e

theorem PartialOp.outline_var (i : I) :
    (var x i).outline = Wiring.var (fun j => (x j).shape) i := by
  refine Eq.symm (Wiring.Valid.ext_lines (Wiring.valid_var _ _) (valid_outline _) rfl ?_)
  rintro (_|n) l e
  · cases e
  cases e
  by_cases h : n < (x i).n
  · change (var x i).outline.Line _ (if n < (x i).n then _ else _)
    rw [ite_eq_left h]
    let m : Fin (x i).n := ⟨n, h⟩
    let a : (var x i).UsedPort := ⟨⟨i, rfl⟩, m⟩
    exact (show a.ConnectsToOutput m from fun _ => .of_forall fun _ => rfl).line
  · exact (ite_eq_right h).trans ((valid_outline _).past h).symm

omit [Finite I] in
def PartialOp.UsedPort.pull (a : A.UsedPort) (f : Q ⟶ P) : (A.pull f).UsedPort := ⟨a.arm, a.n⟩

theorem PartialOp.outline_pull (A : PartialOp x s) (f : Q ⟶ P) :
    (A.pull f).outline = A.outline := by
  refine Eq.symm (Wiring.Valid.ext_lines (valid_outline A) (valid_outline (A.pull f)) rfl ?_)
  intro t l e
  induction e using lines with
  | loose a n k =>
    exact (show (a.pull f).ConnectsToOutput n from fun q => k (f q)).line
  | past n h => exact ((valid_outline (A.pull f)).past h).symm
  | knot a b k ha =>
    exact (show (a.pull f).Joins (b.pull f) from fun q => k (f q)).joinsInputs ha

variable {J : Type} [Finite J] {R : J → Manifold.Collars.CollaredPiece 2}
  {y : ∀ j, EnumeratedSiteFamily (R j) P}
  (A : PartialOp x s) (B : ∀ i, PartialOp y (x i)) (h : DisjointSupports fun i => (B i).dom)

def PartialOp.keep (i : A.dom) (c : (B i).UsedPort) : (A.sub B h).UsedPort :=
  ⟨⟨_, A.in_sub B h i.prop c.arm.prop⟩, c.n⟩

def PartialOp.route (a : A.UsedPort) : (A.sub B h).UsedPort :=
  A.keep B h a.arm ((B a.arm).source a.n)

theorem PartialOp.substitutedPort_route (a : A.UsedPort) :
    Wiring.substitutedPort (fun i => (B i).outline) a.inputPort = [(A.route B h a).inputPort] :=
  (B a.arm).outline_root a.n

omit [Finite I] in
abbrev PartialOp.UsedPort.reflectionPlacement {A : PartialOp x s} (a : A.UsedPort) (p : P)
    (d : OpenUnit) :=
  A.leg p a.arm.prop ((a.equivariantModels p).half (0, d))

theorem PartialOp.reflectionPlacement_keep (i : A.dom) (c : (B i).UsedPort) (p d) :
    (A.keep B h i c).reflectionPlacement p d = A.leg p i.prop (c.reflectionPlacement p d) :=
  congrFun (A.leg_sub B h p i.prop c.arm.prop) _

theorem PartialOp.keep_joins (i : A.dom) {c c' : (B i).UsedPort} (k : c.Joins c') :
    (A.keep B h i c).Joins (A.keep B h i c') := by
  intro p
  obtain ⟨s, z, t, t'⟩ := k p
  have r :=
    (LocalDiffeoAt.smoothAt ((((A.admissibleOp p).placements i).preservesOrientation.pointwise
            z).regular)).continuous.tendsto
  exact ⟨s, _, (r.comp t).congr fun d => (A.reflectionPlacement_keep B h i c p d).symm,
    (r.comp t').congr fun d => (A.reflectionPlacement_keep B h i c' p d).symm⟩

theorem PartialOp.reflectionPlacement_route (a : A.UsedPort) (p) :
    (A.route B h a).reflectionPlacement p =ᶠ[smallDepth] a.reflectionPlacement p :=
  ((B a.arm).source_joinsOutput a.n p).mono fun d e =>
    (A.reflectionPlacement_keep B h a.arm _ p d).trans (congrArg _ e)

theorem PartialOp.route_side (a : A.UsedPort) :
    (A.route B h a).side = a.side := ((B a.arm).source_joinsOutput a.n).side

theorem PartialOp.route_joinsOutput {a : A.UsedPort} {n} (k : a.ConnectsToOutput n) :
    (A.route B h a).ConnectsToOutput n :=
  fun p => (A.reflectionPlacement_route B h a p).trans (k p)

theorem PartialOp.route_joins {a b : A.UsedPort} (k : a.Joins b) :
    (A.route B h a).Joins (A.route B h b) := by
  intro p
  obtain ⟨_, z, t, t'⟩ := k p
  refine ⟨?_, z, Tendsto.congr' (A.reflectionPlacement_route B h a p).symm t,
    Tendsto.congr' (A.reflectionPlacement_route B h b p).symm t'⟩
  rw [PartialOp.UsedPort.out, PartialOp.UsedPort.out, route_side, route_side]
  exact k.side

theorem PartialOp.outline_sub :
    (A.sub B h).outline = A.outline.sub fun i => (B i).outline := by
  refine Eq.symm (Wiring.Valid.ext_lines
    (A.valid_outline.sub (fun i => (B i).valid_outline) h) ((A.sub B h).valid_outline)
      (Set.ext fun _ => (A.mem_sub B h).symm) ?_)
  intro t l e
  rcases Wiring.sub_line.mp e with ⟨_,k,rfl⟩|⟨rfl,i,u,a,b,k,ha,rfl⟩
  · clear e
    induction k using lines with
    | loose a n k =>
      simp only [Wiring.expand, List.flatMap_cons, List.flatMap_nil, A.substitutedPort_route B h,
          List.append_nil]
      exact (A.route_joinsOutput B h k).line
    | past n r =>
      exact ((valid_outline (A.sub B h)).past r).symm
    | knot a b k ha =>
      simp only [Wiring.expand, List.flatMap_cons, List.flatMap_nil, A.substitutedPort_route B h,
          List.append_nil]
      exact Wiring.joinsInputs_line
        ((A.route_joins B h k).joinsInputs ((A.route_side B h a).trans ha))
  · exact (A.keep_joins B h ⟨i, u⟩ k).joinsInputs ha

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open PortShape OAI.CategoryTheory.DG

namespace ThroughStrand

def centralFrame : Crossing.FramedPoint where
  y := 0
  inPlate := Metric.mem_ball_self (show (0 : ℝ) < 1 from zero_lt_one)
  frame := Crossing.standardFrame
  pos := by rw [Crossing.standardFrame_det]; exact zero_lt_one

def spots : TangleCategory.FramedPoints Manifold.Collars.planeDisk.toOpenManifold :=
  ⟨{centralFrame.pt}, fun _ _ => centralFrame.iso⟩

def unitBoundary : Cylinder.Boundary .bare Manifold.Collars.planeDisk := .unit (unphasedBoundary spots)

def verticalArc : DecoratedTangle unitBoundary.signature :=
  (Cylinder.ExtendedDecoration.through (unphasedBoundary spots)).act

def site : WeightedTangle.Site Manifold.Collars.planeCylinder := .weightZero unitBoundary.signature ⟨verticalArc⟩

def sample : RegularTangle site := .weightZero verticalArc

lemma all_sample : sample.all = verticalArc := RegularTangle.all_weightZero _

abbrev enumeratedSiteFamily : EnumeratedSiteFamily Manifold.Collars.planeCylinder P :=
  .const ThroughStrand.site

def unit (x : ∀ i, EnumeratedSiteFamily (L i) P) : PartialOp x enumeratedSiteFamily where
  dom := ∅
  admissibleOp _ := .null _ sample
  plot := RegularOpPlot.null _ enumeratedSiteFamily.plot (RegularTanglePlot.const sample)
  finiteNonzeroFibers _ c n := by
    change (_root_.Function.support ((RegularTangle.weightZero verticalArc).profile c)).Finite
    rw [RegularTangle.weightZero_weightZero verticalArc c n, support_zero]
    exact finite_empty

lemma sub_unit [Finite I] {J : Type} [Finite J] {R : J → Manifold.Collars.CollaredPiece 2}
    {y : ∀ j, EnumeratedSiteFamily (R j) P} {x : ∀ i, EnumeratedSiteFamily (L i) P}
    (B : ∀ i, PartialOp y (x i)) (h) :
    (unit x).sub B h = unit y :=
  PartialOp.test _ _ (Set.ext fun j => by simp [PartialOp.mem_sub, unit])
    (fun _ _ _ n => n.elim)
    (fun _ _ => rfl)

end ThroughStrand

universe u

structure ChamberFamily where
  Index : Type u
  chamber : Index → Manifold.Collars.CollaredPiece 2

def ChamberFamily.cell (K : ChamberFamily) : Option K.Index → Manifold.Collars.CollaredPiece 2
  | none => Manifold.Collars.planeCylinder
  | some i => K.chamber i

structure ExtendedSite (K : ChamberFamily) (P : Topology.Prism) where
  key : Option K.Index
  interior : EnumeratedSiteFamily (K.cell key) P
  special : ∀ h : key = none, interior = h.symm ▸ (ThroughStrand.enumeratedSiteFamily : EnumeratedSiteFamily (K.cell none) P)

namespace ExtendedSite
variable {K : ChamberFamily}

abbrev chamber (c : ExtendedSite K P) := K.cell c.key

def strand : ExtendedSite K P := ⟨none, ThroughStrand.enumeratedSiteFamily, fun _ => rfl⟩

def site (i : K.Index) (x : EnumeratedSiteFamily (K.chamber i) P) : ExtendedSite K P :=
  ⟨some i, x, fun h => by cases h⟩

def shape (c : ExtendedSite K P) : PortShape :=
  if c.key.isSome then c.interior.shape else PortShape.strand

@[elab_as_elim] def cases {r : ExtendedSite K P → Sort*} (c : ExtendedSite K P)
    (actor : r ExtendedSite.strand)
    (site : ∀ i x, r (ExtendedSite.site i x)) : r c := by
  rcases c with ⟨(_|i),x,h⟩
  · obtain rfl : x = ThroughStrand.enumeratedSiteFamily := h rfl
    exact actor
  · exact site i x

lemma site_ne (i : K.Index) (x : EnumeratedSiteFamily (K.chamber i) P) :
    (ExtendedSite.site i x).shape ≠ PortShape.strand := x.not_strand

variable {c : ExtendedSite K P}

lemma strand_iff : c.shape = PortShape.strand ↔ c = strand := by
  induction c using ExtendedSite.cases with
  | actor => exact iff_of_true rfl rfl
  | site i x =>
    exact iff_of_false (site_ne _ _) (fun e => by cases (congrArg key e))

lemma on_site (h : c.shape ≠ PortShape.strand) : c.shape = c.interior.shape := by
  induction c using ExtendedSite.cases with
  | actor => exact (h rfl).elim
  | site => rfl

lemma interior_pin (c : ExtendedSite K P) (n : Fin c.interior.n) :
    c.shape.Pin n (c.interior.side n) := by
  induction c using ExtendedSite.cases with
  | actor => exact Fin.elim0 n
  | site i x => exact x.shape_pin n

def pull (c : ExtendedSite K P) (f : Q ⟶ P) : ExtendedSite K Q where
  key := c.key
  interior := c.interior.pull f
  special := by
    induction c using ExtendedSite.cases with
    | actor => exact fun _ => rfl
    | site => intro h; cases h

end ExtendedSite

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace PortAction
open Manifold.Cutting

/-- Include all orientations. -/
def ChamberFamily.inputPoints (K : ChamberFamily) : ChamberFamily where
  Index := Σ i : K.Index, Orientation.Field (K.chamber i).body.inner.domain
  chamber x := { K.chamber x.1 with cell := { (K.chamber x.1).cell with orientation := x.2 } }

def ChamberFamily.neg (K : ChamberFamily) (x : K.inputPoints.Index) : K.inputPoints.Index :=
  ⟨x.1, x.2.neg⟩

def ChamberFamily.turn (K : ChamberFamily)
    (w : ∀ M : Manifold.Collars.CollaredPiece 2, Orientation.Field M.body.inner.domain)
    (x : K.inputPoints.Index) : K.inputPoints.Index :=
  ⟨x.1, w (K.inputPoints.chamber x)⟩

def ChamberFamily.first (K : ChamberFamily) (x : K.Index) : K.inputPoints.Index :=
  ⟨x, (K.chamber x).cell.orientation⟩

end PortAction

end

end OAI.Geometry.Skein.WeightedTangle

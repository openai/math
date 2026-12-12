import OAI.Geometry.Skein.Cylinder.OrderedInputs
import OAI.Geometry.Skein.OrderedCylinders

/-!
Multiplying by a circle-valued phase changes a cylinder decoration without changing its underlying
field. The adjustment gives pointwise realizations of composable families.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

def LogField.u (K : LogField Y) (x : (infiniteCylinder Y).X) :=
  Circle.exp (K x.1 x.2)

def phaseMark : LogField Y →+ Field (infiniteCylinder Y) where
  toFun K := makeField 0 K.u
  map_zero' := Field.ext rfl (funext fun _ => Circle.exp_zero)
  map_add' _ _ := Field.ext (zero_add _).symm (funext fun _ => Circle.exp_add ..)

lemma phaseMark_forgetPhase (K : LogField Y) : forgetPhase (phaseMark K) = 0 := rfl

structure PhaseShift (a b : Cylinder.Boundary h Y) (K : LogField Y) : Prop where
  good : GoodPhaseLog h .spaced K
  s : a.s = b.s
  t : a.t = b.t
  phase : b.phase = a.phase * K.endPhase

namespace PhaseShift

/-- Gauge on full spine. -/
abbrev phaseAction (a b : Cylinder.Boundary h Y) (K : LogField Y) (x : (infiniteCylinder Y).X) :=
  K.u x * (b.src.phase x.1 / a.src.phase x.1)

abbrev phaseFactor (a b : Cylinder.Boundary h Y) (K : LogField Y) :=
  phaseAction a b K ∘ bandIncl

section

variable {a b : Cylinder.Boundary h Y} {K : LogField Y}

lemma forget (w : PhaseShift a b K) : PhaseShift a.forget b.forget 0 where
  good := .zero
  s := w.s
  t := w.t
  phase := by rw [LogField.endPhase_zero,mul_one,Boundary.bare_phase,Boundary.bare_phase]

lemma phaseAction_forget : phaseAction a.forget b.forget 0 = 1 := by
  funext x
  change Circle.exp 0 * (1 / 1) = 1
  rw [Circle.exp_zero, div_one, one_mul]

lemma formula (w : PhaseShift a b K) (u : Unit → Field (infiniteCylinder Y)) :
    glueMarks (fun _ : Unit => a) b (fun _ => .refl _) (phaseMark K) u =
      multiplyPhase (phaseAction a b K) (u ()) := by
  rw [glueMarks, finsum_eq_sum_of_fintype, Fintype.sum_unique, Rect.push_refl]
  apply Field.ext
  · have hr : a.sourceMark.frame = b.sourceMark.frame :=
      congrArg (fun p : Configuration Y => pullFrame (infiniteCylinder Y) (B := Y.toOpenManifold) Prod.fst p.w) w.s
    rw [Field.frame_add, Field.frame_add, Field.frame_sub, show (phaseMark K).frame = 0 from rfl,
      hr, zero_add, add_sub_cancel]
  · rw [Field.phase_add, Field.phase_add, Field.phase_sub]
    change b.sourceMark.phase * (K.u * ((u ()).phase / a.sourceMark.phase)) =
      K.u * (b.sourceMark.phase / a.sourceMark.phase) * (u ()).phase
    simp only [div_eq_mul_inv]
    ac_rfl

private lemma multiplyPhase_end {p q : Endpoint h Y} (e : p.points = q.points)
    {u : Field (infiniteCylinder Y)}
    (g : (infiniteCylinder Y).X → Circle) (z)
    (hu : u z = gaugePull (infiniteCylinder Y) Prod.fst 1 p.field z)
    (hg : g z = q.phase z.1 / p.phase z.1) :
    multiplyPhase g u z = gaugePull (infiniteCylinder Y) Prod.fst 1 q.field z := by
  rw [gaugePull_one] at hu ⊢
  apply Fiber.ext
  · exact (without_expected_type congrArg Fiber.frame hu).trans
      (congrArg (fun p : Configuration Y => pullFrame (infiniteCylinder Y) (B := Y.toOpenManifold) Prod.fst p.w z) e)
  · change g z * (u z).phase = q.phase z.1
    rw [hu, hg]
    exact div_mul_cancel ..

lemma constantEnds (w : PhaseShift a b K) {d : ℝ} {u : Field (infiniteCylinder Y)}
    (hu : ConstantEnds a u d)
    (hc : ∀ y t, (t ≤ -d → K y t = K y (-1)) ∧ (d ≤ t → K y t = K y 1)) :
    ConstantEnds b (multiplyPhase (phaseAction a b K) u) d where
  west z hz := by
    apply multiplyPhase_end w.s _ _ (hu.west z hz)
    rw [phaseAction, LogField.u, (hc _ _).1 hz, w.good.spaced rfl (0 : ℝ) rfl, Circle.exp_zero,
        one_mul]
  east z hz := by
    apply multiplyPhase_end w.t _ _ (hu.east z hz)
    rw [phaseAction, LogField.u, (hc _ _).2 hz]
    change K.endPhase z.1 * _ = _
    have H : b.tgt.phase z.1 / b.src.phase z.1 =
        a.tgt.phase z.1 / a.src.phase z.1 * K.endPhase z.1 := congrFun w.phase _
    rw [div_eq_iff_eq_mul.mp H]
    symm
    apply div_eq_iff_eq_mul.mpr
    simp only [div_eq_mul_inv]
    ac_rfl

lemma read_multiplyPhase (a b : Cylinder.Boundary h Y) (K : LogField Y)
    (u : Field (infiniteCylinder Y)) :
    gaugePull (cylinder Y) id (phaseFactor a b K) (restrictBand
        (multiplyPhase (phaseAction a b K) u)) = restrictBand u :=
  Field.ext (pullFrame_id _) (show (phaseFactor a b K * (restrictBand u).phase) / phaseFactor a b
      K = u.phase ∘ bandIncl by
    rw [mul_div_cancel_left]; rfl)

end

section

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}
variable {a b : P.X → Cylinder.Boundary h Y} {K : P.X → LogField Y}

lemma phaseCompat (w : ∀ p, PhaseShift (a p) (b p) (K p))
    (ha : Cylinder.BoundaryFamily P s a) (hb : Cylinder.BoundaryFamily P s b)
      (hk : PhaseLogFamily h .spaced P s K) :
    GaugeOn h (fun z : P.X × (infiniteCylinder Y).X => (a z.1).src.phases z.2.1)
      (fun z => (b z.1).src.phases z.2.1)
      (fun z => phaseAction (a z.1) (b z.1) (K z.1) z.2) (Prod.fst ⁻¹' s) := by
  apply ((markedPoint_phaseCompat_family ha.src hb.src (fun p => (w p).s)).comp
    (f := fun z : P.X × (infiniteCylinder Y).X => (z.1, z.2.1)) (by fun_prop)
    (fun _ => id)).trans (g' := fun z => (K z.1).u z.2)
  exact phaseCompatible_cont (Circle.exp.continuous.comp_continuousOn hk.ct)
    (fun e z hz => (congrArg Circle.exp (hk.bare e z.1 hz z.2.1 z.2.2)).trans Circle.exp_zero)

lemma phaseFactor_phaseCompatible (w : ∀ p, PhaseShift (a p) (b p) (K p))
    (ha : Cylinder.BoundaryFamily P s a) (hb : Cylinder.BoundaryFamily P s b)
      (hk : PhaseLogFamily h .spaced P s K) :
    GaugeOn h (fun z : P.X × (cylinder Y).X => (a z.1).signature.phases z.2)
      (fun z => (b z.1).signature.phases z.2)
      (fun z => phaseFactor (a z.1) (b z.1) (K z.1) z.2) (Prod.fst ⁻¹' s) :=
  (phaseCompat w ha hb hk).comp
    (f := fun z : P.X × (cylinder Y).X => (z.1, bandIncl z.2))
    (by unfold bandIncl; fun_prop) (fun _ => id)

lemma admissibleMarks (w : ∀ p, PhaseShift (a p) (b p) (K p))
    (ha : Cylinder.BoundaryFamily P s a) (hb : Cylinder.BoundaryFamily P s b)
      (hk : PhaseLogFamily h .spaced P s K)
    {x : ∀ p : P.X, ExtendedDecoration (a p)} (hx : ExtendedDecorationFamily P s x) :
    AdmissibleMarks P s b (fun p => multiplyPhase (phaseAction (a p) (b p) (K p)) (x p).field) where
  phaseCondition := phaseFamily_multiplyPhase hx.phaseCondition (phaseCompat w ha hb hk)
  small := by
    filter_upwards [hx.small, ha.src.trivialAtInfinity, hb.src.trivialAtInfinity, hk.small]
      with y hx ha hb hk p hp t
    have he : (b p).src.phase y = (a p).src.phase y :=
      congrArg Fiber.phase ((hb p hp).2.trans (ha p hp).2.symm)
    apply multiplyPhase_zero _ (hx p hp t)
    change Circle.exp (K p y t) * _ = _
    rw [hk p hp t, Circle.exp_zero, div_eq_one.mpr he, one_mul]
  constantEnds := by
    obtain ⟨d, d₀, d₁, H⟩ := hx.constantEnds
    obtain ⟨ε, hε, G⟩ := hk.collar
    obtain ⟨d', g, k⟩ := exists_between (show max d (1-ε) < 1 from
      max_lt d₁ (by linarith))
    obtain ⟨a, b⟩ := max_lt_iff.mp g
    exact ⟨d', d₀.trans a, k, fun p hp => (w p).constantEnds ((H p hp).mono a.le)
      (fun y t => ⟨fun h => (G p hp y t).1 (by linarith),
        fun h => (G p hp y t).2 (b.trans_le h)⟩)⟩

lemma respectsSupports (w : ∀ p, PhaseShift (a p) (b p) (K p))
    (ha : Cylinder.BoundaryFamily P s a) (hb : Cylinder.BoundaryFamily P s b)
      (hk : PhaseLogFamily h .spaced P s K) :
    RespectsSupports P s (fun p (_ : Unit) => a p) b (fun _ _ => .refl _) (phaseMark ∘ K) := by
  intro l Q _ t f hf _ x hx
  simp only [Function.comp_apply, fun p => (w p).formula]
  exact admissibleMarks (fun _ => w _) (ha.reparam hf) (hb.reparam hf) (hk.reparam hf) (hx ())

end

section
variable {a b : Cylinder.Boundary h Y} {K : LogField Y}

lemma gluingData (w : PhaseShift a b K) :
    GluingData (fun _ : Unit => a) b (fun _ => .refl _) (phaseMark K)
      (fun _ => phaseFactor a b K) where
  disjointImages := fun _ _ h => (h rfl).elim
  phaseCompat _ := by
    rw [Rect.placement_refl]
    exact (phaseFactor_phaseCompatible (fun _ => w) ⟨.const _, .const _⟩ ⟨.const _,
          .const _⟩ w.good).comp
      (f := fun y => ((0 : ℝ), y)) (by fun_prop) (fun _ _ => rfl)
  fixedEnds hu := by
    rw [w.formula]
    have e : ConstantOutside K := w.good.ends (show (0 : ℝ) ∈ ({0} : Set ℝ) from rfl)
    exact w.constantEnds (hu ()) (fun y _ => ⟨fun h => e.west h y, fun h => e.east h y⟩)
  read _ _ := by rw [w.formula, Rect.placement_refl]; exact read_multiplyPhase ..
  realize x := by
    rw [w.formula]
    exact (admissibleMarks (fun _ => w) ⟨.const _, .const _⟩ ⟨.const _, .const _⟩ w.good
      (.const (x ()))).realize (p := (0 : ℝ)) rfl

lemma forgetPhase (w : PhaseShift a b K) :
    GluingData (fun _ : Unit => a.forget) b.forget (fun _ => .refl _) 0 1 := by
  have h := w.forget.gluingData
  simp only [map_zero, phaseFactor, phaseAction_forget] at h
  exact h

def op (w : PhaseShift a b K) : Insertion (fun _ : Unit => a.signature) b.signature :=
  w.gluingData.op w.forgetPhase (phaseMark_forgetPhase _)

lemma realizes (w : PhaseShift a b K) : Realizes (fun _ => .refl _) (phaseMark K) w.op :=
  w.gluingData.op_realizes w.forgetPhase (phaseMark_forgetPhase _)

end

lemma op_family {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {a b : P.X → Cylinder.Boundary h Y} {K : P.X → LogField Y}
    (w : ∀ p, PhaseShift (a p) (b p) (K p)) (ha : Cylinder.BoundaryFamily P s a)
      (hb : Cylinder.BoundaryFamily P s b)
    (hk : PhaseLogFamily h .spaced P s K) : InsertionFamilyOn P s (fun p => (w p).op) := by
  refine Realizes.family (fun p => (w p).realizes) (fun _ => ha) hb
    (fun _ => ⟨.const _, .const _⟩) ?_ (respectsSupports w ha hb hk) ?_
  · intro i
    simp only [Rect.placement_refl]
    exact phaseFactor_phaseCompatible w ha hb hk
  · rw [← show phaseMark ∘ (fun _ : P.X => (0 : LogField Y)) = 0 from funext fun _ => map_zero _]
    exact respectsSupports (fun p => (w p).forget) ha.forget hb.forget .zero

lemma op_piecewiseSmooth {P : Topology.Prism} {a b : P → Cylinder.Boundary h Y} {K : P → LogField Y}
    (w : ∀ p, PhaseShift (a p) (b p) (K p)) (ha : BoundaryPiecewiseSmooth a)
      (hb : BoundaryPiecewiseSmooth b)
    (hk : PhaseLogPiecewiseSmooth h .spaced P K) :
    InsertionPlot (fun p => (w p).op) := by
  rw [op_plotFilter]
  filter_upwards [boundary_plotFilter.mp ha, boundary_plotFilter.mp hb, hk] with p ha hb hk
  exact op_family (fun _ => w _) ha hb hk

lemma anchor (a : Cylinder.Boundary h Y) (p : Endpoint h Y) (he : a.s = p.points) :
    PhaseShift a (a.anchor p he) 0 :=
  ⟨.zero, he, rfl, by rw [Boundary.phase_anchor, LogField.endPhase_zero, mul_one]⟩

end PhaseShift

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open CylinderReparam

variable {P : Topology.Prism} {h : PhaseMode}
variable {ι κ : Type} {U V Y : Manifold.Collars.OrientedManifold 2}
  {X : ι → Manifold.Collars.OrientedManifold 2} {Z : κ → Manifold.Collars.OrientedManifold 2}

abbrev BoundaryPrism.signature (a : BoundaryPrism h Y P) (p : P) := (a.get p).signature

abbrev PointwiseOperation (a : ∀ i, BoundaryPrism h (X i) P) (b : BoundaryPrism h Y P) :=
  ∀ p, Insertion (fun i => (a i).signature p) (b.signature p)

/-- Rectangle at a point. -/
abbrev RectPrism.rect (r : RectPrism P U Y) (p : P) : Rect U Y :=
  ⟨r.placementPrism.atPt p, r.height.get p⟩

lemma phaseMark_pushTime (r : Rect U Y) (K : LogField U) :
    phaseMark (pushTime r.map r.interval 0 K) = r.push (phaseMark K) := by
  refine r.post.eq_send ?_ ?_
  · apply Field.ext
    · exact pullFrame_zero ..
    · funext z
      change Circle.exp (pushTime r.map r.interval 0 K (r.map.f z.1) (r.interval.f z.2)) = _
      rw [pushTime_on, inverseTime, LittleDisks.Homothety.inv_cancel]
      rfl
  · intro y hy
    apply Fiber.ext
    · rfl
    · change Circle.exp (pushTime r.map r.interval 0 K y.1 y.2) = 1
      rw [pushTime_off (mt (r.post_range y).mpr hy), Circle.exp_zero]

lemma phaseMark_pushLog (s : RectPrism P U Y) (K : P → LogField U) (p : P) :
    phaseMark (pushLog s K p) = (s.rect p).push (phaseMark (K p)) :=
  phaseMark_pushTime (s.rect p) (K p)

variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}
  {d : ∀ j, BoundaryPrism h (Z j) P}
variable {r : ∀ i, RectPrism P (X i) Y} {K : P → LogField Y}

lemma phaseMark_finsum [Finite ι] (L : P → LogField Y) (s : ∀ i, RectPrism P (X i) Y)
    (M : ∀ i, P → LogField (X i)) (p : P) :
    phaseMark ((L + ∑ᶠ i, pushLog (s i) (M i)) p) =
      phaseMark (L p) + ∑ᶠ i, ((s i).rect p).push (phaseMark (M i p)) := by
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, Pi.add_apply, map_add, Finset.sum_apply, map_sum,
      phaseMark_pushLog]

def Realizable (a : ∀ i, BoundaryPrism h (X i) P) (b : BoundaryPrism h Y P)
    (r : ∀ i, RectPrism P (X i) Y) (K : P → LogField Y) : Prop :=
  ∃ F : PointwiseOperation a b, InsertionPlot F ∧ ∀ p : P,
    Realizes (fun i => (r i).rect p) (phaseMark (K p)) (F p)

def Realizable.op (h : Realizable a b r K) : PointwiseOperation a b := h.choose

lemma Realizable.piecewiseSmooth (h : Realizable a b r K) : InsertionPlot h.op := h.choose_spec.1

lemma Realizable.realizes (h : Realizable a b r K) (p : P) :
    Realizes (fun i => (r i).rect p) (phaseMark (K p)) (h.op p) :=
  h.choose_spec.2 p

def PlacementPrism.cast (s : PlacementPrism P U Y) (c : BoundaryPrism h U P) :
    PointwiseOperation (fun (_ : Unit) => c) (s.boundaryPrism c) :=
  fun p => (DisjointPlacements.single (s.atPt p)).op (fun _ => c.get p)

lemma PlacementPrism.cast_piecewiseSmooth (s : PlacementPrism P U Y) (c : BoundaryPrism h U P) :
    InsertionPlot (s.cast c) :=
  DisjointPlacementsPiecewiseSmooth.op (f := fun p => DisjointPlacements.single (s.atPt p))
    (a := fun p _ => c.get p)
    (fun _ => s.piecewiseSmooth) (fun _ => c.piecewiseSmooth)

lemma PlacementPrism.realizes (s : PlacementPrism P U Y) (c : BoundaryPrism h U P) (p : P) :
    Realizes (fun _ => ⟨s.atPt p, 1⟩) 0 (s.cast c p) :=
  (DisjointPlacements.single (s.atPt p)).realizes (fun _ => c.get p)

lemma orderedStack_of_composableBoundaries {c : ι → BoundaryPrism h Y P}
    {g : ι → CouponArray.Height P}
    {l : List ι} (full : ∀ i, i ∈ l)
    (space : l.Pairwise fun i j => CouponArray.away (g i) (g j))
    (pairs : composableBoundaries c b.src l b.tgt) (p : P) :
    OrderedStack (fun i => (c i).get p) (b.get p) l (fun i => (g i).get p) := by
  refine ⟨full, space.imp (fun h => h p), ?_⟩
  rw [← List.map_id (l := l)]
  exact pairs.map (fun x => x.get p) id (fun _ _ => rfl) (fun _ _ => rfl)

namespace Realizable

lemma subst [Finite ι] [Finite κ] {s : ∀ j, RectPrism P (Z j) Y} {L : P → LogField Y}
    (h : Realizable d b s L)
    {J : κ → Type} [∀ j, Finite (J j)] {k : ∀ j, J j → ι} (hk : InputPartition k)
    {t : ∀ j x, RectPrism P (X (k j x)) (Z j)} {M : ∀ j, P → LogField (Z j)}
    (g : ∀ j, Realizable (fun x => a (k j x)) (d j) (t j) (M j))
    (hr : ∀ j x, r (k j x) = (t j x).seq (s j))
    (hK : K = L + ∑ᶠ j, pushLog (s j) (M j)) :
    Realizable a b r K := by
  refine ⟨_, h.piecewiseSmooth.subst (fun p i => (a i).signature p) hk
    (fun p j => (g j).op p) (fun j => (g j).piecewiseSmooth), fun p => ?_⟩
  exact (h.realizes p).subst (fun j => (g j).realizes p) hk
    (fun j x => by rw [hr]; rfl) (by rw [hK, phaseMark_finsum])

lemma row_split (ι : Type) : InputPartition (fun (i : ι) (_ : Unit) => i) :=
  ⟨by rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ rfl; rfl, fun i => ⟨⟨i, ()⟩, rfl⟩⟩

lemma tail_split (ι : Type) : InputPartition (fun (_ : Unit) (i : ι) => i) :=
  ⟨by rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ rfl; rfl, fun i => ⟨⟨(), i⟩, rfl⟩⟩

lemma phaseShift {c : BoundaryPrism h Y P} (hk : PhaseLogPiecewiseSmooth h .spaced P K)
    (hs : b.s = c.s) (ht : b.t = c.t)
    (hK : ∀ p, c.phase p = b.phase p * (K p).endPhase) :
    Realizable (fun _ : Unit => b) c (fun _ => .refl ..) K := by
  have w (p : P) : PhaseShift (b.get p) (c.get p) (K p) :=
    ⟨hk.point p, congrArg (fun x => x.p p) hs,
      congrArg (fun x => x.p p) ht, hK p⟩
  exact ⟨_, PhaseShift.op_piecewiseSmooth w b.piecewiseSmooth c.piecewiseSmooth hk,
      fun p => (w p).realizes⟩

lemma amend [Finite ι] {c : BoundaryPrism h Y P} (hf : Realizable a b r 0)
    (hk : PhaseLogPiecewiseSmooth h .spaced P K)
    (hs : b.s = c.s) (ht : b.t = c.t)
    (hK : ∀ p, c.phase p = b.phase p * (K p).endPhase) :
    Realizable a c r K :=
  (phaseShift hk hs ht hK).subst (tail_split ι) (t := fun _ => r) (M := fun _ => 0)
    (fun _ => hf) (fun _ _ => (RectPrism.seq_refl _).symm) (by simp)

lemma move (s : PlacementPrism P U Y) (c : BoundaryPrism h U P) :
    Realizable (fun _ : Unit => c) (s.boundaryPrism c) (fun _ => ⟨s, 1⟩) 0 :=
  ⟨_, s.cast_piecewiseSmooth c, fun p => by rw [Pi.zero_apply, map_zero]; exact s.realizes c p⟩

lemma stackFamily [Finite ι] {c : ι → BoundaryPrism h Y P} {g : ι → CouponArray.Height P}
    {l : List ι} (full : ∀ i, i ∈ l)
    (space : l.Pairwise fun i j => CouponArray.away (g i) (g j))
    (pairs : composableBoundaries c b.src l b.tgt) :
    Realizable c b (fun i => ⟨.refl .., g i⟩) 0 := by
  refine ⟨_, OrderedStack.op_piecewiseSmooth g (orderedStack_of_composableBoundaries full space
        pairs) (fun i => (c i).piecewiseSmooth) b.piecewiseSmooth,
    fun p => ?_⟩
  rw [Pi.zero_apply, map_zero]
  exact (orderedStack_of_composableBoundaries full space pairs p).realizes

end Realizable

namespace Composition

lemma InputList.realizable {t : Composition .spaced a b} {f : κ → ι}
    {r : ∀ j, RectPrism P (X (f j)) Y} {l} (hs : t.InputList f r l) :
    Realizable (fun j => a (f j)) b r t.phaseLog := by
  have := hs.finite
  obtain ⟨e, c, g, k, k', w, j⟩ := hs.anchor
  refine Realizable.amend ?_ t.valid (congrArg EndpointFamily.forget k) k' j
  refine (Realizable.stackFamily hs.full (hs.spaced rfl) w).subst (Realizable.row_split κ)
    (t := fun i _ => ⟨(r i).placementPrism, 1⟩) (M := fun _ => 0)
    (fun i => ?_) (fun i _ => RectPrism.ext rfl (mul_one _).symm) (by simp)
  exact (Realizable.move (r i).placementPrism (a (f i))).amend .zero
    (g i).1.symm (g i).2.1.symm
    (fun p => by rw [(g i).2.2, Pi.zero_apply, LogField.endPhase_zero, mul_one])

variable (t : Composition .spaced a b)

def pointwise : PointwiseOperation (fun i : t.used => a i.val) b :=
  t.inputList.realizable.op

lemma pointwise_piecewiseSmooth : InsertionPlot t.pointwise :=
  t.inputList.realizable.piecewiseSmooth

lemma realizes (p : P) :
    Realizes (fun i => (t.box i).rect p) (phaseMark (t.phaseLog p)) (t.pointwise p) :=
  t.inputList.realizable.realizes p

end Composition

end

end OAI.Geometry.Skein.Cylinder

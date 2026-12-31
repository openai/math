module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.CategoryTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.PullSystem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Transfer.ArrowTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Consequences
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.GenLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLaw

/-!
# Transport of simultaneous prices

If a strong extension has prices (at mapped places) then restrict to
old bounded arrows and old local arrows. Costs on structural isomorphisms
are nonpositive in both directions. All evaluation and PF compatibilities
work with the central choices on either side.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Transfer

open CategoryTheory.Langlands

open scoped Ac NNReal
open Arith Rotor
open MeasureTheory
open Tensor (Format)

variable {R S : Arith}
  {V : Set R.Place} {W : Set S.Place} (m : Map R S)

structure Over (m : Map R S) (V : Set R.Place) (W : Set S.Place) where
  spot : V → W
  spot_inj : Function.Injective spot
  at_spot (v) : m.place v.val = (spot v).val
  range : W ⊆ m.place '' V

namespace Over

variable {m} (u : Over m V W)

theorem weight (v) : (u.spot v).val.weight = v.val.weight := by rw [←u.at_spot, m.weight_place]

variable {ι : Type} [Fintype ι] (t : Tour V ι)

def tour : Tour W ι where
  spot i := u.spot (t.spot i)
  inj := u.spot_inj.comp t.inj
  bonus := t.bonus
  bonus_nonneg := t.bonus_nonneg
  positive := by simpa only [u.weight] using t.positive

theorem bonus : (u.tour t).bonus = t.bonus := rfl
theorem wt (i) : (u.tour t).wt i = t.wt i := u.weight _
theorem total : (u.tour t).total = t.total := by simp only [Tour.total, u.wt, u.bonus]
theorem color : (u.tour t).color = t.color := by ext; simp [u.total]
theorem outside (D b) : (u.tour t).outside (m.twist D) b = t.outside D b := by
  simp only [Tour.outside, m.twist_deg, u.wt]

def down [EvalMPAPI] (v : V) (d : World (u.spot v).val) : World v.val :=
  { d with
    eval := m.eval _ _ ∘ d.eval
    continuous_eval := (m.continuous_eval ..).comp d.continuous_eval
    map_eval := by
      rw [←Measure.map_map (m.continuous_eval ..).measurable d.continuous_eval.measurable,
        d.map_eval, (m.eval_mp (u.at_spot v)).map_eq] }

variable {N : Type}
abbrev gen := m.onBoundT u.range
abbrev ports (A : Ports (R.boundCat V)) := A.send u.gen 1
abbrev send (A B) := Rotor.send u.gen A B

variable [SlopeTensor R] [SlopeTensor S]
  [∀ v : V, v.val.Central] [∀ w : W, w.val.Central]

abbrev loc (v : V) := m.onLT (u.at_spot v)
abbrev localSend (v : V) (A B) := Rotor.send (u.loc v) A B

def price [EvalMPAPI] (p : System W N) : System V N where
  world v := u.down v (p.world _)
  gen := p.gen.pull u.gen 1
  loc v w := (p.loc (u.spot v) w).pull (u.loc v) 1

variable {t}
  {A B : Ports (R.boundCat V)}
  {L H : Type} {F : Format H L}
  {f : L → Mor A.obj B.obj}

theorem entries (v : V) :
    (fun l => atPlace (u.spot v) (u.send A B (f l))) =
    (fun l => u.localSend v A B (atPlace v (f l))) :=
  funext fun _ => send_spec m u.range (u.at_spot v) v.prop (u.spot v).prop ..

theorem expected [Finite L] [EvalMPAPI] (p : System W N) (v : V) (a x) :
    p.expected (u.spot v) (u.ports A) (u.ports B) F a (fun l => u.send A B (f l)) x =
    (u.price p).expected v A B F a f x := by
  unfold System.expected
  erw [u.entries (f := f) v]
  rfl

theorem paint [Finite L] [EvalMPAPI] (p : System W N) (c : ℝ≥0)
    (a : H → Apt N) (x : Config A.pos B.pos H L) :
    (u.price p).gen.placed (A.paint c) (B.paint c) F a f x =
    p.gen.placed ((u.ports A).paint c) ((u.ports B).paint c) F a (fun l => u.send A B (f l)) x := by
  have h := Price.pull_paint (L := L) (p := p.gen) (r := 1)
    (A := A.retime x.tin) (B := B.retime x.tout) u.gen c
  rw [one_mul] at h
  exact h _ _ _

variable (hm : m.Strong)

omit [∀ v : V, v.val.Central] [∀ w : W, w.val.Central] [SlopeTensor R] [SlopeTensor S] in
include hm in
theorem good (ha : A.Good Bundle.BoundedSlopes) : (u.ports A).Good Bundle.BoundedSlopes := by
  intro i
  rw [Ports.send_wire]
  exact (hm.boundedSlopes_iff _).mpr (ha i)

include hm in
theorem accepts {z y x D b c} (h : t.Accepts 1 A B F f z y x D b c) :
    (u.tour t).Accepts 1 (u.ports A) (u.ports B) F (fun l => u.send A B (f l))
      z y x (fun l => m.twist (D l)) b c where
  source := u.good hm h.source
  target := u.good hm h.target
  layout := by simp only [u.total, u.bonus, u.wt]; exact h.layout
  zscores := h.zscores
  yscores := h.yscores
  xscores := h.xscores
  zruns := h.zruns.send _ _
  yruns i := (h.yruns i).send _ _
  xruns i := by
    erw [u.entries (f := f) (t.spot i)]
    exact (h.xruns i).send (u.loc _) 1
  symmetric := h.symmetric.map ⟨⟨_, m.twist_zero⟩, m.twist_add⟩
  budget l := {
    pays := send_budget m u.range A B _ (h.budget l).pays
    bounded :=
      let ⟨_, e, d⟩ := (h.budget l).bounded
      ⟨_, m.twist_nonneg e, m.twist_mono d⟩
    split i := m.twist_split (u.at_spot _) ((h.budget l).split i)
  }
  pays l := by simp only [u.total, u.bonus, u.wt, u.outside]; exact h.pays l

variable [EvalMPAPI] [Compatible R] [Compatible S]
  [SingAPI R.G] [SingAPI S.G] [LocalSingAPI R] [LocalSingAPI S]
  {p : System W N}
include hm

set_option backward.isDefEq.respectTransparency.types false in
omit [Compatible R] [Compatible S] [SingAPI R.G] [SingAPI S.G]
    [LocalSingAPI R] [LocalSingAPI S] in
theorem core (hp : p.Law 1)
    (eg : p.gen.Embeds u.gen 1 Bundle.BoundedSlopes Bundle.BoundedSlopes)
    (el : ∀ (v : V) (w),
      (p.loc (u.spot v) w).Embeds (u.loc v) 1 Bundle.BoundedSlopes Bundle.BoundedSlopes) :
    (u.price p).Core 1 where
  pos := hp.pos
  gen := eg.bookLaw hp.gen
  loc v w := (el v w).bookLaw (hp.loc _ _)
  homogeneous := eg.homogeneous hp.homogeneous
  colorless v w := (el v w).colorless (hp.colorless _ _)
  regular v :=
    let w : p.world (u.spot v) := Classical.ofNonempty
    ⟨fun hf => (hp.regular _).bounded ((el v w).allowed hf),
      fun hf => (hp.regular _).lsc ((el v w).allowed hf)⟩
  width v w := hp.width _ _
  agree v w := by
    intro L _ F s f hs
    change ((p.loc (u.spot v) w).pull _ _).val .one .one F s _ = (p.gen.pull _ _).val .one .one F s _
    rw [Price.pull_val, Price.pull_val]
    simp only [loc, gen]
    convert hp.agree (u.spot v) w
      (fun i => Rotor.send m.bundleT .one .one (f i)) hs using 1 <;> congr 1 <;>
        funext i
    · exact send_loc ..
    · exact send_gen ..
  dom := by
    intro v w A B L _ F s f hf b
    change ((p.loc (u.spot v) w).pull (u.loc v) 1).val A B F s (fun l => atPlace v (f l)) ≤
      (p.gen.pull u.gen 1).val (A.paint 0) (B.paint 0) F s f
    rw [Price.pull_val, Price.pull_paint, mul_zero]
    have nz : ∀ l, (u.spot v).val.HasBound (atPlace (u.spot v) (u.send A B (f l))) 0 := by
      intro l
      rw [congrFun (u.entries (f := f) v) l]
      exact send_bound m (u.at_spot v) A B (b l)
    erw [← u.entries (f := f) v]
    exact hp.dom (u.spot v) w (eg.allowed hf) nz
  pf := by
    intro ι _ t A B H L _ F f z y x D b c h a
    have he := hp.pf (u.accepts hm h) a
    rw [u.paint, u.paint]
    simp only [u.total, u.bonus, u.wt] at he
    rw [u.color] at he
    have ee (i) : p.expected ((u.tour t).spot i) (u.ports A) (u.ports B) F a
        (fun l => u.send A B (f l)) (x i) = (u.price p).expected (t.spot i) A B F a f (x i) :=
      u.expected p _ a _
    simpa only [ee] using he

theorem restrict (hp : p.Law 1) (hc : p.Calibration 1) :
    (u.price p).Core 1 ∧ (u.price p).Calibration 1 := by
  have unit : R.unit.BoundedSlopes := NeutralTensor.unit.boundedSlopes
  have unit' : S.unit.BoundedSlopes := hp.gen.good_unit
  have good {X} : Bundle.BoundedSlopes X → (m.bundle X).BoundedSlopes :=
    (hm.boundedSlopes_iff _).mpr
  have gencheap {X Y : S.B} (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
      (c) (g : Mor X Y) : p.gen.size c c ((S.bound W).incl.map g) ≤ ↑(0 : ℝ) := by
    erw [(hc.gen hx hy c c _).size_le, singLaw_ceiling_iff]
    have h : (Bundle.map X Y g).ScoreCost (Bundle.hn X) (Bundle.hn Y) 0 := by
      intro t; simpa using Bundle.map_hn X Y g t
    simpa using! h.scale c.prop
  have genfree {X Y : S.B} (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
      (i : IsoA X Y) (c) : p.gen.FreeIso c ((S.bound W).incl.iso i) :=
    ⟨gencheap hx hy c i.hom, gencheap hy hx c i.inv⟩
  have eg : p.gen.Embeds u.gen 1 Bundle.BoundedSlopes Bundle.BoundedSlopes := {
    good_unit := unit
    good_tensor := Bundle.BoundedSlopes.tensor
    maps_good := good
    unit c := by
      erw [m.onBoundT_unit]
      exact genfree unit' (good unit) _ _
    mul hx hy c := by
      erw [m.onBoundT_mul]
      exact genfree ((good hx).tensor (good hy)) (good (hx.tensor hy)) _ _
  }
  have el (v : V) (w) :
      (p.loc (u.spot v) w).Embeds (u.loc v) 1 Bundle.BoundedSlopes Bundle.BoundedSlopes := by
    have cheap {X Y : S.B} (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
        (c) (g : Mor X Y) : (p.loc (u.spot v) w).size c c ((u.spot v).val.atL.map g) ≤ 0 := by
      simpa using! hp.size_le (u.spot v) w hx hy ((u.spot v).val.hasBound_atL g) c c
    have free {X Y : S.B} (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
        (i : IsoA X Y) (c) : (p.loc (u.spot v) w).FreeIso c ((u.spot v).val.atL.iso i) :=
      ⟨cheap hx hy c i.hom, cheap hy hx c i.inv⟩
    exact {
      good_unit := unit
      good_tensor := Bundle.BoundedSlopes.tensor
      maps_good := good
      unit c := free unit' (good unit) m.bundleT.unit _
      mul hx hy c := free ((good hx).tensor (good hy)) (good (hx.tensor hy)) (m.bundleT.mul _ _) _
    }
  refine ⟨u.core hm hp eg el, ⟨?_, ?_⟩⟩
  · intro X Y hx hy c d f
    erw [hm.hn_singLaw X Y]
    have e := hc.gen (good hx) (good hy) c d (u.gen.map f)
    refine ⟨e.capped, ?_⟩
    intro s t h
    change (p.gen.pull u.gen 1).cost (.leaf X s c) (.leaf Y t d) f = _
    rw [Price.pull_wire, one_mul, one_mul]
    exact e.cost h
  · intro v w X Y hx hy c d f
    have e := hc.loc (u.spot v) w (good hx) (good hy) c d ((u.loc v).map f)
    rw [show v.val.singLaw ((u.price p).world v |>.eval w) f = _
      from m.onL_singLaw (u.at_spot v) ((p.world (u.spot v)).eval w) f]
    refine ⟨e.capped, ?_⟩
    intro s t h
    change ((p.loc (u.spot v) w).pull (u.loc v) 1).cost (.leaf X s c) (.leaf Y t d) f = _
    rw [Price.pull_wire, one_mul, one_mul]
    exact e.cost h

end Over

public theorem restrict [EvalMPAPI] [SlopeTensor R] [SlopeTensor S]
    [∀ v : V, v.val.Central] [∀ w : W, w.val.Central]
    [Compatible R] [Compatible S] [SingAPI R.G] [SingAPI S.G]
    [LocalSingAPI R] [LocalSingAPI S] (hm : m.Strong)
    (eq : m.place '' V = W) (inj : V.InjOn m.place) {N : Type} [Nontrivial N]
    (h : HasPrices W N) : HasPrices V N := by
  subst W
  let u : Over m V (m.place '' V) := {
    spot v := ⟨m.place v.val, Set.mem_image_of_mem _ v.prop⟩
    spot_inj := fun {x y} e => Subtype.ext (inj x.prop y.prop (congrArg Subtype.val e))
    at_spot _ := rfl
    range := Set.Subset.rfl
  }
  obtain ⟨p, hp, hc⟩ := h _ zero_lt_one
  obtain ⟨a, b⟩ := u.restrict hm hp hc
  exact b.hasPrices a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Transfer

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionStripJetPoly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Pricing across a pair of histories

Auxiliary techniques for the gauge procedure in strip initiation (ADS
`xlocal`). We estimate two fields in tandem: one smoother field with mild
bounds on ordinary derivatives; a second field with strong conormal
bounds on the difference. We organize a few prices into a scale,
inserting the bootstrap prices (primed; allowing losses in a larger budget).

This file is purely pointwise, independent of the geometry of the
particular fields that we'll need to price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed
open scoped Real ContDiff Topology
sb_fix_matrix

namespace Shuttle
open scoped Ultra.Auction
open Ruler

/-- Prices, strongest first. `move` is for displacements. `low` and `mid`
are for split connection and full phase, respectively. `leak` is
`low` over the strip scale, used e.g. for a connection residual. -/
inductive Rate where
  | move | move' | low | low' | leak | mid | mid'

namespace Rate

def rank : Rate → ℕ
  | move => 0
  | move' => 1
  | low => 2
  | low' => 3
  | leak => 4
  | mid => 5
  | mid' => 6

instance : LE Rate := ⟨fun s t => s.rank ≤ t.rank⟩
instance (s t : Rate) : Decidable (s ≤ t) := inferInstanceAs (Decidable (s.rank ≤ t.rank))

end Rate

open Rate

variable [Request] [Design] [Scene]

def Rate.b : Rate → Budget
  | move' | low' | mid' => purse
  | _ => coin

structure Post where
  q : Hy (V 4 → ℝ)
  n : Hy ℝ
  ν : Hy ℝ
  x : Hy (V 4)
  scales : Scales n ν
  spot : Spot coin q r2 (waist q n x) x

abbrev Post.w (p : Post) : Hy ℝ := waist p.q p.n p.x

def Post.size (p : Post) : Rate → Hy ℝ
  | move | move' => r2 * p.ν
  | low | low' => p.ν
  | leak => p.ν / r2
  | mid | mid' => p.ν / p.w

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Due (p : Post) (k : ℕ) (r : Rate) (f : Hy (V 4 → E)) : Prop :=
  Tight r.b k p.q r2 p.w p.x (p.size r) f

/-- Pairing at a point. `f` has mild prices to all orders; `g` is the
second field. -/
structure Cord (p : Post) (k : ℕ) (r : Rate) (f g : Hy (V 4 → E)) : Prop where
  base : AllJetAt coin 1 f p.x
  delta : Due p k r (g - f)

variable [Sparse]

lemma Rate.sub (r : Rate) : coin ≤ r.b := by
  cases r <;> first | exact coinPurse.le | exact le_rfl

lemma Rate.hi (r : Rate) : r.b ≤ purse := by
  cases r <;> first | exact coinPurse.le | exact le_rfl

namespace Post
variable (p : Post)

lemma facts :
    Ev (0 < p.ν ∧ 0 < p.n ∧ p.n ≤ p.w ∧ p.w ≤ r2) ∧
      p.ν ≲[coin] p.n ∧ r2 ≺[purse] 1 ∧ coin < purse :=
  p.scales.facts p.q p.x

lemma leakTiny : p.ν / r2 ≺[purse] 1 := by
  aprice [p.scales.charge,mFine,purseStrap,strapRope]

lemma tiny {r : Rate} (hr : r ≤ leak) : p.size r ≺[r.b] 1 := by
  cases r <;> try contradiction
  all_goals simp only [size,Rate.b]
  all_goals aprice [p.facts,p.leakTiny]

lemma mild (r : Rate) : p.size r ≲[r.b] 1 := by
  by_cases h : r ≤ leak
  · aprice [p.tiny h]
  cases r <;> try contradiction
  all_goals simp only [size,Rate.b]
  all_goals aprice [p.facts]

omit [Request] [Design] [Scene] [Sparse] in
private lemma chain (P : Rate → Prop)
    (a : P move → P move') (b : P move' → P low)
    (c : P low → P low') (d : P low' → P leak)
    (e : P leak → P mid) (f : P mid → P mid')
    {r s : Rate} (h : r ≤ s) : P r → P s := by
  cases r <;> cases s <;> intro hr <;>
    repeat first | assumption | contradiction | apply a | apply b | apply c | apply d | apply e | apply f

end Post

variable {p : Post} {k j : ℕ} {r s : Rate} {f g : Hy (V 4 → E)}

lemma due_raise (h : Due p k r f) (hs : r ≤ s) : Due p k s f := by
  refine Post.chain (fun r => Due p k r f) (fun g => ?_) (fun g => ?_) (fun g => ?_)
    (fun g => ?_) (fun g => ?_) (fun g => ?_) hs h
  all_goals simp only [Due,Post.size,Rate.b] at g ⊢
  · exact p.spot.send g coinPurse.le
  · exact g.cash coinPurse.le (by aprice [p.facts])
  · exact p.spot.send g coinPurse.le
  · exact g.cash coinPurse.le (by aprice [p.facts])
  · exact g.mono (by aprice [p.facts])
  · exact p.spot.send g coinPurse.le

namespace Cord

lemma toRate (s : Rate) (h : Cord p k r f g) (hs : r ≤ s := by decide) :
    Cord p k s f g :=
  ⟨h.base,due_raise h.delta hs⟩

lemma order (h : Cord p k r f g) (hj : j ≤ k) :
    Cord p j r f g :=
  ⟨h.base,(p.spot.wider r.sub).lower h.delta hj⟩

lemma testBase (h : Cord p k r f g) : Tight r.b k p.q r2 p.w p.x 1 f :=
  p.spot.send (p.spot.tight (h.base k)) r.sub

lemma pair (h : Cord p k r f g) {X : Hy (G → V 4)}
    (hx : Probe r.b k p.q r2 p.w p.x X) :
    PairAt r.b k (p.size r) (g ∘ X) (f ∘ X) 0 0 :=
  PairAt.of_right (h.testBase hx) (p.mild r) (h.delta hx)

lemma test (h : Cord p k r f g) : Tight r.b k p.q r2 p.w p.x 1 g := by
  intro G _ _ X hx
  exact (h.pair hx).left

section
omit [Sparse]

lemma congr {f' g' : Hy (V 4 → E)} (h : Cord p k r f g)
    (he : Ev (f' =ᶠ[𝓝 p.x] f)) (hj : Ev (g' =ᶠ[𝓝 p.x] g)) :
    Cord p k r f' g' :=
  ⟨fun j => (h.base j).congr he,
   h.delta.congr ((he.and hj).mono fun z => z.2.sub z.1)⟩

lemma refl (hf : AllJetAt coin 1 f p.x) :
    Cord p k r f f :=
  ⟨hf,Tight.zero.congr (.of_forall (Eventually.of_forall fun _ => sub_self _))⟩

lemma prod {u v : Hy (V 4 → F)} (h : Cord p k r f g) (d : Cord p k r u v) :
    Cord p k r (fun x => (f x,u x)) (fun x => (g x,v x)) :=
  ⟨fun j => (h.base j).prodMk (d.base j), h.delta.prodMk d.delta⟩

lemma fst {u v : Hy (V 4 → E × F)} (h : Cord p k r u v) :
    Cord p k r (fun x => (u x).1) (fun x => (v x).1) :=
  ⟨fun j => (h.base j).fst, h.delta.fst⟩

lemma snd {u v : Hy (V 4 → E × F)} (h : Cord p k r u v) :
    Cord p k r (fun x => (u x).2) (fun x => (v x).2) :=
  ⟨fun j => (h.base j).snd, h.delta.snd⟩

lemma map (L : E →L[ℝ] F) (h : Cord p k r f g) :
    Cord p k r (fun x => L (f x)) (fun x => L (g x)) :=
  ⟨fun j => (h.base j).map L, (h.delta.map L).congr
    (.of_forall (Eventually.of_forall fun _ => (map_sub L _ _).symm))⟩

lemma add {u v : Hy (V 4 → E)} (h : Cord p k r f g) (d : Cord p k r u v) :
    Cord p k r (fun x => f x + u x) (fun x => g x + v x) :=
  ⟨fun j => (h.base j).add (d.base j), (h.delta.add d.delta).congr
    (.of_forall (Eventually.of_forall fun _ => add_sub_add_comm ..))⟩

lemma sub {u v : Hy (V 4 → E)} (h : Cord p k r f g) (d : Cord p k r u v) :
    Cord p k r (fun x => f x - u x) (fun x => g x - v x) :=
  ⟨fun j => (h.base j).sub (d.base j), (h.delta.sub d.delta).congr
    (.of_forall (Eventually.of_forall fun _ => sub_sub_sub_comm ..))⟩

end

lemma app {u v : Hy (V 4 → E →L[ℝ] F)} (d : Cord p k r u v) (h : Cord p k r f g) :
    Cord p k r (fun x => u x (f x)) (fun x => v x (g x)) := by
  refine ⟨fun j => ((d.base j).clm_apply (h.base j) (.const _)).mono (by aprice []), ?_⟩
  intro G _ _ X hx
  exact ((d.pair hx).clm_apply (h.pair hx)).sub_jet

lemma poly [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {P : E → F}
    (h : Cord p k r f g) (hp : IsPolyMap P) :
    Cord p k r (fun x => P (f x)) (fun x => P (g x)) := by
  refine ⟨fun j => (h.base j).polyMap hp, ?_⟩
  intro G _ _ X hx
  exact ((h.pair hx).polyMap hp).sub_jet

lemma compose {L : Hy (E → F)} (h : Cord p k r f g)
    (hl : ∀ y : Hy E, Ev (y ∈ segment ℝ (g p.x) (f p.x)) → AllJetAt coin 1 L y) :
    Cord p k r (fun x => L (f x)) (fun x => L (g x)) := by
  refine ⟨fun j => (h.base j).comp_left (hl _ (.of_forall (right_mem_segment ..)) j) (.const j), ?_⟩
  intro G _ _ X hx
  have hc := h.pair hx
  refine (hc.comp_left (q:=L) (r:=L) (PairAt.of_segment ?_ hc.val)).sub_jet
  intro y hy
  apply JetAt.mono_budget (hl y ?_ (k+1)) r.sub
  filter_upwards [hy,hx.through] with i hi he
  simpa [he] using hi

end Cord

/-- A near-standard point. Notation in anchor-first order, like membership. -/
abbrev Arrives (e : E) (z : Hy E) := Ultra.Near (𝓝 e) z

section
omit [Request] [Design] [Scene] [Sparse] [NormedSpace ℝ E] [NormedSpace ℝ F]

namespace Arrives
variable {e : E} {x y : Hy E}

lemma prod {e' : F} {y : Hy F} (hx : Arrives e x) (hy : Arrives e' y) :
    Arrives (e,e') (x,y) := hx.tendsto.prodMk_nhds hy

lemma congr (hx : Arrives e x) (h : Ev (y = x)) :
    Arrives e y := hx.tendsto.congr' (h.mono fun he => he.symm)

lemma push {f : E → F} (hx : Arrives e x) (hf : ContinuousAt f e) :
    Arrives (f e) (f x) :=
  hx.map hf

lemma nil {b : Budget} (h : ‖x‖ ≺[b] 1) :
    Arrives 0 x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simp only [dist_zero_right]
  change Ev (‖x‖ < ε)
  aprice [h,hε]

lemma drift {b : Budget} (hx : Arrives e x) (h : ‖y-x‖ ≺[b] 1) :
    Arrives e y := by
  have ht := (nil h).tendsto.add hx.tendsto
  unfold Arrives Ultra.Near
  simpa using ht

lemma find {s : Set E} (hc : IsCompact s) (hx : Ev (x ∈ s)) :
    ∃ e ∈ s, Arrives e x := by
  exact hc.ultrafilter_le_nhds' (ultra.map @x) hx

end Arrives
end

omit [Sparse] in
lemma Post.center (p : Post) : ∃ x ∈ dish, Arrives x p.x :=
  Arrives.find compactDish p.spot.here

lemma Cord.arrives {e : E} (h : Cord p k r f g) (ha : Arrives e (f p.x))
    (hr : r ≤ leak := by decide) :
    Arrives e (g p.x) := by
  have hj : ‖g p.x - f p.x‖ ≲[r.b] p.size r := (p.spot.wider r.sub).val h.delta
  exact ha.drift (b:=r.b) (by aprice [hj,p.tiny hr])

lemma Cord.bend {e : E} {P : E → F} (h : Cord p k r f g) (ha : Arrives e (f p.x))
    (hp : ContDiffAt ℝ ∞ P e) (hr : r ≤ leak := by decide) :
    Cord p k r (fun x => P (f x)) (fun x => P (g x)) := by
  refine ⟨fun j => (h.base j).comp_left (.of_near (hp.of_le kInf) ha) (.const _), ?_⟩
  intro G _ _ X hx
  have hpr := h.pair hx
  have hf : Arrives e (f (X 0)) := ha.congr (hx.through.mono fun he => congrArg _ he)
  have hg : Arrives e (g (X 0)) :=
    (h.arrives ha hr).congr (hx.through.mono fun he => congrArg _ he)
  exact (hpr.comp_left (PairAt.of_near (hp.of_le (show (k:ℕ∞ω)+1 ≤ ∞ from kInf))
    hg hf hpr.val)).sub_jet

section
omit [Request] [Design] [Scene] [Sparse]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Ruler.Tight.scale
    {b : Budget} {q : Hy (V 4 → ℝ)} {l w A : Hy ℝ} {x : Hy (V 4)}
    (h : Tight b k q l w x A f) (s : Hy ℝ) :
    Tight b k q l w x (s*A) (fun y => s • f y) := by
  intro G _ _ X hx
  exact (h hx).const_smul (by aprice [])

end

/-! ### Weighting

In residual pricing it's convenient to multiply both entries by the
width so that no large factors appear. The multiplier used for this
is a constant on the germ we're pricing, not a function across the
strip.
-/

abbrev Post.wet (p : Post) (f : Hy (V 4 → E)) : Hy (V 4 → E) :=
  fun x => p.w • f x

lemma Cord.weight_leak (h : Cord p k mid' f g) :
    Cord p k leak (p.wet f) (p.wet g) := by
  have hb : p.w ≲[coin] 1 := by aprice [p.facts]
  have hd : Due p k low' (p.wet g - p.wet f) :=
    ((h.delta.scale p.w).mono (B:=p.size low') (by
      simp only [Post.size,Rate.b]; aprice [p.facts])).congr
      (.of_forall (Eventually.of_forall fun _ => (smul_sub ..).symm))
  exact ⟨fun j => ((h.base j).const_smul hb).mono (by aprice []),due_raise hd (by decide)⟩

abbrev Peak (p : Post) (k : ℕ) (f : Hy (V 4 → E)) : Prop :=
  Mid coin k p.q r2 p.n p.x (p.ν/r2) f

omit [Sparse] in
lemma peak_of_wet (h : Cord p k leak (p.wet f) (p.wet g)) :
    Peak p k (g - f) := by
  have hd : Tight coin k p.q r2 p.w p.x (p.ν/r2) (p.wet g - p.wet f) := h.delta
  refine ((hd.scale p.w⁻¹).congr (g:=g-f) ?_).mono (by aprice [])
  filter_upwards [p.spot.pos] with i hi
  apply Eventually.of_forall
  intro y
  change g y - f y = (p.w)⁻¹ • (p.w • g y - p.w • f y)
  rw [← smul_sub,inv_smul_smul₀ hi.ne']

lemma Cord.of_peak (hb : AllJetAt coin 1 f p.x) (hd : Peak p k (g-f)) :
    Cord p k leak (p.wet f) (p.wet g) := by
  have hw : p.w ≲[coin] 1 := by aprice [p.facts]
  refine ⟨fun j => ((hb j).const_smul hw).mono (by aprice []), ?_⟩
  have : Peak p k (g-f) := hd
  change Tight coin _ _ _ p.w _ ((p.ν / r2) / p.w) _ at this
  exact ((this.scale p.w).mono (B:=p.ν/r2) (by aprice [p.facts])).congr
    (.of_forall (Eventually.of_forall fun _ => (smul_sub ..).symm))

lemma peak_pay (h : Due p k mid' f) :
    Peak p k f := by
  change Tight purse _ _ _ _ _ (p.ν/p.w) _ at h
  change Tight coin _ _ _ _ _ (p.ν/r2/p.w) _
  exact h.cash coinPurse.le (by aprice [p.facts])

/-! ### Crossing to a pair of mildly different maps

If the difference costs `low` or less, then we can price samples of
fields in conormal estimates along even the second (rougher)
member of a pair. Our sheet parameter must be the pullback from
the target by the **first** map.
-/

abbrev YardJet (Q : Hy (V 4 → E)) : Prop :=
  Across (plate fabric) (fun x => AllJetAt coin 1 Q x)

structure Passage (p : Post) (k : ℕ) (Q : Hy (V 4 → ℝ))
    (y z : Hy (V 4 → V 4)) : Prop extends Cord p k low y z where
  left : Ev (y p.x ∈ plate fabric)
  right : Ev (z p.x ∈ plate fabric)
  optic : Ev (Q ∘ y =ᶠ[𝓝 p.x] p.q)
  mild : YardJet Q
  small : AllJetAt coin r2 (y - id) p.x

namespace Passage

variable {Q : Hy (V 4 → ℝ)} {y z : Hy (V 4 → V 4)}
    (h : Passage p k Q y z)
include h

omit [Sparse] in
lemma yard {v : Hy (V 4)} (hv : Ev (v ∈ segment ℝ (z p.x) (y p.x))) :
    Ev (v ∈ plate fabric) := by
  filter_upwards [hv,h.left,h.right] with i hv hy hz
  exact (convexPlate (convex_Icc ..)).segment_subset hz hy hv

lemma sample (hf : YardJet f) :
    Cord p k low (f ∘ y) (f ∘ z) :=
  h.toCord.compose fun _ hv => hf (h.yard hv)

lemma sheet : Cord p k low p.q (Q ∘ z) :=
  (h.sample h.mild).congr (h.optic.mono fun he => he.symm) (.of_forall .rfl)

lemma widths : p.w ≐[coin] waist Q p.n (z p.x) := by
  have hd : ‖Q (z p.x) - p.q p.x‖ ≲[coin] p.ν := p.spot.val h.sheet.delta
  have hu : Ev (|p.w - waist Q p.n (z p.x)| ≤ ‖Q (z p.x) - p.q p.x‖) := by
    apply Ev.of_forall
    unfold Post.w waist Ruler.width
    intro
    rw [Real.norm_eq_abs,abs_sub_comm (Q _)]
    refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
    rw [add_sub_add_left_eq_sub]
    exact abs_abs_sub_abs_le_abs_sub ..
  aprice [hd,hu,p.facts,p.scales.facts Q (z p.x)]

lemma travel {X : Hy (G → V 4)} (hx : Probe coin k p.q r2 p.w p.x X) :
    Probe coin k Q r2 (waist Q p.n (z p.x)) (z p.x) (z ∘ X) := by
  refine ⟨hx.through.mono fun he => congrArg _ he, ?_, ?_⟩
  · have d : Tight coin k p.q r2 p.w p.x r2 (z-id) :=
      (((show Tight coin _ _ _ _ _ p.ν _ from h.delta).mono (by aprice [p.facts])).add
        (p.spot.tight (h.small k))).congr
          (.of_forall (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))
    refine (((d hx).add hx.mov).sub (.const (p.spot.val d))).congr
      (.of_forall (Eventually.of_forall fun t => ?_))
    simp only [Function.comp_apply,Pi.sub_apply,id_eq]
    abel
  · have d : Tight coin k p.q r2 p.w p.x p.w (Q ∘ z - p.q) :=
      (show Tight coin _ _ _ _ _ p.ν _ from h.sheet.delta).mono (by aprice [p.facts])
    refine ((((d hx).add hx.shift).sub (.const (p.spot.val d))).mono h.widths.1).congr
      (.of_forall (Eventually.of_forall fun t => ?_))
    simp only [Function.comp_apply,Pi.sub_apply]
    abel

lemma transfer {A : Hy ℝ} (hf : YardJet f)
    (hv : Low coin k Q r2 p.n (z p.x) A (g-f))
    (hA : p.ν ≲[coin] A) :
    Tight coin k p.q r2 p.w p.x A (g ∘ z - f ∘ y) := by
  have hd : Tight coin k p.q r2 p.w p.x A ((g-f) ∘ z) := by
    intro G _ _ X hx
    exact hv (h.travel hx)
  exact (hd.add ((h.sample hf).delta.mono hA)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma carryLow (hf : YardJet f)
    (hv : Low coin k Q r2 p.n (z p.x) p.ν (g-f)) :
    Cord p k low (f ∘ y) (g ∘ z) :=
  ⟨(h.sample hf).base,h.transfer (A:=p.ν) hf hv (by aprice [])⟩

lemma carryLeak (hf : YardJet f)
    (hv : Low coin k Q r2 p.n (z p.x) (p.ν/r2) (g-f)) :
    Cord p k leak (f ∘ y) (g ∘ z) :=
  ⟨(h.sample hf).base,h.transfer (A:=p.ν/r2) hf hv (by aprice [p.facts])⟩

lemma carryMid (hf : YardJet f)
    (hv : Mid coin k Q r2 p.n (z p.x) p.ν (g-f)) :
    Cord p k mid (f ∘ y) (g ∘ z) :=
  ⟨(h.sample hf).base,h.transfer (A:=p.ν/p.w) hf
    (hv.mono (B:=p.ν/p.w) (by aprice [h.widths]))
    (by aprice [p.facts])⟩

lemma carryPeak (hf : YardJet f)
    (hv : Mid coin k Q r2 p.n (z p.x) (p.ν/r2) (g-f)) :
    Cord p k leak (p.wet (f ∘ y)) (p.wet (g ∘ z)) :=
  Cord.of_peak (h.sample hf).base
    (h.transfer (A:=p.ν/r2/p.w) hf
      (hv.mono (B:=p.ν/r2/p.w) (by aprice [h.widths]))
      (by aprice [p.facts]))

end Passage

/-! ### Spike emergence

Suppose that a pair of fields has first-order expressions
in terms of a pair of potentials. To price their difference one
needs to capture a spike (a differentiated rougher potential).
In its leading term the smoother coefficients suffice.
-/

theorem spike {B C : Hy (V 4 → (V 4 →L[ℝ] E) →L[ℝ] F)}
    {r s : Hy (V 4 → F)} {U : Hy (V 4 → F)}
    (hb : Cord p k low' B C)
    (hg : Cord p (k+1) mid f g)
    (hr : Cord p k mid' r s)
    (hs : Ev (ContDiffAt ℝ ∞ B p.x))
    (he : Ev (∀ᶠ y in 𝓝 p.x, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y ∧
      U y = (C y (fderiv ℝ g y) + s y) - (B y (fderiv ℝ f y) + r y))) :
    Spike coin k p.q r2 p.n p.x p.ν U (g-f) B := by
  refine ⟨⟨hs,hb.base _⟩,hg.delta,peak_pay ?_⟩
  have hprod : Due p k mid' (fun y => (C y - B y) (fderiv ℝ g y)) := by
    have d := p.spot.send (p.spot.diff hg.test) coinPurse.le
    intro G _ _ X hx
    refine ((hb.delta hx).clm_apply (d hx) (.const k)).mono ?_
    simp only [Post.size,Rate.b]
    aprice []
  refine (hprod.add hr.delta).congr (he.mono fun hw => hw.mono ?_)
  rintro y ⟨hf,hg,he⟩
  simp only [he,fderiv_sub hg hf,map_sub,sub_apply,Pi.sub_apply]
  abel

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

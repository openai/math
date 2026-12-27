module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Bid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlainSee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Interp

/-!
# Unary prices

The bounded-budget master and the gauges obtained by calibration give joint estimates
of matrix families for all axes at once. This includes section choices,
thanks to splitting for exact sequences.

* `buy_reduce` (leg reduction): SES by regularity and
  concentration of the complementary leg slot.
* `buy_pin` (pole increase by pins, rational): pin separation at
  the leg.
* `buy_start` (leg activation): interpolation in strict width regimes.
* In each case the trick is to get the mono or epi **on-window**.
  Then the map on sections has a retraction/section, and this gives
  a purchase (matrix price, support) because the capture is strict.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4

open P2 SharedCat Log

namespace WX.Box.CapturesG.Lifts

variable {C : Context} {W : WX C} {g : Glass C.R}
variable {x y : W.Box} {X Y : W.α → Dress C}
variable {h : x.CapturesG g X} {k : y.CapturesG g Y}
variable {f : x.secG g ⟶ y.secG g} {a : ∀ i, (X i).rawG g ⟶ (Y i).rawG g}

theorem buy_sec (r : h.Lifts k f a) (c : h.Strict) (d : k.Strict) (hf : Epi f) :
    g.plot.Buy W.b (fun i => .sec (g.live (W.support i)) (a i)) := by
  have := r.epi.mp hf
  let s := section_ r.hom
  have e : s ≫ r.hom = 𝟙 _ := by simp [s]
  exact ⟨s.raw, fun i => ⟨s.over i, congrArg (VP.eval i).map e⟩,
    (VP.good_iff_concrete d c _).mp s.good⟩

theorem buy_retraction (r : h.Lifts k f a) (c : h.Strict) (d : k.Strict) (hf : Mono f) :
    g.plot.Buy W.b (fun i => .retraction (g.live (W.support i)) (a i)) := by
  have := r.mono.mp hf
  let s := retraction r.hom
  have e : r.hom ≫ s = 𝟙 _ := by simp [s]
  exact ⟨s.raw, fun i => ⟨s.over i, congrArg (VP.eval i).map e⟩,
    (VP.good_iff_concrete d c _).mp s.good⟩

end WX.Box.CapturesG.Lifts

theorem WX.Box.SendsG.hom_nil_proj {C : Context} {W : WX C} {g : Glass C.R}
    {w : W.α → Wrd W.I} {d : W.T} {ps : List (Cut W.T)}
    (h : WX.Box.SendsG (W := W) ⟨⟨w, []⟩, d⟩ g ⟨⟨w, ps⟩, d⟩) :
    h.hom = (Γmap (QSlot.π (W.XG g w) ps)).app d := by
  refine h.hom_eq_res_same.trans (congrArg (fun t => (Γmap t).app d) ?_)
  exact (Category.id_comp _).symm.trans (QSlot.π_res _ [] _ _)

namespace Gear.Rotor
open LegTwist
variable {C : Context} {I : Type} (r : Rotor C I)
variable {d d' : Pole} (w : Wrd Unit) {p q : Cut Leg}

theorem refines (hd : d ≤ d') (hp : q ≤ p) :
    (r.tooth d w p).Refines (r.tooth d' w q) := by
  refine ⟨rfl, r.twist_mono hd, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.mp he
  exact ⟨_, List.mem_singleton.mpr rfl, sub_le_sub (r.twist_mono hd)
    ((oneLeg ()).monotone' (r.cut_mono hp))⟩

theorem good_res (hd : d ≤ d') (hp : q ≤ p) :
    C.R.plot.Good (.basic 0) (VP.matrices fun i =>
      (slot C (r.x i) d w p).res (slot C (r.x i) d' w q)) :=
  ((r.captures ..).lifts_res (r.captures ..) (r.refines w hd hp)).strict
    (r.strict ..) (r.strict ..)

open scoped SharedCat.Cut

theorem buy_reduce (d : Pole) (hp : q ≤ p) :
    C.R.plot.Buy (.basic 0) (fun i => .sec (C.inBlock (r.aux i))
      ((slot C (r.x i) d w p).res (slot C (r.x i) d w q))) := by
  let a : r.W.Box := ⟨⟨fun _ => w, []⟩, r.twist d⟩
  let s : Cut r.W.L := ⟨(r.cut p).val - (r.cut q).val, sub_nonneg.mpr (r.cut_mono hp)⟩
  let u : Cut r.W.T := legCut () (r.cut q)
  let v : Cut r.W.T := legCut () s
  have eq : u + v = legCut () (r.cut p) := by
    apply Subtype.ext
    change oneLeg () (r.cut q).val + oneLeg () ((r.cut p).val - (r.cut q).val) = _
    rw [← map_add, add_sub_cancel]
    rfl
  have seg : ((a.cut v).shift (-u.val)).Segment (r.tooth d w p) (r.tooth d w q) :=
    .shrink a u v (.refl _) (by rw [eq]; exact .refl _) (.refl _)
  have sx : ((a.cut v).shift (-u.val)).Sound :=
    (r.W.loose_bounded _ r.bounded).soundG_of_length (r.valid w)
      (P2.Forest.mark (.leg s rfl)) (Nat.card_unique (α := Unit)).symm
  exact ((r.captures ..).lifts_res (r.captures ..) seg.snd).buy_sec
    (r.strict ..) (r.strict ..) (seg.ses sx (r.sound ..).blank (r.sound ..).blank).epi

private theorem iso_resize {W : WX C} {t : W.Tray} {g : Glass C.R}
    {a b : W.T} (h : (t.box a).SendsG g (t.box b)) (p : Cut W.T)
    (e : b = a + p.val) (hp : IsIso (QSlot.increase (t.slotG g) p)) :
    IsIso h.hom := by
  have e : a = b - p.val := by rw [e, add_sub_cancel_right]
  subst a
  rw [h.hom_eq_map]
  exact inferInstanceAs (IsIso ((sections W.I _).map ((QSlot.increase (t.slotG g) p).app b)))

theorem iso_pin (p : Cut Leg) (hd : d ≤ d') (hp : (d' - d).IsPin) :
    IsIso ((r.refines w hd (le_refl p)).sendsG (.rat _)).hom := by
  let u : Cut r.W.P := ⟨r.pole (d' - d), fun _ => sub_nonneg.mpr hd⟩
  exact iso_resize (t := (r.tooth d w p).toTray) _ (pinCut () u) (r.twist_eq d' d)
    ((r.W.unpinned_rat (r.cut p) u (fun _ => hp) (Leg.priced_bounded r.bounded _ _)).pin
      r.W.loose_rat (r.valid w) ())

theorem buy_pin (p : Cut Leg) (hd : d ≤ d') (hp : (d' - d).IsPin) :
    (Glass.rat C.R).plot.Buy (.basic 0) (fun i =>
      .sec ((Glass.rat C.R).live (C.model.spread (r.aux i))) ((Glass.rat C.R).push.map
        ((slot C (r.x i) d w p).res (slot C (r.x i) d' w p)))) := by
  have := r.iso_pin w p hd hp
  have l := ((r.captures ..).push (.rat _)).lifts_resG ((r.captures ..).push _)
    (r.refines w hd (le_refl p))
  exact l.buy_sec ((r.captures ..).strict_push (r.strict ..) _)
    ((r.captures ..).strict_push (r.strict ..) _) inferInstance

/-! ## Plain to leg -/

abbrev plain (C : Context) (x : ℝ) (d : Pole) : Dress C :=
  C.plain (Box.single x d)

abbrev tray (r : Rotor C I) (d : Pole) : r.W.Box :=
  r.W.rectBox (fun _ => r.pole d)

theorem plots (hd : 0 ≤ d.width) :
    r.W.PlotsRect (fun _ => r.pole d) (fun i => Box.single (r.x i) d) :=
  ⟨fun _ _ => hd, fun i => (live_single ..).trans (r.range i).ge, fun _ _ => Box.single_self ..⟩

theorem bare_tooth (d : Pole) (p : Cut Leg) : (r.tray d).Refines (r.tooth d 1 p) :=
  ⟨rfl, le_rfl, fun _ h => by cases h⟩

theorem good_start (hd : 0 ≤ d.width) (p : Cut Leg) :
    C.R.plot.Good (.basic 0) (VP.matrices fun i =>
      (plain C (r.x i) d).res (slot C (r.x i) d 1 p)) :=
  ((r.plots hd).captures.lifts_res (r.captures ..) (r.bare_tooth d p)).strict
    (r.plots hd).strict (r.strict ..)

theorem buy_start
    (hs : ∀ i, Set.Infinite (r.aux i ∩ C.model.axes)) {a t : ℝ} (h : a ≤ t) (m : ℕ)
    (hp : p.val = m • Leg.band a t) (hd : 0 < d.width) :
    let f i := (plain C (r.x i) d).res (slot C (r.x i) d 1 p)
    (d.width < m * (Real.exp t - Real.exp a) →
      C.R.plot.Buy (.basic 0) (fun i => .retraction (C.inBlock (r.aux i)) (f i))) ∧
    (m * (Real.exp t - Real.exp a) < d.width →
      C.R.plot.Buy (.basic 0) (fun i => .sec (C.inBlock (r.aux i)) (f i))) := by
  have wd : C.R.b + (d - C.R.ref).width = d.width := by simp
  have k := r.W.interpolation r.bounded
    (fun i => (hs i).mono (fun _ hx => ⟨hx.2, C.model.pool_subset_spread hx.1⟩))
    () (r.cut p) a t h m (fun _ => hp)
    (d - C.R.ref) (wd.symm ▸ hd) (r.twist d) (r.twist_eq ..)

  have proj : (r.bare_tooth d p).hom =
      (Γmap (QSlot.π (r.W.XG (.clear _) 1) [legCut () (r.cut p)])).app (r.twist d) :=
    WX.Box.SendsG.hom_nil_proj (r.bare_tooth d p).sends
  rw [wd, ← proj] at k
  have l := (r.plots hd.le).captures.lifts_res (r.captures ..) (r.bare_tooth d p)
  constructor
  · intro lt
    have : IsSplitMono (r.bare_tooth d p).hom := k.1 lt
    exact l.buy_retraction (r.plots hd.le).strict (r.strict ..) inferInstance
  · intro lt
    have : IsSplitEpi (r.bare_tooth d p).hom := k.2 lt
    exact l.buy_sec (r.plots hd.le).strict (r.strict ..) inferInstance

theorem good_plain (hd : 0 ≤ d.width) :
    C.R.plot.Good (.basic 0) (VP.matrices fun i =>
      (plain C (r.x i) d).res (plain C (r.x i) d)) :=
  ((r.plots hd).captures.lifts_res (r.plots hd).captures (.refl _)).strict
    (r.plots hd).strict (r.plots hd).strict

/-! ## Choosing retractions -/

def Long (d : Pole) (p : Cut Leg) : Prop :=
  0 < d.width ∧ ∃ (a t : ℝ) (m : ℕ), a ≤ t ∧ p.val = m • Leg.band a t ∧
    d.width < m * (Real.exp t - Real.exp a)

structure Room (C : Context) (x : ℝ) (S : Set ℝ) : Prop where
  axis : x ∈ C.model.axes
  mem : x ∈ S
  infinite : Set.Infinite (S ∩ C.model.axes)

def house (C : Context) : Rotor C {i : ℝ × Set ℝ // Room C i.1 i.2} where
  x i := i.val.1
  mem i := i.prop.axis
  aux i := i.val.2
  self i := i.prop.mem

theorem buy_long (C : Context) (h : Long d p) :
    C.R.plot.Buy (.basic 0) (fun i => .retraction (C.inBlock ((house C).aux i))
      ((plain C ((house C).x i) d).res (slot C ((house C).x i) d 1 p))) :=
  let ⟨hd, _, _, _, at', hp, l⟩ := h
  ((house C).buy_start (fun i => i.prop.infinite) at' _ hp hd).1 l

open Classical in
/-- A chosen unary retraction for long legs. -/
def pluck (C : Context) (x : ℝ) (d : Pole) (p : Cut Leg) (S : Set ℝ) :
    (slot C x d 1 p).raw ⟶ (plain C x d).raw :=
  if h : Long d p ∧ Room C x S then (buy_long C h.1).choose ⟨(x, S), h.2⟩ else 0

theorem Long.pluck_info (h : Long d p) {x S} (s : Room C x S) :
    (pluck C x d p S).over (C.inBlock S) ∧
    (plain C x d).res (slot C x d 1 p) ≫ pluck C x d p S = 𝟙 _ := by
  rw [pluck, dite_eq_left ⟨h, s⟩]
  exact (buy_long C h).choose_spec.1 ⟨(x, S), s⟩

theorem Long.good_pluck (h : Long d p) {x : I → ℝ} {S : I → Set ℝ}
    (s : ∀ i, Room C (x i) (S i)) :
    C.R.plot.Good (.basic 0) (VP.matrices fun i => pluck C (x i) d p (S i)) := by
  have e : ∀ i, pluck C (x i) d p (S i) = (buy_long C h).choose ⟨(_, _), s i⟩ :=
    fun i => dite_eq_left ⟨h, s i⟩
  simp only [e]
  exact (buy_long C h).choose_spec.2.comp (fun i => ⟨(_, _), s i⟩)

end Gear.Rotor
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer

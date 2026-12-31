module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Rapids.Edge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Iridescent

/-! Weight splitting and persistence at each dyadic station. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith ArithmeticIntersections.Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}

open Shutter

namespace Rapids
variable {w : ℝ} (r : Rapids X Y w) (a : Canal X) (b : Canal Y)

abbrev reel := (lace r.v r.m.toRack).pair ()
abbrev light := r.reel.weight


abbrev vertical (ζ d) := r.reel.v.pre (jetty ζ) d
abbrev horizontal (ζ d) := r.reel.h.pre (jetty ζ) (d*w)

lemma lv {ζ} {x y t} (p : 0 ≤ x) (i : r.geo.L*x + y*w < t) :
    (r.vertical ζ x).lit ⊓ (r.horizontal ζ y).lit ≤ (r.light (jetty ζ) t).lit := by
  have k := r.reel.head_weight (jetty ζ) p i
  rw [Reel.head_lit] at k
  have top : (r.geo'.band.pre r.geo.L).lit = ⊤ := by
    erw [r.geo'.band.top_of le_rfl]; rfl
  rwa [top,inf_top_eq] at k

lemma dk {ζ} {x y t} (i : t ≤ r.geo.freq.lo*x + y*w) :
    (r.vertical ζ x).dim ⊓ (r.horizontal ζ y).dim ≤ (r.light (jetty ζ) t).dim := by
  have k := r.reel.tail_dim (jetty ζ) r.geo.positive.le i
  have bot : (r.geo'.band.pre r.geo.freq.lo).dim = ⊤ := by
    erw [r.geo'.band.bot_of le_rfl]; rfl
  rwa [bot,inf_top_eq] at k



variable (s : Span B)


namespace Sound
variable {a b r} (h : r.Sound a b)
include h

lemma vl (ζ x) :
    (r.vertical ζ x).lit = (ambL X Y) (a.row ζ x) := by
  change ambL X Y (r.left.pkt ..) = _
  rw [h.vertical]
  rfl

lemma vd (ζ x) :
    (r.vertical ζ x).dim = ambL X Y (a.jet .infinity (1-x)) := by
  change ambL X Y (r.left.pkt _ (r.left.w-x)) = _
  rw [h.single,h.vertical]

lemma hl (ζ x) :
    (r.horizontal ζ x).lit = ambR X Y (b.row ζ x) := by
  change ambR X Y (r.right.pkt ..) = _
  rw [h.horizontal]
  rfl

lemma hd (ζ x) :
    (r.horizontal ζ x).dim = ambR X Y (b.jet .infinity (1-x)) := by
  change ambR X Y (r.right.pkt _ (r.right.w-x*w)) = _
  rw [h.broad,←h.horizontal,sub_mul,one_mul]


variable {s}
omit h in
lemma high (k : a.Good s) (P) (x : ℝ) (u : 1 ≤ x) : a.wet s P x = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  refine le_trans ?_ (rk_mono (s.mono _ (k.mono _ u)))
  rw [s.topsize,s.size,k.measure _ zero_le_one le_rfl,one_mul]

omit h in
lemma pairWide (k : a.Good s) (ζ d) :
    a.wet s (.ofDyad ζ) d ⊔ a.wet s .infinity (1-d) = ⊤ := by
  rcases le_total d 0 with z|z
  · rw [high k .infinity _ (by linarith)]
    exact sup_eq_right.mpr le_top
  rcases le_total 1 d with u|u
  · rw [high k _ _ u]
    exact sup_eq_left.mpr le_top
  rw [sup_comm]
  exact k.pair dot_inf (dot_root _) (by simp [Site.ofDyad]) z u

variable (k : r.Local a b s)
include k

lemma pv (ζ d) : (r.vertical ζ d).Persists (sp s (X.tensor Y)) := by
  change (r.mate.v.flip (jetty ζ).finite d).Persists _
  rw [MDS.flip_eq]
  refine h.vStable k _ ?_ _
  exact fun | false => dot_root ζ | true => dot_inf
lemma ph (ζ d) : (r.horizontal ζ d).Persists (sp s (X.tensor Y)) := by
  change (r.mate.h.flip (jetty ζ).finite (d*w)).Persists _
  rw [MDS.flip_eq]
  refine h.hStable k _ ?_ _
  exact fun | false => dot_root ζ | true => dot_inf

lemma pw (ζ t) : (r.light (jetty ζ) t).Persists (sp s (X.tensor Y)) := by
  apply Reel.persists _ _ _ (h.pv k _) _
  · exact (h.fiber k).band
  · intro z
    simpa only [Rapids.horizontal,div_mul_cancel₀ _ h.pos.ne'] using h.ph k ζ (z/w)

abbrev beam (ζ t) := (h.pw k ζ t).after

lemma lit {ζ x y t} (p : 0 ≤ x) (i : r.geo.L*x+y*w < t) :
    west s a Y (.ofDyad ζ) x ⊓ east s b X (.ofDyad ζ) y ≤ (h.beam k ζ t).lit := by
  unfold west east Canal.wet
  rw [← s.rect, ←amb_inf X Y]
  apply s.mono
  have l := r.lv (ζ:=ζ) p i
  rw [h.vl,h.hl] at l
  exact l

lemma dim {ζ x y t} (i : t ≤ w*x+y*w) :
    west s a Y .infinity (1-x) ⊓ east s b X .infinity (1-y) ≤ (h.beam k ζ t).dim := by
  unfold west east Canal.wet
  rw [← s.rect, ←amb_inf X Y,←h.vd ζ,←h.hd ζ]
  exact s.mono _ (r.dk (by rw [h.lo]; exact i))


lemma holds (ζ t e) :
    (h.beam k ζ t).Keeps (s.sp _ (r.cone e)) :=
  (h.pw k ζ t).keeps (h.cone_keeps ..)

lemma wlit (ζ t d) : (h.beam k ζ t).Keeps (west s a Y (.ofDyad ζ) d) := by
  unfold west Canal.wet
  rw [←s.spL,←ambL_eq]
  apply (h.pw k ..).keeps
  change Keeps _ (ambL _ _ (a.row ζ d))
  rw [←h.vl]
  exact (Reel.wall_vert (r.reel.weight_wall _ _) _).1

lemma wdim (ζ t d) : (h.beam k ζ t).Keeps (west s a Y .infinity (1-d)) := by
  unfold west Canal.wet
  rw [←s.spL,←ambL_eq]
  apply (h.pw k ..).keeps
  rw [←h.vd ζ]
  exact (Reel.wall_vert (r.reel.weight_wall _ _) _).2

lemma elit (ζ t d) : (h.beam k ζ t).Keeps (east s b X (.ofDyad ζ) d) := by
  unfold east Canal.wet
  rw [←s.spR,←ambR_eq]
  apply (h.pw k ..).keeps
  change Keeps _ (ambR _ _ (b.row ζ d))
  rw [←h.hl]
  exact (Reel.wall_hor (r.reel.weight_wall _ _) _).1

lemma edim (ζ t d) : (h.beam k ζ t).Keeps (east s b X .infinity (1-d)) := by
  unfold east Canal.wet
  rw [←s.spR,←ambR_eq]
  apply (h.pw k ..).keeps
  rw [←h.hd ζ]
  exact (Reel.wall_hor (r.reel.weight_wall _ _) _).2


omit h k [Venue B] in
lemma aim {m : Shutter (s.red (X.tensor Y).obj)} {u v} (top : u ⊔ v = ⊤)
    (keep : m.Keeps u) (low : v ≤ m.dim) : m.lit ≤ u := by
  rw [←m.cast_top,←top,m.cast_sup]
  rw [cast_eq_bot.mpr low,sup_bot_eq]
  exact keep

omit h k in
lemma wpair (ka : a.Good s) (ζ d) :
    west s a Y (.ofDyad ζ) d ⊔ west s a Y .infinity (1-d) = ⊤ := by
  rw [west,west,←map_sup,pairWide ka,map_top]
omit h k in
lemma epair (kb : b.Good s) (ζ d) :
    east s b X (.ofDyad ζ) d ⊔ east s b X .infinity (1-d) = ⊤ := by
  rw [east,east,←map_sup,pairWide kb,map_top]

omit h k in
lemma wf (ka : a.Good s) (P d) (u : 1 ≤ d) : west s a Y P d = ⊤ := by rw [west,high ka _ _ u,map_top]
omit h k in
lemma ef (kb : b.Good s) (P d) (u : 1 ≤ d) : east s b X P d = ⊤ := by rw [east,high kb _ _ u,map_top]


omit k in
lemma light_lt {x y t} (p : 0 ≤ x) (l : x ≤ 1) (lt : x+y+τ ≤ t) :
    r.geo.L*x+y*w < t*w := by
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right h.hi p) le_rfl)
  have z : (1+mist)*x+y < t := by
    linarith [mist_t,mul_le_mul_of_nonneg_left l mist_pos.le]
  linarith only [mul_lt_mul_of_pos_right z h.pos]

lemma stripe (ζ e) :
    Striped s a b (s.sp _ (r.cone e)) (.ofDyad ζ) .infinity := by
  intro d p l
  let t := (d+2*τ)*w
  have u : τ ≤ 1 := by linarith [t_small]
  refine ⟨h.beam k ζ t, h.holds .., h.wdim .., h.edim ..,
    h.lit k p (h.light_lt p l (by linarith)), h.lit k t_pos.le (h.light_lt t_pos.le u (by linarith)),
    le_inf (aim (wpair k.aGood ..) (h.wlit ..) ?_) (aim (epair k.bGood ..) (h.elit ..) ?_)⟩
  · have i := h.dim k (ζ:=ζ) (x:=d+3*τ) (y:=0) (t:=t)
      (by unfold t; linarith [mul_pos h.pos t_pos])
    rwa [ef k.bGood _ _ (by simp),inf_top_eq] at i
  · have i := h.dim k (ζ:=ζ) (x:=0) (y:=d+3*τ) (t:=t)
      (by unfold t; linarith [mul_pos h.pos t_pos])
    rwa [wf k.aGood _ _ (by simp),top_inf_eq] at i


lemma tailStripe (ζ e) :
    Striped s a b (s.sp _ (r.cone e)) .infinity (.ofDyad ζ) := by
  intro d p _
  let t := (2-d-2*τ)*w
  let m := h.beam k ζ t
  have u := mul_pos h.pos t_pos
  refine ⟨mᶜ, (h.holds k ζ t e).compl, (h.wlit k ζ t _).compl, (h.elit k ζ t _).compl, ?_, ?_, ?_⟩
  · have i := h.dim k (ζ:=ζ) (x:=1-d) (y:=1-τ) (t:=t) (by unfold t; linarith)
    rwa [sub_sub_cancel,sub_sub_cancel] at i
  · have i := h.dim k (ζ:=ζ) (x:=1-τ) (y:=1-d) (t:=t) (by unfold t; linarith)
    rwa [sub_sub_cancel,sub_sub_cancel] at i
  rcases le_total 1 (d+3*τ) with ll|ll
  · rw [wf k.aGood _ _ ll,ef k.bGood _ _ ll,inf_top_eq]; exact le_top
  have n := sub_nonneg.mpr ll
  rw [←sub_sub_cancel 1 (d+3*τ)]
  apply le_inf
  · refine aim (by rw [sup_comm]; exact wpair k.aGood ζ _) (h.wdim k ζ t _).compl ?_
    have i := h.lit k (ζ:=ζ) (y:=1) (t:=t) n
      (h.light_lt n (by linarith [t_pos]) (by linarith))
    rwa [ef k.bGood _ _ le_rfl,inf_top_eq] at i
  · refine aim (by rw [sup_comm]; exact epair k.bGood ζ _) (h.edim k ζ t _).compl ?_
    have i := h.lit k (ζ:=ζ) (y:=1-(d+3*τ)) (t:=t) zero_le_one
      (h.light_lt zero_le_one le_rfl (by linarith))
    rwa [wf k.aGood _ _ le_rfl,top_inf_eq] at i

lemma ferry : Ferry s a b (s.sp _ (r.cone (bell w))) where
  left := k.aGood
  right := k.bGood
  xpos := h.fresh
  ypos := h.rich
  pay := h.auxiliary _
  small := h.thin _
  stripe ζ := h.stripe k ζ _
  tail := h.tailStripe k 1 _

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Rapids.Sound

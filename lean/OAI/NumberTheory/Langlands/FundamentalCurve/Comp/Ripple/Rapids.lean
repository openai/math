module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Basin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Descent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate.Generation

/-!
# Geometry of the single-axis match for the uniform comparison
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith ArithmeticIntersections.Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}


open Shutter


def mist : ℝ := τ^2

lemma mist_pos : 0 < mist := pow_pos t_pos _
lemma mist_t : mist < τ := by norm_num [mist,τ]

/-- Geometric data (untwisted horizontally). -/
structure Rapids (X Y : B.R.Bundle) (w : ℝ) where
  v : Loom X.gen Unit
  m : Motif Y Unit


namespace Rapids
variable {w : ℝ} (r : Rapids X Y w) (a : Canal X) (b : Canal Y)


abbrev left := r.v.ax ()
abbrev right := r.m.ax ()
abbrev geo := r.v.base
abbrev mate := r.v.singlePair r.m.toRack ()
abbrev geo' := r.geo.map (ambL X Y)
abbrev cone := r.m.cut r.v

structure Sound : Prop where
  wide : 1 ≤ w
  fresh : 0 < X.rank
  rich : 0 < Y.rank
  lo : r.geo.freq.lo = w
  hi : r.geo.L ≤ (1+mist)*w
  age : r.geo.age (mist*w) = ⊤
  single : r.left.w = 1
  broad : r.right.w = w
  vertical (P d) : r.left.pkt P d = a.jet P d
  horizontal (P d) : r.right.pkt P (d*w) = b.jet P d
  solo (P t) : r.m.span P t = r.right.pkt (P ()) t
  sharp : r.mate.Sharp

abbrev sp (s : Span B) (Z) := s.place.canSpec.spMono s.a s.b Z

structure Local (s : Span B) : Prop where
  aGood : a.Good s
  bGood : b.Good s
  band (x) : (r.geo.band.pre x).Persists (sp s X)

lemma solo_plain (h : Rack Y.gen Unit) (P t) :
    (Motif.plain h).span P t = (h.ax ()).pkt (P ()) t := by
  apply le_antisymm (iSup_le fun z => iSup_le fun e =>
    (iInf_le _ ()).trans ((h.ax ()).mono _ (by simpa using e)))
  exact le_iSup₂_of_le (fun _ => t) (by simp) (le_iInf fun | () => le_rfl)


namespace Sound
variable {a b r} (h : r.Sound a b)
include h

lemma pos : 0 < w := lt_of_lt_of_le zero_lt_one h.wide

lemma fast : w ≤ r.geo.L := h.lo.ge.trans r.geo.freq.ok

lemma launch (ζ) {d g e}
    (dn : 0 ≤ d) (l : (mist + (1+mist)*d + g)*w < e) :
    (a.row ζ d).tensor (b.row ζ g) ≤ r.cone e := by
  have fee : mist*w + r.v.tax (fun _ => d) + g*w < e := by
    simp only [Loom.tax,Fintype.sum_unique]
    linarith only [l,mul_le_mul_of_nonneg_right h.hi dn]
  have v := r.m.add_cut r.v (mul_nonneg mist_pos.le h.pos.le)
    (P:=fun _ => Site.ofDyad ζ) (by simp [Site.ofDyad]) fee
  rw [h.solo,h.horizontal,Loom.foot,h.age,inf_top_eq] at v
  apply le_trans _ v
  exact Sb.tensor_mono (le_iInf fun | () => (h.vertical _ _).ge) le_rfl

end Sound

abbrev bell (w : ℝ) := (τ + 4*mist)*w


namespace Sound
variable {a b r} (h : r.Sound a b)
include h

lemma auxiliary (s : Span B) :
    bank s a b aux ≤ s.sp _ (r.cone (bell w)) := by
  refine iSup_le fun q => s.mono _ (h.launch _ q.nd (mul_lt_mul_of_pos_right ?_ h.pos))
  have d : q.d ≤ 1 := by
    linarith [q.sum,q.nh,show aux < 1 by norm_num [aux,τ]]
  have z : aux = τ+mist := rfl
  linarith [q.sum,mul_le_mul_of_nonneg_left d mist_pos.le,mist_pos]


lemma full : r.geo.age r.geo.L = ⊤ :=
  top_le_iff.mp (h.age.ge.trans (r.geo.mono
    ((mul_le_of_le_one_left h.pos.le (by norm_num [mist,τ])).trans h.fast)))

lemma cone_eq (e) : r.cone e = r.mate.freeze r.geo.freq 1 e := by
  apply le_antisymm
  · refine r.m.cut_le r.v (fun u n P o y z q => ?_)
    let v := min (u/r.geo.L) 1
    have hv : v ∈ Set.Icc 0 1 := ⟨le_min (div_nonneg n r.geo.pos.le) zero_le_one,min_le_right ..⟩
    have eq : r.geo.L * (u/r.geo.L) = u := mul_div_cancel₀ _ r.geo.pos.ne'
    have le : r.geo.L*v ≤ u := (mul_le_mul_of_nonneg_left (min_le_left ..) r.geo.pos.le).trans eq.le
    have top : r.geo.age u ≤ r.geo.box r.geo.freq v := by
      simp only [BaseGeo.box,Line.bin_full,lit_top,inf_top_eq]
      unfold v
      rcases min_choice (u/r.geo.L) 1 with f|f
      · rw [f,eq]
      rw [f,mul_one,h.full]
      exact le_top
    have lt : r.geo.L*(v+y ())+z < e := by
      simp only [Loom.tax,Fintype.sum_unique] at q
      linarith only [q,le]
    refine le_trans ?_ (r.mate.freeze_tile hv ⟨_,o ()⟩ lt)
    rw [h.solo,mate,Loom.singlePair,alloy_tile]
    exact Sb.tensor_mono (inf_le_inf (iInf_le _ ()) top) le_rfl
  refine r.mate.freeze_le (fun u n P y z lt => ?_)
  have q : r.geo.L*u + r.v.tax (fun _ => y) + z < e := by
    simpa [Loom.tax,mul_add,BaseGeo.L] using lt
  refine le_trans ?_ (r.m.add_cut r.v (mul_nonneg r.geo.pos.le n.1)
    (P:=fun _ => P.s) (fun _ => P.finite) q)
  rw [h.solo,mate,Loom.singlePair,alloy_tile]
  exact Sb.tensor_mono (inf_le_inf (le_iInf fun | () => le_rfl) inf_le_left) le_rfl

lemma cone_keeps (p x e) :
    (r.mate.reel.weight p x).Keeps (r.cone e) := by
  rw [h.cone_eq]
  exact h.sharp.keeps le_rfl zero_le_one ..

lemma thin (s : Span B) :
    rk (s.sp _ (r.cone (bell w))) ≤ (2*τ+20*τ^2)*(s.time*(X.rank*Y.rank)) := by
  rw [Span.size,mul_left_comm _ s.time,h.cone_eq]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right ..)
  have age0 : r.geo'.age 0 = ⊥ := h.sharp.zero
  have box0 : r.geo'.box r.geo.freq 0 = ⊥ := by rw [BaseGeo.box,mul_zero,age0,bot_inf_eq]
  have box1 : r.geo'.box r.geo.freq 1 = ⊤ := by
    rw [geo',alloy_box,BaseGeo.box,mul_one,h.full,Line.bin_full,lit_top,inf_top_eq,map_top]
  have zero : r.mate.freeze r.geo.freq 0 (bell w) = ⊥ :=
    le_bot_iff.mp (r.mate.freeze_box.trans box0.le)
  have A : r.mate.A r.geo.freq = r.geo.L := by
    have : r.mate.v.w = 1 := h.single
    rw [Mate.A,this,mul_one]; rfl
  have C : r.mate.h.w = w := h.broad
  have ok : bell w ∈ Set.Icc 0 (r.mate.limit r.geo.freq) := by
    have k : bell w ≤ w := mul_le_of_le_one_left h.pos.le (by norm_num [τ,mist])
    rw [Mate.limit,A,C]
    exact ⟨mul_nonneg (by norm_num [τ,mist]) h.pos.le,le_min (k.trans h.fast) k⟩
  have lt := r.mate.upper (i:=r.geo.freq) (a:=⟨0,1,zero_le_one⟩) (t:=bell w)
    h.sharp le_rfl le_rfl ok (by simp)
  dsimp only [Mate.increment,BaseGeo.mass] at lt
  rw [zero,box0,box1,rk_bot,sub_zero,sub_zero,
    ← mul_assoc,show rk (⊤ : (X.tensor Y).Cut) = X.rank*Y.rank from
      (Sb.rk_top _).trans (B.R.rank_tensor ..)] at lt
  refine lt.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg h.fresh.le h.rich.le))
  rw [Mate.fraction,Mate.extent,A,C,h.lo]
  have x : (r.geo.L+w-bell w)/w ≤ 2 := by
    apply (div_le_iff₀ h.pos).mpr
    unfold bell
    have : mist*w ≤ (τ+4*mist)*w := mul_le_mul_of_nonneg_right (by norm_num [mist,τ]) h.pos.le
    linarith only [this,h.hi]
  calc
    _ = (r.geo.L+w-bell w)/w * (τ+4*mist) := by
      change r.geo.L/w * _ = _
      unfold bell; field_simp [h.pos.ne',r.geo.pos.ne']
    _ ≤ 2 * (τ+4*mist) := mul_le_mul_of_nonneg_right x (by norm_num [mist,τ])
    _ ≤ _ := by norm_num [mist,τ]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Rapids.Sound

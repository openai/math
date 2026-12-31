module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite.Ride

/-!
# Harvest probe: recovering budget for energy loss

At a prime where the payload's reading has depth Z, interpolate
with a free tile (depth Z) via profile blend. Compare to a
larger payload with reduced threshold, using the cold slope
and the nondecreasing deficit along that ray. Thus we sell a
cold drop once again.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
open Real (log)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

private lemma arc_average {p : Nat.Primes} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {u a m b : Raster V L}
    (h : ∀ σ, Pad.Arc t (m σ) (a σ) (b σ))
    (free : ∀ i, (View.mk p i).Free u a)
    (hu : ∀ σ, (u σ).Nice) (hm : ∀ σ, (m σ).Nice) (hb : ∀ σ, (b σ).Nice) :
    Reaches through (fun σ => (1-t)*(u σ).avg p + t*(b σ).avg p - (m σ).avg p) 0 := by
  intro ε he
  filter_upwards [View.uniform_gap p free _ he] with σ hu'
  let l := V.B.mean p
  have k : (m σ).avg p ≤ (1-t)*((u σ).avg p + ε) + t*(b σ).avg p := by
    rw [Pad.avg,Pad.avg,Pad.avg,← l.const ε, ← Mean.add, ← Mean.const_mul,
      ← Mean.const_mul, ← Mean.add]
    refine l.mono ((hm σ).bounded p)
      (((HasBound.const _).mul (((hu σ).bounded p).add (HasBound.const _))).add
       ((HasBound.const _).mul ((hb σ).bounded p))) (fun i => ?_)

    have q : ((a σ).pack p i).price ≤ ((u σ).pack p i).price + ε := by
      simpa [Pad.pack] using Probe.price_mono (hu' (i,i,0))
    rw [← EReal.coe_le_coe_iff, EReal.coe_add,EReal.coe_mul,EReal.coe_add,EReal.coe_mul,
      ← (hm σ).sample_eq, ← (hu σ).sample_eq, ← (hb σ).sample_eq]
    exact ((h σ).bow.sample ht p i).trans (add_le_add (mul_le_mul_of_nonneg_left q
      (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht.2))) le_rfl)
  linarith [mul_nonneg ht.1 he.le]


variable {A : Stack V L} {c : ℝ} {n : ℕ}

/-- If m can be interpolated at δ between free and point
1/δ on a ray, then the hot rise is at most the cold rise
for the ray at 1. -/
private lemma interpolate {p} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (k : Budget A c) {P : Piece V L} (f : Fits A P n)
    {a m : Raster V L} (hm : ∀ σ, (m σ).Nice)
    (h : ∀ σ, Pad.Arc δ (m σ) (a σ) (fitted A P σ δ⁻¹))
    (free : ∀ i, (View.mk p i).Free (plate A) a) :
    Reaches through (fun σ =>
      (fitted A P σ 1).rate - (A σ 0).rate - ((m σ).avg p - (A σ 0).avg p)) 0 := by
  obtain ⟨e,he⟩ := f.exists_slope k.sound
  have hi : 0 ≤ δ⁻¹ := by positivity
  have hs := Reaches.of_tendsto ((he _ zero_le_one).sub ((he _ hi).const_mul δ))
  rw [one_mul, mul_inv_cancel_left₀ hd.ne',sub_self] at hs
  have hl := f.deficit k p (le_refl 0) hi
  simp only [f.zero,Pad.loss] at hl
  have ha := arc_average ⟨hd.le,hd'⟩ h free (k.sound.base) hm (fun _ => f.nice k.sound ..)
  simp only [plate] at ha
  intro ε he
  have he' : 0 < ε/3 := by positivity
  filter_upwards [hs _ he',hl _ he',ha _ he'] with σ u v w
  linear_combination u + δ*v + w + ε/3*hd'


namespace Kite

variable [SaveAPI] {I X : Type} [Fintype I] [Finite X]
  (k : Kite I X) (x : L → X)

/-- A tile depth on every sensor's band. -/
def patch (Z : ℝ) : Pad V L :=
  ⨆ i, chisel k.P 1 x (k.y i) (tile k.pole (k.band i).a (k.band i).b Z) 0

private lemma arc_patch {Z δ : ℝ} (hd : 0 < δ)
    {r : I → ℝ} (hr : ∀ i, r i ≤ (1-δ)*Z) (t : ℝ) :
    Pad.Arc δ (k.mast x 0 t) (k.patch (V := V) x Z)
      (k.ray x t (-r) δ⁻¹) := by
  apply Pad.Arc.iSup
  intro i
  convert! chisel_arc δ 0 0 (depth_tile _ _ _ _) (k.depth _ _ _) (k.depth _ _ _)
    (fun h => .of_forall ?_) using 2
  · simp
  · intro q
    rcases le_or_gt (k.form t 0 i q) 0 with hq | hq
    · exact hq.trans (add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (posPart_nonneg _))
        (mul_nonneg hd.le (posPart_nonneg _)))
    have hm := ((k.band i).tent_pos ..).mp (k.positive le_rfl hq)
    rw [tile_on ⟨(k.band i).ha.trans hm.1,hm.1,hm.2⟩]
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (le_posPart _) (sub_nonneg.mpr h.2))
      (mul_le_mul_of_nonneg_left (le_posPart _) hd.le))
    rw [scaled,posPart_eq_self.mpr (by positivity : 0 ≤ δ⁻¹),mul_inv_cancel_left₀ hd.ne']
    simp only [form, Pi.zero_apply,Pi.neg_apply]
    linarith [hr i]

variable [Nonempty L]

/-- Available depth on each sensor band. -/
def Bathed (w : View V) (s : Raster V L) (Z : ℝ) :=
  ∀ i q, q ∈ inside k.pole (k.band i).a (k.band i).b →
    w.Deep s (w.beam k.P 1) q Z (k.y i ∘ x)



private lemma patch_free {Z} {w : View V} {s : Raster V L}
    (hx : w.Home s (info x)) (h : k.Bathed x w s Z) :
    w.Free s (still (k.patch x Z)) := by
  let f (i : I) : Pad V L :=
    chisel k.P 1 x (k.y i) (tile k.pole (k.band i).a (k.band i).b Z) 0
  have hf (i) : w.Free s (still (f i)) := by
    rw [View.chisel_deep_iff (cheap_tile (k.band i).ha ..) hx]
    refine .of_forall fun q => ?_
    by_cases hm : q ∈ inside k.pole (k.band i).a (k.band i).b
    · rw [tile_on hm]
      exact h i q hm
    · rw [tile_off hm]
      exact View.deep_nonpos (hx.comp _) le_rfl
  rw [show still (k.patch (V := V) x Z) = ⨆ i, still (f i) from by
    funext; erw [iSup_apply]; rfl]
  have := View.Covers.iSup hf
  rw [finsum_zero] at this
  exact this


variable {b : Post} (cost : Budget A c) (f : Fresh A b n)
  {p : Nat.Primes} {Z : ℝ}
  (h : ∀ i, k.Bathed x (View.mk p i) (focus A b.clock) Z)
include cost f h

private lemma cool (land : k.P.F ∈ V.fields) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    {r : I → ℝ} (hr : 0 ≤ r) (hr' : ∀ i, r i ≤ (1-δ)*Z)
    (pin : Pin A b (info x)) :
    Reaches through (fun σ =>
      (append A b (k.mast x (-r)) n σ 0).rate - (A σ 0).rate -
        ((append A b (k.mast x 0) n σ 0).avg p - (A σ 0).avg p)) 0 := by
  apply Reaches.fresh (F := fun σ t =>
    (fitted A (deliver b (k.mast x (-r))) σ t).rate - (A σ 0).rate -
      ((fitted A (deliver b (k.mast x 0)) σ t).avg p - (A σ 0).avg p)) n
  · intro σ τ e
    simp [fitted,deliver,f.stack e,f.time e]
  refine .of_forall fun t => ?_
  let a : Raster V L := plate A ⊔ (still (k.patch x Z)).vert b.clock.read
  have arc (σ) :
      Pad.Arc δ (fitted A (deliver b (k.mast x 0)) σ t) (a σ)
        (fitted A (deliver b (k.ray x t (-r))) σ δ⁻¹) :=
    (Pad.arc_const _ _).sup ((k.arc_patch x hd hr' t).vert (by ring))

  simpa only [fitted,deliver,k.ray_one] using interpolate hd hd' cost
    ((k.safe_ray x land t (neg_nonpos.mpr hr)).fits pin f)
    (fun _ => ((k.safe x land).fits pin f).nice cost.sound _ _) arc
    (fun i => (((View.mk p i).covers_vert_iff ..).mpr
      (k.patch_free x pin.home (h i))).keep)


/-- Deficit increase at a bathed prime proportional to energy loss. -/
lemma rebate (land : k.P.F ∈ V.fields) {e D} (hb : b.pole = k.pole) (actor : Ready A {⟨b,info x,e⟩})
    (hd : 0 ≤ D) (hz : ∀ i, D*(k.band i).b ≤ Z) :
    let B := append A b (k.mast x 0) n
    Reaches through (fun σ => (B σ 0).loss p - (A σ 0).loss p)
      (D * (e - energy B b (info x))) := by
  intro B ε he
  let g (δ : ℝ) := (1-δ) * D * (e - energy B b (info x))
  have hc : Tendsto g (𝓝[>] 0) (𝓝 (D * (e - energy B b (info x)))) := by
    have h : Continuous g := by unfold g; fun_prop
    simpa [g] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨δ,hg,hδ,hδ'⟩ := ((Reaches.of_tendsto hc _ (half_pos he)).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  let D' := (1-δ)*D
  let r i := D' * (k.band i).b
  have hh : 0 ≤ 1-δ := sub_nonneg.mpr hδ'
  have hd' : 0 ≤ D' := mul_nonneg hh hd
  have hr : 0 ≤ r := fun i => mul_nonneg hd' (k.band i).hb.le

  have hr' (i) : r i ≤ (1-δ)*Z := by
    unfold r D'; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz i) hh
  have h' :=
    ((k.free_move x land actor.sound hb hd' (r := r) (fun _ => le_rfl)).effect
      (k.safe x land) hd' actor f).add (k.cool x cost f h land hδ hδ' hr hr' actor.pin)
  filter_upwards [h' _ (half_pos he)] with σ hσ
  dsimp only [Pad.loss,D',B,g] at *
  linarith

end Kite

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

variable [SaveAPI] [Nonempty L] {T : Teller V} {b : Post}
variable {I X : Type} [Fintype I] [Finite X] {x : L → X} {k : Kite I X}

omit [SaveAPI] [Nonempty L] in
lemma Kite.stamp (k : Kite I X) (land : k.P.F ∈ V.fields)
    {W} (sm : k.Small W) :
    Stamp (V:=V) b (info x) (k.mast x 0) (k.smallFee W 1) := by
  intro m n hn hb
  apply Ink.rod
  filter_upwards [hb,TailClock.exists_slot hn]
  rintro l ⟨d,eq⟩ ⟨j,rfl⟩
  let g (i : I) : Pennant V (Fin (l+1)) L :=
    ⟨V.ap,k.pole,k.band i,j,k.P,land,X,x,k.y i,W i,sm.1 i,
      fun e z => by simpa [Kite.ink] using sm.2 i z (e.comp k.P.color.symm.toRingEquiv.toRingHom)⟩
  refine ⟨⟨V.ap,0,d,info x,Finset.univ.toList.map g,by simp [g]⟩,le_rfl,?_,?_⟩
  swap
  · intro σ
    unfold Rod.board
    have hz := k.axial (V := V) x 0 (σ (slot m j))
    have u := Pad.vert_mono hz (d (σ ∘ slot m))
    rw [vert_axis,zero_add] at u
    simp only [← Multiset.map_coe,Finset.coe_toList,Multiset.map_map,
      ← Finset.sup_def,Finset.sup_eq_iSup]
    simp [Rod.site,deliver,← eq,Apt.site,g]
    refine (congrArg (_ ⊔ ·) ?_).trans (sup_eq_right.mpr u)
    unfold Kite.mast
    rw [Pad.vert_iSup]
    unfold Ordinary.Tent.raw chisel Kite.form
    simp [Pennant.tent]
  simp only [Rod.cost,List.map_map,Finset.sum_map_toList]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := (k.band i).ha
  simp [g,Pennant.cost,Band.breadth]
  field_simp
  have h : log 7 ≤ log (4 * 2) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (x := 4) (by norm_num),
    Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]

/-- Use a probe, rebate by summing deficit increase at indicated primes.
Result: new tags in addition to any inscriptions retained by journey. -/
lemma Till.probe (land : k.P.F ∈ V.fields) {d : Clock} (p : Till T A ⟨d,k.pole⟩ (info x) c)
    {W} (small : k.Small W) (F : Finset Nat.Primes) (Z D : Nat.Primes → ℝ)
    (hd : ∀ q ∈ F, 0 ≤ D q)
    (hz : ∀ q ∈ F, ∀ i, D q * (k.band i).b ≤ Z q)
    (bath : ∀ q ∈ F, ∀ i, k.Bathed x (View.mk q i) (focus A d) (Z q)) :
    ∃ B d',
      Journey A ⟨d,k.pole⟩ B ⟨d',k.pole⟩ (info x) ∧
      (∀ i (w : View V), w.Tag (focus B d') k.P k.pole (k.band i).a (k.band i).b
        1 (k.y i ∘ x)) ∧
      Till T B ⟨d',k.pole⟩ (info x)
        (c + k.smallFee W 1 - (∑ q ∈ F, D q) *
          (energy A ⟨d,k.pole⟩ (info x) - energy B ⟨d',k.pole⟩ (info x))) := by
  let b : Post := ⟨d,k.pole⟩
  obtain ⟨m,_,_,_,U,c',cost,r,ok,u,g⟩ := p.hide
  obtain ⟨n,⟨f,r'⟩,hn⟩ := (((p.sound.fresh b).and
    (r.append (k.safe x land))).and (eventually_ge_atTop m)).exists

  let A' := append A b (k.mast x 0) n
  let loss := energy A b (info x) - energy A' b (info x)
  have budget := cost.attach_gain ((k.postage x land small).afford p.pin f p.sound)
    ((k.stamp land small _ _ hn ok.1).reads ok.2) F
    (fun q => D q * loss)
    (fun q hq => k.rebate x cost.budget f (bath q hq) land rfl p.ready (hd q hq) (hz q hq))
  rw [← Finset.sum_mul] at budget
  have hide : Hide T A' b (info x)
      (c + k.smallFee W 1 - (∑ q ∈ F, D q) * loss) := by
    refine ⟨_,_,_,_,U,_,budget,r',ok,u,?_⟩
    rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
    exact g.more le_append
  obtain ⟨B,d',t,j,e⟩ := hide.activate
  refine ⟨B,d',((k.safe x land).journey p.pin f p.sound).trans j,
    fun i => j.keeps.tag (y := k.y i ∘ x)
      ((info_le ..).mpr (fun _ _ => congrArg _)) (fun w => k.tag x A b n w i), ?_⟩
  rw [e]
  exact t

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

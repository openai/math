module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Reverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Slant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Forecast.Exposure

/-!
# Assembly of the Prism
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

/-! ## Entry cost for narrow sectors -/

namespace BSD.P4.Ribbon.Speed

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth RCat Atlantic G Rays Log Filter Topology

variable {C : Context} {I : Type} {u v m : I → ℝ} {X : I → Ribbon}
  {hx : Speed C u v X}
  {p : I → Place ℚ} {x y : I → ℤ}

open RankCat
variable {f : hx.Arrows} {s : I → Times}

lemma Quick.onTime (q : hx.Quick m s)
    (hs : ∀ i, IsSector (X i).star.face (s i))
    (pure : ∀ i, (hx.valid i).Pure (s i) (f i)) : hx.OnTime m f :=
  let ⟨_,w,_,t⟩ := q
  t.congr fun i => (w i).unique (pure i) (hs i)

section
variable {L W a b z : I → ℝ}
    (t : hx.OnTime 0 f)
    (pure : ∀ i, (hx.valid i).Pure (s i) (f i))
    (ha : ∀ i, a i ∈ (X i).star.face)
    (hb : ∀ i, b i ∈ (X i).star.face)
    (ne : ∀ i, a i ≠ b i)
    (n : ∀ i, 0 ≤ L i)
    (mw : Moderate u W)
    (k : ∀ i, ∀ t ∈ (X i).times, t ∈ s i →
      |t (a i) - t (b i) - z i| ≤ W i * Real.exp (-L i))
    (mp : Moderate u (fun i => (p i).sizeR))
    (mx : Moderate u (fun i => x i))
    (my : Moderate u (fun i => y i))
include t pure ha hb ne n mw k mp mx my

/-- Direct estimate when narrowness is moderate (from slab). -/
private lemma narrow (ml : Moderate u L) :
    Relief u L (fun i => rk (((f i).localMap (p i)) (y i) (x i))) := by
  obtain ⟨c,h⟩ := t
  have mn : Moderate u (fun i => (⌈L i⌉₊:ℝ)) :=
    (ml.add (.const _ 1)).of_le' fun i => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.ceil_lt_add_one (n i)).le
  obtain ⟨_,_,_,e,_,mb,_,_,d⟩ := h.sample (.const ..) mn mp mx my
  let r i := Real.exp (-L i) * |W i|
  have dr : Relief u L r := (Relief.of_exp (fun _ => le_rfl)).mul mw.abs
    (fun _ => abs_nonneg _)
  have g := hx.relief_slab ha hb ne dr (fun i => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
    mb d.high (d.error.shift fun _ => Nat.le_ceil _) (c:=z) (by
      intro i Y hy g pos outside
      rw [← pre_act,((pure i).reflects _).no hy g pos,map_zero]
      intro t' ht mem
      have k' := k _ t' (g.times ht) mem
      have e' : |t' (a i) - t' (b i) - z i| ≤ r i :=
        k'.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _))
      rw [abs_le] at e'
      rcases outside with d|d
      · linarith only [e'.1,show t' (a i) - t' (b i) < z i - r i from d ht]
      · linarith only [e'.2,show z i + r i < t' (a i) - t' (b i) from d ht])
  refine (g.add (e.shift fun _ => Nat.le_ceil _)).of_le fun i => ?_

  rw [← Point.total_of_core (T:=C.tame) (r:=.L), ← h.records_rule i rfl,
    ← total_localAt (p i), ← Point.total_neg (_ - _)]
  refine le_trans ?_ (add_le_add (Point.total_post _
    (((hx.valid i).atl.LA (p i)).πCore (y i))) le_rfl)
  refine le_trans ?_ (Point.total_add ..)
  rw [neg_sub,add_sub_cancel]

/-- Test with cost raised to make narrowness moderate; absorb. -/
private lemma narrow' {θ : ℝ} (lt : θ < 1) :
    Relief u (fun i => θ * L i)
      (fun i => rk (((f i).localMap (p i)) (y i) (x i))) := by
  let D i := (1-θ) * L i
  let w i := |u i| + Bound.ell (D i)
  have b : Poly w u := (Poly.refl _).of_le' fun _ =>
    le_add_of_nonneg_right (ell_nonneg _)
  have md : Moderate w D := (Poly.refl _).of_le' fun _ =>
    (abs_of_nonneg (ell_nonneg _)).le.trans (le_add_of_nonneg_left (abs_nonneg _))
  have ml : Moderate w L := ((Moderate.const _ (1-θ)⁻¹).mul md).congr fun i => by
    rw [← mul_assoc, inv_mul_cancel₀ (by linarith : 1-θ ≠ 0),one_mul]
  obtain ⟨P,r⟩ := narrow (t.test id b) pure ha hb ne n (mw.mono b) k (mp.mono b)
    (mx.mono b) (my.mono b) ml
  obtain ⟨Q,e⟩ := Relief.absorb P
  refine ⟨Q,fun i => (r i).trans (Real.exp_le_exp.mpr ?_)⟩
  have nn : 0 ≤ D i := mul_nonneg (by linarith) (n i)
  specialize e _ (abs_nonneg (u i)) _ nn
  rw [abs_of_nonneg (show 0 ≤ w i by unfold w; positivity)]
  beta_reduce
  unfold w
  unfold D at *
  linarith

/-- Interpolate with far-entry bound. -/
lemma OnTime.shutter {θ : ℝ} (lt : θ < 1) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      rk (((f i).localMap (p i)) (y i) (x i)) ≤
        Real.exp (P |u i| - θ * L i - max ((x i : ℝ) - y i) 0 / rate (v i) K) := by
  obtain ⟨r,hr,g⟩ : ∃ r, 0 < r ∧ max θ 0 + r < 1 := by
    obtain ⟨_,l,u⟩ := exists_between (max_lt lt zero_lt_one)
    exact ⟨_,sub_pos.mpr l,by rwa [add_sub_cancel]⟩
  obtain ⟨Q,short⟩ := narrow' t pure ha hb ne n mw k mp mx my g
  obtain ⟨c,hc,h⟩ := t.exists_nonneg
  obtain ⟨P,deep⟩ := h.decay (.const ..) mp mx my hc
  obtain ⟨K,_,b⟩ := le_rate ((rate_expLin v c).mul (.const _ r⁻¹))
  refine ⟨K,P+Q+Growth.const (r*2),fun i => ?_⟩
  specialize deep i
  specialize short i
  beta_reduce at short
  dsimp only [Forecast.gap] at deep
  rw [Pi.zero_apply,abs_zero,sub_zero,h.records_rule i rfl,Point.total_of_core] at deep
  rw [Growth.add_apply,Growth.add_apply,Growth.const_apply,abs_of_nonneg (by positivity : 0 ≤ r*2)]
  let Δ := max ((x i:ℝ)-y i) 0 / rate (v i) c
  have gain : max ((x i:ℝ)-y i) 0 / rate (v i) K ≤ r*Δ := by
    rw [mul_comm r]
    unfold Δ
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (rate_pos ..) (rate_pos ..),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
    exact (div_le_iff₀' hr).mp (by rw [div_eq_mul_inv]; exact b i)
  have θL := mul_le_mul_of_nonneg_right (le_max_left θ 0) (n i)
  rcases le_or_gt Δ (max 2 (L i)) with w|w
  · have hΔ : Δ ≤ 2 + L i := w.trans (max_le (by linarith [n i]) (by linarith))
    refine short.trans (Real.exp_le_exp.mpr ?_)
    linarith only [gain, θL, P.nonneg |u i|, mul_le_mul_of_nonneg_left hΔ hr.le]
  obtain ⟨w,l⟩ := max_lt_iff.mp w
  refine (deep.resolve_left w.not_ge).trans (Real.exp_le_exp.mpr ?_)
  have θΔ := mul_le_mul_of_nonneg_left l.le (le_max_right θ 0)
  have rΔ := mul_le_mul_of_nonneg_right g.le (show 0 ≤ Δ by linarith)
  unfold Δ at *
  linarith only [θL,θΔ,rΔ,hr,gain,Q.nonneg |u i|]

end
end BSD.P4.Ribbon.Speed

/-! ## Assembly -/

namespace BSD.P4.Ribbon


open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic G Rays Log


open Time Topology Filter

namespace Speed

variable {v : I → ℝ} {X : I → Ribbon} (hx : Speed C u v X)

lemma quick_urge {s : I → Times} {f : hx.Arrows}
    (hs : ∀ i, IsSector (X i).star.face (s i)) (p : ∀ i, (hx.valid i).Pure (s i) (f i))
    {m : I → ℝ} (q : hx.Quick m s) (mm : Moderate u m) (nn : ∀ i, 0 ≤ m i) :
    Pressure u v m f := by
  obtain ⟨_,t⟩ := q.onTime hs p
  exact t.press (fun _ => rfl) mm nn

lemma quick_pressure {s : I → Times} {f : hx.Arrows}
    (hs : ∀ i, IntervalSector (X i).star.face (s i)) (p : ∀ i, (hx.valid i).Pure (s i) (f i)) :
    Pressure u v 0 f :=
  hx.quick_urge (fun i => (hs i).isSector) p (hx.quick_interval hs)
    (.const ..) (fun _ => le_rfl)

lemma quick_shutter {s : I → Times} {f : hx.Arrows} (pure : ∀ i, (hx.valid i).Pure (s i) (f i))
    (hs : ∀ i, IntervalSector (X i).star.face (s i))
    {a b : I → ℝ} (ha : ∀ i, a i ∈ (X i).star.face) (hb : ∀ i, b i ∈ (X i).star.face)
    (ne : ∀ i, a i ≠ b i) {d W c : I → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hw : Moderate u W)
    (e : ∀ i, ∀ t ∈ (X i).times, t ∈ s i →
      |t (a i) - t (b i) - c i| ≤ W i * Real.exp (-d i))
    {p : I → Place ℚ} (hp : Moderate u (fun i => (p i).sizeR))
    {x y : I → ℤ} (mx : Moderate u (fun i => x i)) (my : Moderate u (fun i => y i))
    {θ : ℝ} (hθ : θ < 1) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      RankCat.rk (((f i).localMap (p i)) (y i) (x i)) ≤
        Real.exp (P |u i| - θ * d i - max ((x i : ℝ) - y i) 0 / rate (v i) K) := by
  exact ((hx.quick_interval hs).onTime (fun i => (hs i).isSector) pure).shutter
    pure ha hb ne hd hw e hp mx my hθ

end Speed

namespace Valid
variable {X : Ribbon} (hx : X.Valid C)

lemma gloss : hx.Gloss := by
  apply hx.gloss_induction
  intro i hi j hj a
  obtain ⟨f,p,g,_⟩ := (Speed.fixed hx).quick_interval (fun _ : Unit => .le hi hj a)
  exact ⟨_,p (),g ()⟩

lemma guard_pure {s : Times} {f : hx.atl ⟶ hx.atl}
    (p : IsSector X.star.face s → hx.Pure s f)
    (z : ¬ IsSector X.star.face s → f = 0) : hx.Guarded f := by
  by_cases hs : IsSector X.star.face s
  · rw [← hx.gloss.eq hs (p hs)]
    exact hx.gloss.guarded _
  · rw [z hs]
    exact .zero _

lemma slab_fades {a b} (ha : a ∈ X.star.face) (hb : b ∈ X.star.face)
    (ne : a ≠ b) (z : ℝ) {f : ℝ → (hx.atl ⟶ hx.atl)}
    (p : ∀ ε, hx.Pure (slab a b z ε) (f ε)) :
    Atlantic.Fades (𝓝[>] 0) f := by
  have h := Speed.fixed (I:=ℝ) hx
  have s ε : IntervalSector X.star.face (slab a b z ε) := .Icc ha hb _ _
  have m : Atlantic.Uniform f := by
    refine (h.quick_pressure s p).uniform X.reef ?_
    rintro ε (q|_) e _
    · exact (p ε).strict (hx.off_reef.mp e) (s ε).isSector
    · exact (e hx.infinite_mem_reef).elim
  refine ⟨m, fun v => ⟨m.atPlace _, fun y x => ?_⟩⟩
  let θ : ℝ := 1/2
  let r (d : ℝ) := Real.exp (-|d|)
  obtain ⟨K,P,g⟩ := h.quick_shutter (fun d => p (r d)) (fun d => s (r d))
    (fun _ => ha) (fun _ => hb) (fun _ => ne) (fun d => abs_nonneg d) (.const _ 1)
    (c:=fun _ => z)
    (fun d t _ ht => by
      rw [one_mul,abs_le]
      constructor
      · linarith [show z - Real.exp (-|d|) ≤ t a - t b from ht.1]
      · linarith [show t a - t b ≤ z + Real.exp (-|d|) from ht.2])
    (p:=fun _ => v) (.const ..) (x:=fun _ => x) (.const ..) (y:=fun _ => y) (.const ..)
    (show θ < 1 by norm_num [θ])
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have l := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have k : Tendsto (fun ε => P |0| - θ * (-Real.log ε)) (𝓝[>] 0) atBot := by
    refine tendsto_atBot.mpr (fun b => ?_)
    filter_upwards [(l.const_mul_atTop (show 0 < θ by norm_num [θ])).eventually
      (eventually_ge_atTop (P |0|-b))] with ε nn
    exact sub_le_comm.mp nn
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (Real.tendsto_exp_atBot.comp k)
  filter_upwards [self_mem_nhdsWithin, l.eventually (eventually_ge_atTop (0:ℝ))] with ε pos nn
  have b := g (-Real.log ε)
  unfold r at b
  change 0 ≤ -Real.log ε at nn
  change 0 < ε at pos
  rw [abs_of_nonneg nn,neg_neg,Real.exp_log pos] at b
  exact b.trans (Real.exp_le_exp.mpr
    (sub_le_self _ (div_nonneg (le_max_right ..) (rate_pos ..).le)))

lemma free_image (v) : (hx.gloss.proj.image (atPlace C v)).Free := by
  intro Y a ha b hb ne z f e
  have h := hx.slab_fades ha hb ne z (fun _ => hx.gloss.pure (.Icc ha hb _ _))
  refine (RCat.Fades.const_iff (L:=𝓝[>] (0:ℝ)) f).mp ⟨.const _, fun y x => ?_⟩
  refine (((h.place v).pre (.const f)).entry y x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε pos
  exact congrArg (fun g => g y x) (e ε pos)

end Valid

lemma assembled (C) : Nonempty (Prism C) :=
  ⟨{ proj hx := hx.gloss.proj
     back hx hy _ g := hx.gloss.back hy g.restores
     junk hx := hx.gloss.junk
     supported hx := hx.gloss.supported
     local_free hx := hx.free_image
     strict hx _ hp := hx.gloss.strict hp
     natural hx hy g _ hs := (hx.gloss.pure hs).trim (hy.gloss.pure (g.face ▸ hs)) hs g
     back_strict hx hy _ g _ hp k :=
       (hx.gloss.back_allows hy g.restores).mpr (hx.gloss.strict hp _ k)
     forward hx hy _ g := hx.gloss.forward hy g.restores
     backward hx hy _ g := hx.gloss.backward hy g.restores hy.gloss
     backed hx hy _ g := hx.gloss.backed hy g.restores }⟩

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer

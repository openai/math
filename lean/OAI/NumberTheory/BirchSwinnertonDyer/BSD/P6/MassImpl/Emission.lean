module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.MassImpl.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Decays.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Price operator emissions throughout a translated parabolic region

* Rapid PM matrices give nuclear series.
* Conjugate by any bounded level change.
* On such a translate, use bounds at adjusted output levels.
  Can pay for restoration; far enough, it's free.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Det BSD.P3.Jensen BSD.P3.Potential
open BSD.Bound Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace BSD.P6.MassImpl

universe u₀

variable {P : Probe.{u₀}} [P.Saturated] {X Y : RList} {I : Type*}

omit [P.Saturated] in
private lemma poly_rank (Y : RList) (u : I → ℝ) {W : I → Ban ℂ P}
    {r : ℝ} (hr : ∀ i, (W i).rank ≤ ENNReal.ofReal r) :
    PolyRank Ban.rank u (fun i => Y.seq (W i)) := by
  obtain ⟨g,hg⟩ := Y.count_r.poly
  refine ⟨g * Growth.const r, fun i h hh => ?_⟩
  let B := (Y.count_r.fin ⌊h⌋₊).toFinset
  have mem (x : Y) : x ∈ B ↔ |((Y.r x : ℤ) : ℝ)| ≤ h := by
    simp [B, Nat.le_floor_iff hh]
  have hc : (B.card : ℝ) ≤ g (|u i|+h) := by
    have hc := hg ⌊h⌋₊
    dsimp only at hc
    rw [Set.ncard_eq_toFinset_card _ (Y.count_r.fin _),
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hc
    exact hc.trans (g.mono ((Nat.floor_le hh).trans (le_add_of_nonneg_left (abs_nonneg _))))
  change (∑' x : Y, if |((Y.r x : ℤ):ℝ)| ≤ h then (W i).rank else 0) ≤ _
  rw [tsum_eq_sum (s := B), Growth.mul_apply, Growth.const_apply,
    ENNReal.ofReal_mul (g.nonneg _)]
  · refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal r)
      (fun x hx => by rw [_root_.ite_eq_left ((mem x).mp hx)]; exact hr i)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc)
      (ENNReal.ofReal_le_ofReal (le_abs_self _))
  · exact fun x hx => _root_.ite_eq_right (fun h => hx ((mem x).mpr h))

lemma nSeries {W : Ban ℂ P} {f : RM W X Y} (hf : f.Rapid) (hr : W.rank ≠ ⊤) :
    NSeries f.operator := by
  have hy : PolyRank Ban.rank (fun _ : Unit => 0) (fun _ => (Y.seq W).formal.base) :=
    poly_rank Y _ (fun _ => (ENNReal.ofReal_toReal hr).ge)
  rw [hf.operator_eq]
  exact hf.decays.nSeries Ban.shrinkRank_id_le hy

private lemma pay (A : DSeq (Ban ℂ P)) {p q : A.ι → ℝ} {B} (h : ∀ i, p i - q i ≤ B) :
    ∃ f, Emits (Mat.id A) p q f ∧
      ocost f B = 0 ∧ ocost f 0 ≤ ∑' i, ocost (𝟙 (A.obj i)) (-(p i - q i)) := by
  let g i := Real.exp (p i - q i) • 𝟙 (A.obj i)
  have he (i) : ocost (g i) B = 0 := by
    refine nonpos_iff_eq_zero.mp ((ocost_smul _ _ ?_).trans (ocost_id _ le_rfl).le)
    simpa [abs_of_pos (Real.exp_pos _)] using h i
  have hg : Ban.CanMapPi g :=
    (Ban.canMapPi_iff _).mpr ⟨B, by simp [he]⟩
  refine ⟨Ban.bmapPi g hg, .id_of q (fun i => ?_), ?_, ?_⟩
  · change Ban.bmapPi g hg ≫ (Real.exp (q i) • Ban.bπ A.obj i) = Real.exp (p i) • Ban.bπ A.obj i
    rw [Linear.comp_smul, Ban.bmapPi_bπ]
    unfold g
    rw [Linear.comp_smul, Category.comp_id, smul_smul, ← Real.exp_add, add_sub_cancel]
  · rw [Ban.ocost_bmapPi]; simp [he]
  · refine (Ban.ocost_bmapPi g hg 0).le.trans (ENNReal.tsum_le_tsum (fun _ => ocost_smul _ _ ?_))
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, add_neg_cancel]

private lemma conjugate {W : Ban ℂ P} {f : RM W X X}
    (hf : f.Rapid) (hrank : W.rank ≠ ⊤)
    {p : X → ℝ} (hp : ∃ B, ∀ i, |p i| ≤ B) :
    ∃ g : X.floor W ⟶ X.floor W, NSeries g ∧ ld (𝟙 _ - g) = ld (𝟙 _ - f.operator) ∧
      ∀ z : ℂ, Emits (f.table.eval z) p p ((Entire.eval z).map g) := by
  obtain ⟨B,h⟩ := hp
  obtain ⟨l, hl, tl, _⟩ := pay (X.seq W) (p := 0) (q := p) (B := B)
    (fun i => by simpa using (neg_le_abs (p i)).trans (h i))
  obtain ⟨r, hr, tr, _⟩ := pay (X.seq W) (p := p) (q := 0) (B := B)
    (fun i => by simpa using (le_abs_self _).trans (h i))
  refine ⟨Entire.const (Tame.of_ocost_zero tr) ≫ f.operator ≫
      Entire.const (Tame.of_ocost_zero tl), ((nSeries hf hrank).comp _).precomp _, ?_, ?_⟩
  · funext z
    let e : (X.seq W).tower ≅ (X.seq W).tower :=
      ⟨l, r, (hl.comp hr).unique_of_eq .id (by simp),
        (hr.comp hl).unique_of_eq .id (by simp)⟩
    have hn : NSeries ((𝟙 _ - f.operator) - 𝟙 _) := by simpa using (nSeries hf hrank).neg
    unfold ld
    rw [← D_conjugate (hn.pivot_eval z) e]
    simp only [Functor.map_sub, CategoryTheory.Functor.map_id, Functor.map_comp, Entire.eval_const,
      Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, e.inv_hom_id]
    rfl
  · intro z
    rw [Functor.map_comp, Functor.map_comp, Entire.eval_const, Entire.eval_const]
    simpa using! hr.comp ((hf.emits.eval f.operator.isEntire z).comp hl)

/-- Hypotheses for evaluating on translates by x, with prescribed
base gain d at parameter |u|+ℓ d. -/
structure Ticket {W : I → Ban ℂ P} (f : ∀ i, RM (W i) X X)
    (x : I → ℂ) (u d T M : I → ℝ) where
  d_nonneg : ∀ i, 0 ≤ d i
  x_mod : Moderate (fun i => |u i| + ell (d i)) (fun i => ‖x i‖)
  rank : ∃ r : ℝ, ∀ i, (W i).rank ≤ ENNReal.ofReal r
  rapid : ∀ i, (f i).Rapid
  a : ℝ
  b : ℝ
  w : RList.Pack X X I → ℝ
  pm : PMWeight (Entry.param (fun i => |u i| + ell (d i)))
    (fun _ => a) (fun _ => b) w (fun e => f e.i e.y e.x)
  α : ℝ
  pos : 0 < α
  small : 8*α ≤ a
  p : I → X → ℝ
  q : I → X → ℝ
  L : Growth
  shift : ∀ (e : RList.Pack X X I) t, t ∈ Icc a b →
    -t * (x e.i).re + w e ≤ -α * (d e.i + RMat.gain X X e.y e.x) + L |u e.i|
      - p e.i e.x + q e.i e.y
  bounded : ∀ i, ∃ B, ∀ j, |p i j| ≤ B
  restore : ∀ i j, q i j - p i j ≤ α * T i
  nonneg : ∀ i, 0 ≤ M i
  fee : ∀ i, (∑' j, ocost (𝟙 (W i)) (-(q i j - p i j))) ≤ ENNReal.ofReal (M i)

namespace Ticket

variable {W : I → Ban ℂ P} {f : ∀ i, RM (W i) X X}
  {x : I → ℂ} {u d T M : I → ℝ} (h : Ticket f x u d T M)

private lemma sqrt_abs (n : ℕ) : √|((n:ℤ):ℝ)| ≤ n := by
  rcases n with _|n
  · simp
  · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact le_self_pow₀ (by simp) (by decide)

private lemma evaluation :
    ∃ g, (∀ j : I × span, Emits ((f j.1).table.eval (x j.1 + j.2)) (h.p j.1) (h.q j.1) (g j)) ∧
      Soft (fun j => |u j.1| + ell (d j.1))
        (fun j => -h.α*j.2.val.re - h.α * (d j.1 + 2*j.2.val.re)) g := by
  let v (j : I × span) := -h.α*j.2.val.re - h.α * (d j.1 + 2*j.2.val.re)
  let u' (j : I × span) := |u j.1| + ell (d j.1)
  have hd : PDecay u' (fun j => (f j.1).table.eval (x j.1 + j.2))
      (fun j => h.p j.1) (fun j => h.q j.1) (fun _ => h.α)
      (fun j => v j + h.L |u j.1|) := by
    refine ⟨Format.const .., Format.const .., DecayRate.const _ h.pos, of_weight ?_⟩
    let ρ (e : RList.Pack X X (I × span)) : RList.Pack X X I := ⟨e.i.1,e.x,e.y⟩
    refine tariff (x := fun e => x e.i.1) (h.pm.reindex ρ)
      (by linarith only [h.small,h.pos]) ?_ (fun e => e.i.2.2) ?_
    · refine (h.x_mod.comp (fun e => (ρ e).i)).mono ((Poly.refl _).of_le' (fun _ =>
        (le_add_of_nonneg_right (ell_nonneg _)).trans (le_add_of_nonneg_right (ell_nonneg _))))
    · intro e t ht
      have hg : √|(e.dx : ℝ)| + √|(e.dy : ℝ)| ≤ RMat.gain X X (ρ e).y (ρ e).x := by
        rw [add_comm]
        exact add_le_add (sqrt_abs (X.r e.y)) (sqrt_abs (X.r e.x))
      have hr : 0 ≤ e.i.2.val.re := zero_le_one.trans e.i.2.2.1
      unfold v
      linarith only [h.shift (ρ e) t ht,
        mul_le_mul_of_nonneg_left hg h.pos.le,
        mul_le_mul_of_nonneg_right (show 6*h.α ≤ h.a by linarith only [h.small,h.pos]) hr]
  obtain ⟨_,hr⟩ := h.rank
  have hu : Poly u' (fun j => |u j.1|) :=
    (Poly.refl _).of_le' (fun _ => by rw [abs_abs]; exact le_add_of_nonneg_right (ell_nonneg _))
  exact ⟨_, hd.emits, (hd.strong_emit_base Ban.shrinkRank_id_le
    (poly_rank X u' (fun j => hr j.1)) (.const ..)).soft.of_le_add (hu.growth h.L)
    (fun _ => le_refl _)⟩

private lemma bound {C : Type*} [Category C] [Preadditive C] [CostCat C]
    {A : I → C} {g : ∀ i, A i ⟶ A i} {u d k : I → ℝ} {a : ℝ}
    (ha : 0 < a) (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i)
    (hg : Soft (fun i => |u i| + ell (d i)) (fun i => -a*k i - a*(d i+2*k i)) g)
    {R : Growth} (hR : ∀ s, 0 < R s) :
    ∃ Q : Growth, ∀ i (t : ℝ), 0 ≤ t →
      ocost (g i) (-a*k i - t) ≤ ENNReal.ofReal (Q |u i| * Real.exp (t/4) / R (d i+2*k i)) := by
  let D i := a*(d i+2*k i)
  have hp : Poly D (fun i => d i+2*k i) :=
    ((Poly.const D a⁻¹).mul (Poly.refl _)).congr (fun i => inv_mul_cancel_left₀ ha.ne' _)
  have hd' : Poly D d := hp.of_le' fun i => by rw [abs_of_nonneg (hd i)]; linarith [hk i]
  have hm : Poly (fun i => |u i| + ell (D i)) (fun i => |u i| + ell (d i)) := by growth_bound
  obtain ⟨q,hq⟩ := hp.growth R
  obtain ⟨Q,hQ⟩ := Soft.profile (u := u) (d := D) (w := fun i => -a*k i)
    ((hg.mono hm).of_le fun i => by
      have := hd i; have := hk i
      rw [abs_of_nonneg (by unfold D; positivity)]) q
  refine ⟨smooth Q, fun i t ht => ?_⟩
  rw [ENNReal.ofReal_div_of_pos (hR _),
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (hR _)).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm ((smooth Q) _)]
  exact le_trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hq i))) _)
    ((hQ i t ht).trans (ENNReal.ofReal_le_ofReal (smooth_spec Q (abs_nonneg _) ht)))

include h in
/-- Nuclear-cost bounds for a single conjugation on the whole chart. -/
lemma conjugate_price {R : Growth} (hR : ∀ s, 0 < R s) :
    ∃ Q : Growth, ∀ i, ∃ g : X.floor (W i) ⟶ X.floor (W i),
      NSeries (g - 𝟙 _) ∧ ld g = ld (𝟙 _ - (f i).operator) ∧
      ∀ z ∈ span, ∀ t : ℝ, 0 ≤ t →
        ocost ((Entire.eval (x i + z)).map g - 𝟙 _) (-t) ≤
          ENNReal.ofReal (Q |u i| * Real.exp (t/4) / R (d i + 2*z.re)) +
            if T i ≤ z.re then 0 else ENNReal.ofReal (M i) := by
  obtain ⟨g,hg,hs⟩ := h.evaluation
  obtain ⟨Q,hQ⟩ := bound (d := fun j : I × span => d j.1)
    (k := fun j => j.2.val.re) h.pos (fun j => h.d_nonneg j.1)
    (fun j => zero_le_one.trans j.2.2.1) hs hR
  obtain ⟨_,hr⟩ := h.rank
  refine ⟨Q, fun i => ?_⟩
  obtain ⟨e,hn,hl,he⟩ := conjugate (h.rapid i)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hr i)) (h.bounded i)
  obtain ⟨k,hk,hfree,hfee⟩ := pay (X.seq (W i)) (h.restore i)
  refine ⟨𝟙 _ - e, by simpa using hn.neg, hl, fun z hz t ht => ?_⟩
  let j : I × span := (i,⟨z,hz⟩)
  have hj := hQ j t ht
  have h0 : 0 ≤ h.α*z.re := mul_nonneg h.pos.le (zero_le_one.trans hz.1)
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, sub_sub_cancel_left, ocost_neg,
    ← ((hg j).comp hk).unique_of_eq (he (x i + z)) (by simp [j])]
  rw [show -t = (-h.α*z.re - t) + h.α*z.re by ring]
  refine (ocost_comp ..).trans (add_le_add hj ?_)
  split
  · exact (ocost_mono k (mul_le_mul_of_nonneg_left (by assumption) h.pos.le)).trans hfree.le
  · exact (ocost_mono k h0).trans (hfee.trans (h.fee i))

end Ticket
end BSD.P6.MassImpl

end OAI.NumberTheory.BirchSwinnertonDyer

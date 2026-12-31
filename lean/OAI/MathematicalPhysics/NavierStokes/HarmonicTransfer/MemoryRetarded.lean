module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportOnTiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Probe
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Retarded primitive on packets

For a `Chart` with `TimeOK`, can transport a probe to all earlier
points. We allow the backtrack duration to vary (in a regular,
controlled way). This takes care of the issue of fast lanes
travelling a long distance: fix their travel distance, and, once
the distance is substantial, even compensate the axial displacement
of the probe. Used for estimates of `rollQ`.

For a lane packet, estimate on any memory probe, using `Probe.fly`
to trace it back. Both the weight and the demodulator transport
exactly down the ray. So `spin`'s probe estimate immediately
applies.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Memory

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
variable [Scale] {c : Chart}

namespace Chart

variable {x : TZ} {s v : 𝓡}

theorem duration (hs : c.S x.1 ≤ c.S s) : ‖s - x.1‖ ≤ c.S s :=
  um_sub (c.norm_le_S s) ((c.norm_le_S x.1).trans hs)

theorem slow (hs : c.S x.1 ≤ c.S s) (hv : ‖v‖ ≤ 1) :
    c.Z x ≤ c.Z (ray v x s) := by
  refine (c.Z_bound (x := ray v x s) hs).trans (max_le le_rfl ?_)
  rw [norm_sub_rev, ray]
  dsimp
  rw [add_sub_cancel_left]
  exact um_mul_right ((duration hs).trans (c.S_le_Z (ray v x s))) hv

private theorem axial_near (c : Chart) (x : TZ) :
    ∃ l : 𝓡, 0 < l ∧ c.Z x ≤ ‖l‖ ∧
      ∀ s y, c.S x.1 ≤ c.S s → |y| ≤ l → c.Z x ≤ c.Z (s, x.2 + y) := by
  obtain ⟨r, hr, he⟩ := exists_col_pos (c.Z_pos x)
  rcases le_or_gt (c.Z x) (c.S x.1) with hs | hs
  · exact ⟨r, hr, he.ge, fun s y h _ => hs.trans (h.trans (c.S_le_Z (s, x.2+y)))⟩
  cases hm : c.mode with
  | some _ =>
    refine ⟨r, hr, he.ge, fun s y h _ => ?_⟩
    simp only [Z, hm]
    exact max_le_max h (min_le_min (mul_le_mul_of_nonneg_left h (norm_nonneg _)) le_rfl)
  | none =>
    have hz : c.Z x ≤ min ‖P‖ ‖c.bar x.2‖ := by
      apply (le_max_iff.mp (show c.Z x ≤ max (c.S x.1) _ from ?_)).resolve_left hs.not_ge
      simp [Z, hm]
    let p := |c.bar x.2| / 2
    have hp : ‖p‖ = ‖c.bar x.2‖ := by simp [p, norm_abs_eq_norm]
    have hp0 : 0 < p :=
      (div_nonneg (abs_nonneg _) (by norm_num)).lt_of_ne
        (norm_pos_iff.mp (hp.symm ▸ (c.Z_pos x).trans_le (le_min_iff.mp hz).2)).symm
    obtain ⟨hP, hz⟩ := le_min_iff.mp hz
    refine ⟨p, hp0, hz.trans hp.ge, fun s y _ hy => ?_⟩
    have hb : |c.bar x.2| ≤ |c.bar (x.2 + y)| + |y| := by
      simpa [bar] using
        (abs_cbar_le c.per _).trans (abs_add_le (c.bar (x.2+y)) (-y))
    have hh := norm_mono hp0.le (show p ≤ |c.bar (x.2+y)| by
      rw [← add_le_add_iff_right p]
      simpa [p] using hb.trans (add_le_add le_rfl hy))
    rw [hp, norm_abs_eq_norm] at hh
    conv_rhs => rw [Z, hm]
    exact le_max_of_le_right (le_min hP (hz.trans hh))

/-- Decide when to compensate the probe axial displacement during
a fast flight. -/
private structure Cut (c : Chart) (x : TZ) (v : 𝓡) (k : 𝓡 → 𝓡) : Prop where
  reg : Regular k
  here : k x.1 = 0
  travel : ∀ s, ‖k s‖ * c.Z x ≤ ‖s - x.1‖ * ‖v‖
  keep : ∀ s, c.S x.1 ≤ c.S s → ‖1 - k s‖ * c.Z x ≤ c.Z (ray v x s)
  jac : ∀ s, ‖deriv k s‖ * c.Z x ≤ ‖v‖

private theorem cut (c : Chart) (x : TZ) (v : 𝓡) : ∃ k, Cut c x v k := by
  obtain ⟨l, hl, he, hn⟩ := c.axial_near x
  have hpos := norm_pos_iff.mpr hl.ne'
  let travel s := (s - x.1)*v
  refine ⟨fun s => 1 - ccut l (travel s), ?_, ?_, ?_, ?_, ?_⟩
  · exact (RegularOn.const 1).sub
      ((regular_ccut l).after ((RegularOn.id.sub (.const _)).mul (.const _)))
  · simp only [travel, sub_self, zero_mul,
      ccut_eq_one_of_lt hl (norm_zero.trans_lt hpos)]
  · intro s
    rw [← norm_mul]
    rcases lt_or_ge ‖travel s‖ ‖l‖ with h | h
    · rw [ccut_eq_one_of_lt hl h, sub_self, norm_zero, zero_mul]; positivity
    · have : ‖1 - ccut l (travel s)‖ ≤ 1 := by
        simpa using ((JetBound.const (1:𝓡)).sub (cjet_ccut hl (travel s))).norm
      exact (mul_le_of_le_one_left (c.Z_pos x).le this).trans (he.trans h)
  · intro s hs
    rw [sub_sub_cancel]
    rcases le_total |travel s| l with h | h
    · exact (mul_le_of_le_one_left (c.Z_pos x).le (cjet_ccut hl (travel s)).norm).trans
        (hn s _ hs h)
    · rw [ccut_eq_zero hl h, norm_zero, zero_mul]; exact (c.Z_pos _).le
  · intro s
    have h := cjet_ccut hl (travel s)
    have fee := (h.dirDerivWithin_of_width 1 (c.Z_pos x) (fun d hd => by
      simp only [mem_ofPred, smul_eq_mul, mul_one, hd]; exact le_max_of_le_right he)).norm
    rw [dirDerivWithin_one, derivWithin_univ] at fee
    have hv : HasDerivAt travel v s := by
      simpa using ((hasDerivAt_id' s).sub_const x.1).mul_const v
    change ‖deriv (fun x => 1 - (ccut l ∘ travel) x) s‖ * _ ≤ _
    rw [((h.reg.diff.hasDerivAt.scomp s hv).const_sub 1).deriv, norm_neg,
      norm_smul, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) ((le_div_iff₀ (c.Z_pos x)).mp fee)

variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {t z V : E → 𝓡} {u : E} {D : Set E}

private structure Flights (c : Chart) (x : TZ) (t z V : E → 𝓡) (D : Set E) (u : E)
    (φ : E → 𝓡 → 𝓡) : Prop where
  warp : ∀ I, Warp φ u I
  endpt : ∀ y, φ y x.1 = t y
  jac : ∀ s, Jac φ D u s
  time : ∀ s, c.S x.1 ≤ c.S s → CJetOffset D (fun y => φ y s) u (c.S s / c.B)
  axial : ∀ s, c.S x.1 ≤ c.S s →
    CJetOffset D (fun y => z y + (φ y s - t y) * V y) u (c.Z (ray (V u) x s) / c.B)

private theorem flights_slow (he : t u = x.1) (hv : ‖V u‖ ≤ 1)
    (ht : CJetOffset D t u (c.S x.1 / c.B))
    (hz : CJetOffset D z u (c.Z x / c.B))
    (hV : CJetOffset D V u (1 / c.B)) :
    ∃ φ, Flights c x t z V D u φ := by
  obtain ⟨S, hS, hu, hr⟩ := ht.reg
  refine ⟨fun y s => t y + (s - x.1), fun I => ⟨⟨S, hS, hu, ?_⟩, by simp [he]⟩,
    by simp, fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact (hr.comp RegularOn.id.fst (fun _ h => h.1)).add (RegularOn.id.snd.sub (.const _))
  · unfold Jac
    simp only [deriv_const_add, deriv_sub_const, deriv_id'']
    exact JetBound.const_of norm_one.le
  · exact (ht.add_const _).mono (div_le_div_of_nonneg_right hs c.B_pos.le)
  · simp only [add_sub_cancel_left]
    refine (hz.add (hV.const_mul _)).mono (max_le
      (div_le_div_of_nonneg_right (slow hs hv) c.B_pos.le) ?_)
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      ((duration hs).trans (c.S_le_Z (ray _ x s))) c.B_pos.le

private theorem flights (he : t u = x.1)
    (ht : CJetOffset D t u (c.S x.1 / c.B))
    (hz : CJetOffset D z u (c.Z x / c.B))
    (hV : CJetOffset D V u (max 1 ‖V u‖ / c.B)) :
    ∃ φ, Flights c x t z V D u φ := by
  rcases le_or_gt ‖V u‖ 1 with hv | hv
  · rw [max_eq_left hv] at hV
    exact flights_slow he hv ht hz hV
  rw [max_eq_right hv.le] at hV
  have hv' := zero_lt_one.trans hv
  have hn := norm_pos_iff.mp hv'
  have hV' := (hV.mono (div_le_self hv'.le c.B_one)).cjet le_rfl
  have hne : ∀ᶠ y in 𝓝 u, V y ≠ 0 := hV.reg.diff.continuousAt.eventually_ne hn
  obtain ⟨k, hk⟩ := cut c x (V u)
  let corr (y : E) (d a : 𝓡) := (d * (V y - V u) + a * (z y - z u)) / V y
  have H (d a : 𝓡) (ha : ‖a‖ * c.Z x ≤ ‖d‖ * ‖V u‖) :
      JetBound D (fun y => corr y d a) u (‖d‖ / c.B) := by
    refine (JetBound.div (((JetBound.const d).mul hV.offset).add ((JetBound.const a).mul hz.offset))
      hV' hn le_rfl).mono ?_
    rw [div_le_iff₀ hv', div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc]
    exact max_le le_rfl (div_le_div_of_nonneg_right ha c.B_pos.le)
  let φ (y : E) (s : 𝓡) := (t y + (s - x.1)) - corr y (s - x.1) (k s)
  refine ⟨φ, fun I => ⟨?_, by simp [φ, corr, he]⟩, by simp [φ, corr, hk.here],
    fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨S, hS, hu, hr⟩ := ht.reg.prod (hV.reg.prod hz.reg)
    refine Across.of_mem (inter_mem (hS.mem_nhds hu) hne) ?_
    have h := hr.comp (S := (S ∩ {y | V y ≠ 0}) ×ˢ I) RegularOn.id.fst (fun _ h => h.1.1)
    exact (h.fst.add (RegularOn.id.snd.sub (.const _))).sub
      ((((RegularOn.id.snd.sub (.const _)).mul (h.snd.fst.sub (.const _))).add
        ((hk.reg.after RegularOn.id.snd).mul (h.snd.snd.sub (.const _)))).div
        h.snd.fst (fun _ hp => hp.1.2))
  · have hd := (hasDerivAt_id' s).sub_const x.1
    have hk' := (hk.reg.regAt (x := s) univ_mem).diff.hasDerivAt
    have hφ : (fun y => deriv (φ y) s) = fun y => 1 - corr y 1 (deriv k s) :=
      funext fun y => ((hd.const_add _).sub
        (((hd.mul_const _).add (hk'.mul_const _)).div_const _)).deriv
    rw [Jac, hφ]
    refine ((JetBound.const 1).sub (H 1 _ (by simpa using hk.jac s))).mono ?_
    rw [norm_one]
    exact max_le le_rfl (div_le_self zero_le_one c.B_one)
  · exact ((ht.add_const _).sub (H _ _ (hk.travel s)).toOffset).mono (max_le
      (div_le_div_of_nonneg_right hs c.B_pos.le)
      (div_le_div_of_nonneg_right (duration hs) c.B_pos.le))
  · -- axial displacement exactly (1-k) δz
    let z₀ := k s * z u + (s - x.1) * V u
    refine (((hz.const_mul (1 - k s)).add_const z₀).mono ?_).congr ?_
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hk.keep s hs) c.B_pos.le
    · filter_upwards [hne] with y hy
      dsimp [φ, corr, z₀]
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy]
      ring

section
variable (c) (a : Atlas) (p r : TZYQ) (s t : 𝓡)

theorem b_ray : c.b a (a.ray p s) = c.b a p := by
  rw [b, b, a.A_ray]; rfl

theorem width_ray : c.width a (a.ray p s) = c.width a p := by
  rw [width, width, a.A_ray]

theorem branch_ray : c.branch a (a.ray p s) (a.ray r t) = c.branch a p r := by
  rw [branch, branch, a.A_ray, a.A_ray]; rfl

theorem hot_ray : c.Hot a (a.ray p s) ↔ c.Hot a p := by
  rw [Hot, Hot, b_ray]; rfl

theorem weight_ray : (c.key a (a.ray p s)).weight = (c.key a p).weight := by
  classical
  simp only [key, hot_ray, b_ray]; rfl

theorem phase_ray :
    (c.key a (a.ray p s)).phase (a.ray r t) = (c.key a p).phase r := by
  classical
  simp only [key, hot_ray]
  split
  · exact c.branch_ray ..
  · rfl

end

theorem Probe.fly {a : Atlas} {p : TZYQ} {g : E → TZYQ}
    (h : c.Probe a p D g u) (hq : p.2 ∈ qBand.dom) :
    ∃ φ : E → 𝓡 → 𝓡, (∀ I, Warp φ u I) ∧
      (∀ y, φ y p.1.1.1 = (g y).1.1.1) ∧ (∀ s, Jac φ D u s) ∧
      ∀ s, c.S p.1.1.1 ≤ c.S s →
        c.Probe a (a.ray p s) D (fun y => a.ray (g y) (φ y s)) u := by
  obtain rfl := h.hit.symm
  obtain ⟨φ, hφ⟩ := flights (c := c) (x := (g u).1.1)
    (t := fun y => (g y).1.1.1) (z := fun y => (g y).1.1.2) (V := fun y => a.v (g y).2)
    rfl (c.inv_τ _ ▸ h.t) (c.inv_ζ _ ▸ h.z)
    (by rw [div_eq_mul_inv, mul_comm]; exact h.v a hq)
  refine ⟨φ, hφ.warp, hφ.endpt, hφ.jac, fun s hs => ?_⟩
  refine ⟨⟨by rw [(hφ.warp univ).id s trivial], ?_⟩, ?_, ?_⟩
  · simp only [dirQ, dirY, dir, inv_τ, inv_ζ]
    exact (((hφ.time s hs).toMap.prod (hφ.axial s hs).toMap).prod h.y.toMap).prod h.q.toMap
  · rw [hot_ray, width_ray]
    simpa only [Function.comp_def, a.A_ray] using! h.cool
  · rw [hot_ray]
    simpa only [Function.comp_def, branch_ray] using h.hot

end Chart
end HarmonicTransfer.Memory

namespace HarmonicTransfer

open Analysis.AsymptoticField HarmonicTransfer.Frame Memory Set Packet
open scoped FastPack
namespace Span
variable [Scale] (w : Span)

section
variable [CellCap w.slab]

lemma pathQ (a : Atlas) (x : TZYQ) (s : 𝓡) :
    path (fun y => a.v y.2) x s = a.ray x s := by
  simp [path, drift_prod, drift_base, t_prod, t_base, Atlas.ray, ray]

lemma spinQ (hs : w.Small) (a : Atlas) :
    w.SpinOK w.slab.qSlab (fun x => a.v x.2) :=
  (SpinBase.slab w).qSlab (C := ‖P‖) a.reg
    (fun q hq => (a.jet _ hq).mono (max_le (by tfast) (a.speed _ hq))) hs

lemma freeQ (hs : w.Small) (a : Atlas) (f : w.slab.Qpkt) :
    a.free (w.rollQ a f) = liftQ (liftY w.ramp) * f := by
  simp only [a.free_eq, Atlas.proto, rollQ, rollQFld, liftQ, liftY, ramp, Pack.map_single,
    Pack.single_zero_mul]
  ext i x hx
  simp only [Pack.add_apply, Pack.smul_apply, dt, dz, pd_apply, Pack.map_apply,
    smul_eq_mul, TrigonometricField.add_apply, TrigonometricField.mul_apply,
    a.protoFld_apply hx, TrigonometricField.fst_apply _ hx,
      TrigonometricField.fst_apply _ hx.1, w.rampFld_apply hx.1.1]
  rw [← Algebra.smul_def, ← Algebra.smul_def]
  exact (w.spinQ hs a).duhamel (f i) hx

lemma paysQ (hs : w.Small) {a : Atlas} {f : w.slab.Qpkt} {c : Chart} (hc : c.TimeOK w)
    {x : TZYQ} {m : 𝓡 → ℝ} {n : ℝ}
    (hf : ∀ s ∈ uIcc w.lo x.1.1.1, Pays (c.key a (a.ray x s)) f (m s))
    (hb : Budget w.lo x.1.1.1 m n) :
    Pays (c.key a x) (w.rollQ a f) n := by
  have hx : x ∈ w.slab.qSlab.dom := by
    have h := (hf _ right_mem_uIcc).mem
    rwa [c.key_x, ← pathQ, show x.1.1.1 = t x from rfl, path_here] at h
  have h := w.spinQ hs a
  rw [rollQ, rollQFld]
  refine ⟨hx, fun i => ?_⟩
  rw [Pack.map_apply]
  refine Key.Sees.of_probe (((c.key a x).reg_demFactor i).mul ((TrigonometricField.jet _ hx).reg)) ?_
  intro E E₀ _ _ _ _ _ D g u hD hg
  obtain rfl := hg.hit.symm
  obtain ⟨φ, hp, ht, hj, hf'⟩ := hg.fly hx.2
  refine h.probe (fun _ hy => h.spin_apply (f i) hy) hg.reg rfl hx
    (((c.key a (g u)).reg_demFactor i).comp hg.reg) (hp _) (.of_forall ht)
    ?_ (hb.mul_const ((c.key a (g u)).weight.nonneg i))
  intro s hs
  have hp' := hf' s (hc.earlier hx.1.1.1 hs)
  refine ⟨hj s, hp'.t.mono ?_, ?_⟩
  · exact (c.inv_τ_le s).trans (hc.bound s (h.segment hx hs))
  · simpa only [pathQ, Key.dem, c.phase_ray, c.weight_ray] using
      ((hf s hs).sees i).probe hD hp'

end

lemma pathT (v : 𝓡) (x : TZ) (s : 𝓡) : path (fun _ => v) x s = ray v x s := by
  simp [path, drift_base, t_base, ray]

lemma spinT (v : 𝓡) : w.SpinOK w.slab (fun _ => v) :=
  (SpinBase.slab w).const v

lemma freeT (v : 𝓡) (f : Packet w.slab) :
    dt (w.roll v f) + v • dz (w.roll v f) = w.ramp * f := by
  rw [roll, rollFld, ramp, Pack.single_zero_mul]
  ext i x hx
  rw [Pack.add_apply, Pack.smul_apply, Pack.smul_apply, pd_apply, pd_apply, Pack.map_apply,
    smul_eq_mul, TrigonometricField.add_apply, TrigonometricField.smul_apply,
      TrigonometricField.mul_apply, w.rampFld_apply hx, ← Algebra.smul_def]
  exact (w.spinT v).duhamel (f i) hx

lemma paysT {v : 𝓡} (hv : ‖v‖ ≤ 1)
    {f : Packet w.slab} {c : Chart} (hc : c.TimeOK w)
    {x : TZ} {m : 𝓡 → ℝ} {n : ℝ}
    (hf : ∀ s ∈ uIcc w.lo x.1, Pays (c.box (ray v x s)) f (m s))
    (hb : Budget w.lo x.1 m n) :
    Pays (c.box x) (w.roll v f) n := by
  have hx' : ray v x x.1 = x := by simp [ray]
  have hx : x ∈ w.slab.dom := hx' ▸ (hf _ right_mem_uIcc).mem
  rw [roll, rollFld]
  refine ⟨hx, fun i => ?_⟩
  rw [Pack.map_apply, Key.dem_box]
  refine Key.Sees.box ((w.spinT v).jet hx (c.dir_zero x)
    (fun d hd => le_trans hd.1 ?_) (hb.mul_const ((c.box x).weight.nonneg i)) ?_)
  · exact (c.inv_τ_le _).trans (hc.bound _ hx.1)
  · intro s hs
    have h := (hf s hs).sees i
    rw [Key.dem_box] at h
    refine h.jet (c.dir_zero x) ?_ (pathT _ _ _) ?_
    · exact (RegularAt.id.add (.const _)).add (.const _)
    · refine ((PositiveOrderJetBound.id (c.dir_zero _) ?_).add_const _).add_const _
      have he := hc.earlier hx.1 hs
      intro d hd
      simp only [Chart.dir, c.inv_τ, c.inv_ζ] at hd ⊢
      exact ⟨hd.1.trans (div_le_div_of_nonneg_right he c.B_pos.le),
        hd.2.trans (div_le_div_of_nonneg_right (Chart.slow he hv) c.B_pos.le)⟩

end Span

open HarmonicTransfer.Span

public theorem Memory.retarded : Retarded where
  rollQFld_apply w _ hs a f x hx := by
    simp only [rollQFld, (w.spinQ hs a).spin_apply _ hx, pathQ, t_prod, t_base]
  star_rollQ w _ hs a f := by
    rw [rollQ, rollQFld]
    exact Pack.ext fun _ => by
      simp only [Pack.star_apply, Pack.map_apply, (w.spinQ hs a).star_spin]
  free_rollQ w := w.freeQ
  pays_rollQ w := w.paysQ
  rollFld_apply w v _ f x hx := by
    simp only [rollFld, (w.spinT v).spin_apply _ hx, pathT, t_base]
  star_roll w v _ f := by
    rw [roll, rollFld]
    exact Pack.ext fun _ => by
      simp only [Pack.star_apply, Pack.map_apply, (w.spinT v).star_spin]
  free_roll w v _ := w.freeT v
  pays_roll w := w.paysT

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

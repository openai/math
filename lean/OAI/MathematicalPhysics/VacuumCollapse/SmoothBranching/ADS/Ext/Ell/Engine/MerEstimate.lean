module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerLens

/-!
# Global Schwarzschild estimates

Compactness for exhaustion and global Schauder estimates;
for the Schwarzschild stationary inverses (ADS qscreen and
ttorus, respectively with screen and with bolt).
See also `Mer.Lens` for some common parts of these arguments.

We start with compactness and the screen estimate. Then we
analyze the singular weight, needed for the bolt, and put
the bolt estimate together.

## Compactness at a fixed Schwarzschild weight; a priori screen estimate

With the local Hölder estimates, pass to standard part on compact
sets and keep track of the weighted bound. Bolt: both full charts.
Screen: also the screen; continue the limit through it.

We also include some tools for using the standard part locally, for
the a priori argument where the weight can degenerate; and a
smoothness consequence of the interior boost.

For the screen this compactness leads directly to the a priori
estimate. These are the bounds used to construct the stationary
inverse in ADS qscreen (we solve for smooth data via exhaustion,
in weighted Hölder norms).

Following the improvement scheme of `Mer.Lens`, in the normalized
small-data case with an auxiliary norm bounded (here: weighted sup
plus finite-dimensional unknown), bound the full norm. Compactness
and the boundary analysis now yield a smooth homogeneous solution in
the limit, thus zero. Hence a gain on that auxiliary norm (at infinity
use again the argument from `Mer.Lens`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open scoped Real _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Chart Engine Ell.Reg _root_.Filter Ultra

section

variable {α p C : ℝ} {R : Hy ℝ} {k : Rank}

lemma Exhaust.screen (hr : Exhaust R) {x : V 4} (hx : x ∈ screenDom 0) :
    Ev (x ∈ screenDom R) :=
  (hr.room (.const x)).mono fun h => ⟨hx.1, h⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Hy (V 4 → E)} {v : V 4 → E} {s : Set (V 4)}

lemma NearState.here (h : NearState s u v) {x} (x' : x ∈ s) :
    Lim (jetTwo u x) (jetTwo v x) :=
  (h _ x' _ (.of_forall x') (.refl _)).lim

lemma NearState.values (h : NearState s u v) {x : V 4} (hx : x ∈ s) {y : Hy (V 4)}
    (hy : Ev (y ∈ s)) (hl : Lim y x) :
    Lim (u y) (v x) :=
  (h _ hx _ hy hl.halo).lim.map continuous_fst.continuousAt

lemma NearState.bound {Z : Zone} (h : NearState s u v) (hs : Z.set ⊆ s) (t : Hy (Set (V 4)))
    (hm : ∀ x ∈ Z.set, Ev (x ∈ t))
    (hb : Ev (({ Z with set := t }).BdX α C u)) :
    Z.BdX α C v := by
  have q (x y : V 4) (hy : y ∈ Z.set) : Lim (Z.xQty u x y) (Z.xQty v x y) :=
    (h.here (hs hy)).map (f := Z.scaled x) (by unfold Zone.scaled; fun_prop)
  constructor
  · intro x hx
    exact (q x x hx).norm.le (.const C) ((hb.and (hm x hx)).mono fun ⟨h, hx⟩ => h.bound x hx)
  · intro x hx y hy hxy
    exact ((q x y hy).sub (q x x hx)).norm.le (.const _)
      ((hb.and ((hm x hx).and (hm y hy))).mono fun ⟨h, hx, hy⟩ => h.holder x hx y hy hxy)

end

namespace Lim

lemma eq {E : Type} [MetricSpace E] {x y : Hy E} {a b : E}
    (hx : Lim x a) (hy : Lim y b) (h : Ev (x = y)) : a = b :=
  (hx.congr h).unique hy

variable {𝕜 : Type} [RCLike 𝕜] {x : Hy (k.Ten 𝕜)} {a : k.Ten 𝕜}

lemma symmetric (h : Lim x a) (hs : Ev (k.Symm x)) : k.Symm a :=
  k.isClosed_symm.mem_of_tendsto h hs

lemma pull (h : Lim x a) (J) : Lim (k.pull J x) (k.pull J a) :=
  h.map (f := k.pull J) (k.pullL J).toContinuousLinearMap.continuous.continuousAt

end Lim

namespace Apriori

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : V 4} {m : ℕ}

lemma hc_cd {u : V 4 → E} (h : HAt α m x u) : ContDiffAt ℝ m u x := by
  obtain ⟨_, h'⟩ := (h.cd x (.refl _)).exists
  exact h'

variable [FiniteDimensional ℝ E] {u : Hy (V 4 → E)}

lemma shadow_hc (ha : 0 < α) (h : HAt α m x u) : HAt α m x (shadow u) := by
  obtain ⟨r, hr, C, hC, -⟩ := h.fatou ha
  exact hAt_iff.mpr ⟨r, hr, max C 1, lt_max_of_lt_right one_pos,
    .of_forall (hC.mono (le_max_left ..))⟩

lemma shadow_val (h : HAt α m x u) : Lim (u x) (shadow u x) :=
  have := FiniteDimensional.proper_real E
  near_st (h.val x (.refl _))

end

/-! ### Bolt -/

lemma valid_limit {n : ℕ∞ω} {u : Hy (Pair k)} {v : Pair k} (hr : Exhaust R)
    (hd : Ev (BRegular k n R u))
    (he : ∀ x ∈ extDom, Lim (u.1 x) (v.1 x))
    (hw : ∀ x ∈ wickDom, Lim (u.2 x) (v.2 x)) : Valid v where
  both x hx :=
    have hb := (hd.and (hr.bolt (.const x) hx)).mono fun ⟨h, hx⟩ => h.both _ hx
    ⟨fun t => (he _ (shiftT_mem_extDom hx t)).eq (he _ hx) (hb.mono fun h => h.time t),
      fun z => ((he _ (rot_mem_extDom hx z)).pull _).eq (he _ hx) (hb.mono fun h => h.axial z),
      ((he _ (rev_mem_extDom hx)).pull _).eq (he _ hx) (hb.mono fun h => h.reverse)⟩
  symm x hx := (he _ hx).symmetric
    ((hd.and (hr.bolt (.const x) hx)).mono fun ⟨h, hx⟩ => (h.symm _ hx).self_of_nhds)
  wick_symm x hx := (hw _ hx).symmetric (hd.mono fun h => h.wick_symm x hx)
  linked x hx := ((hw _ (whirl_mem hx)).pull _).eq
    (((he _ hx.1).map k.cast.continuous.continuousAt).pull _) (hd.mono fun h => h.linked x hx)

lemma smooth [Kerr.BLTheory] [InteriorTheory] [ChartTheory] [RegTheory]
    {u f : Pair k} (ha : Goodα α) (hv : Valid u) (hl : BothLocal False α 2 u 1)
    (hf : BOK k 0 f) (he : BEq k 0 u f) : BOK k 0 u := by
  refine BRegular.zero_iff.mpr ⟨hv, ⟨?_, ?_⟩⟩
  · intro x hx
    refine contDiffAt_infty.mpr fun n => ?_
    have huu := hl.ext _ hx False.elim
    have hff := hAt_of_cd (k := n) (α_closed ha)
      ((hf.cd x ⟨hx, .inl rfl⟩).of_le (WithTop.coe_le_coe.mpr le_top))
    exact (hc_cd (bl_boost ha hx hff ⟨1, huu⟩ huu.val
      (fun _ hy => (Exhaust.zero.bolt hy.lim hx).mono fun h => (hv.both _ h.1).time)
      (fun _ hy => (Exhaust.zero.bolt hy.lim hx).mono fun h => he.1 h))).of_le
      (by exact_mod_cast Nat.le_add_right n 2)
  · intro x hx
    refine contDiffAt_infty.mpr fun n => ?_
    have huu := hl.wick _ hx
    have hff := hAt_of_cd (k := n) (α_closed ha)
      ((hf.wick_cd x hx).of_le (WithTop.coe_le_coe.mpr le_top))
    exact (hc_cd (wick_boost hx (α_open ha) hff ⟨1, huu⟩ huu.val
      (fun _ hy => (hy.lim.inside_wick hx).mono fun h => he.2 h))).of_le
      (by exact_mod_cast Nat.le_add_right n 2)

def pairShadow (u : Hy (Pair k)) : Pair k :=
  (shadow (Prod.fst u), shadow (Prod.snd u))

theorem compact_bolt [ReductionTheory] {u : Hy (Pair k)}
    (ha : Goodα α) (hr : Exhaust R) (hd : Ev (BWeak k R u)) (hb : Ev (BBdX α 1 R C u)) :
    ∃ v : Pair k, BWeak k 0 v ∧ BBdX α 1 0 C v ∧
      NearState (boltDom 0) (Prod.fst u) v.1 ∧ NearState wickDom (Prod.snd u) v.2 := by
  have hl := bothLocal_compact ha hr hd hb
  have xe (x : V 4) (hx : x ∈ extDom) := hl.ext x hx False.elim
  let v := pairShadow u
  have he : NearState (boltDom 0) (Prod.fst u) v.1 :=
    fun x hx _ _ hy => Lim.halo ((xe x hx.1).near_shadow_state ha.1 hy)
  have hw : NearState wickDom (Prod.snd u) v.2 :=
    fun x hx _ _ hy => Lim.halo ((hl.wick x hx).near_shadow_state ha.1 hy)
  refine ⟨v, BRegular.zero_iff.mpr ⟨?_, ?_⟩, ⟨?_, ?_⟩, he, hw⟩
  · exact valid_limit hr hd (fun x hx => shadow_val (xe x hx))
      (fun x hx => shadow_val (hl.wick x hx))
  · exact ⟨fun x hx => (xe x hx).contDiffAt_shadow ha.1,
      fun x hx => (hl.wick x hx).contDiffAt_shadow ha.1⟩
  · exact he.bound boltTrim_sub (boltTrim R)
      (fun x hx => (hr.room (.const x)).mono fun h => ⟨hx.1, h⟩) (hb.mono fun h => h.fst)
  · exact hw.bound wickTrim_sub wickTrim (fun _ hx => .of_forall hx) (hb.mono fun h => h.snd)

/-! ### Screen -/

/-- To get regularity on the domain from compactness on a half-space,
use an extra coordinate for radial distance from the screen. -/
lemma screen_shadow_cd {u : Hy (V 4 → k.R)} (ha : Goodα α) {x : V 4} (hx : x ∈ screenDom 0)
    (hu : HC α 2 (Face.collar 0 x) u 1) :
    ContDiffWithinAt ℝ 2 (shadow u) (screenDom 0) x := by
  let φ (x : V 4) : V 5 := tx (srad x - 3) x
  let ψ (y : V 5) : V 4 := sp y + (y 0 + 3 - srad (sp y)) • dr (sp y)
  have e (x) : ψ (φ x) = x := by simp [φ, ψ]
  have hm : Set.MapsTo φ (screenDom 0) (half 0) := fun _ h => sub_nonneg.mpr h.1
  have hp : 0 < srad x := lt_of_lt_of_le (by norm_num) hx.1
  have hp' : 0 < srad (sp (φ x)) := by simpa only [φ, sp_tx]
  have cf : ContDiffAt ℝ 2 φ x := ((contDiffAt_srad hp).sub contDiffAt_const).tx contDiffAt_id
  have cg : ContDiffAt ℝ 3 ψ (φ x) :=
    contDiff_sp.contDiffAt.add
      ((((contDiff_apply ℝ ℝ _).contDiffAt.add contDiffAt_const).sub
        ((contDiffAt_srad hp').comp _ contDiff_sp.contDiffAt)).smul
        ((contDiffAt_dr hp').comp _ contDiff_sp.contDiffAt))
  have hg (y : V 5) (hy : y ∈ half 0) (hyr : 0 < srad (sp y)) : ψ y ∈ screenDom 0 := by
    have : sp (ψ y) = (y 0 + 3) • unitDir (sp y) := by
      unfold ψ
      rw [sp_add, sp_smul, dr, sp_tx, sub_smul, srad, ← dir, rad_smul_dir, add_sub_cancel]
      rfl
    refine ⟨?_, .inl rfl⟩
    rw [srad, this, rad_smul, rad_unitDir hyr, mul_one]
    exact le_trans (le_add_of_nonneg_left hy) (le_abs_self _)
  have hub : HC α 2 (halfHalo 0 (φ x)) (u ∘ ψ) 1 := by
    refine hu.precomp_near (α_closed ha) cg (fun _ h => h.1.lim) ?_
    intro y hy
    have hy' := hy.1.lim
    refine ⟨?_, ?_⟩
    · simpa only [e] using (hy'.map cg.continuousAt).halo
    · exact (hy.2.and ((Lim.const 0).lt
        (hy'.map continuous_sp.continuousAt).srad hp')).mono fun ⟨h, r⟩ => hg _ h r
  have eq : shadow u = shadow (u ∘ ψ) ∘ φ := by ext x; simp only [Function.comp, shadow, e]
  rw [eq]
  exact (hub.contDiffWithinAt_shadow ha.1 (hm hx)).comp x cf.contDiffWithinAt hm

lemma tangent_patch {x : V 4} (hx : x ∈ screenDom 0) :
    ∃ s ⊆ screenDom 0, x ∈ s ∧ Convex ℝ s ∧ UniqueDiffOn ℝ s := by
  have hp : 0 < srad x := lt_of_lt_of_le (by norm_num) hx.1
  let L (y : V 4) := sp x ⬝ᵥ sp y
  have hL : IsLinearMap ℝ L :=
    ⟨fun _ _ => by unfold L; rw [sp_add, dotProduct_add],
      fun _ _ => by unfold L; rw [sp_smul, dotProduct_smul]⟩
  have e : L x = srad x * srad x := by unfold L; rw [srad, ← rad_sq, sq]
  have hc := convex_halfSpace_ge hL (L x)
  refine ⟨_, ?_, le_refl (L x), hc, uniqueDiffOn_convex hc ?_⟩
  · intro y hy
    have h : srad x * srad x ≤ srad x * srad y :=
      e ▸ (show L x ≤ L y from hy).trans (dotProduct_le ..)
    exact ⟨hx.1.trans (le_of_mul_le_mul_left h hp), .inl rfl⟩
  · have g : Continuous L := (hL.mk' L).continuous_of_finiteDimensional
    have : L x < L (x+x) := by rw [hL.map_add, lt_add_iff_pos_right, e]; positivity
    exact ⟨_, mem_interior_iff_mem_nhds.mpr (g.continuousAt (le_mem_nhds this))⟩

/-- Agreement of the jets up to the screen: take standard parts
on a convex patch, then use the Hölder estimate. -/
lemma nearState_screen {u : Hy (V 4 → k.R)} {v : V 4 → k.R} (ha : Goodα α)
    (hu : ∀ x ∈ screenDom 0, HC α 2 (Face.collar 0 x) u 1)
    (hv : SWeak k 0 v) (he : Set.EqOn v (shadow u) (screenDom 0)) :
    NearState (screenDom 0) u v := by
  intro x hx y hy hl
  obtain ⟨s, hs, hx', hc, hd⟩ := tangent_patch hx
  obtain ⟨_, hr, _, _, hb⟩ := hc_halo_on_iff.mp (hu x hx)
  have hj := (fatou_of_ext ha.1 (hc.inter (convex_ball ..)) (hd.inter Metric.isOpen_ball)
    (hb.mono fun h => h.subset fun _ hz => ⟨hz.2, hs hz.1⟩)
    (fun _ hz => hv.cd _ (hs hz.1))
    (fun _ hz => he (hs hz.1))).2
  refine Lim.halo (near_state_of_pds fun l hle => Lim.trans
    (hj.at_self ⟨hx', Metric.mem_ball_self hr⟩ l hle) ?_)
  have ht : Lim (1 * dist y x ^ α) 0 := by
    simpa only [dist_self, Real.zero_rpow ha.1.ne', one_mul] using
      (Lim.const 1).mul ((hl.lim.dist (.const x)).rpow α (.inr ha.1.le))
  simp only [Halo, dist_eq_norm]
  exact ((hu x hx).holder l hle y ⟨hl, hy⟩ x ⟨.refl _, .of_forall hx⟩).trans_strict ht.lit

theorem compact_screen [BoundaryTheory] {u : Hy (V 4 → k.R)}
    (ha : Goodα α) (hp : GoodP p) (hr : Exhaust R)
    (hd : Ev (SWeak k R u)) (hb : Ev (SBdX α p R C u)) :
    ∃ v : V 4 → k.R, SWeak k 0 v ∧ SBdX α p 0 C v ∧ NearState (screenDom 0) u v := by
  have hu := fun (x : V 4) => collar_compact (a := x) ha hp hr hd hb
  have cd : ContDiffOn ℝ 2 (shadow u) (screenDom 0) :=
    fun x hx => screen_shadow_cd ha hx (hu x hx)
  have hl (x : V 4) (hx : x ∈ screenDom 0) : Lim (u x) (shadow u x) :=
    near_st ((hu x hx).val x ⟨.refl _, .of_forall hx⟩)
  obtain ⟨v, hv, he⟩ := BoundaryTheory.extend (by decide) cd
    (fun x hx => (hl x hx).symmetric
      ((hd.and (hr.screen hx)).mono fun ⟨h, hx⟩ => (h.symm x hx).self_of_nhds))
    (fun x hx t => (hl _ (band_shift hx t)).eq (hl x hx)
      ((hd.and (hr.screen hx)).mono fun ⟨h, hx⟩ => h.time x hx t))
    (fun x hx => ((hl _ ⟨by rw [inversion_srad]; exact hx.1, .inl rfl⟩).pull _).eq (hl x hx)
      ((hd.and (hr.screen hx)).mono fun ⟨h, hx⟩ => h.parity x hx))
  have hn := nearState_screen ha hu hv he
  exact ⟨v, hv, hn.bound le_rfl (screenDom R) (fun _ hx => hr.screen hx) hb, hn⟩

end Apriori

theorem compact_theory [InteriorTheory] [BoundaryTheory] [ChartTheory]
    [ReductionTheory] [RegTheory] [Kerr.BLTheory] :
    CompactTheory where
  screen := Apriori.compact_screen
  bolt := Apriori.compact_bolt
  bolt_smooth ha hd hb hf he :=
    Apriori.smooth ha (BRegular.zero_iff.mp hd).1
      (Apriori.bothLocal_compact ha .zero (.of_forall hd) (.of_forall hb)) hf he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Engine.compact_theory

/-! ### A priori estimate with screen -/

lemma Lim.operator {𝕜 : Type} [RCLike 𝕜] {u : Hy (V 4 → k.Ten 𝕜)} {v : V 4 → k.Ten 𝕜}
    {x : V 4} (h : Lim (jetTwo u x) (jetTwo v x)) (g) :
    Lim (L k g u x) (L k g v x) :=
  h.map (Engine.LC k (jetTwo g x)).continuous.continuousAt

lemma Lim.eq_zero {E : Type} [NormedAddCommGroup E] {x : Hy E} {a : E}
    (h : Lim x a) {c : Hy ℝ} (hc : c ≺ 1) (hle : Ev (‖x‖ ≤ c)) : a = 0 :=
  norm_le_zero_iff.mp (h.norm.le (.of_lit hc) hle)

namespace Apriori

lemma outer_smul {E : Type} [AddCommMonoid E] [Module ℝ E] {r : ℝ} {u : V 4 → E}
    (h : Outer r u) (s : ℝ) : Outer r (s • u) := by
  intro hr x hx
  rw [Pi.smul_apply, h hr x hx, smul_zero]

namespace Screen

lemma row {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : S2 → E} {j} (h : Face.NormLE j α C f) (n) : ‖f n‖ ≤ C := by
  have e : sph.toSph n.1 = n := sph.toSph_incl n
  simpa only [norm_iteratedFDeriv_zero, Function.comp_apply, e] using (h 0 (Nat.zero_le _) n).1

lemma near_zero {d : Hy (Face.Door k)} {v : Face.Door k} {c : Hy ℝ}
    (hc : c ≺ 1) (hb : Ev (Face.Bound k α c d)) (hn : Face.NearDoor d v) :
    v = 0 :=
  have hz (n : S2) := hn.2 n n (.refl _)
  Prod.ext
    (funext fun n => (hz n).1.lim.eq_zero hc (hb.mono fun h => row h.1 n))
    (Prod.ext
      (funext fun n => (hz n).2.1.lim.eq_zero hc (hb.mono fun h => row h.2.1 n))
      (Prod.ext
        (funext fun n => (hz n).2.2.lim.eq_zero hc (hb.mono fun h => row h.2.2.1 n))
        (hn.1.lim.eq_zero hc (hb.mono fun h => h.2.2.2))))

abbrev X (k : Rank) := (V 4 → k.R) × Face.Aux

structure Data (α p r : ℝ) (x : X k) (c : ℝ) : Prop where
  ok : SOK k r x.1
  outer : Outer r x.1
  y : SBdY α p r c (schwarzOp k x.1)
  face : Face.Bound k α c (Face.bc k x.1 x.2)

def Aux (p r : ℝ) (x : X k) (c : ℝ) :=
  ValBd 3 p r x.1 c ∧ ‖x.2‖ ≤ c

def Goal (α p r : ℝ) (x : X k) (c : ℝ) :=
  SBdX α p (r/2) c x.1 ∧ ‖x.2‖ ≤ c

variable {r : ℝ}

lemma data_homogeneous [BoundaryAlgebra] (hr : GoodR r) :
    Homogeneous (Data (k := k) α p r) where
  mono h e := ⟨h.ok, h.outer, h.y.mono e, h.face.mono e⟩
  smul {x c s} h hs := by
    refine ⟨h.ok.smul s, outer_smul h.outer s, ?_, ?_⟩
    · rw [Prod.smul_fst, schwarzOp_smul]
      simpa only [abs_of_pos hs] using h.y.smul s
    · rw [Prod.smul_fst, Prod.smul_snd, Face.bc_smul hr h.ok.weak]
      simpa only [abs_of_pos hs] using h.face.smul (Face.bc_polished hr h.ok x.2) s

lemma aux_smul {x : X k} {s c : ℝ} (h : ‖x.2‖ ≤ c) (hs : 0 < s) :
    ‖(s • x).2‖ ≤ s*c := by
  rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left h hs.le

lemma aux_homogeneous : Homogeneous (Aux (k := k) p r) where
  mono h e := ⟨val_homogeneous.mono h.1 e, h.2.trans e⟩
  smul h hs := ⟨val_homogeneous.smul h.1 hs, aux_smul h.2 hs⟩

lemma goal_homogeneous : Homogeneous (Goal (k := k) α p r) where
  mono h e := ⟨h.1.mono e, h.2.trans e⟩
  smul {x c s} h hs :=
    ⟨by simpa only [abs_of_pos hs, Prod.smul_fst] using h.1.smul s, aux_smul h.2 hs⟩

lemma Data.controlled [ReductionTheory] {x : X k} {c : ℝ} (d : Data α p r x c)
    (hp : GoodP p) (hr : GoodR r) (h : Aux p r x 1) : Controlled k 3 p srad r α c x.1 where
  range := by constructor <;> norm_num
  ok _ := screenZ_ok hp
  len_time := reset_srad
  len_far _ _ := rfl
  unique := uniqueDiffOn_screenDom hr
  cd := d.ok.cd
  cd_op x hx := ((ReductionTheory.schwarz_regular hr d.ok).cd x hx).of_le (by decide)
  time := d.ok.time
  outer := d.outer
  val := h.1
  y := d.y

lemma weak_half {u : V 4 → k.R} (h : SWeak k r u) : SWeak k (r/2) u where
  symm x hx := h.symm x (band_half hx)
  near_cd x hx := h.near_cd x (band_half hx)
  time x hx := h.time x (band_half hx)
  parity x hx := h.parity x (band_half hx)

section

variable [BoundaryTheory] [BoundaryAlgebra]
  {c : Hy ℝ} {u : Hy (V 4 → k.R)} {b : Hy Face.Aux}
  (h : Scene k 3 p srad R α c u)
  (hu : Ev (SOK k R u)) (hb : Ev (Face.Bound k α c (Face.bc k u b)))

include h hu hb

lemma upgrade [InteriorTheory] [Kerr.BLTheory] (hb' : ‖b‖ ≲ 1) :
    ∃ C : ℝ, 0 < C ∧ Ev (SBdX α p (R/2) C u) := by
  refine h.upgrade fun x a hx hl =>
    (h.lens hx hl).x_of_hc h.holder.1.le ?_
  have ha := hl.from_band hx
  have hw := wide_screen (p := p) (R := R) (.const _) ha
  suffices HC α 2 (Face.collar R a) u 1 from
    this.subset fun _ hy => ⟨hl.halo.trans hy.1, hy.2⟩
  rcases ha.eq_or_lt with he | he
  · have hd := (Lim.of_lit h.small).lt (.const 1) one_pos
    exact BoundaryTheory.boost h.holder h.exhaust.good hu (.of_forall (fun _ => rfl))
      ((hb.and hd).mono fun ⟨h, d⟩ => h.mono d.le) hb' he.symm
      (fun _ hy => h.val hy.2 hy.1.lim)
      ((h.source (h.exhaust.screen ⟨ha, .inl rfl⟩) hw).mono h.small.bound)
  · exact (h.interior he hw).subset fun _ hy => hy.1

lemma small [CompactTheory] [KernelTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory]
    (hb' : ‖b‖ ≲ 1) (hx : Ev (SBdX α p (R/2) C u)) :
    Ev (Aux p R (u, b) (1/2)) := by
  have weak := hu.mono fun h => h.weak
  obtain ⟨v, hv, vx, hn⟩ := CompactTheory.screen h.holder h.decay h.exhaust.half
    (weak.mono fun h => weak_half h) hx
  obtain ⟨d, hd⟩ := Lim.of_bound hb'
  have eq : SEq k 0 v 0 := by
    intro a ha
    have hl := (hn.here ha).operator (Kerr.bl 0)
    have ha' := h.exhaust.screen ha
    have ht := (h.source ha' (wide_screen (.const _) ha.1)).val a ⟨.refl _, ha'⟩
    exact hl.unique (.of_tiny (ht.trans_strict h.small))
  have ez : Face.bc k v d = 0 :=
    near_zero h.small hb (BoundaryTheory.bc_near h.exhaust.good weak hv
      (fun a ha y hy h₃ => hn a ⟨ha.ge, .inl rfl⟩ y (h₃.mono fun h => ⟨h.ge, .inl rfl⟩) hy)
      b d hd.halo)
  obtain ⟨w, hw, hwv, wx, wq, wz⟩ := BoundaryTheory.upgrade (a := d)
    h.holder h.decay hv vx SRegular.zero eq
    (by rw [ez]; exact (Face.OK.zero k).polished)
  obtain ⟨zero, rfl⟩ := KernelTheory.screen (p_open h.decay).1 hw wq wx.faded (wz.trans ez)
  have ht := hd.norm.lt (.const (1/2)) (by norm_num)
  refine (h.small_val ?_).and (ht.mono le_of_lt)
  intro x a hx hl
  have ha : a ∈ screenDom 0 := ⟨hl.from_band hx, .inl rfl⟩
  simpa only [(hwv ha).symm.trans (zero ha), Pi.zero_apply] using
    hn.values ha (hx.mono fun h => ⟨h.1, .inl rfl⟩) hl

end

theorem estimate_screen [CompactTheory] [KernelTheory] [ReductionTheory] [InteriorTheory]
    [BoundaryTheory] [BoundaryAlgebra] [Kerr.BLTheory] [Kerr.BLExtraTheory]
    (k : Rank) (ha : Goodα α) (hp : GoodP p) :
    ∃ M R₀ : ℝ, 0 < M ∧ 20 ≤ R₀ ∧
      ∀ {R C : ℝ} {u f : V 4 → k.R} {c : Face.Aux},
      (R = 0 ∨ R₀ ≤ R) → 0 ≤ C →
      SOK k R u → Outer R u → (R = 0 → Fades p u) →
      SEq k R u f → SBdY α p R C f → Face.Bound k α C (Face.bc k u c) →
      SBdX α p (R/2) (M*C) u ∧ ‖c‖ ≤ M*C := by
  obtain ⟨M, R₀, hM, h₀, h⟩ := estimate (fun r (_ : Unit) => Data (k := k) α p r)
    (fun r _ => Aux p r) (fun r _ => Goal α p r)
    (fun _ hr _ => data_homogeneous hr)
    (fun _ _ => aux_homogeneous) (fun _ _ => goal_homogeneous)
    (fun _ _ _ => (closed_bd ..).inter isClosed_Ici) (by
      intro R _ x c hr _ hc d aux
      have sc : Scene k 3 p srad R α c x.1 :=
        ⟨ha, hr, hc, ((d.and aux).and hr.good).mono fun ⟨⟨d, a⟩, hr⟩ => d.controlled hp hr a⟩
      have ok := d.mono fun h => h.ok
      have b := d.mono fun h => h.face
      have b' : ‖x.2‖ ≲ 1 := Bound.of_le (.of_forall (norm_nonneg _)) (aux.mono fun h => h.2)
      obtain ⟨C, _, hx⟩ := upgrade sc ok b b'
      exact ⟨small sc ok b b' hx, max C 1, (hx.and aux).mono fun ⟨h, a⟩ =>
        ⟨h.mono (le_max_left ..), a.2.trans (le_max_right ..)⟩⟩)
  refine ⟨M, R₀, hM, h₀, ?_⟩
  intro r C u f c hr nn d o faded e y b
  obtain ⟨D, vd⟩ := val_finite (p_open hp).1
    (fun x hx => (d.cd x hx).continuousAt.continuousWithinAt) d.time faded
  exact h r hr () (u, c) C nn ⟨d, o, y.congr (fun _ hx => (e hx).symm), b⟩
    ⟨max D ‖c‖, val_homogeneous.mono vd (le_max_left ..), le_max_right ..⟩

end Screen
end Apriori
end

/-!
## Local analysis near a singular weight

For the Schwarzschild a priori estimate with a degenerating weight
(bolt, near the meridian sources). Suppose on a neighborhood we
already have bounded a field in C^{1, 1/2}. We show the weighted
second-derivative estimate; and, when the source is infinitesimal
in its weight,

* regularity and the homogeneous equation for the limit,
* smallness of the Hölder seminorm of the first derivatives locally
  at small scales.

For the latter, average the field over short translations along the
last spatial coordinate. A key fact is that the degenerating length
scale dominates the absolute value of that coordinate, and even the
exponent 1/2 + α is integrable in that coordinate.
-/

section

namespace Apriori

local notation "β" => (1/2 : ℝ)

variable {α : ℝ} {k : Rank} {x y : Hy (V 4)} {a : V 4}
  {c d r : Hy ℝ}

structure Scale (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  bnd : d ≲ 1

lemma Scale.one : Scale 1 := ⟨.of_forall one_pos, .rfl⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (V 4 → E)}

/-- Scaled Hölder control, with the allowance d^{-1/2}. -/
def AtSize (α : ℝ) (x : Hy (V 4)) (d : Hy ℝ) (f : Hy (V 4 → E)) (c : Hy ℝ) :=
  HC α 0 (Halo 0) (f ∘ zoom x d) (c * d ^ (-β))

lemma AtSize.mono (h : AtSize α x d f c) (g : c ≲ r) : AtSize α x d f r :=
  HC.mono h (g.mul .rfl)

lemma atSize_iff (hd : Scale d) :
    AtSize α x d f c ↔ HC α 0 (Halo 0) (fun z => √d • f (zoom x d z)) c := by
  constructor
  · intro h
    exact (HC.const_smul h .rfl).mono (by ugrow [hd.pos])
  · intro h
    refine ((h.const_smul (Bound.rfl (x := (√d)⁻¹))).mono ?_).congr_f ?_
    · ugrow [hd.pos]
    filter_upwards [hd.pos] with i hd
    funext z
    exact inv_smul_smul₀ (Real.sqrt_pos.mpr hd).ne' _

lemma atSize_of_halo (ha : 0 ≤ α) (hf : HC α 0 (Halo a) f c) (hx : Lim x a) (hd : Scale d) :
    AtSize α x d f c :=
  (hf.comp_zoom x ha hd.bnd (fun _ h => (hx.zoom hd.bnd h).halo)).mono
    (by ugrow [hd.pos, hd.bnd])

lemma zoom_zero' (x : V 4) (d : ℝ) : zoom x d 0 = x := by simp [zoom]

lemma AtSize.val (h : AtSize α x d f c) : ‖f x‖ ≲ c * d ^ (-β) := by
  simpa only [Function.comp_apply, zoom_zero'] using HC.val h 0 (.refl _)

lemma unzoom (hd : Scale d) (h : dist x y ≺ d) :
    ∃ z : Hy (V 4), Halo 0 z ∧ Ev (zoom x d z = y ∧ dist (0 : V 4) z = dist x y / d) := by
  let z : Hy (V 4) := d⁻¹ • (y - x)
  have e : Ev (zoom x d z = y ∧ dist (0 : V 4) z = dist x y / d) := by
    filter_upwards [hd.pos] with i hd
    rw [dist_comm x, dist_eq_norm y x]
    simp [zoom, z, smul_inv_smul₀ hd.ne', norm_smul, abs_of_pos hd, div_eq_inv_mul]
  refine ⟨z, ?_, e⟩
  simp only [Halo, dist_comm _ (0 : V 4)]
  ugrow [e.right, h, hd.pos]

lemma AtSize.close (hd : Scale d) (hx : AtSize α x d f c) (h : dist x y ≺ d) :
    ‖f x - f y‖ ≲ c * dist x y ^ α * d ^ (-(β+α)) := by
  obtain ⟨z, hz, e⟩ := unzoom hd h
  refine (HC.diff hx 0 (.refl _) z hz).congr ?_ ?_
  · filter_upwards [e] with i e
    simp only [Function.comp_apply, zoom_zero', e.1]
  · filter_upwards [e, hd.pos] with i e hd
    rw [e.2, Real.div_rpow dist_nonneg hd.le, div_eq_mul_inv _ (d^α),
      ← Real.rpow_neg hd.le, neg_add, Real.rpow_add hd]
    exact (mul_assoc ..).trans
      ((congrArg _ (mul_left_comm ..)).trans (mul_assoc ..).symm)

lemma AtSize.far (ha : 0 ≤ α) (hd : Scale d) (hx : AtSize α x d f c)
    {D : Hy ℝ} (hn : Ev (0 ≤ D)) (h : ¬ D ≺ d) :
    ‖f x‖ ≲ c * D ^ α * d ^ (-(β+α)) := by
  have he := bnd_rpow ha (hd.pos.mono le_of_lt) hn (by ugrow [h, hd.pos])
  exact hx.val.trans (by ugrow [he, hd.pos])

lemma AtSize.osc (ha : 0 ≤ α) (hd : Scale d) (hr : Scale r)
    (hx : AtSize α x d f c) (hy : AtSize α y r f c) :
    ‖f x - f y‖ ≲ c * dist x y ^ α * (d ^ (-(β+α)) + r ^ (-(β+α))) := by
  have he : d ^ (-(β+α)) ≲ d ^ (-(β+α)) + r ^ (-(β+α)) := by ugrow [hd.pos, hr.pos]
  have hg : r ^ (-(β+α)) ≲ d ^ (-(β+α)) + r ^ (-(β+α)) := by ugrow [hd.pos, hr.pos]
  by_cases h : dist x y ≺ d
  · exact (hx.close hd h).trans (.mul .rfl he)
  by_cases h' : dist x y ≺ r
  · have hy' : dist y x ≺ r := by simpa only [dist_comm] using h'
    simpa only [← dist_eq_norm, dist_comm] using
      (hy.close hr hy').trans (.mul .rfl hg)
  exact bnd_norm_sub
    ((hx.far ha hd (.of_forall dist_nonneg) h).trans (.mul .rfl he))
    ((hy.far ha hr (.of_forall dist_nonneg) h').trans (.mul .rfl hg))

lemma AtSize.halo (ha : 0 ≤ α) (h : AtSize α a 1 f c) :
    HC α 0 (Halo a) f c := by
  simp only [AtSize, Real.one_rpow, mul_one] at h
  refine (h.translate (-a) ha ?_).congr_f ?_
  · intro z hz
    simpa using ((Lim.const (-a)).add hz.lim).halo
  · exact .of_forall (by intro i; funext z; simp [zoom])

end

/-! ### Affine approximation on zooming in -/

lemma alpha_beta (ha : Goodα α) : α ≤ β := ha.2.trans (by norm_num)

def coeff (k : Rank) (a : V 4) : JetTwo k.R →L[ℝ] k.R :=
  LC k (jetTwo (Kerr.bl 0) a)

lemma coeff_hc [Kerr.BLTheory] (k : Rank) (m : ℕ) (ha : Goodα α) (hx : a ∈ extDom) :
    HAt α m a (coeff k) :=
  hAt_of_cd (α_closed ha)
    (((analytic_LC k (g := jetTwo (Kerr.bl 0) a) (bl_metric hx).det_ne).comp a
      (cd_jetTwo (bl_metric hx).contDiffAt le_top)).of_le le_top)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def line (u : V 4 → E) (a y : V 4) : E :=
  u a + fderiv ℝ u a (y-a)

variable (u : V 4 → E) (a : V 4)

lemma line_cd (y) : ContDiffAt ℝ ω (line u a) y :=
  contDiffAt_const.add ((fderiv ℝ u a).contDiff.contDiffAt.comp y
    (contDiffAt_id.sub contDiffAt_const))

lemma line_pd (i) : pd i (line u a) = fun _ => pd i u a := by
  funext y
  have h : HasFDerivAt (line u a) (fderiv ℝ u a) y :=
    (((fderiv ℝ u a).hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const a)).const_add (u a)
  rw [pd, h.fderiv]; rfl

lemma line_grad (y) : grad (line u a) y = grad u a := by ext; simp [grad, line_pd]

lemma line_hess (y) : hess (line u a) y = 0 := by
  ext; simp [hess, line_pd, pd]

lemma line_time (hd : ContDiffAt ℝ ∞ u a) (hs : StationaryAt u a) (y) :
    StationaryAt (line u a) y := by
  have path : HasDerivAt (fun t : ℝ => a + t • dt) dt 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const dt).const_add a
  have ha' : HasFDerivAt u (fderiv ℝ u a) (a + (0:ℝ) • dt) := by
    simpa using (hd.differentiableAt (by simp)).hasFDerivAt
  have h : fderiv ℝ u a dt = 0 :=
    (ha'.comp_hasDerivAt 0 path).unique ((hasDerivAt_const _ (u a)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by rw [Function.comp_apply, ← shiftT_eq_add_smul]; exact hs t))
  intro t
  rw [line, line, shiftT_eq_add_smul, add_sub_right_comm, map_add, map_smul, h, smul_zero, add_zero]

lemma line_subtract (y) (hd : ContDiffAt ℝ ∞ u y) :
    grad (u - line u a) y = grad u y - grad u a ∧ hess (u - line u a) y = hess u y := by
  have e := congrArg Prod.snd (jetTwo_sub (hd.of_le (by decide)) ((line_cd u a y).of_le le_top))
  change (grad _ _, hess _ _) = (grad u y - grad _ _, hess u y - hess _ _) at e
  simpa only [line_grad, line_hess, sub_zero, Prod.mk.injEq] using e

lemma grad_rescale (d y) :
    grad (u ∘ zoom a d) y = d • grad u (zoom a d y) :=
  congrArg (fun s => s.2.1) (jetTwo_zoom u a d y)

lemma hess_rescale (d y) :
    hess (u ∘ zoom a d) y = d^2 • hess u (zoom a d y) :=
  congrArg (fun s => s.2.2) (jetTwo_zoom u a d y)

end

structure Framed (a : V 4) (u : Hy (V 4 → k.R)) : Prop where
  ext : a ∈ extDom
  low : HAt β 1 a u
  cd (x : Hy (V 4)) : Lim x a → Ev (ContDiffAt ℝ ∞ u x)
  time (x : Hy (V 4)) : Lim x a → Ev (StationaryAt u x)

variable {u : Hy (V 4 → k.R)}

namespace Framed
variable (h : Framed a u)
include h

lemma affine (ha : Goodα α) (hx : Lim x a) : HAt α 2 a (line u x) :=
  (HC.const (h.low.val x hx.halo)).add
    ((HC.const (h.low.fderiv.val x hx.halo) |>.clm_apply
      ((HC.id (α_closed ha) (fun _ hy => hy.lim.bound)).sub (HC.const hx.bound))).of_one_mul)

lemma affine_op [Kerr.BLTheory] (ha : Goodα α) (hx : Lim x a) :
    HAt α 0 a (schwarzOp k (line u x)) :=
  ((coeff_hc k 0 ha h.ext).clm_apply (h.affine ha hx).state).of_one_mul

lemma taylor (hx : Lim x a) (hd : Scale d) (hy : Halo 0 y) :
    ‖(u - line u x) (zoom x d y)‖ ≲ d^(1+β) := by
  obtain ⟨_, hr, C, _, g⟩ := hAt_iff.mp h.low
  have hv : dist (zoom x d y) x ≲ d := by
    simp only [zoom, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hv := hy.lim.bound
    ugrow [hv]
  have hp := bnd_rpow (by norm_num : 0 ≤ β)
    (.of_forall dist_nonneg) (hd.pos.mono le_of_lt) hv
  have hu : Ev (‖(u - line u x) (zoom x d y)‖ ≤
      (4*C) * dist (zoom x d y) x ^ β * dist (zoom x d y) x) := by
    filter_upwards [g, hx.halo.ball hr, (hx.zoom hd.bnd hy).halo.ball hr] with i h hx hy
    rw [Pi.sub_apply, line, ← sub_sub]
    exact_mod_cast h.taylor (by norm_num) (convex_ball ..) hx hy
  exact (Bound.of_le (.of_forall (norm_nonneg _)) hu).trans
    (((Bound.const (4*C)).mul hp |>.mul hv).trans (by ugrow [hd.pos]))

variable [Kerr.BLTheory] [InteriorTheory]

/-- The remainder after subtracting the affine Taylor field.
The interior boost applies at scale d, taking advantage of the
source estimate at this same scale. -/
lemma boost_remainder (ha : Goodα α) (hx : Lim x a) (hd : Scale d)
    (hf : AtSize α x d (schwarzOp k u) 1) :
    HC α 2 (Halo 0) ((u - line u x) ∘ zoom x d) (d ^ (1+β)) := by
  have bg : HAt α 2 0 ((Kerr.bl 0) ∘ zoom x d) :=
    (hAt_of_cd (α_closed ha) ((bl_metric h.ext).contDiffAt.of_le le_top)).comp_zoom
      x ha.1.le hd.bnd (fun _ hy => (hx.zoom hd.bnd hy).halo)
  have rhs := (HC.sub hf (atSize_of_halo ha.1.le (h.affine_op ha hx) hx hd)).const_smul
    (Bound.rfl (x := d^2))
  refine InteriorTheory.boost (α_open ha) (InteriorTheory.static_bl h.ext) ?_ bg
    (rhs.mono (by ugrow [hd.pos])) ?_ (fun _ => h.taylor hx hd) ?_ ?_
  · simpa only [Function.comp_apply, zoom_zero'] using
      (hx.map (bl_metric h.ext).contDiffAt.continuousAt).halo
  · refine exists_hc (α_closed ha) (fun y hy => ?_)
    filter_upwards [h.cd _ (hx.zoom hd.bnd hy)] with i g
    exact ((g.of_le (by decide)).sub ((line_cd ..).of_le le_top)).comp y (zoom_cd ..)
  · intro y hy
    filter_upwards [h.time _ (hx.zoom hd.bnd hy), h.cd _ hx, h.time _ hx] with i h g h'
    exact stationary_zoom (fun t => congrArg₂ (· - ·) (h t) (line_time _ _ g h' _ t))
  · intro y hy
    filter_upwards [h.cd _ (hx.zoom hd.bnd hy)] with i g
    refine (L_zoom ..).trans (congrArg (d^2 • ·) ?_)
    change coeff k _ (jetTwo _ (zoom x d y)) = _
    rw [jetTwo_sub (g.of_le (by decide)) ((line_cd ..).of_le le_top), map_sub]
    rfl

lemma hess_at (ha : Goodα α) (hx : Lim x a) (hd : Scale d)
    (hf : AtSize α x d (schwarzOp k u) 1) :
    AtSize α x d (hess u) 1 := by
  have hb := (h.boost_remainder ha hx hd hf).hess.const_smul (Bound.rfl (x := (d^2)⁻¹))
  refine (hb.mono (by ugrow [hd.pos])).congrHalo fun y hy => ?_
  filter_upwards [hd.pos, h.cd _ (hx.zoom hd.bnd hy)] with i hd g
  rw [hess_rescale, inv_smul_smul₀ (pow_ne_zero 2 hd.ne'), (line_subtract _ _ _ g).2]
  rfl

lemma jet_at (ha : Goodα α) (hx : Lim x a) (hd : Scale d)
    (hf : AtSize α x d (schwarzOp k u) 1) :
    AtSize α x d (jetTwo u) 1 :=
  have hl := h.low.decrease ha.1.le (alpha_beta ha)
  HC.prodMk (atSize_of_halo ha.1.le (hl.lower (by decide)) hx hd)
    (HC.prodMk (atSize_of_halo ha.1.le hl.grad hx hd) (h.hess_at ha hx hd hf))

lemma close_grad (ha : Goodα α) (hx : Lim x a) (hd : Scale d)
    (hf : AtSize α x d (schwarzOp k u) 1) (hy : dist x y ≺ d) :
    ‖grad u x - grad u y‖ ≲ d^(-β) * dist x y := by
  obtain ⟨z, hz, he⟩ := unzoom hd hy
  have b := (h.boost_remainder ha hx hd hf).grad.lip (.halo _) 0 (.refl _) z hz
  have b' : d * ‖grad u x - grad u y‖ ≲ d^(1+β) * (dist x y/d) := by
    refine b.congr ?_ (he.right.mono (congrArg _))
    filter_upwards [hd.pos, h.cd _ hx, h.cd _ (hx.zoom hd.bnd hz), he] with i hd g g' e
    rw [grad_rescale, grad_rescale, zoom_zero', (line_subtract _ _ _ g).1,
      (line_subtract _ _ _ g').1, e.1, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  ugrow [b', hd.pos]

end Framed

/-! ### Finite averaging -/

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def mean (N : ℕ) (F : ℕ → E) := (N:ℝ)⁻¹ • ∑ j ∈ Finset.range N, F j

namespace mean

variable {N : ℕ} {F G : ℕ → E}

lemma const (hn : 0 < N) (a : E) : mean N (fun _ => a) = a := by
  have : (N:ℝ) ≠ 0 := by positivity
  simp only [mean, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ this]

lemma congr (h : ∀ j, j < N → F j = G j) : mean N F = mean N G := by
  unfold mean
  rw [Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj))]

lemma add : mean N (fun j => F j + G j) = mean N F + mean N G := by
  simp [mean, Finset.sum_add_distrib]

lemma sub : mean N F - mean N G = mean N (fun j => F j - G j) := by
  simp [mean, Finset.sum_sub_distrib, smul_sub]

lemma mul (a : ℝ) (W : ℕ → ℝ) :
    mean N (fun j => a * W j) = a * mean N W := by
  unfold mean; rw [← Finset.mul_sum, smul_eq_mul, smul_eq_mul, mul_left_comm]

lemma apply {X : Type} (V : ℕ → X → E) (x) :
    mean N V x = mean N (fun j => V j x) := by simp [mean]

end mean

end

namespace mean

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma le {N : ℕ} {F : ℕ → E} {W : ℕ → ℝ} (h : ∀ j, j < N → ‖F j‖ ≤ W j) :
    ‖mean N F‖ ≤ mean N W := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (Finset.sum_le_sum (fun _ hj => h _ (Finset.mem_range.mp hj)))) (by positivity)

lemma bound {N : Hy ℕ} {F : Hy (ℕ → E)} (W : Hy (ℕ → ℝ))
    (hw : ∀ j : Hy ℕ, Ev (j < N) → Ev (0 ≤ W j))
    (hf : ∀ j : Hy ℕ, Ev (j < N) → ‖F j‖ ≲ W j) :
    ‖mean N F‖ ≲ mean N W := by
  by_contra h
  obtain ⟨M, hM, g⟩ := overspill
    (fun m => ¬ |‖mean N F‖| ≤ ((m:ℝ) + 1) * |mean N W|)
    (fun n => ev_not.mpr fun e => h ⟨_, by positivity, e⟩)
  have all : Ev (∀ j : ℕ, j < N → ‖F j‖ ≤ ((M:ℝ) + 1) * W j) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
    obtain ⟨C, _, f⟩ := hf j hj
    filter_upwards [hw j hj, f, near_atTop.mp (hM.map tendsto_natCast_atTop_atTop) C] with i hw f hC
    rw [abs_of_nonneg hw, abs_norm] at f
    exact f.trans (mul_le_mul_of_nonneg_right (hC.trans (le_add_of_nonneg_right zero_le_one)) hw)
  refine ev_not.mp g (all.mono ?_)
  intro i all
  have t := le all
  rw [mul] at t
  rw [abs_norm]
  exact t.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

lemma uniform {N : Hy ℕ} {F : Hy (ℕ → E)} (hn : Ev (0 < N))
    (hf : ∀ j : Hy ℕ, Ev (j < N) → ‖F j‖ ≲ c) :
    ‖mean N F‖ ≲ c :=
  ((bound (fun _ => |c|) (fun _ _ => .of_forall (abs_nonneg _))
    (fun j h => (hf j h).trans (abs_same _).2)).congr
      (.of_forall rfl) (hn.mono (fun h => const h _))).trans (abs_same _).1

lemma sum_cd {s : Finset ℕ} {V : ℕ → V 4 → E} {x} {n : ℕ∞ω}
    (h : ∀ j ∈ s, ContDiffAt ℝ n (V j) x) :
    ContDiffAt ℝ n (∑ j ∈ s, V j) x := by
  simpa only [← Finset.sum_apply] using ContDiffAt.sum h

variable {N : ℕ} {U : ℕ → V 4 → E} {b : V 4}

lemma cd {n : ℕ∞ω} (h : ∀ j, j < N → ContDiffAt ℝ n (U j) b) :
    ContDiffAt ℝ n (mean N U) b :=
  (sum_cd (fun j hj => h j (Finset.mem_range.mp hj))).const_smul ((N:ℝ)⁻¹)

lemma jet (h : ∀ j, j < N → ContDiffAt ℝ ∞ (U j) b) :
    jetTwo (mean N U) b = mean N (fun j => jetTwo (U j) b) := by
  rw [mean, jetTwo_smul, mean]
  refine congrArg _ ?_
  induction N with
  | zero => simp [jetTwo_zero]
  | succ n ih =>
    have h' := fun j (hj : j < n) => h j (Nat.lt_succ_of_lt hj)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, jetTwo_add, ih h']
    · exact sum_cd (fun j hj => (h' j (Finset.mem_range.mp hj)).of_le (by decide))
    · exact (h n (by omega)).of_le (by decide)

lemma map {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : E →L[ℝ] E') (F : ℕ → E) : L (mean N F) = mean N (fun j => L (F j)) := by simp [mean]

lemma gradient (h : ∀ j, j < N → ContDiffAt ℝ ∞ (U j) b) :
    grad (mean N U) b = mean N (fun j => grad (U j) b) :=
  let L : JetTwo E →L[ℝ] (Fin 4 → E) :=
    (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
  (congrArg L (jet h)).trans (map L _)

lemma op {V : ℕ → V 4 → k.R}
    (h : ∀ j, j < N → ContDiffAt ℝ ∞ (V j) b) :
    schwarzOp k (mean N V) b = mean N (fun j => schwarzOp k (V j) b) :=
  (congrArg (coeff k b) (jet h)).trans (map _ _)

lemma hc {n : Hy ℕ} (hn : Ev (0 < n)) (F : Hy (ℕ → V 4 → E))
    (h : ∀ j : Hy ℕ, Ev (j < n) → HC α 0 (Halo a) (F j) c) :
    HC α 0 (Halo a) (mean n F) c := by
  refine HC.order_zero ?_ ?_ ?_
  · intro x hx
    have g : Ev (∀ j, j < n → ContDiffAt ℝ 0 (F j) x) :=
      ev_forall.mpr fun j => ev_imp.mpr fun hj => (h j hj).cd x hx
    exact g.mono cd
  · intro x hx
    simp only [apply]
    exact uniform hn (fun j hj => (h j hj).val x hx)
  · intro x hx y hy
    simp only [apply, sub]
    exact uniform hn (fun j hj => (h j hj).diff x hx y hy)

lemma near {n : Hy ℕ} {v : Hy E} {F : Hy (ℕ → E)} (hn : Ev (0 < n))
    (h : ∀ j : Hy ℕ, Ev (j < n) → ‖v - F j‖ ≲ c) : ‖v - mean n F‖ ≲ c := by
  refine (uniform (F := fun j => v - F j) hn h).congr (hn.mono fun hn => ?_) (.of_forall rfl)
  rw [←sub, const hn]

end mean

namespace Framed

variable {U : Hy (ℕ → V 4 → k.R)} {n : Hy ℕ}

lemma cds (h : ∀ j : Hy ℕ, Ev (j < n) → Framed a (U j))
    (hx : Lim x a) : Ev (∀ j, j < n → ContDiffAt ℝ ∞ (U j) x) :=
  ev_forall.mpr fun j => ev_imp.mpr fun hj => (h j hj).cd x hx

lemma average (hn : Ev (0 < n)) (h : ∀ j : Hy ℕ, Ev (j < n) → Framed a (U j)) :
    Framed a (mean n U) where
  ext := (h 0 hn).ext
  low := by
    refine hc_of_grad (fun _ hx => (cds h hx.lim).mono fun h => (mean.cd h).of_le (by decide))
      (mean.hc hn U (fun j hj => (h j hj).low.lower (by decide))) ?_
    refine (mean.hc hn (fun j => grad (U j)) (fun j hj => (h j hj).low.grad)).congrHalo
      (fun _ hx => (cds h hx.lim).mono fun h => ?_)
    rw [mean.apply, mean.gradient h]
  cd _ hx := (cds h hx).mono mean.cd
  time x hx := by
    have g : Ev (∀ j, j < n → StationaryAt (U j) x) :=
      ev_forall.mpr fun j => ev_imp.mpr fun hj => (h j hj).time x hx
    refine g.mono fun g t => ?_
    rw [mean.apply, mean.apply]
    exact mean.congr fun j hj => g j hj t

end Framed

section

variable {n : Hy ℕ} {l : Hy (ℕ → V 4 → ℝ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Hy (ℕ → V 4 → E)} {b : Hy ℝ}

/-- Collect fields whose d^{-1/2} scale-bound is known at variable
lengths; infer the bound for the mean at a fixed scale, using two
moments of the length, for values and two-point differences. -/
lemma collect (ha : Goodα α) (hd : Scale d) (hb : Ev (0 < b))
    (hf : ∀ (j : Hy ℕ) (x : Hy (V 4)), Ev (j < n) → Lim x a →
      Scale (l j x) ∧ AtSize α x (l j x) (F j) b ∧ Ev (ContDiffAt ℝ 0 (F j) x))
    (hm : ∀ s ∈ Set.Icc β (3/4), ∀ x : Hy (V 4), Lim x a →
      b * mean n (fun j => l j x ^ (-s)) ≲ c * d ^ (-s))
    (hx : Lim x a) :
    AtSize α x d (mean n F) c := by
  refine HC.order_zero ?_ ?_ ?_
  · intro y hy
    have g : Ev (∀ j, j < n → ContDiffAt ℝ 0 (F j) (zoom x d y)) :=
      ev_forall.mpr fun j => ev_imp.mpr fun hj => (hf j _ hj (hx.zoom hd.bnd hy)).2.2
    exact g.mono fun h => (mean.cd h).comp _ (zoom_cd ..)
  · intro y hy
    simp only [Function.comp_apply, mean.apply]
    have hy' := hx.zoom hd.bnd hy
    refine (mean.bound (fun j => b * l j (zoom x d y) ^ (-β)) ?_
      (fun j hj => (hf j _ hj hy').2.1.val)).trans ?_
    · intro j hj
      filter_upwards [hb, (hf j _ hj hy').1.pos] with i hb hl
      positivity
    · simp only [mean.mul]
      exact hm _ (by constructor <;> norm_num) _ hy'
  · intro y hy z hz
    simp only [Function.comp_apply, mean.apply, mean.sub]
    let Y : Hy (V 4) := zoom x d y
    let Z : Hy (V 4) := zoom x d z
    have hY : Lim Y a := hx.zoom hd.bnd hy
    have hZ : Lim Z a := hx.zoom hd.bnd hz
    refine (mean.bound (fun j => b * dist Y Z ^ α *
      (l j Y ^ (-(β+α)) + l j Z ^ (-(β+α)))) ?_ ?_).trans ?_
    · intro j hj
      filter_upwards [hb, (hf j _ hj hY).1.pos, (hf j _ hj hZ).1.pos] with i hb h₁ h₂
      positivity
    · intro j hj
      obtain ⟨s, f, _⟩ := hf j _ hj hY
      obtain ⟨t, g, _⟩ := hf j _ hj hZ
      exact f.osc ha.1.le s t g
    · simp only [mean.mul, mean.add]
      have h := hm (β+α) (by constructor <;> linarith [ha.1, ha.2])
      refine (((h _ hY).add (h _ hZ)).mul (Bound.rfl (x := dist Y Z ^ α))).congr
        (.of_forall ?_) (hd.pos.mono ?_)
      · intro i
        rw [← mul_add, mul_right_comm]
      · intro i hd
        unfold Y Z
        rw [dist_zoom, abs_of_pos hd, Real.mul_rpow hd.le dist_nonneg,
          ← mul_assoc, mul_assoc _ (_ ^ (-(β+α))) _, ← Real.rpow_add hd, neg_add, neg_add_cancel_right]

end

/-! ### Moment bound for an evenly spaced grid

Average of the negative-power weight along the grid, by
telescoping a primitive. -/

namespace Primitive
open scoped RealArith

def P (s w : ℝ) := w⁺ ^ (1-s) - w⁻ ^ (1-s)

variable {s b c M : ℝ}

lemma drop (hs : s ∈ Set.Ioo 0 1) (hc : 0 ≤ c) (h : c ≤ b) (hm : b ≤ M) :
    (b-c) * ((1-s) * M^(-s)) ≤ b^(1-s) - c^(1-s) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have hb : 0 < b := hc.trans_lt h
  have hp := sub_nonneg.mpr hs.2.le
  have g := rpow_one_add_le_one_add_mul_self
    (s := (c-b)/b) ((le_div_iff₀ hb).mpr (by rarith [hc])) hp (sub_le_self _ hs.1.le)
  rw [show 1+(c-b)/b = c/b by rw [sub_div, div_self hb.ne']; rarith,
    Real.div_rpow hc hb.le, div_le_iff₀ (by positivity), add_mul, one_mul] at g
  have e : (c-b)/b * b^(1-s) = (c-b) * b^(-s) := by
    rw [sub_eq_add_neg 1, Real.rpow_add hb, Real.rpow_one, ←mul_assoc,
      div_mul_cancel₀ _ hb.ne']
  rw [mul_assoc (1-s), e] at g
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hb hm (neg_nonpos.mpr hs.1.le)) hp) (sub_nonneg.mpr h.le)) ?_
  rarith [g]

lemma lower (hs : s ∈ Set.Ioo 0 1) (h : c ≤ b)
    (h₁ : -c ≤ M) (h₂ : b ≤ M) :
    (b-c) * ((1-s) * M^(-s)) ≤ P s b - P s c := by
  have hM : 0 ≤ M := by rarith [h, h₁, h₂]
  have hp : c⁺ ≤ b⁺ := max_le_max h le_rfl
  have hm : b⁻ ≤ c⁻ := max_le_max (neg_le_neg h) le_rfl
  have u := drop hs (posPart_nonneg _) hp (max_le h₂ hM)
  have v := drop hs (negPart_nonneg _) hm (max_le h₁ hM)
  have e : b-c = (b⁺-c⁺)+(c⁻-b⁻) := by rarith [posPart_sub_negPart b, posPart_sub_negPart c]
  rw [e, add_mul, P, P]
  exact le_trans (add_le_add u v) (by rarith)

lemma upper (hs : s ∈ Set.Ioo 0 1) (h : c ≤ b) :
    P s b - P s c ≤ (b-c)^(1-s)+(b-c)^(1-s) := by
  have hp := sub_nonneg.mpr hs.2.le
  have hr (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ (b-c)+y) :
      x^(1-s) ≤ (b-c)^(1-s) + y^(1-s) :=
    (Real.rpow_le_rpow hx hxy hp).trans
      (Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hy hp (sub_le_self _ hs.1.le))
  have e := hr _ _ (posPart_nonneg b) (posPart_nonneg c) (max_le
    (by rarith [show c ≤ c⁺ from le_max_left ..])
    (add_nonneg (sub_nonneg.mpr h) (posPart_nonneg _)))
  have f := hr _ _ (negPart_nonneg c) (negPart_nonneg b) (max_le
    (by rarith [show -b ≤ b⁻ from le_max_left ..])
    (add_nonneg (sub_nonneg.mpr h) (negPart_nonneg _)))
  rw [P, P]; rarith [e, f]

def kappa (s : ℝ) := (1-s) * (2:ℝ)^(-s)

lemma kp (hs : s ∈ Set.Ioo 0 1) : 0 < kappa s :=
  mul_pos (sub_pos.mpr hs.2) (by positivity)

lemma step (hs : s ∈ Set.Ioo 0 1) {d : ℝ}
    (hd : 0 < d) (hc : |c| ≤ M) (hm : d ≤ M) :
    d * kappa s * M^(-s) ≤ P s (c+d) - P s c := by
  have u := abs_le.mp hc
  have g := lower hs (show c ≤ c+d from le_add_of_nonneg_right hd.le)
    (M := 2*M) (by rarith [u.1, hd, hm]) (by rarith [u.2, hm])
  rw [add_sub_cancel_left, Real.mul_rpow (by norm_num) (hd.trans_le hm).le] at g
  rw [kappa, mul_assoc, mul_assoc]
  exact g

lemma grid (hs : s ∈ Set.Ioo 0 1) {n : ℕ} {τ : ℝ} (hn : 0 < n) (ht : 0 < τ)
    (w : ℕ → ℝ) (hw : ∀ j, j < n → |c + j*(τ/n)| ≤ w j ∧ τ/n ≤ w j) :
    |mean n (fun j => w j ^ (-s))| ≤ (2/kappa s) * τ^(-s) := by
  let d := τ / n
  have hd : 0 < d := by unfold d; positivity
  have e : (n:ℝ) * d = τ := mul_div_cancel₀ _ (by positivity)
  have g (j : ℕ) (hj : j ∈ Finset.range n) :
      d * kappa s * w j ^ (-s) ≤ P s (c + (j+1:ℕ)*d) - P s (c + j*d) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ←add_assoc]
    obtain ⟨u, v⟩ := hw _ (Finset.mem_range.mp hj)
    exact step hs hd u v
  have b := Finset.sum_le_sum g
  rw [←Finset.mul_sum, Finset.sum_range_sub (fun j => P s (c + j*d)),
    e, Nat.cast_zero, zero_mul, add_zero] at b
  have b' := b.trans (upper hs (le_add_of_nonneg_right ht.le))
  rw [add_sub_cancel_left, ←two_mul, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one] at b'
  rw [mean, smul_eq_mul, abs_of_nonneg]
  · apply le_of_mul_le_mul_left _ (mul_pos ht (kp hs))
    rw [←mul_assoc, mul_right_comm τ, ← div_eq_mul_inv τ]
    refine b'.trans ?_
    rw [←mul_assoc (τ*kappa s), mul_assoc τ, mul_div_cancel₀ _ (kp hs).ne', mul_left_comm, mul_assoc]
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj =>
      Real.rpow_nonneg (hd.trans_le (hw j (Finset.mem_range.mp hj)).2).le _)

lemma grid_hy (hs : s ∈ Set.Ioo 0 1) {n : Hy ℕ} {τ : Hy ℝ} (c : Hy ℝ) (w : Hy (ℕ → ℝ))
    (hn : Ev (0 < n)) (ht : Ev (0 < τ))
    (hw : ∀ j : Hy ℕ, Ev (j < n) → Ev (|c + j*(τ/n)| ≤ w j ∧ τ/n ≤ w j)) :
    mean n (fun j => w j ^ (-s)) ≲ τ^(-s) := by
  have a : Ev (∀ j, j < n → |c + j*(τ/n)| ≤ w j ∧ τ/n ≤ w j) :=
    ev_forall.mpr fun j => ev_imp.mpr (hw j)
  refine ⟨_, div_pos (by norm_num : (0:ℝ) < 2) (kp hs), ?_⟩
  filter_upwards [hn, ht, a] with i hn ht hw
  rw [abs_of_pos (Real.rpow_pos_of_pos ht (-s))]
  exact grid hs hn ht w hw

end Primitive

/-! ### Small-source cusp

The hypotheses hold on a full halo. There is a length scale at
each point, and a bound on the source measured at that scale.
The length dominates the last coordinate and also some internal
floor. -/

structure Fleck (t : Hy ℝ) : Prop where
  pos : Ev (0 < t)
  tiny : t ≺ 1

lemma Fleck.scale (h : Fleck c) : Scale c := ⟨h.pos, h.tiny.bound⟩

structure Cusp (α : ℝ) (a : V 4) (u : Hy (V 4 → k.R)) (c : Hy ℝ)
    (l : Hy (V 4 → ℝ)) : Prop extends Framed a u where
  holder : Goodα α
  small : Fleck c
  scale (x : Hy (V 4)) : Lim x a → Scale (l x)
  floor : ∃ e : Hy ℝ, Ev (0 < e) ∧ ∀ x : Hy (V 4), Lim x a → Ev (e ≤ l x ∧ |x 3| ≤ l x)
  source (x : Hy (V 4)) : Lim x a → AtSize α x (l x) (schwarzOp k u) c

variable {l : Hy (V 4 → ℝ)} {t : Hy ℝ} {p : Hy (V 4)}

lemma near_add (hp : Lim p 0) (hx : Lim x a) : Lim (p+x) a := by simpa using hp.add hx

lemma near_of_le (ht : Fleck t) (h : Ev (‖p‖ ≤ t)) : Lim p 0 :=
  Lim.of_tiny ((Bound.of_le (.of_forall (norm_nonneg _)) h).trans_strict ht.tiny)

lemma Framed.translate (h : Framed a u) (hp : Lim p 0) :
    Framed a (fun y => u (p+y)) where
  ext := h.ext
  low := h.low.translate p (by norm_num) fun _ hx => (near_add hp hx.lim).halo
  cd x hx := (h.cd _ (near_add hp hx)).mono fun h => h.comp x
    (contDiffAt_const.add contDiffAt_id)
  time _ hx := (h.time _ (near_add hp hx)).mono fun h t => by
    dsimp only
    rw [shiftT_eq_add_smul, ← add_assoc, ←shiftT_eq_add_smul, h t]

lemma Framed.cd_op [Kerr.BLTheory] (h : Framed a u) (hx : Lim x a) :
    Ev (ContDiffAt ℝ 0 (schwarzOp k u) x) :=
  ((h.cd _ hx).and (Exhaust.zero.bolt hx h.ext)).mono fun ⟨hu, hx⟩ =>
    cd_L ((bl_metric hx.1).contDiffAt.of_le le_top) (bl_metric hx.1).det_ne hu (by decide)

namespace Cusp

variable [Kerr.BLTheory] [InteriorTheory] (h : Cusp α a u c l)
include h

lemma hess (hx : Lim x a) : AtSize α x (l x) (Reg.hess u) 1 :=
  h.hess_at h.holder hx (h.scale _ hx) ((h.source _ hx).mono h.small.tiny.bound)

/-- Commuting the operator with a small translation. -/
lemma shift (ht : Fleck t) (hp : Ev (‖p‖ ≤ t)) (hx : Lim x a) :
    AtSize α x (l (p+x)) (schwarzOp k (fun y => u (p+y))) (c+t) := by
  have pn := near_of_le ht hp
  have hl := near_add pn hx
  let d : Hy ℝ := l (p+x)
  have hd : Scale d := h.scale _ hl
  have hs := h.source _ hl
  have hj := h.jet_at h.holder hl hd (hs.mono h.small.tiny.bound)
  have co : HC α 0 (Halo a) (fun y => coeff k y - coeff k (p+y)) t := by
    have co' := (coeff_hc k 1 h.holder h.ext).translate_sub (U := Halo a) 0 p
      (fun _ hx _ hz => (near_add
        ((SegClosed.halo 0) _ (.refl _) _ pn.halo _ hz).lim hx.lim).halo)
    simp only [zero_add, one_mul, dist_zero_left] at co'
    exact co'.mono (Bound.of_le (.of_forall (norm_nonneg _)) hp)
  have ch := (co.comp_zoom x h.holder.1.le hd.bnd
    (fun _ hy => (hx.zoom hd.bnd hy).halo)).clm_apply hj
  have ce : c ≲ c+t := by ugrow [ht.pos, h.small.pos]
  have te : t ≲ c+t := by ugrow [ht.pos, h.small.pos]
  refine ((ch.mono ?_).add (hs.mono ce)).congr_f (.of_forall ?_)
  · simpa using te.mul (Bound.rfl (x := d ^ (-β)))
  · intro i
    funext y
    have e : zoom (p+x) d y = p + zoom x d y := add_assoc ..
    change (coeff k _ - coeff k _ : JetTwo k.R →L[ℝ] k.R) (jetTwo u (zoom (p+x) d y)) +
      coeff k (zoom (p+x) d y) (jetTwo u (zoom (p+x) d y)) =
      coeff k (zoom x d y) (jetTwo (fun z => u (p+z)) _)
    rw [jetTwo_translate, e, sub_apply, sub_add_cancel]

end Cusp

lemma grid_size {e : Hy ℝ} (ht : Ev (0 < t)) (he : Ev (0 < e)) :
    ∃ n : Hy ℕ, Ev (0 < n) ∧ Ev (t/n ≤ e) := by
  rw [show (∃ n : Hy ℕ, Ev (0 < n) ∧ Ev (t/n ≤ e)) ↔
      Ev (∃ n : ℕ, 0 < n ∧ t/n ≤ e) by simp only [ev_exists, ev_and]]
  filter_upwards [ht, he] with i ht he
  obtain ⟨n, h⟩ := exists_nat_gt (t/e)
  have hn : 0 < (n:ℝ) := (div_pos ht he).trans h
  exact ⟨n, by exact_mod_cast hn, (div_le_iff₀ hn).mpr ((div_le_iff₀' he).mp h.le)⟩

def grid (t : ℝ) (n j : ℕ) : V 4 := Pi.single 3 (j * (t/n))

lemma grid_le {n j : ℕ} {t : ℝ} (ht : 0 < t) (hj : j < n) : ‖grid t n j‖ ≤ t := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_le j).trans_lt hj |>.ne'
  have hw : (j:ℝ) * (t/n) ≤ t :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)).trans_eq
      (mul_div_cancel₀ _ hn)
  simpa only [grid, Pi.norm_single, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ j*(t/n) by positivity)] using hw

lemma shift_effect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {m : ℕ} (hf : HAt β m a f)
    (ht : Fleck t) (hx : Lim x a) (hp : Ev (‖p‖ ≤ t)) :
    ‖f x - f (p+x)‖ ≲ t ^ β := by
  have hv : dist x (p+x) ≲ t := by
    simpa using (Bound.of_le (.of_forall (norm_nonneg _)) hp)
  refine (hf.diff x hx.halo (p+x) (near_add (near_of_le ht hp) hx).halo).trans ?_
  simpa using bnd_rpow (by norm_num : 0 ≤ β)
    (.of_forall dist_nonneg) (ht.pos.mono le_of_lt) hv

lemma Framed.grid_grad (h : Framed a u) {n : Hy ℕ} (hx : Lim x a)
    (ht : Fleck t) (hn : Ev (0 < n))
    (g : ∀ j : Hy ℕ, Ev (j < n) → Ev (‖grid t n j‖ ≤ t)) :
    ‖grad u x - grad (mean n (fun j y => u (grid t n j + y))) x‖ ≲ t ^ β := by
  refine (mean.near hn (F := fun j => grad u (grid t n j + x))
    (fun j hj => shift_effect h.low.grad ht hx (g j hj))).congr ?_ (.of_forall rfl)
  have hd := cds (n := n) (U := fun j y => u (grid t n j + y))
    (fun j hj => h.translate (near_of_le ht (g j hj))) hx
  filter_upwards [hd] with i hd
  rw [mean.gradient hd]
  exact congrArg (fun v => ‖grad u x - v‖) (mean.congr fun j _ =>
    congrArg (fun v => v.2.1) (jetTwo_translate u _ _).symm)

namespace Cusp

variable [Kerr.BLTheory] [InteriorTheory] (h : Cusp α a u c l)
include h

/-- Smooth by averaging shifts at scale t. The source is controlled
at another scale d, under a condition on t, d, c and the intended bound.
The condition pays both for the source and for varying the coefficients. -/
lemma smooth {b : Hy ℝ} (hx : Lim x a) (hd : Scale d) (ht : Fleck t)
    (pay : ∀ s ∈ Set.Icc β (3/4), (c+t)*t^(-s) ≲ b*d^(-s)) :
    ∃ v : Hy (V 4 → k.R), Framed a v ∧ AtSize α x d (schwarzOp k v) b ∧
      ∀ y : Hy (V 4), Lim y a → (‖u y - v y‖ ≲ t^β) ∧ (‖grad u y - grad v y‖ ≲ t^β) := by
  obtain ⟨e, he, w⟩ := h.floor
  obtain ⟨n, hn, step⟩ := grid_size ht.pos he
  let g : Hy (ℕ → V 4) := grid t n
  let U : Hy (ℕ → V 4 → k.R) := fun j y => u (g j + y)
  have gp (j : Hy ℕ) (hj : Ev (j < n)) : Ev (‖g j‖ ≤ t) :=
    (ht.pos.and hj).mono fun ⟨ht, hj⟩ => grid_le ht hj
  have gn (j : Hy ℕ) (hj : Ev (j < n)) := near_of_le ht (gp j hj)
  have hf (j : Hy ℕ) (hj : Ev (j < n)) : Framed a (U j) := h.translate (gn j hj)
  refine ⟨mean n U, Framed.average hn hf, ?_, ?_⟩
  · suffices AtSize α x d (mean n (fun j => schwarzOp k (U j))) b by
      refine HC.congrHalo this fun y hy => (Framed.cds hf (hx.zoom hd.bnd hy)).mono fun hd => ?_
      exact (mean.apply _ _).trans (mean.op hd).symm
    refine collect (l := fun j y => l (g j + y)) h.holder hd
      ((h.small.pos.and ht.pos).mono fun ⟨p, q⟩ => add_pos p q) ?_ ?_ hx
    · intro j y hj hy
      exact ⟨h.scale _ (near_add (gn j hj) hy), h.shift ht (gp j hj) hy, (hf j hj).cd_op hy⟩
    · intro s hs y hy
      have hs' : s ∈ Set.Ioo 0 1 :=
        ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
      refine (Bound.mul .rfl (Primitive.grid_hy hs' (y 3) _ hn ht.pos ?_)).trans (pay s hs)
      intro j hj
      filter_upwards [step, w _ (near_add (gn j hj) hy)] with i hs hw
      refine ⟨?_, hs.trans hw.1⟩
      simpa only [g, grid, Pi.add_apply, Pi.single_eq_same, add_comm] using hw.2
  · intro y hy
    refine ⟨?_, h.grid_grad hy ht hn gp⟩
    simp only [mean.apply]
    exact mean.near hn (fun j hj => shift_effect h.low ht hy (gp j hj))

end Cusp

/-! ### Consequences: two choices of scales -/

lemma shadow_agree {v : Hy (V 4 → k.R)} (hv : HAt α 2 a v) (ht : Fleck t)
    (h : ∀ y : Hy (V 4), Lim y a → ‖u y - v y‖ ≲ t ^ β) :
    shadow u =ᶠ[𝓝 a] shadow v := by
  have ht' : t ^ β ≺ t ^ (1/4:ℝ) := by ugrow [ht.pos, ht.tiny]
  obtain ⟨_, hr, e⟩ := halo_saturate (x := a)
    (fun y => |‖u y - v y‖| < |t ^ (1/4:ℝ)|) (fun y hy => ((h y hy.lim).trans_strict ht').lt)
  obtain ⟨_, hs, _, _, f⟩ := hAt_iff.mp hv
  filter_upwards [Metric.ball_mem_nhds _ hr, Metric.ball_mem_nhds _ hs] with y hy hy'
  refine st_eq (Lim.trans (near_st_of_le (f.mono fun h => h.val _ hy')) ?_)
  simp only [Halo, dist_eq_norm]
  exact (Bound.of_abs_le (e.mono fun h => (h y hy).le)).trans_strict (tiny_rpow (by norm_num) ht.tiny)

namespace Cusp

variable [Kerr.BLTheory] [InteriorTheory] (h : Cusp α a u c l)
include h

/-- Use a smoothing at the scale of the data size. Its source is
infinitesimal even without any weight, so we get more regularity
of the shadow. -/
theorem homogeneous :
    HAt α 2 a (shadow u) ∧ schwarzOp k (shadow u) a = 0 := by
  have hs := h.small
  have ha := h.holder
  obtain ⟨v, fr, size, e⟩ := h.smooth (b := c^(1/4:ℝ)) (.const a) .one hs
    (fun s hp => by
      have g := bnd_rpow (sub_nonneg.mpr hp.2) (hs.pos.mono le_of_lt)
        (.of_forall zero_le_one) hs.tiny.bound
      simp only [Real.one_rpow, mul_one] at *
      ugrow [g, hs.pos])
  have hb := size.halo ha.1.le
  have ht := tiny_rpow (by norm_num : (0:ℝ)<1/4) hs.tiny
  have hv : HAt α 2 a v :=
    bl_boost ha h.ext (hb.mono ht.bound)
      (exists_hc (α_closed ha) fun _ hy => (fr.cd _ hy.lim).mono fun h => h.of_le (by decide))
      fr.low.val (fun _ hy => fr.time _ hy.lim) (fun _ _ => .of_forall rfl)
  have eq := shadow_agree hv hs (fun y hy => (e y hy).1)
  refine ⟨(shadow_hc ha.1 hv).congrHalo (fun _ hy => hy.lim.ev eq.symm), ?_⟩
  have hj : Lim (jetTwo v a) (jetTwo (shadow u) a) :=
    (jetTwo_congr eq).symm ▸ hv.near_shadow_state ha.1 (.refl _)
  exact (hj.operator (Kerr.bl 0)).unique (.of_tiny ((hb.val _ (.refl _)).trans_strict ht))

end Cusp

/-- Scale bookkeeping for the gradient seminorm. Pick a scale just larger
and a scale just smaller than the test-distance. Their ratio can be paid for by
c + (test-distance), so after smoothing at the small scale the source is
controlled even at the large one. -/
lemma two_scales (hs : Fleck c) (hr : Fleck r) :
    ∃ d t : Hy ℝ, Scale d ∧ Fleck t ∧ r ≺ d ∧ t ≺ r ∧
      ∀ s ∈ Set.Icc β (3/4), (c+t)*t^(-s) ≲ 1*d^(-s) := by
  let e : Hy ℝ := c+r
  have he : Fleck e := ⟨(hs.pos.and hr.pos).mono fun ⟨p, q⟩ => add_pos p q,
    hs.tiny.add hr.tiny⟩
  let d : Hy ℝ := r / √e
  let t : Hy ℝ := r * √e
  have re : r ≲ e := by unfold e; ugrow [hs.pos, hr.pos]
  have ce : c ≲ e := by unfold e; ugrow [hs.pos, hr.pos]
  have rd : r ≺ d := by unfold d; ugrow [hr.pos, he.pos, he.tiny]
  have tr : t ≺ r := by unfold t; ugrow [hr.pos, he.pos, he.tiny]
  have pd : Ev (0 < d) :=
    (hr.pos.and he.pos).mono fun ⟨p, q⟩ => div_pos p (Real.sqrt_pos.mpr q)
  have pt : Ev (0 < t) :=
    (hr.pos.and he.pos).mono fun ⟨p, q⟩ => mul_pos p (Real.sqrt_pos.mpr q)
  refine ⟨d, t, ⟨pd, ?_⟩, ⟨pt, tr.trans hr.tiny⟩, rd, tr, ?_⟩
  · unfold d; ugrow [he.tiny, he.pos, re]
  intro s hs
  have g := bnd_rpow (sub_nonneg.mpr (hs.2.trans (by norm_num)))
    (he.pos.mono le_of_lt) (.of_forall zero_le_one) he.tiny.bound (α := 1-s)
  simp only [Real.one_rpow] at g
  have f : e*e^(-s) ≲ 1 := by ugrow [g, he.pos]
  have eq : Ev (t^(-s) = e^(-s) * d^(-s)) := by
    filter_upwards [he.pos, pd] with i p q
    rw [← Real.mul_rpow p.le q.le]
    unfold d t
    rw [←mul_div_assoc, mul_comm e r, mul_div_assoc,
      show e / √e = √e from (div_eq_iff (Real.sqrt_pos.mpr p).ne').mpr
        (Real.mul_self_sqrt p.le).symm]
  refine ((ce.add (tr.bound.trans re)).mul (Bound.of_ev_eq eq)).trans ?_
  simpa only [← mul_assoc] using f.mul (Bound.rfl (x := d^(-s)))

lemma dist_tiny (hx : Lim x a) (hy : Lim y a) : dist x y ≺ 1 :=
  hy.halo.symm.trans hx.halo

/-- At a small distance, use smoothing on a slightly smaller
scale and boost on a slightly larger scale. Thus the first
derivatives don't saturate their Hölder bound. -/
theorem Cusp.thin [Kerr.BLTheory] [InteriorTheory]
    (h : Cusp α a u c l) (hx : Lim x a) (hy : Lim y a)
    (hp : Ev (0 < dist x y)) :
    ‖grad u x - grad u y‖ ≺ dist x y ^ β := by
  obtain ⟨d, t, hd, ht, rd, tr, pay⟩ := two_scales h.small ⟨hp, dist_tiny hx hy⟩
  obtain ⟨v, hv, hf, e⟩ := h.smooth hx hd ht pay
  have g : t^β ≺ dist x y ^ β := by ugrow [tr, hp, ht.pos]
  have f : d^(-β)*dist x y ≺ dist x y ^ β := by ugrow [rd, hd.pos, hp]
  have b := (hv.close_grad h.holder hx hd hf rd).trans_strict f
  refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_strict
    ((((e x hx).2.trans_strict g).add b).add ((e y hy).2.trans_strict g))
  exact .of_forall (by
    intro i
    rw [norm_sub_rev (grad u y)]
    simp only [←dist_eq_norm]
    exact dist_triangle4 ..)

end Apriori
end

/-!
## A priori estimate with bolt

For both covectors and metrics, the weighted estimate used to
construct the Schwarzschild stationary inverse in ADS
(regular-horizon version). Uniform for degenerating source weight
near the meridian circle.

The same improvement argument as for the screen
(as above), but for the auxiliary norm
we use not only the weighted sup: also a C^{1, 1/2}
bound on a compact collar containing that circle.
Thus the preceding local analysis applies:
with auxiliary norm bounded and infinitesimal data, we get
a weighted second-derivative bound even at the circle,
the limit still solves the homogeneous equation,
and there's a gain in that collar norm too.

Here also the combined a priori theory.
-/

namespace Apriori
namespace Bolt

local notation "β" => (1/2 : ℝ)

variable {α C : ℝ} {R : Hy ℝ} {k : Rank}

def collar : Set (V 4) :=
  Metric.closedBall 0 4 ∩ srad ⁻¹' Set.Icc 2.5 4

lemma compact : IsCompact collar :=
  (isCompact_closedBall ..).inter_right (isClosed_Icc.preimage continuous_srad)

section
variable {r s : ℝ} {a : V 4}

lemma thick (hx : srad a = 3) : 2.1 < srad a := by rw [hx]; norm_num

lemma reset_collar (hx : srad a = 3) : collar ∈ 𝓝 (reset a) := by
  have h : reset a ∈ Metric.closedBall 0 3 := reset_ball hx.le
  exact inter_mem (Metric.closedBall_mem_nhds_of_mem
      ((Metric.mem_closedBall.mp h).trans_lt (by norm_num)))
    (continuous_srad.continuousAt (Icc_mem_nhds (by rw [reset_srad, hx]; norm_num)
      (by rw [reset_srad, hx]; norm_num)))

lemma collar_sub (hr : GoodR r) : collar ⊆ boltDom r :=
  fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.2.1,
    hr.imp_right fun h => hx.2.2.trans ((by norm_num : (4:ℝ) ≤ 10).trans h)⟩

structure Data (α r s : ℝ) (u : Pair k) (c : ℝ) : Prop where
  size : GoodH s
  ok : BOK k r u
  outer : Outer r u.1
  y : BBdY α s r c (boltOp k u)

structure Aux (r : ℝ) (u : Pair k) (c : ℝ) : Prop where
  val : ValBd 2.1 0.8 r u.1 c
  wick : ∀ x ∈ wickTrim, ‖u.2 x‖ ≤ c
  local_hb : HB β 1 collar u.1 c

abbrev Goal (α r s : ℝ) (u : Pair k) (c : ℝ) := BBdX α s (r/2) c u

lemma data_homogeneous : Homogeneous (Data (k := k) α r s) where
  mono h e := ⟨h.size, h.ok, h.outer, h.y.mono e⟩
  smul {u c t} h ht := by
    refine ⟨h.size, h.ok.smul t, outer_smul h.outer t, ?_⟩
    simpa only [abs_of_pos ht, boltOp_smul] using h.y.smul t

lemma aux_homogeneous : Homogeneous (Aux (k := k) r) where
  mono h e := ⟨val_homogeneous.mono h.val e, fun _ hx => (h.wick _ hx).trans e, h.local_hb.mono e⟩
  smul {u c t} h ht := by
    refine ⟨val_homogeneous.smul h.val ht, ?_, ?_⟩
    · intro x hx
      rw [Prod.smul_snd, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (h.wick _ hx) ht.le
    · simpa only [abs_of_pos ht, Prod.smul_fst] using h.local_hb.const_smul t

lemma goal_homogeneous : Homogeneous (Goal (k := k) α r s) where
  mono h e := h.mono e
  smul {u c t} h ht := by simpa only [abs_of_pos ht] using h.smul t

lemma closed_goal (u : Pair k) : IsClosed {c | Goal α r s u c} := by
  have e : {c | Goal α r s u c} =
      {c | (boltZ s (r/2)).BdX α c u.1} ∩ {c | wickZ.BdX α c u.2} :=
    Set.ext fun _ => ⟨fun h => ⟨h.fst, h.snd⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact (closed_bd ..).inter (closed_bd ..)

lemma finite_aux {u : Pair k} (hr : GoodR r) (hd : BOK k r u)
    (hf : r=0 → Fades 0.8 u.1) : ∃ c, Aux r u c := by
  obtain ⟨a, ha⟩ := val_finite (b := 2.1) (by norm_num)
    (fun _ hx => (hd.cd _ (boltTrim_sub hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (hd.both _ (boltTrim_sub hx)).time) hf
  obtain ⟨b, hb⟩ := (compact_rho _).bddAbove_image (f := fun x => ‖u.2 x‖)
    (fun _ hx => (hd.wick_cd _ (wickTrim_sub hx)).continuousAt.norm.continuousWithinAt)
  obtain ⟨d, hd⟩ := exists_hb (α := β) (k := 1) (by constructor <;> norm_num) compact
    (fun _ hx => (hd.cd _ (collar_sub hr hx)).of_le (by decide))
  exact ⟨max a (max b d), val_homogeneous.mono ha (le_max_left ..),
    fun _ hx => le_max_of_le_right (le_max_of_le_left (hb ⟨_, hx, rfl⟩)),
    hd.mono (le_max_of_le_right (le_max_right ..))⟩

lemma Data.controlled [ReductionTheory] {u : Pair k} {c : ℝ}
    (d : Data α r s u c) (hr : GoodR r) (h : Aux r u 1) :
    Controlled k 2.1 0.8 (boltLen s) r α c u.1 where
  range := by constructor <;> norm_num
  ok _ := boltZ_ok d.size.1
  len_time x := by rw [boltLen, boltLen, radius, radius, reset_srad]; rfl
  len_far _ hx := boltLen_far d.size.1.le (le_trans (by norm_num) hx)
  unique := uniqueDiffOn_boltTrim hr
  cd _ hx := d.ok.cd _ (boltTrim_sub hx)
  cd_op _ hx := ((ReductionTheory.bolt_regular hr d.ok).cd _ (boltTrim_sub hx)).of_le (by decide)
  time _ hx := (d.ok.both _ (boltTrim_sub hx)).time
  outer := d.outer
  val := h.val
  y := d.y.fst

lemma floor (hs : GoodH s) (hx : 2.1 ≤ srad a) :
    max (s^(0.9:ℝ)) |a 3| ≤ boltLen s a := by
  have hp := Real.rpow_pos_of_pos hs.1 (0.9:ℝ)
  refine max_le (le_trans (le_mul_of_one_le_left hp.le (le_trans (by norm_num) hx))
    (r_mul_le_boltLen hs _)) (le_min ?_ ?_)
  · exact le_trans (norm_le_pi_norm (reset a) 3) (mem_closedBall_zero_iff.mp (reset_ball le_rfl))
  · unfold radius
    linarith [abs_nonneg (srad a - 3), abs_nonneg (a 3)]

end

/-- Normalized regime. -/
structure Trial (α : ℝ) (R s : Hy ℝ) (u : Hy (Pair k)) (c : Hy ℝ) : Prop where
  holder : Goodα α
  exhaust : Exhaust R
  small : Fleck c
  data : Ev (Data α R s u c)
  aux : Ev (Aux R u 1)

namespace Trial

variable {u : Hy (Pair k)} {s c : Hy ℝ} {a : V 4} {x : Hy (V 4)}
  (h : Trial α R s u c)
include h

lemma ok : Ev (BOK k R u) := h.data.mono fun d => d.ok
lemma size : Ev (GoodH s) := h.data.mono fun d => d.size

lemma low (ha : srad a = 3) : HAt β 1 a u.1 := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (reset_collar ha)
  have hu : HAt β 1 (reset a) u.1 :=
    hAt_iff.mpr ⟨_, hr, 1, one_pos, h.aux.mono fun g => g.local_hb.subset hs⟩
  have hp : ContDiffAt ℝ 2 (shiftT (-a 0)) a := by
    simp_rw [show shiftT (-a 0) = _ from funext (shiftT_eq_add_smul (-a 0))]
    fun_prop
  refine (hu.precomp_near (by constructor <;> norm_num) hp (fun _ hx => hx.lim)
    (fun _ hx => (hx.lim.map hp.continuousAt).halo)).congrHalo ?_
  exact fun _ hx => (h.ok.and (h.exhaust.bolt hx.lim (thick_ext (thick ha)))).mono
    fun ⟨d, hx⟩ => (d.both _ hx).time _

variable [ReductionTheory]

lemma scene : Scene k 2.1 0.8 (boltLen s) R α c u.1 :=
  ⟨h.holder, h.exhaust, h.small.tiny, (h.data.and (h.exhaust.good.and h.aux)).mono
    fun ⟨d, hr, a⟩ => d.controlled hr a⟩

/-- We can apply the singular-weight analysis on the collar. -/
lemma cusp (ha : srad a = 3) : Cusp α a u.1 c (boltLen s) := by
  have ht := thick ha
  have inb {x : Hy (V 4)} (hx : Lim x a) := h.exhaust.band hx ht
  have lens {x : Hy (V 4)} (hx : Lim x a) := h.scene.lens (inb hx) hx
  have sc (x : Hy (V 4)) (hx : Lim x a) : Scale (boltLen s x) :=
    ⟨(lens hx).pos, (lens hx).len⟩
  refine ⟨⟨thick_ext ht, h.low ha, fun _ hx => h.scene.interior_cd ht hx.halo,
    fun _ hx => h.scene.interior_time ht hx.halo⟩, h.holder, h.small, sc, ?_, ?_⟩
  · exact ⟨_, h.size.mono (fun hs => Real.rpow_pos_of_pos hs.1 (0.9:ℝ)),
      fun _ hx => (h.size.and (inb hx)).mono fun ⟨hs, hx⟩ => max_le_iff.mp (floor hs hx.1)⟩
  · intro x hx
    exact (atSize_iff (sc x hx)).mpr
      (((lens hx).sqrt_of_y (h.scene.measures x (inb hx))).subset
        fun _ hy => ⟨hy, inb (hx.zoom (lens hx).len hy)⟩)

lemma op_ok : Ev (BOK k R (boltOp k u)) :=
  (h.exhaust.good.and h.ok).mono fun ⟨hr, d⟩ => ReductionTheory.bolt_regular hr d

lemma source : BothLocal True α 0 (boltOp k u) c := by
  refine .untrim h.holder (h.op_ok.mono fun g => g.linked) h.small.pos ?_ ?_
  · intro a ha hn
    exact h.scene.interior_source ha (wide_bolt (.const _) (thick_ext ha) h.size (hn trivial))
  · intro a ha
    have bw := all_y (.of_forall wickZ_ok) h.holder.1.le
      (h.op_ok.mono fun g _ hx => (g.wick_cd _ (wickTrim_sub hx)).of_le (by decide))
      (h.data.mono fun d => d.y.snd)
    exact (wide_wick.hc_of_y h.holder.1.le (bw a (.of_forall ha.le))).subset
      fun _ hx => ⟨hx, hx.lim.inside_wick_trim ha⟩

variable [Kerr.BLTheory] [InteriorTheory] [RegTheory] [ChartTheory]

lemma both : BothLocal True α 2 u 1 := by
  refine .untrim h.holder (h.ok.mono fun g => g.linked) (.of_forall one_pos) ?_ ?_
  · intro a ha hn
    exact h.scene.interior ha (wide_bolt (.const _) (thick_ext ha) h.size (hn trivial))
  · intro a ha
    have hw := thick_wick ha
    refine wick_boost hw (α_open h.holder) ((h.source.wick a hw).mono h.small.tiny.bound)
      ?_ ?_ (fun _ _ => .of_forall rfl)
    · exact exists_hc (α_closed h.holder) fun _ hx =>
        (h.ok.and (hx.lim.inside_wick hw)).mono fun ⟨d, hx⟩ => (d.wick_cd _ hx).of_le (by decide)
    · exact fun _ hx => Bound.of_le (.of_forall (norm_nonneg _))
        ((h.aux.and (hx.lim.inside_wick_trim ha)).mono fun ⟨a, hx⟩ => a.wick _ hx)

lemma first (ha : a ∈ extDom) : HAt α 1 a u.1 := by
  by_cases e : srad a = 3
  · exact (h.low e).decrease h.holder.1.le (alpha_beta h.holder)
  · exact (h.both.ext a ha (fun _ => e)).lower (by decide)

lemma upgrade : ∃ C : ℝ, Ev (Goal α R s u C) := by
  have hp := h.holder.1.le
  obtain ⟨C, _, he⟩ := h.scene.upgrade (by
    intro x a hx hl
    have lens := h.scene.lens hx hl
    have ha := h.scene.to_ext (hl.from_band hx)
    by_cases e : srad a = 3
    · have c := h.cusp e
      refine lens.x_of_sqrt hp ((h.first ha).subset fun _ hy => hl.halo.trans hy.1) ?_
      exact ((atSize_iff (c.scale x hl)).mp (c.hess hl)).subset fun _ hy => hy.1
    · exact lens.x_of_hc hp
        ((h.both.ext a ha (fun _ => e)).subset fun _ hy => hl.halo.trans hy.1))
  obtain ⟨D, _, hw⟩ := bd_of_all_x (.of_forall wickZ_ok) hp (u := u.2) (by
    intro x hx
    obtain ⟨a, ha, hl⟩ := Lim.of_wick_trim hx
    exact wide_wick.x_of_hc hp
      ((h.both.wick a (wickTrim_sub ha)).subset fun _ hy => hl.halo.trans hy.1))
  exact ⟨max C D, (he.and hw).mono fun ⟨e, w⟩ =>
    ⟨e.mono (le_max_left ..), w.mono (le_max_right ..)⟩⟩

end Trial

lemma end_bound {r s : ℝ} {u : Pair k} (hs : GoodH s)
    (h : BBdX α s r C u) : (strip 5 0.8 srad r).BdX α C u.1 := by
  let Z := strip 5 0.8 srad r
  have sub : Z.set ⊆ (boltZ s r).set := fun _ hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩
  have e {x} (hx : x ∈ Z.set) : (boltZ s r).l x = Z.l x :=
    boltLen_far hs.1.le (le_trans (by norm_num) hx.1)
  have q {x} (hx : x ∈ Z.set) : Z.xQty u.1 x = (boltZ s r).xQty u.1 x := by
    funext y
    simp only [Zone.xQty, Zone.scaled, Zone.top, Zone.σ, e hx]
    rfl
  constructor
  · intro x hx
    rw [q hx]
    exact h.fst.bound x (sub hx)
  · intro x hx y hy
    rw [q hx, ← e hx]
    exact h.fst.holder x (sub hx) y (sub hy)

namespace Trial

variable [ReductionTheory] [Kerr.BLTheory] [InteriorTheory] [RegTheory] [ChartTheory]
  {u : Hy (Pair k)} {s c : Hy ℝ} {a : V 4} {x : Hy (V 4)}
  (h : Trial α R s u c)
include h

lemma faded : Faded 0.8 (pairShadow u).1 := by
  obtain ⟨C, hx⟩ := h.upgrade
  have hn : NearState (band 5 0) u.1 (pairShadow u).1 :=
    fun _ ha _ _ hl => Lim.halo ((h.both.ext _ (lt_of_lt_of_le (by norm_num) ha.1)
      (fun _ => (lt_of_lt_of_le (by norm_num) ha.1).ne')).near_shadow_state h.holder.1 hl)
  have b := hn.bound (Z := strip 5 0.8 srad 0) (fun _ h => h) (band 5 (R/2))
    (fun x hx => (h.exhaust.half.room (.const x)).mono fun g => ⟨hx.1, g⟩)
    ((h.size.and hx).mono fun ⟨hs, g⟩ => end_bound hs g)
  exact b.faded fun _ hx => ⟨⟨hx, .inl rfl⟩, rfl⟩

lemma limit_local : BothLocal False α 2 (pairShadow u) 1 where
  ext a ha _ := by
    by_cases e : srad a = 3
    · exact (h.cusp e).homogeneous.1
    · exact shadow_hc h.holder.1 (h.both.ext a ha (fun _ => e))
  wick a ha := shadow_hc h.holder.1 (h.both.wick a ha)

lemma harmonic : BEq k 0 (pairShadow u) 0 := by
  constructor
  · intro a ha
    by_cases e : srad a = 3
    · exact (h.cusp e).homogeneous.2
    · have hl := (h.both.ext a ha.1 (fun _ => e)).near_shadow_state h.holder.1 (.refl _)
      have ht := (h.source.ext a ha.1 (fun _ => e)).val a (.refl _)
      exact (Lim.operator hl _).unique (.of_tiny (ht.trans_strict h.small.tiny))
  · intro a ha
    have hl := (h.both.wick a ha).near_shadow_state h.holder.1 (.refl _)
    have ht := (h.source.wick a ha).val a (.refl _)
    exact (Lim.operator hl _).unique (.of_tiny (ht.trans_strict h.small.tiny))

lemma zero [KernelTheory] :
    Set.EqOn (pairShadow u).1 0 (boltDom 0) ∧ Set.EqOn (pairShadow u).2 0 wickDom := by
  have hv : Valid (pairShadow u) := valid_limit h.exhaust h.ok
    (fun _ ha => shadow_val (h.first ha)) (fun _ ha => shadow_val (h.both.wick _ ha))
  exact KernelTheory.bolt (by norm_num)
    (smooth h.holder hv h.limit_local BRegular.zero h.harmonic) h.harmonic h.faded

end Trial

/-! ### Gain in the collar seminorm -/

section
variable {E : Type} [NormedAddCommGroup E]
  {S : Set (V 4)} {u : Hy (V 4 → E)} {a : V 4}

def Thin (u : Hy (V 4 → E)) (a : V 4) :=
  ∀ x y : Hy (V 4), Lim x a → Lim y a → Ev (0 < dist x y) →
    ‖u x - u y‖ ≺ dist x y ^ β

def Half (S : Set (V 4)) (u : V 4 → E) :=
  (∀ x ∈ S, ‖u x‖ ≤ 1/2) ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖u x - u y‖ ≤ 1/2 * dist x y ^ β)

lemma sup_half (hs : IsCompact S)
    (hz : ∀ a ∈ S, ∀ x : Hy (V 4), Lim x a → Lim (u x) 0) :
    Ev (∀ x ∈ S, ‖u x‖ ≤ 1/2) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨a, ha, hx⟩ := Lim.compact hs hx
  exact ((hz a ha x hx).norm.lt (.const _) (by norm_num)).mono le_of_lt

lemma half (hs : IsCompact S)
    (hz : ∀ a ∈ S, ∀ x : Hy (V 4), Lim x a → Lim (u x) 0)
    (ht : ∀ a ∈ S, Thin u a) : Ev (Half S u) := by
  refine (sup_half hs hz).and (ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_)
  obtain ⟨a, ha, hx⟩ := Lim.compact hs hx
  obtain ⟨b, hb, hy⟩ := Lim.compact hs hy
  rcases eq_or_ne a b with rfl|ne
  · by_cases e : Ev (x = y)
    · filter_upwards [e] with i e
      rw [e, sub_self, norm_zero]
      positivity
    · have g := (ht a ha x y hx hy ((ev_not.mpr e).mono dist_pos.mpr)).little (by norm_num : 0 < β)
      filter_upwards [g] with i g
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at g
  · have h := dist_pos.mpr ne
    refine (((hz a ha x hx).sub (hz b hb y hy)).norm.lt ((Lim.const β).mul
      ((hx.dist hy).rpow β (.inl h.ne'))) ?_).mono le_of_lt
    rw [sub_self, norm_zero]; positivity

variable [NormedSpace ℝ E]

lemma thin (h : HAt α 1 a u) : Thin u a := by
  intro x y hx hy hp
  refine (h.lip (.halo _) x hx.halo y hy.halo).trans_strict ?_
  ugrow [dist_tiny hx hy, hp]

lemma hb_one (hd : Ev (∀ x ∈ S, ContDiffAt ℝ 1 u x))
    (h : ∀ l : List (Fin 4), l.length ≤ 1 → Ev (Half S (pds l u))) :
    Ev (HB β 1 S u (1/2)) := by
  have hg : Ev (∀ i, Half S (pds [i] u)) := eventually_all.mpr fun i => h [i] le_rfl
  filter_upwards [hd, h [] (by decide), hg] with j hd h hg
  have g (l : List (Fin 4)) (hl : l.length ≤ 1) : Half S (pds l u) := by
    match l with
    | [] => exact h
    | [_] => exact hg _
    | _::_::_ => simp at hl
  exact ⟨hd, fun l hl => (g l hl).1, fun l hl => (g l hl).2⟩

end

namespace Trial

variable [ReductionTheory] [Kerr.BLTheory] [InteriorTheory] [RegTheory] [ChartTheory]
  {u : Hy (Pair k)} {s c : Hy ℝ} {a : V 4} {x : Hy (V 4)}
  (h : Trial α R s u c)
include h

lemma grad_thin (ha : a ∈ extDom) : Thin (grad u.1) a := by
  by_cases e : srad a = 3
  · exact fun _ _ => (h.cusp e).thin
  · exact thin (h.both.ext a ha (fun _ => e)).grad

lemma pds_thin (ha : a ∈ extDom) (l : List (Fin 4)) (hl : l.length ≤ 1) :
    Thin (pds l u.1) a := by
  match l with
  | [] => exact thin (h.first ha)
  | [i] =>
    intro x y hx hy hp
    exact (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_pi_norm (grad u.1 x - grad u.1 y) i))).trans_strict
        (h.grad_thin ha x y hx hy hp)
  | _::_::_ => simp at hl

variable [KernelTheory]

lemma tiny (ha : a ∈ extDom) (hx : Lim x a) (l : List (Fin 4)) (hl : l.length ≤ 1) :
    Lim (pds l u.1 x) 0 := by
  have e : shadow u.1 =ᶠ[𝓝 a] 0 := by
    filter_upwards [isOpen_extDom.mem_nhds ha] with b hb
    exact h.zero.1 ⟨hb, .inl rfl⟩
  simpa [e.pds_eq, pds_zero] using (h.first ha).near_shadow_pds h.holder.1 hx.halo l hl

lemma small_aux [Kerr.BLExtraTheory] : Ev (Aux R u (1/2)) := by
  have he := h.scene.small_val fun _ _ hx hl =>
    h.tiny (h.scene.to_ext (hl.from_band hx)) hl [] (by decide)
  have hw := sup_half (S := wickTrim) (u := u.2) (compact_rho _) (by
    intro a ha x hx
    have ha' := wickTrim_sub ha
    rw [← show shadow u.2 a = 0 from h.zero.2 ha']
    exact (h.both.wick a ha').near_shadow_pds h.holder.1 hx.halo [] (by decide))
  have sub : collar ⊆ extDom := fun _ hx => (collar_sub (.inl rfl) hx).1
  have hb := hb_one (h.aux.mono fun g => g.local_hb.cd) (fun l hl => half compact
    (fun _ ha _ hx => h.tiny (sub ha) hx l hl)
    (fun _ ha => h.pds_thin (sub ha) l hl))
  exact (he.and (hw.and hb)).mono fun ⟨e, w, b⟩ => ⟨e, w, b⟩

end Trial
end Bolt
end Apriori

open Engine.Apriori Engine.Apriori.Bolt

theorem global_theory [CompactTheory] [KernelTheory] [ReductionTheory] [InteriorTheory]
    [RegTheory] [ChartTheory] [BoundaryTheory] [BoundaryAlgebra]
    [Kerr.BLTheory] [Kerr.BLExtraTheory] : GlobalTheory where
  screen k := Screen.estimate_screen k
  bolt k {α} ha := by
    obtain ⟨M, R₀, hM, h₀, h⟩ := estimate (Data (k := k) α) (fun r _ => Aux r) (Goal α)
      (fun _ _ _ => data_homogeneous) (fun _ _ => aux_homogeneous)
      (fun _ _ => goal_homogeneous) (fun _ _ => closed_goal)
      (fun _ _ _ _ hr hp hc d a =>
        have t := Trial.mk ha hr ⟨hp, hc⟩ d a
        ⟨t.small_aux, t.upgrade⟩)
    refine ⟨M, R₀, hM, h₀, ?_⟩
    intro r s C u f hr hs nn ok outer fades eq y
    have gr : GoodR r := hr.imp_right fun hr => le_trans (by norm_num) (h₀.trans hr)
    exact h r hr s u C nn ⟨hs, ok, outer,
      y.fst.congr (eq.1.symm.mono boltTrim_sub), y.snd.congr (eq.2.symm.mono wickTrim_sub)⟩
      (finite_aux gr ok fades)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Engine.global_theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine

module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Corner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Function spaces for the local expansion at a focus

* `CleanIn`, log-free models
* `sec`, finite secant polynomial
* `Packed`, Cartesian pieces
* `Temper`, tempered fields

Also preparatory lemmas applying to a `Cove`:
* Scaled phase jets of the background have clean models.
* Radial-weighted fields (`Tone`) are stable under scaled
  Eulerian and angular derivatives.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Shop
open _root_.Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg GlobalK
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-!
## Pure log-free models

Fields which, after scaling space on scale s and with wavelength s p,
are smooth through both faces (no logs). In particular they're in B.
We also allow a target set restriction and demand the values stay in a
compact subset in an appropriate sense.
-/

structure SoftAt (U : Set F) (f : Hy (E → F)) (x : Hy E) : Prop where
  jet : TameAt .base f x
  mem : Ev (f x ∈ U)
  near : ∃ y ∈ U, Near (𝓝 y) (f x)

namespace SoftAt

variable {U : Set F} {f : Hy (E → F)} {x : Hy E}
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : Set G}

lemma plain [FiniteDimensional ℝ F] (h : TameAt .base f x) : SoftAt Set.univ f x := by
  obtain ⟨C, _, b⟩ := Budget.bound_base.mp h.val
  have he : Ev (‖f x‖ ≤ C) := by simpa using b
  exact ⟨h, .of_forall trivial,
    (exists_near_of_norm_le he).imp fun _ hn => ⟨trivial, hn⟩⟩

lemma comp {q : Hy (G → E)} {z : Hy G} (hf : SoftAt U f (q z))
    (hq : TameAt .base q z) : SoftAt U (f ∘ q) z :=
  ⟨hq.comp_left hf.jet, hf.mem, hf.near⟩

lemma map {k : F → G} (hf : SoftAt U f x)
    (h : ∀ y ∈ U, ContDiffAt ℝ ∞ k y ∧ k y ∈ W) : SoftAt W (k ∘ f) x := by
  obtain ⟨y,hy,hn⟩ := hf.near
  have hk := (h y hy).1
  exact ⟨hf.jet.comp_left
    ⟨AllJetAt.of_near hk hn, fun _ => hf.mem.mono fun e => (h _ e).1⟩,
    hf.mem.mono fun e => (h _ e).2,
    k y, (h y hy).2, hn.map hk.continuousAt⟩

lemma pair {g : Hy (E → G)} (hf : SoftAt U f x) (hg : SoftAt W g x) :
    SoftAt (U ×ˢ W) (fun t => (f t, g t)) x := by
  obtain ⟨y,p,h⟩ := hf.near
  obtain ⟨z,q,k⟩ := hg.near
  exact ⟨hf.jet.prodMk hg.jet, hf.mem.and hg.mem, (y,z), ⟨p,q⟩, h.prodMk k⟩

end SoftAt

def Covers (d : ℝ) (f : ℝ → V 4 → E) (g : BCoord → E) : Prop :=
  ∀ s p z b, (s,p,z,b) ∈ bDom 1 d → 0 < s → 0 < p → s*p = b^4 →
    f b (sh s z) = g (s,p,z,b)

def OnBox (d : ℝ) (U : Set E) (g : Hy (BCoord → E)) :=
  ∀ q : Hy BCoord, Ev (q ∈ bDom 1 d) → SoftAt U g q

def CleanIn (d : ℝ) (U : Set E) (f : Hy (ℝ → V 4 → E)) : Prop :=
  ∃ g : Hy (BCoord → E), OnBox d U g ∧ Ev (Covers d f g)

abbrev Clean (d : ℝ) (f : Hy (ℝ → V 4 → E)) : Prop := CleanIn d Set.univ f

variable {s p b d d' : ℝ} {z : V 4}
variable {U : Set E} {W : Set F} {f : Hy (ℝ → V 4 → E)}

lemma OnBox.smooth {g : Hy (BCoord → E)} (h : OnBox d U g) :
    Ev (∀ x ∈ bDom 1 d, ContDiffAt ℝ ∞ g x ∧ g x ∈ U) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).jet.sm.and (h x hx).mem

def boxLoc (q : BCoord) := sh q.1 q.2.2.1

lemma box_near {q : Hy BCoord} (h : Ev (q ∈ bDom 1 d)) :
    ∃ y : BCoord, Near (𝓝 y) q ∧ 0 ≤ y.2.1 ∧ 0 < kap y.2.1 y.2.2.1 := by
  obtain ⟨y,hy⟩ := exists_near_of_norm_le (h.mono fun h => bDom_norm h)
  have hk := (Near.const _).le
    ((hy.snd.fst.prodMk hy.snd.snd.fst).map continuous_kap.continuousAt)
    (h.mono fun a => a.2.2.1.kap_lower.le)
  exact ⟨y,hy,(Near.const _).le hy.snd.fst (h.mono fun a => a.2.1),one_half_pos.trans_le hk⟩

lemma box_jet {q : Hy BCoord} (h : Ev (q ∈ bDom 1 d)) :
    TameAt .base boxLoc q := by
  have hc : ContDiff ℝ ∞ boxLoc :=
    contDiff_sh.comp (contDiff_fst.prodMk contDiff_snd.snd.fst)
  obtain ⟨_,hy,-⟩ := box_near h
  exact JAt.of_near (Eventually.of_forall fun _ => hc.contDiffAt) hy

lemma box_dia {q : Hy BCoord} (h : Ev (q ∈ bDom 1 d)) :
    Ev (diamond d (boxLoc q)) := h.mono fun a => a.2.2.2.1

lemma box_one {q : BCoord} {a} (h : q ∈ bDom a d) : q ∈ bDom 1 d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    le_min (le_trans h.2.2.2.2.2 (min_le_right ..)) (le_trans h.2.2.2.2.2 (min_le_right ..))⟩

namespace CleanIn

lemma comp {k : E → F} (hf : CleanIn d U f)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ k x ∧ k x ∈ W) :
    CleanIn d W (fun b z => k (f b z)) := by
  obtain ⟨g, hg, r⟩ := hf
  exact ⟨k ∘ g, fun x a => (hg x a).map h,
    r.mono fun e s p z b hx hs hp he => congrArg k (e s p z b hx hs hp he)⟩

lemma enlarge {U' : Set E} (hf : CleanIn d U f) (h : U ⊆ U') : CleanIn d U' f :=
  hf.comp (k := id) fun _ hx => ⟨contDiffAt_id, h hx⟩

lemma clean (hf : CleanIn d U f) : Clean d f := hf.enlarge (Set.subset_univ _)

lemma pair {k : Hy (ℝ → V 4 → F)} (hf : CleanIn d U f) (hk : CleanIn d W k) :
    CleanIn d (U ×ˢ W) (fun b z => (f b z, k b z)) := by
  obtain ⟨g, hg, r⟩ := hf
  obtain ⟨l, hl, t⟩ := hk
  exact ⟨fun q => (g q, l q), fun x a => (hg x a).pair (hl x a),
    (r.and t).mono fun e s p z b hx hs hp he =>
      Prod.ext (e.1 s p z b hx hs hp he) (e.2 s p z b hx hs hp he)⟩

lemma cart {k : Hy (V 4 → E)}
    (h : ∀ z : Hy (V 4), Ev (diamond d z) → SoftAt U k z) :
    CleanIn d U (fun _ => k) :=
  ⟨k ∘ boxLoc, fun _ a => (h _ (box_dia a)).comp (box_jet a),
    .of_forall fun _ _ _ _ _ _ _ _ => rfl⟩

lemma bclass (hf : CleanIn d U f) {a : Hy ℝ} {β : Budget} : B β a d f := by
  obtain ⟨g, hg, r⟩ := hf
  exact ⟨_, LogChart.of_base (f := g) fun x h =>
    (hg x (h.mono box_one)).jet.mono_budget (Budget.base_le _),
    r.mono fun e s p z b hx => e s p z b (box_one hx)⟩

lemma near (hf : CleanIn d U f) {bw a : Hy ℝ} {w : Hy (V 4)}
    (hb : Ev (bOK a bw)) (hw : Ev (diamond d w)) :
    ∃ y ∈ U, Near (𝓝 y) (f bw w) := by
  obtain ⟨g, hg, r⟩ := hf
  obtain ⟨y,hy,p⟩ := (hg _ ((hb.and hw).mono fun h => box_one (bDom_canon h.1 h.2))).near
  refine ⟨y,hy,p.congr ?_⟩
  filter_upwards [hb, hw, r] with i h k e
  simpa only [sh_base h.1] using (e _ _ _ _ (box_one (bDom_canon h k))
    (rho_pos h.1 w) (frac_pos h.1 w) (rho_mul_frac h.1 w)).symm

lemma outer (hf : CleanIn d U f) :
    Ev (∀ z, punct d z → ∃ y ∈ U, Weak 1 (fun b => f b z - y)) := by
  obtain ⟨g, hg, r⟩ := hf
  filter_upwards [hg.smooth, r] with i c r z hz
  let p (b : ℝ) := b^4 / rz z
  let u (b : ℝ) : BCoord := (rz z,p b,sh (rz z)⁻¹ z,b)
  have hm : ∀ᶠ b in 𝓝 0, u b ∈ bDom 1 d := bDom_outer one_pos (axisDom_canon hz)
  obtain ⟨hc, hu⟩ := c _ hm.self_of_nhds
  have cw : ContDiffAt ℝ ∞ (g ∘ u) 0 :=
    hc.comp _ (contDiffAt_const.prodMk (((contDiffAt_id.pow 4).div_const _).prodMk
      (contDiffAt_const.prodMk contDiffAt_id)))
  have id : Weak 1 (fun b : ℝ => b - 0) := by simpa using Weak.id
  refine ⟨_, hu, (id.comp cw).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds] with b hb h
  have e := r _ _ _ _ h hz.2 (div_pos (pow_four_pos hb) hz.2)
    (mul_div_cancel₀ _ hz.2.ne')
  rw [sh_sh_inv hz.2.ne'] at e
  rw [e]
  rfl

lemma inner (hf : CleanIn d U f) :
    Ev (∀ z, slab d z → ∃ y ∈ U, Weak 1 (fun b => f b (sh (b^4) z) - y)) := by
  obtain ⟨g, hg, r⟩ := hf
  filter_upwards [hg.smooth, r] with i c r z hz
  let p := (kap 1 z)⁻¹
  have hp : 0 < p := inv_pos.mpr (kap_one_pos z)
  let u (b : ℝ) : BCoord := (b^4 / p,p,sh p z,b)
  have hm : ∀ᶠ b in 𝓝 0, u b ∈ bDom 1 d := bDom_inner one_pos (farDom_canon hz)
  obtain ⟨hc, hu⟩ := c _ hm.self_of_nhds
  have cw : ContDiffAt ℝ ∞ (g ∘ u) 0 :=
    hc.comp _ (((contDiffAt_id.pow 4).div_const _).prodMk
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))
  have id : Weak 1 (fun b : ℝ => b - 0) := by simpa using Weak.id
  refine ⟨_, hu, (id.comp cw).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds] with b hb h
  have he := div_mul_cancel₀ (b^4) hp.ne'
  have e := r _ _ _ _ h (div_pos (pow_four_pos hb) hp) hp he
  rw [sh_sh, he] at e
  rw [e]
  rfl

end CleanIn

namespace Clean

lemma prodMk {k : Hy (ℝ → V 4 → F)} (hf : Clean d f) (hk : Clean d k) :
    Clean d (fun b z => (f b z, k b z)) := (hf.pair hk).clean

lemma map {k : E → F} (hf : Clean d f) (hk : ContDiff ℝ ∞ k) :
    Clean d (fun b z => k (f b z)) := hf.comp fun _ _ => ⟨hk.contDiffAt, trivial⟩

lemma smul {k : Hy (ℝ → V 4 → ℝ)} (hk : Clean d k) (hf : Clean d f) :
    Clean d (fun b z => k b z • f b z) :=
  (hk.prodMk hf).map (k := fun q => q.1 • q.2) (contDiff_fst.fun_smul contDiff_snd)

variable [FiniteDimensional ℝ E]

lemma cart {k : Hy (V 4 → E)}
    (h : ∀ z : Hy (V 4), Ev (diamond d z) → TameAt .base k z) :
    Clean d (fun _ => k) := CleanIn.cart fun z a => .plain (h z a)

lemma const (c : E) : Clean d (fun _ _ => c) :=
  cart fun _ _ => JAt.const (Budget.Bound.const _)

lemma pi {ι : Type} [Fintype ι] {f : Hy (ℝ → V 4 → ι → E)}
    (h : ∀ i, Clean d (fun b z => f b z i)) : Clean d f := by
  choose g hg r using h
  have e : Ev (∀ i, Covers d (fun b z => f b z i) (g i)) := eventually_all.mpr r
  exact ⟨fun q i => g i q, fun x a => .plain (JAt.pi fun i => (hg i x a).jet),
    e.mono fun h s p z b hx hs hp he => funext fun i => h i s p z b hx hs hp he⟩

end Clean

def roundQ (q : BCoord) := (q.2.1,q.2.2.1)

lemma roundQ_cd : ContDiff ℝ ∞ roundQ :=
  contDiff_snd.fst.prodMk contDiff_snd.snd.fst

lemma round_jet {q : Hy BCoord} (h : Ev (q ∈ bDom 1 d)) {g : BCoord → E}
    (c : ∀ x, 0 ≤ x.2.1 → 0 < kap x.2.1 x.2.2.1 → ContDiffAt ℝ ∞ g x) :
    TameAt .base g q := by
  obtain ⟨y,hy,hp,hk⟩ := box_near h
  exact ⟨AllJetAt.of_near (c y hp hk) hy,
    fun _ => h.mono fun a => c _ a.2.1 a.2.2.1.kap_pos⟩

namespace Clean

lemma standard [FiniteDimensional ℝ E] {f : ℝ → V 4 → E} (g : BCoord → E)
    (c : ∀ x, 0 ≤ x.2.1 → 0 < kap x.2.1 x.2.2.1 → ContDiffAt ℝ ∞ g x)
    (h : Covers d f g) : Clean d f :=
  ⟨g, fun _ a => .plain (round_jet a c), .of_forall h⟩

lemma radius : Clean d rho :=
  standard (fun q => q.1 * kap q.2.1 q.2.2.1)
    (fun q _ hk => contDiffAt_fst.mul ((contDiffAt_kap hk).fun_comp (f := roundQ) q roundQ_cd.contDiffAt))
    (fun _ _ _ _ _ hs _ he => rho_sh hs.le he _)

lemma fraction : Clean d frac :=
  standard (fun q => Cove.ratio q.2.1 q.2.2.1)
    (fun q _ hk => (Cove.ratio_cd hk).fun_comp q roundQ_cd.contDiffAt)
    (fun _ _ _ _ _ hs _ he => frac_sh hs he _)

lemma mixer (h : Half) : Clean d (fun b z => mix h (frac b z) (sp z)) := by
  refine standard (fun q => mix h (Cove.ratio q.2.1 q.2.2.1) (sp q.2.2.1))
    (fun q hp hk => cd_mix h ((Cove.ratio_cd hk).fun_comp q roundQ_cd.contDiffAt)
      (contDiff_sp.contDiffAt.fun_comp _ contDiffAt_snd.snd.fst) (Cove.ratio_eq hp hk)) ?_
  intro s p z b hz hs hp he
  dsimp only
  rw [frac_sh hs he, sp_sh, mix_smul hs]
  rfl

lemma masked : Clean d (fun b z => mask (frac b z) (sp z)) := by
  refine standard (fun q => mask (Cove.ratio q.2.1 q.2.2.1) (sp q.2.2.1))
    (fun q hp hk => cd_mask ((Cove.ratio_cd hk).fun_comp q roundQ_cd.contDiffAt)
      (contDiff_sp.contDiffAt.fun_comp _ contDiffAt_snd.snd.fst) (Cove.ratio_eq hp hk)) ?_
  intro s p z b hz hs hp he
  dsimp only
  rw [frac_sh hs he, sp_sh, mask_smul hs]
  rfl

end Clean

/-! ### Scaled Eulerian differentiation

At constant s, the inverse of `chart ∘ sh s` has derivatives with one power
of s in the denominator. Here is its scaled differential.
-/

namespace Cove

def tang (c : Cove) (s : ℝ) (z : V 4) (i : Fin 4) : V 4 :=
  let v := pd i c.toChart (c.chart (sh s z))
  tx (s * v 0) (sp v)

namespace Core

variable {c : Cove} (g : c.Core)
include g

lemma cd_unpull {f : V 4 → E} (hz : Polar.diamond c.maxT z)
    (h : ContDiffAt ℝ ∞ (f ∘ c.chart) z) : ContDiffAt ℝ ∞ f (c.chart z) := by
  have hc : ContDiffAt ℝ ∞ (f ∘ c.chart) (c.toChart (c.chart z)) := by rw [g.left_inv hz]; exact h
  exact (hc.comp _ (g.loc_cd hz)).congr_of_eventuallyEq
    ((g.right_germ hz).fun_comp f).symm

/-- Read off scaled derivatives in model coordinates. -/
lemma tang_pd (hs : s ≠ 0) (hz : Polar.diamond c.maxT (sh s z)) {f : V 4 → E}
    {F : V 4 → E} (hf : DifferentiableAt ℝ F z)
    (h : (fun w => f (c.chart (sh s w))) =ᶠ[𝓝 z] F) (i) :
    s • pd i f (c.chart (sh s z)) = fderiv ℝ F z (c.tang s z i) := by
  let x := c.chart (sh s z)
  let loc := (shCLM s⁻¹) ∘ c.toChart
  have eq : loc x = z := by simp [loc, x, g.left_inv hz, shCLM_apply, sh_inv_sh hs]
  have hl := (shCLM s⁻¹).hasFDerivAt.comp x
    ((g.loc_cd hz).differentiableAt (by simp)).hasFDerivAt
  have e : f =ᶠ[𝓝 x] F ∘ loc := by
    have hm : Tendsto loc (𝓝 x) (𝓝 z) := by rw [← eq]; exact hl.continuousAt
    filter_upwards [hm.eventually h, g.right_germ hz] with y hy hy'
    simpa [loc, shCLM_apply, sh_sh_inv hs, show c.chart (c.toChart y) = y from hy'] using hy
  have has : HasFDerivAt F (fderiv ℝ F z) (loc x) := by rw [eq]; exact hf.hasFDerivAt
  have hd := ((has.comp x hl).congr_of_eventuallyEq e).fderiv
  unfold pd
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    shCLM_apply, ← map_smul]
  congr 1
  unfold tang
  simp only [sh, ← tx_smul, smul_inv_smul₀ hs]
  rfl

lemma branch_cd (hb : b ≠ 0) (hz : Polar.diamond c.maxT z) (h) :
    ContDiffAt ℝ ∞ (c.branch b 0 h) (c.chart z) := by
  have h₁ : Polar.diamond c.maxT (sh 1 z) := by simpa using hz
  have hs := (g.slope_cd h₁ h (pow_four_pos hb).le (rho_pos hb z)).fun_comp
    (f := fun w => (1,b^4,w)) z
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  refine g.cd_unpull hz (((contDiff_apply ℝ ℝ 0).contDiffAt.add hs).congr_of_eventuallyEq ?_)
  filter_upwards [hz.eventually] with w hw
  have ho := g.offset_eq (z := w) (s := 1) (by simpa using hw) one_pos
    (pow_four_pos hb) (one_mul _) h 0
  rw [sh_one] at ho
  simp [branch, g.left_inv hw, ho]

lemma phase_cd (hb : b ≠ 0) (hz : Polar.diamond c.maxT z) :
    ContDiffAt ℝ ∞ (c.phase b 0) (c.chart z) := by
  have h₁ : Polar.diamond c.maxT (sh 1 z) := by simpa using hz
  have hs := (g.blended_cd h₁ (pow_four_pos hb).le (rho_pos hb z)).fun_comp
    (f := fun w => (1,b^4,w)) z
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  refine g.cd_unpull hz (((contDiff_apply ℝ ℝ 0).contDiffAt.add hs).congr_of_eventuallyEq ?_)
  filter_upwards [hz.eventually] with w hw
  simpa [blend] using g.phase_eq (z := w) (s := 1) (by simpa using hw) one_pos
    (pow_four_pos hb) (one_mul _) 0

end Core

end Cove

def boxPush : V 4 →L[ℝ] BCoord :=
  (0 : V 4 →L[ℝ] ℝ).prod ((0 : V 4 →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.id ℝ (V 4)).prod (0 : V 4 →L[ℝ] ℝ)))

lemma boxHas {g : BCoord → E} (h : ContDiffAt ℝ ∞ g (s,p,z,b)) :
    HasFDerivAt (fun w => g (s,p,w,b)) ((fderiv ℝ g (s,p,z,b)).comp boxPush) z :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp z
    ((hasFDerivAt_const s z).prodMk ((hasFDerivAt_const p z).prodMk
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const b z))))

namespace Pier.Hall
open scoped SmoothBranching.Ultra.JGrow

variable {c : Pier} (g : c.Hall d)
include g

lemma loc_dir {z : Hy (V 4)} (hz : Ev (diamond d z)) (i) :
    TameAt .base (fun y => pd i c.c.toChart (c.c.chart y)) z :=
  (g.chart_jet hz).comp_left ((g.loc_jet hz).pd i)

lemma tang_jet {x : Hy BCoord} (h : Ev (x ∈ bDom 1 d)) (i) :
    TameAt .base (fun q : BCoord => c.c.tang q.1 q.2.2.1 i) x := by
  let k (z : ℝ × V 4) := tx (z.1 * z.2 0) (sp z.2)
  have hk : ContDiff ℝ ∞ k :=
    (contDiff_fst.mul ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)).tx
      (contDiff_sp.comp contDiff_snd)
  have hf := round_jet (g := Prod.fst) h (fun _ _ _ => contDiffAt_fst)
  exact ((SoftAt.plain (hf.prodMk ((box_jet h).comp_left (g.loc_dir (box_dia h) i)))).map
    (k := k) (W := Set.univ) (fun _ _ => ⟨hk.contDiffAt,trivial⟩)).jet

lemma box_der {x : Hy BCoord} (h : Ev (x ∈ bDom 1 d)) {v : Hy (BCoord → E)}
    (k : TameAt .base v x) (i) :
    TameAt .base (fun q => fderiv ℝ v q (boxPush (c.c.tang q.1 q.2.2.1 i))) x := by
  simpa only [mul_one] using k.fderiv.clm_apply ((g.tang_jet h i).map boxPush)

lemma pd_clean [FiniteDimensional ℝ E]
    (hf : Clean d (fun b z => f b (c.c.chart z))) (i) :
    Clean d (fun b z => rho b z • pd i (f b) (c.c.chart z)) := by
  obtain ⟨v,hv,r⟩ := hf
  refine ⟨fun q => kap q.2.1 q.2.2.1 • fderiv ℝ v q (boxPush (c.c.tang q.1 q.2.2.1 i)), ?_, ?_⟩
  · intro x h
    have hk := round_jet (g := fun q => kap q.2.1 q.2.2.1) h (fun q _ hk =>
      (contDiffAt_kap hk).fun_comp (f := roundQ) q roundQ_cd.contDiffAt)
    exact .plain (by simpa only [mul_one] using hk.smul (g.box_der h (hv x h).jet i))
  · filter_upwards [g.shell, hv.smooth, r] with j g hv r s p z b h hs hp he
    dsimp only
    rw [rho_sh hs.le he, mul_comm, mul_smul]
    congr 1
    have has := boxHas (hv _ h).1
    rw [g.core.tang_pd hs.ne' (h.2.2.2.1.mono g.top.le) has.differentiableAt
      ((bDom_eventually h).mono fun w hw => r s p w b hw hs hp he) i, has.fderiv]
    rfl

lemma cov_clean {φ : Hy (ℝ → PhaseFn)} {v : Hy (BCoord → ℝ)}
    (hv : OnBox d Set.univ v)
    (r : Ev (∀ s p z b, (s,p,z,b) ∈ bDom 1 d → 0 < s → 0 < p → s*p = b^4 →
      φ b (c.c.chart (sh s z)) = z 0 + s * v (s,p,z,b))) :
    Clean d (fun b z => scaleCov (rho b z) (jCov (φ b) (c.c.chart z))) := by
  have m (i) : Clean d (fun b z => pd i (φ b) (c.c.chart z)) := by
    refine ⟨fun q => pd i c.c.toChart (c.c.chart (boxLoc q)) 0 +
      fderiv ℝ v q (boxPush (c.c.tang q.1 q.2.2.1 i)), ?_, ?_⟩
    · exact fun x h => .plain ((((box_jet h).comp_left (g.loc_dir (box_dia h) i)).apply 0).add
        (g.box_der h (hv x h).jet i))
    · filter_upwards [g.shell, hv.smooth, r] with j g hv r s p z b h hs hp he
      dsimp only
      let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have hd := t.hasFDerivAt.add ((boxHas (hv _ h).1).const_mul s)
      apply mul_left_cancel₀ hs.ne'
      rw [← smul_eq_mul,
        g.core.tang_pd hs.ne' (h.2.2.2.1.mono g.top.le) hd.differentiableAt
          ((bDom_eventually h).mono fun w hw => r s p w b hw hs hp he) i,
        hd.fderiv, mul_add]
      rfl
  exact (Clean.pi (f := fun b z i => pd i (φ b) (c.c.chart z)) m).prodMk
    (Clean.pi (f := fun b z i j => rho b z • pd i (pd j (φ b)) (c.c.chart z)) fun i =>
      Clean.pi fun j => g.pd_clean (f := fun b => pd j (φ b)) (m j) i)

lemma slope_jet {x : Hy BCoord} (hx : Ev (x ∈ bDom 1 d)) (h) :
    TameAt .base (fun q : BCoord => c.c.slope h q.1 q.2.1 q.2.2.1) x := by
  let R (q : BCoord) := Cove.ratio q.2.1 q.2.2.1
  have hc (q : BCoord) (hk : 0 < kap q.2.1 q.2.2.1) : ContDiffAt ℝ ∞ R q :=
    (Cove.ratio_cd hk).fun_comp q roundQ_cd.contDiffAt
  obtain ⟨y,hy,hp,hk⟩ := box_near hx
  by_cases hv : sp y.2.2.1 = 0
  · have hr : 4/5 < R y := by unfold R; rw [Cove.ratio_eq hp hk hv]; norm_num
    refine JAt.zero.congr ?_
    filter_upwards [hx, hy.mem ((hc y hk).continuousAt.eventually (lt_mem_nhds hr))] with i a t
    change 4/5 < R x at t
    filter_upwards [(hc _ a.2.2.1.kap_pos).continuousAt.eventually (lt_mem_nhds t)] with q t
    rw [Cove.slope, fringe_eq_zero t.le, zero_mul]
  have hr := rz_pos_iff.mpr hv
  have hoe := (continuous_rz.comp continuous_snd.snd.fst).continuousAt.eventually (lt_mem_nhds hr)
  let pt (q : BCoord) := Cove.point h q.1 q.2.2.1
  have hj : TameAt .base pt x := JAt.of_near (hoe.mono fun q hq =>
    (Cove.point_cd h hq).fun_comp q (contDiffAt_fst.prodMk contDiffAt_snd.snd.fst)) hy
  have hm : Ev (pt x ∈ c.circle) := by
    filter_upwards [g.margin (box_dia hx), hy.ev hoe] with i a hq
    refine ⟨Cove.point_mem h hq a, ?_⟩
    change rad (h.sign • dir (sp x.2.2.1)) = _
    rw [rad_smul, h.abs_sign, rad_dir (rz_pos_iff.mp hq), one_mul]
  have k : TameAt .base (fun q : BCoord => rz q.2.2.1) x :=
    JAt.of_near (hoe.mono fun q hq =>
      (contDiffAt_rz hq).fun_comp q contDiffAt_snd.snd.fst) hy
  have m := hj.comp_left (g.core.phaseRem hm)
  have n := round_jet (g := fringe ∘ R) hx
    (fun q _ hk => fringe_cd.contDiffAt.comp q (hc q hk))
  have f := round_jet (g := Prod.fst) hx (fun _ _ _ => contDiffAt_fst)
  unfold Cove.slope Cove.rem
  dsimp [pt,R, Function.comp_def] at m n
  jgrow [k, m, n, f]

lemma blend_jet {x : Hy BCoord} (hx : Ev (x ∈ bDom 1 d)) :
    TameAt .base (fun q : BCoord => c.c.blended q.1 q.2.1 q.2.2.1) x := by
  have m (h) := round_jet
    (g := fun q => mix h (Cove.ratio q.2.1 q.2.2.1) (sp q.2.2.1)) hx
    (fun q hp hk => cd_mix h ((Cove.ratio_cd hk).fun_comp q roundQ_cd.contDiffAt)
      (contDiff_sp.contDiffAt.fun_comp _ contDiffAt_snd.snd.fst) (Cove.ratio_eq hp hk))
  unfold Cove.blended blend
  jgrow [m .out, m .back, g.slope_jet hx .out, g.slope_jet hx .back]

lemma branch_clean (h) :
    Clean d (fun b z => scaleCov (rho b z) (jCov (c.c.branch b 0 h) (c.c.chart z))) := by
  refine g.cov_clean (fun x a => .plain (g.slope_jet a h)) ?_
  filter_upwards [g.shell] with i g s p z b a hs hp he
  have hz := a.2.2.2.1.mono g.top.le
  simp [Cove.branch, g.core.left_inv hz, g.core.offset_eq hz hs hp he]

lemma phase_clean :
    Clean d (fun b z => scaleCov (rho b z) (jCov (c.c.phase b 0) (c.c.chart z))) := by
  refine g.cov_clean (fun x a => .plain (g.blend_jet a)) ?_
  filter_upwards [g.shell] with i g s p z b a hs hp he
  simp [g.core.phase_eq (a.2.2.2.1.mono g.top.le) hs hp he, blend]

end Pier.Hall

/-!
## Secant polynomials

An elementary Taylor tool. Evaluates a smooth function on a base argument plus
a perturbation, to any order, with the polynomial structure manifest.
In particular we have versions for weak asymptotics as b tends to zero
and for evaluation in a budget.
-/

/-- Evaluate f near x with increment v, to order n, by recursive secants. -/
def sec : ℕ → {E F : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] →
    [NormedAddCommGroup F] → [NormedSpace ℝ F] → (E → F) → E → E → F
  | 0 => fun _ _ _ => 0
  | n+1 => fun f x v => f x + sec n (chord f) (x,x) (v,0) v

lemma cd_chord_diag {f : E → F} {z : E} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (chord f) (z,z) :=
  contDiffAt_chord (by simpa using hf) (by simp)

lemma sec_succ (n : ℕ) [CompleteSpace F] {f : E → F} {z : E} (hf : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ q in 𝓝 (z,(0:E)), f (q.1 + q.2) - sec (n+1) f q.1 q.2 =
      (chord f ((q.1,q.1)+(q.2,0)) - sec n (chord f) (q.1,q.1) (q.2,0)) q.2 := by
  have ht : Tendsto (fun q : E × E => (q.1 + q.2, q.1)) (𝓝 (z,0)) (𝓝 (z,z)) :=
    ((continuous_fst.add continuous_snd).prodMk continuous_fst).continuousAt.trans_eq
      (by simp)
  have hc : ∀ y ∈ segment ℝ z z, ContDiffAt ℝ 1 f y := by
    simpa using hf.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)
  filter_upwards [ht.eventually (eventually_chord_apply_sub hc)] with q h
  simp only [add_sub_cancel_left] at h
  rw [sec, sub_apply, Prod.mk_add_mk, add_zero, h, sub_add_eq_sub_sub]

lemma weak_sec (n : ℕ) [CompleteSpace F] {f : E → F} {z : E} {x v : ℝ → E}
    (hf : ContDiffAt ℝ ∞ f z) (hx : Weak 1 (fun b => x b - z)) (hv : Weak 1 v) :
    Weak n (fun b => f (x b + v b) - sec n f (x b) (v b)) := by
  induction n generalizing E F with
  | zero =>
    have h : Weak 1 (fun b => x b + v b - z) := by
      simpa only [sub_add_eq_add_sub] using hx.add hv
    simpa only [sec, sub_zero, sub_add_cancel] using
      ((h.comp hf).mono (by decide)).add (.const (f z))
  | succ n ih =>
    have ht : Tendsto x (𝓝[≠] 0) (𝓝 z) := by simpa using hx.tendsto.add_const z
    exact ((ih (x := fun b => (x b, x b)) (cd_chord_diag hf) (hx.prodMk hx)
      (hv.prodMk .zero)).bilinear hv (.id ℝ _)).congr
        (((ht.prodMk_nhds hv.tendsto).eventually (sec_succ n hf)).mono fun _ h => h.symm)

lemma eval_sec (n : ℕ) {β : Budget} {a : Hy ℝ} [CompleteSpace F] {f : E → F}
    {z : E} {x v : Hy E} (hf : ContDiffAt ℝ ∞ f z) (hx : Near (𝓝 z) x)
    (hv : Near (𝓝 0) v) (h : ‖v‖ ≲[β] a) :
    ‖f (x + v) - sec n f x v‖ ≲[β] a^n := by
  induction n generalizing E F with
  | zero =>
    have ht : Near (𝓝 z) (x + v) := by simpa using hx.add hv
    simpa only [pow_zero, sec, sub_zero] using (AllJetAt.of_near (b := β) hf ht).val
  | succ n ih =>
    simp only [pow_succ]
    have hp : ‖(v,(0:E))‖ ≲[β] a := by simpa
    apply Budget.Bound.trans _ ((ih (cd_chord_diag hf) (hx.prodMk hx)
      (hv.prodMk (.const 0)) hp).mul h)
    apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [(hx.prodMk hv).ev (sec_succ n hf)] with i hi
    rw [hi]
    exact ContinuousLinearMap.le_opNorm ..

/-!
## The Cartesian algebra

Finitely many power/log terms with tame Cartesian coefficients. Used for
the part of a mean field which persists away from the focus. This is simpler
than B and in particular gives tame outer expansions across the entire
axis, as well as the following transfer: if the order at some points is
at least n, then the same holds along moving points in their closure.
-/

abbrev Grain (β : Budget) (d : ℝ) (p : Hy (V 4 × ℝ → E)) :=
  LogChart β {z | diamond d z} p

inductive Packed (β : Budget) (d : ℝ) : Hy (ℝ → V 4 → E) → Prop
  | atom {p : Hy (V 4 × ℝ → E)} (n : ℕ) (h : Grain β d p) :
      Packed β d (fun b z => b^n • p (z, Real.log b))
  | add {f g : Hy (ℝ → V 4 → E)} (hf : Packed β d @f) (hg : Packed β d @g) :
      Packed β d (fun b z => f b z + g b z)

namespace Packed

variable {β : Budget} {f g : Hy (ℝ → V 4 → E)} {p : Hy (V 4 × ℝ → E)}

lemma grain (hp : Grain β d p) : Packed β d (fun b z => p (z, Real.log b)) := by
  simpa using atom 0 hp

lemma zero : Packed β d (fun _ _ => (0 : E)) := grain LogChart.zero

lemma cart {g : Hy (V 4 → E)} (hg : ∀ z : Hy (V 4), Ev (diamond d z) → TameAt β g z) :
    Packed β d (fun _ => g) :=
  grain (LogChart.of_base hg)

lemma log : Packed β d (fun b _ => Real.log b) := grain LogChart.coord

lemma log_poly {k : ℝ → E} {n} (h : P1 n k) : Packed β d (fun b _ => k (Real.log b)) :=
  grain (LogChart.coord.p1 h)

lemma mon (n : ℕ) : Packed β d (fun b _ => b^n) := by
  have h : Grain β d (fun _ => (1 : ℝ)) := LogChart.const (.const _)
  simpa using atom n h

lemma mono (hf : Packed β d @f) (hd : d' ≤ d) : Packed β d' f := by
  induction hf with
  | atom n h => exact atom n (h.mono (.of_forall (fun hz => diamond.mono hz hd)))
  | add _ _ ih jh => exact ih.add jh

lemma map (L : E →L[ℝ] F) (hf : Packed β d @f) :
    Packed β d (fun b z => L (f b z)) := by
  induction hf with
  | atom n h => simp only [map_smul]; exact atom n (h.map L)
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh

lemma neg (hf : Packed β d @f) : Packed β d (fun b z => -f b z) :=
  hf.map (-ContinuousLinearMap.id ℝ _)

lemma sub (hf : Packed β d @f) (hg : Packed β d @g) :
    Packed β d (fun b z => f b z - g b z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma prodMk {g : Hy (ℝ → V 4 → F)} (hf : Packed β d @f) (hg : Packed β d @g) :
    Packed β d (fun b z => (f b z, g b z)) := by
  simpa using (hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F))

lemma clm_apply {L : Hy (ℝ → V 4 → E →L[ℝ] F)} (hL : Packed β d @L) (hf : Packed β d @f) :
    Packed β d (fun b z => L b z (f b z)) := by
  induction hL with
  | atom n h =>
    induction hf with
    | atom m k =>
      simpa only [pow_add, smul_apply, map_smul, smul_smul] using atom (m+n) (h.clm_apply k)
    | add _ _ ih jh =>
      simp only [map_add]
      exact ih.add jh
  | add _ _ ih jh =>
    simp only [add_apply]
    exact ih.add jh

lemma smul {g : Hy (ℝ → V 4 → ℝ)} (hg : Packed β d @g) (hf : Packed β d @f) :
    Packed β d (fun b z => g b z • f b z) :=
  (hg.map (.lsmul ℝ ℝ)).clm_apply hf

lemma eval {bw : Hy ℝ} (hf : Packed β d @f) (hb : bw ≲[β] 1) (hl : Real.log bw ≲[β] 1)
    (z : Hy (V 4)) (hz : Ev (diamond d z)) :
    TameAt β (f bw) z := by
  induction hf with
  | atom n h =>
    have hl' : ‖Real.log bw‖ ≲[β] 1 := hl.abs
    exact ((JAt.const hb.abs).pow1 n).smul1
      (((JAt.id (diamond_bound hz)).prodMk (.const hl')).comp_left
        (h.tame β le_rfl z hz _ hl'))
  | add _ _ ih jh => exact ih.add jh

lemma continuous (hf : Packed β d @f) :
    Ev (∀ b z, diamond d z → ContinuousAt (f b) z) := by
  induction hf with
  | atom n h =>
    filter_upwards [h.smooth] with i hi b z hz
    exact continuousAt_const.smul
      ((hi z hz _).continuousAt.comp (f := fun w => (w, Real.log b))
        (continuousAt_id.prodMk continuousAt_const))
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with i hi hj b z hz using (hi b z hz).add (hj b z hz)

lemma peel (hf : Packed β d @f) :
    ∃ (p : Hy (V 4 × ℝ → E)) (g : Hy (ℝ → V 4 → E)), Grain β d p ∧ Packed β d g ∧
      Ev (∀ b z, f b z = p (z, Real.log b) + b • g b z) := by
  induction hf with
  | atom n h =>
    cases n with
    | zero => exact ⟨_, _, h, zero, .of_forall (by simp)⟩
    | succ n => exact ⟨_, _, LogChart.zero, atom n h, .of_forall (by simp [pow_succ', mul_smul])⟩
  | add _ _ ih jh =>
    obtain ⟨p, g, hp, hg, hr⟩ := ih
    obtain ⟨q, k, hq, hk, hs⟩ := jh
    refine ⟨_, _, hp.add hq, hg.add hk, ?_⟩
    filter_upwards [hr, hs] with i hi hj b z
    rw [hi, hj, smul_add]
    exact add_add_add_comm ..

lemma weak_move (hf : Packed β d @f) :
    Ev (∀ z, diamond d z → ∀ w, Tendsto w (𝓝[≠] (0:ℝ)) (𝓝 z) →
      Weak 0 (fun b => f b (w b))) := by
  induction hf with
  | @atom p n h =>
    obtain ⟨N,hN⟩ := h.poly
    filter_upwards [hN, h.smooth] with i hi hs z hz w hw
    refine ((Weak.mon n).mono (Nat.zero_le n)).smul (m := 0) ?_
    have hsum (j) (hj : j ∈ Finset.range (N+1)) :
        Weak 0 (fun b => P1.pw N j (Real.log b) • p (w b, j)) :=
      (P1.pw_poly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).weak_log.smul (m := 0)
        (Weak.of_tendsto ((hs z hz j).continuousAt.tendsto.comp
          (hw.prodMk_nhds tendsto_const_nhds)))
    exact (Weak.sum hsum).congr ((hw.eventually hz.eventually).mono fun b hb =>
      ((hi (w b) hb).interp (Real.log b)).symm)
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with i hi hj z hz w hw using (hi z hz w hw).add (hj z hz w hw)

lemma weak (hf : Packed β d f) :
    Ev (∀ z, diamond d z → Weak 0 (fun b => f b z)) :=
  hf.weak_move.mono fun h z hz => h z hz _ tendsto_const_nhds

lemma tail (n : ℕ) (hf : Packed β d f) :
    ∃ g : Hy (ℝ → V 4 → E), Packed β d g ∧
      Ev (∀ z, diamond d z → Weak n (fun b => f b z) → ∀ b, f b z = b^n • g b z) := by
  induction n with
  | zero => exact ⟨_, hf, .of_forall fun _ _ _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := ih
    obtain ⟨p, g, hp, hg, hkg⟩ := hk.peel
    obtain ⟨m, hm⟩ := hp.poly
    refine ⟨g, hg, ?_⟩
    filter_upwards [he, hkg, hm, hg.weak] with i he hkg hm hw z hz hf
    have h := he z hz (hf.mono (Nat.le_succ n))
    have hk : Weak 1 (fun b => k b z) := (hf.congr' h).cancel
    have hp : Weak 1 (fun b => p (z, Real.log b)) :=
      (hk.sub (Weak.id.smul (hw z hz))).congr' fun b => by rw [hkg, add_sub_cancel_right]
    intro b
    have : p (z, Real.log b) = 0 :=
      congrFun ((hm z hz).eq_zero_of_weak_log hp) _
    rw [h, hkg, this, zero_add, pow_succ, mul_smul]

lemma trace (n : ℕ) (hf : Packed β d f) :
    ∃ p : Hy (V 4 × ℝ → E), Grain β d p ∧
      Ev (∀ z, diamond d z → Weak n (fun b => f b z) →
        Trace n (fun b => f b z) (fun L => p (z,L))) := by
  obtain ⟨k, hk, he⟩ := hf.tail n
  obtain ⟨p, g, hp, hg, hkg⟩ := hk.peel
  obtain ⟨m, hm⟩ := hp.poly
  refine ⟨p, hp, ?_⟩
  filter_upwards [he, hkg, hm, hg.weak] with i he hkg hm hw z hz hf
  apply (Trace.monomial n (hm z hz)).of_sub
  refine ((Weak.mon n).smul (Weak.id.smul (hw z hz))).congr' fun b => ?_
  rw [he z hz hf, hkg, smul_add, add_sub_cancel_left]

lemma persist (n : ℕ) (hf : Packed β d f) :
    Ev (∀ z, diamond d z → ∀ w, Tendsto w (𝓝[≠] (0:ℝ)) (𝓝 z) →
      (∀ᶠ b in 𝓝[≠] (0:ℝ), w b ∈ closure {y | diamond d y ∧ Weak n (fun t => f t y)}) →
      Weak n (fun b => f b (w b))) := by
  obtain ⟨k, hk, he⟩ := hf.tail n
  filter_upwards [he, hk.weak_move, hk.continuous, hf.continuous]
    with i he hw hc hc' z hz w ht ha
  apply ((Weak.mon n).smul (hw z hz w ht)).congr
  filter_upwards [ha, ht.eventually hz.eventually] with b hb hd
  have := mem_closure_iff_nhdsWithin_neBot.mp hb
  exact Eq.symm (tendsto_nhds_unique_of_eventuallyEq
    (l := 𝓝[{y | diamond d y ∧ Weak n (fun t => f t y)}] (w b))
    (hc' b _ hd).continuousWithinAt
    ((continuousAt_const (y := b^n)).smul (hc b _ hd)).continuousWithinAt
    (eventually_nhdsWithin_of_forall fun y hy => he y hy.1 hy.2 b))

lemma sec_packed {u : Hy (V 4 → E)} (n : ℕ)
    (hu : ∀ z : Hy (V 4), Ev (diamond d z) → SoftAt U u z)
    {g : E → F} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) (hf : Packed β d f) :
    Packed β d (fun b z => sec n g (u z) (f b z)) := by
  induction n generalizing E F with
  | zero => simp only [sec]; exact zero
  | succ n ih =>
    simp only [sec]
    let D : Set (E × E) := {p | p.1 ∈ U ∧ p.1 = p.2}
    have hv (z : Hy (V 4)) (hz : Ev (diamond d z)) :=
      (hu z hz).map (W := D) (k := fun x => (x,x)) fun _ hx =>
        ⟨contDiffAt_id.prodMk contDiffAt_id, hx, rfl⟩
    refine (cart ?_).add ((ih hv (g := chord g)
      (by rintro ⟨x,y⟩ ⟨hx,e⟩; cases e; exact cd_chord_diag (hg x hx)) (hf.prodMk zero)).clm_apply hf)
    exact fun z hz => ((hu z hz).map (W := Set.univ) (k := g)
      (fun x hx => ⟨hg x hx, trivial⟩)).jet.mono_budget (Budget.base_le _)

end Packed

/-!
## Tempered fields

Here is a useful version of B with an extra fast angle. The field is trig
in the angle; at 'cold' outer points it is independent of the angle to
all orders. For later flexibility we allow any choice of cold points.
-/

structure Ink where
  β : Budget
  a : Hy ℝ
  positive : Ev (0 < a)
  d : ℝ
  cold : Hy (V 4) → Prop
  collar {z : Hy (V 4)} : Ev (punct d z) → cold z →
    ∃ S : Hy (Set (V 4)), Ev (S ∈ 𝓝 z) ∧
      ∀ y : Hy (V 4), Ev (y ∈ S) → cold y

def Ink.Quiet (r : Ink) (f : Hy (ℝ → V 4 → E)) : Prop :=
  ∀ z : Hy (V 4), Ev (punct r.d z) → r.cold z → Ev (∀ n, Weak n (fun b => f b z))

namespace Ink

variable {r : Ink} {f : Hy (ℝ → V 4 → E)}

lemma growth (h : B r.β r.a r.d f) :
    Ev (∀ z, punct r.d z → Weak 0 (fun b => f b z)) := by
  exact (h.shape r.positive).mono fun h _ hz => (h.outside_trace_zero hz).weak

lemma Quiet.pd (hq : r.Quiet f) (h : B r.β r.a r.d f) (i) :
    r.Quiet (fun b z => rho b z • SmoothBranching.pd i (f b) z) := by
  intro z hz hc
  obtain ⟨S, hs, hS⟩ := r.collar hz hc
  have e : Ev (∀ y ∈ S, punct r.d y → ∀ n, Weak n (fun b => f b y)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hp => hq y hp (hS y hy)
  filter_upwards [hz, hs, e, h.shape r.positive, growth (r := r) B.radius]
    with j hz hs he hf hr n
  have hw : ∀ᶠ y in 𝓝 z, Flat (fun b => f b y) :=
    (eventually_mem_set.mpr hs |>.and hz.eventually).mono
      fun y hy => flat_iff_weak.mpr (he y hy.1 hy.2)
  simpa only [zero_add, pds] using
    (hr z hz).smul (flat_iff_weak.mp (hf.outer_pds_flat hz hw [i]) n)

end Ink

structure Temper (r : Ink) (f : Hy (ℝ → V 4 → ℝ → E)) : Prop where
  trig : ∃ n : ℕ, Ev (∀ b, bOK r.a b → ∀ z, diamond r.d z → Trig n (f b z))
  slice (θ : Hy ℝ) : B r.β r.a r.d (fun b z => f b z θ)
  quiet (θ τ : Hy ℝ) : r.Quiet (fun b z => f b z θ - f b z τ)

namespace Temper

variable {r : Ink} {f g : Hy (ℝ → V 4 → ℝ → E)}

lemma constant {k : Hy (ℝ → V 4 → E)} (hk : B r.β r.a r.d k) :
    Temper r (fun b z _ => k b z) where
  trig := ⟨0, .of_forall fun _ _ _ _ => .const _⟩
  slice _ := hk
  quiet _ _ _ _ _ := .of_forall fun n => by simp only [sub_self]; exact .zero

lemma zero : Temper r (fun _ _ _ => (0 : E)) := constant .zero

lemma congr (hf : Temper r f)
    (h : Ev (∀ b, bOK r.a b → ∀ z, diamond r.d z → ∀ θ, f b z θ = g b z θ)) :
    Temper r g where
  trig := by
    obtain ⟨n, hn⟩ := hf.trig
    refine ⟨n, ?_⟩
    filter_upwards [hn, h] with i hi he b hb z hz using (hi b hb z hz).congr (he b hb z hz)
  slice θ := (hf.slice θ).congr (h.mono fun he b hb z hz => he b hb z hz θ)
  quiet θ τ z hz hc := by
    filter_upwards [hf.quiet θ τ z hz hc, h, hz, r.positive] with i hi he hz ha n
    exact (hi n).congr ((eventually_bOK ha).mono fun b hb => by
      simp only [he b hb z hz.1])

lemma shift (hf : Temper r f) (t : Hy ℝ) : Temper r (fun b z θ => f b z (θ+t)) where
  trig := by
    obtain ⟨n, hn⟩ := hf.trig
    exact ⟨n, hn.mono fun hi b hb z hz => (hi b hb z hz).shift t⟩
  slice _ := hf.slice _
  quiet _ _ := hf.quiet _ _

lemma map (L : E →L[ℝ] F) (hf : Temper r f) : Temper r (fun b z θ => L (f b z θ)) where
  trig := by
    obtain ⟨n, hn⟩ := hf.trig
    exact ⟨n, hn.mono fun hi b hb z hz => (hi b hb z hz).clm L⟩
  slice θ := (hf.slice θ).map L
  quiet θ τ z hz hc :=
    (hf.quiet θ τ z hz hc).mono fun hi n => by simpa only [map_sub] using (hi n).clm L

lemma prodMk {g : Hy (ℝ → V 4 → ℝ → F)} (hf : Temper r f) (hg : Temper r g) :
    Temper r (fun b z θ => (f b z θ, g b z θ)) where
  trig := by
    obtain ⟨n, hn⟩ := hf.trig
    obtain ⟨m, hm⟩ := hg.trig
    refine ⟨max n m, ?_⟩
    filter_upwards [hn, hm] with i hi hj b hb z hz
    exact ((hi b hb z hz).mono (le_max_left ..)).prodMk
      ((hj b hb z hz).mono (le_max_right ..))
  slice θ := (hf.slice θ).prodMk (hg.slice θ)
  quiet θ τ z hz hc := by
    filter_upwards [hf.quiet θ τ z hz hc, hg.quiet θ τ z hz hc]
      with i hi hj n using (hi n).prodMk (hj n)

lemma add (hf : Temper r f) (hg : Temper r g) : Temper r (fun b z θ => f b z θ + g b z θ) :=
  (hf.prodMk hg).map (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

lemma sub (hf : Temper r f) (hg : Temper r g) : Temper r (fun b z θ => f b z θ - g b z θ) :=
  (hf.prodMk hg).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

lemma sum {ι : Type} {s : Finset ι} {F : Hy (ι → ℝ → V 4 → ℝ → E)}
    (h : ∀ i ∈ s, Temper r (F i)) : Temper r (fun b z θ => ∑ i ∈ s, F i b z θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma pi {ι : Type} [Fintype ι] {f : Hy (ℝ → V 4 → ℝ → ι → E)}
    (h : ∀ i : ι, Temper r (fun b z θ => f b z θ i)) : Temper r f := by
  classical
  refine (sum (s := Finset.univ) (fun i _ => (h i).map (ContinuousLinearMap.single ℝ
    (fun _ : ι => E) i))).congr ?_
  exact .of_forall fun b _ z _ θ => by ext i; simp [Pi.single_apply]

lemma clm_apply {L : Hy (ℝ → V 4 → ℝ → E →L[ℝ] F)}
    (hL : Temper r L) (hf : Temper r f) : Temper r (fun b z θ => L b z θ (f b z θ)) where
  slice θ := (hL.slice θ).clm_apply (hf.slice θ)
  trig := by
    obtain ⟨n, hn⟩ := hL.trig
    obtain ⟨m, hm⟩ := hf.trig
    refine ⟨n+m, ?_⟩
    filter_upwards [hn, hm] with i hi hj b hb z hz
    exact (hi b hb z hz).map₂ (hj b hb z hz) (ContinuousLinearMap.coeLM ℝ)
  quiet θ τ z hz hc := by
    filter_upwards [hL.quiet θ τ z hz hc, hf.quiet θ τ z hz hc,
      Ink.growth (r := r) (hL.slice θ), Ink.growth (r := r) (hf.slice τ), hz]
      with i h k s t a n
    have h₁ := (s z a).bilinear (k n) (.id ℝ _)
    rw [Nat.zero_add] at h₁
    have h₂ := (h n).bilinear (t z a) (.id ℝ _)
    refine (h₁.add h₂).congr' fun b => ?_
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, map_sub, sub_apply,
      sub_add_sub_cancel]

lemma smul {g : Hy (ℝ → V 4 → ℝ → ℝ)} (hg : Temper r g) (hf : Temper r f) :
    Temper r (fun b z θ => g b z θ • f b z θ) :=
  (hg.map (.lsmul ℝ ℝ)).clm_apply hf

lemma sec_temper (n : ℕ)
    {u : Hy (ℝ → V 4 → E)} (hu : CleanIn r.d U u)
    {g : E → F} (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) (hf : Temper r f) :
    Temper r (fun b z θ => sec n g (u b z) (f b z θ)) := by
  induction n generalizing E F with
  | zero => simp only [sec]; exact zero
  | succ n ih =>
    simp only [sec]
    let V : Set (E × E) := {p | p.1 ∈ U ∧ p.1 = p.2}
    have hv : CleanIn r.d V (fun b z => (u b z, u b z)) :=
      hu.comp (k := fun x => (x,x)) fun _ hx =>
        ⟨contDiffAt_id.prodMk contDiffAt_id, hx, rfl⟩
    exact (constant ((hu.comp (W := Set.univ) (k := g) (fun x hx => ⟨hg x hx, trivial⟩)).bclass)).add
      ((ih hv (g := chord g) (by rintro ⟨x,y⟩ ⟨hx,e⟩; cases e; exact cd_chord_diag (hg x hx))
        (hf.prodMk zero)).clm_apply hf)

lemma smooth_slice (hf : Temper r f) :
    Ev (∀ θ b, bOK r.a b → ∀ z, diamond r.d z →
      ContDiffAt ℝ ∞ (fun w => f b w θ) z) :=
  ev_forall.mpr fun θ => (hf.slice θ).smooth

lemma smooth (hf : Temper r f) :
    Ev (∀ b, bOK r.a b → ∀ z, diamond r.d z → ∀ θ,
      ContDiffAt ℝ ∞ (fun w : V 4 × ℝ => f b w.1 w.2) (z,θ)) := by
  obtain ⟨n, hn⟩ := hf.trig
  filter_upwards [hn, hf.smooth_slice] with i hi hs b hb z hz θ
  exact Trig.contDiffAt_apply (n := n) (u := fun w : V 4 × ℝ => f b w.1)
    (((continuous_fst.continuousAt (x := (z,θ))).eventually hz.eventually).mono
      fun w hw => hi b hb w.1 hw)
    (fun t => (hs t b hb z hz).fun_comp (f := Prod.fst) (z,θ) contDiffAt_fst)
    contDiffAt_snd

lemma trig_deriv {n} {f : ℝ → E} (hf : Trig n f) (θ) :
    ∑ i : Trig.Index n, deriv (Trig.wt i) 0 • f (θ + Trig.node i) = deriv f θ := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Trig.Index n) _ =>
    ((Trig.trig_wt i).differentiable 0).hasDerivAt.smul_const (f (Trig.node i + θ))
  rw [funext ((hf.shift θ).reconstruct)] at hd
  have h := hd.unique (HasDerivAt.comp_add_const 0 θ (hf.differentiable _).hasDerivAt)
  simpa only [add_comm _ θ, add_zero] using h

lemma angle (hf : Temper r f) : Temper r (fun b z => deriv (f b z)) := by
  obtain ⟨n, hn⟩ := hf.trig
  refine (sum (s := Finset.univ) (F := fun (i : Trig.Index n) b z θ =>
    deriv (Trig.wt i) 0 • f b z (θ + Trig.node i)) fun i _ =>
      (constant (B.standard _)).smul (hf.shift _)).congr ?_
  exact hn.mono fun hi b hb z hz θ => trig_deriv (hi b hb z hz) θ

lemma scaled_pd (hf : Temper r f) (i) :
    Temper r (fun b z θ => rho b z • pd i (fun w => f b w θ) z) where
  slice θ := by
    cases i using Fin.cases with
    | zero => exact B.radius.smul (hf.slice θ).pd_time
    | succ i => exact (hf.slice θ).pd_space i
  trig := by
    obtain ⟨n, hn⟩ := hf.trig
    refine ⟨n, ?_⟩
    filter_upwards [hn, hf.smooth_slice] with j h hs b hb z hz
    have htr := Trig.of_hasFDerivAt (u := f b)
      (hz.eventually.mono fun w hw => h b hb w hw)
      (fun θ => ((hs θ b hb z hz).differentiableAt (by simp)).hasFDerivAt)
    exact (htr.clm (ContinuousLinearMap.apply ℝ E (Pi.single i 1))).const_smul _
  quiet θ τ z hz hc := by
    filter_upwards [(hf.quiet θ τ).pd ((hf.slice θ).sub (hf.slice τ)) i z hz hc,
      hz, hf.smooth_slice, r.positive] with j h hz hs ha n
    refine (h n).congr ?_
    filter_upwards [eventually_bOK ha] with b hb
    have hd (t) := (hs t b hb z hz.1).differentiableAt (by simp)
    rw [← smul_sub, ← pd_sub (hd _) (hd _)]
    rfl

end Temper

/-! ### Integer radial weights under Eulerian differentiation -/

lemma rho_zpow (hb : b ≠ 0) (k : ℤ) (z) :
    rho b z ^ k = Real.exp (Real.log (rho b z) * k) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (rho_pos hb z)]

lemma rho_cd (hb : b ≠ 0) (z) : ContDiffAt ℝ ∞ (rho b) z :=
  (contDiffAt_rho (rho_pos hb z)).fun_comp (f := fun w => (b,w)) z
    (contDiffAt_const.prodMk contDiffAt_id)

lemma rho_zpow_cd (hb : b ≠ 0) (k : ℤ) (z) :
    ContDiffAt ℝ ∞ (fun w => rho b w ^ k) z := by
  simp only [rho_zpow hb k]
  exact (((rho_cd hb z).log (rho_pos hb z).ne').mul contDiffAt_const).exp

lemma weighted_pd_exp {f : V 4 → E} (hf : DifferentiableAt ℝ f z)
    {w : V 4 → ℝ} (hw : DifferentiableAt ℝ w z) (i : Fin 4) (r : ℝ) :
    r • pd i (fun y => Real.exp (w y) • f y) z -
      (r • pd i w z) • Real.exp (w z) • f z =
    (Real.exp (w z) * r) • pd i f z := by
  rw [show (fun y => Real.exp (w y) • f y) = (fun y => Real.exp (w y)) • f from rfl,
    pd_smul hw.exp hf, smul_add]
  have e : pd i (fun y => Real.exp (w y)) z = Real.exp (w z) * pd i w z := by
    rw [pd, hw.hasFDerivAt.exp.fderiv]
    rfl
  rw [e, smul_eq_mul, smul_smul, smul_smul, smul_smul,
    mul_assoc r, mul_comm (pd i w z), add_sub_cancel_left, mul_comm]

lemma weighted_pd {f : V 4 → E} (hf : DifferentiableAt ℝ f z)
    (hb : b ≠ 0) (k : ℤ) (i : Fin 4) :
    rho b z • pd i (fun y => rho b y ^ k • f y) z -
      (rho b z • pd i (fun y => Real.log (rho b y) * k) z) • rho b z ^ k • f z =
    rho b z ^ (k+1) • pd i f z := by
  rw [zpow_add_one₀ (rho_pos hb z).ne']
  simp only [rho_zpow hb k]
  exact weighted_pd_exp hf ((((rho_cd hb z).log (rho_pos hb z).ne').mul
    contDiffAt_const).differentiableAt (by simp)) i _

/-- A radial-weighted field in Eulerian coordinates, tempered after pullback
and multiplication by the indicated power of the radius. -/
def Tone (c : Pier) (r : Ink) (k : ℤ) (f : Hy (ℝ → V 4 → ℝ → E)) : Prop :=
  Temper r (fun b z θ => rho b z ^ k • f b (c.c.chart z) θ)

namespace Tone

variable {c : Pier} {r : Ink} {k : ℤ} {f : Hy (ℝ → V 4 → ℝ → E)}

lemma temper (hf : Tone c r k f) :
    Temper r (fun b z θ => rho b z ^ k • f b (c.c.chart z) θ) := hf

lemma local_slice (hf : Tone c r k f) :
    Ev (∀ b, bOK r.a b → ∀ z, diamond r.d z → ∀ θ,
      ContDiffAt ℝ ∞ (fun w => f b (c.c.chart w) θ) z) := by
  filter_upwards [hf.temper.smooth_slice] with i hi b hb z hz θ
  apply ((rho_zpow_cd hb.1 (-k) z).fun_smul (hi θ b hb z hz)).congr_of_eventuallyEq
  exact .of_forall fun w => by
    dsimp only
    rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ (rho_pos hb.1 w).ne')]

lemma local_pd (hf : Tone c r k f) (i) :
    Temper r (fun b z θ => rho b z ^ (k+1) • pd i (fun y => f b (c.c.chart y) θ) z) := by
  have h : Temper r (fun b z _ => Real.log (rho b z) * k) :=
    Temper.constant (B.log_radius.mul (B.standard _))
  apply ((hf.temper.scaled_pd i).sub ((h.scaled_pd i).smul hf.temper)).congr
  filter_upwards [hf.local_slice] with j hj b hb z hz θ
  exact weighted_pd ((hj b hb z hz θ).differentiableAt (by simp)) hb.1 k i

lemma e_pd_aux {c : Cove} (g : c.Core) (hd : r.d < c.maxT) {F : V 4 → E} (hz : diamond r.d z)
    (hw : ContDiffAt ℝ ∞ (F ∘ c.chart) z) (i) (a : ℝ) :
    ∑ j, pd i c.toChart (c.chart z) j • a • pd j (F ∘ c.chart) z =
      a • pd i F (c.chart z) := by
  have ht := hz.mono hd.le
  have h : DifferentiableAt ℝ (F ∘ c.chart) (c.toChart (c.chart z)) := by
    rw [g.left_inv ht]; exact hw.differentiableAt (by simp)
  have he : (F ∘ c.chart) ∘ c.toChart =ᶠ[𝓝 (c.chart z)] F :=
    (g.right_germ ht).fun_comp F
  rw [← he.pd_eq, pd_comp h ((g.loc_cd ht).differentiableAt (by simp)), g.left_inv ht,
    fderiv_apply_eq_sum_pd, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

variable (g : c.Hall r.d)
include g

lemma e_pd (hf : Tone c r k f) (i) :
    Tone c r (k+1) (fun b x θ => pd i (fun y => f b y θ) x) := by
  have h (j) : Temper r (fun _ z _ => pd i c.c.toChart (c.c.chart z) j) :=
    Temper.constant (Clean.cart (fun _ hz => (g.loc_dir hz i).apply j)).bclass
  apply (Temper.sum (s := Finset.univ) (fun j _ => (h j).smul (hf.local_pd j))).congr
  filter_upwards [g.shell, hf.local_slice] with j g hj b hb z hz θ
  exact e_pd_aux (F := fun x => f b x θ) g.core g.top hz (hj b hb z hz θ) i _

lemma smooth (hf : Tone c r k f) :
    Ev (∀ b, bOK r.a b → ∀ z, diamond r.d z → ∀ θ,
      ContDiffAt ℝ ∞ (Function.uncurry (f b)) (c.c.chart z,θ)) := by
  filter_upwards [g.shell, hf.temper.smooth] with i r hi b hb z hz θ
  have hd := r.top
  have g := r.core
  have ht := hz.mono hd.le
  have hr : ContDiffAt ℝ ∞ (fun w : V 4 × ℝ => f b (c.c.chart w.1) w.2)
      (c.c.toChart (c.c.chart z),θ) := by
    rw [g.left_inv ht]
    apply (((rho_zpow_cd hb.1 (-k) z).fun_comp (f := Prod.fst) (z,θ)
      contDiffAt_fst).fun_smul (hi b hb z hz θ)).congr_of_eventuallyEq
    exact .of_forall fun w => by
      dsimp only
      rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ (rho_pos hb.1 w.1).ne')]
  apply (hr.fun_comp (f := fun w => (c.c.toChart w.1,w.2)) (c.c.chart z,θ)
    (((g.loc_cd ht).fun_comp (f := Prod.fst) _ contDiffAt_fst).prodMk
      contDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (g.right_germ ht)] with w hw
  exact congrArg (fun x => f b x w.2) hw.symm

variable {F : Hy (ℝ → V 4 × ℝ → E)}

lemma theta (hf : Tone c r k (fun b x θ => F b (x,θ))) :
    Tone c r k (fun b x θ => dTheta (F b) (x,θ)) := by
  apply hf.temper.angle.congr
  filter_upwards [hf.smooth g] with i hi b hb z hz θ
  exact ((dTheta_slice (v := F b) ((hi b hb z hz θ).differentiableAt (by simp))).const_smul
    (rho b z ^ k)).deriv

lemma space (hf : Tone c r k (fun b x θ => F b (x,θ))) (i) :
    Tone c r (k+1) (fun b x θ => dSpace i (F b) (x,θ)) := by
  apply (hf.e_pd g i).temper.congr
  filter_upwards [hf.smooth g] with j hj b hb z hz θ
  rw [dSpace_slice (v := F b) ((hj b hb z hz θ).differentiableAt (by simp))]

omit g in
lemma tone_zero (hf : Tone c r 0 f) :
    Temper r (fun b z => f b (c.c.chart z)) := by simpa using hf.temper

omit g in
lemma tone_one (hf : Tone c r 1 f) :
    Temper r (fun b z θ => rho b z • f b (c.c.chart z) θ) := by simpa using hf.temper

omit g in
lemma tone_two (hf : Tone c r 2 f) :
    Temper r (fun b z θ => rho b z ^ 2 • f b (c.c.chart z) θ) := hf.temper

lemma jet {F : Hy (ℝ → V 4 → E)} (hf : Tone c r 0 (fun b x _ => F b x)) :
    Temper r (fun b z _ => scaleJ (rho b z) (j2 (F b) (c.c.chart z))) := by
  apply Temper.prodMk
  · apply Temper.prodMk hf.tone_zero
    exact Temper.pi (fun i => (hf.e_pd g i).tone_one)
  · exact Temper.pi (fun i => Temper.pi fun j => ((hf.e_pd g j).e_pd g i).tone_two)

lemma cov {φ : Hy (ℝ → PhaseFn)} (hf : Tone c r (-1) (fun b x _ => φ b x)) :
    Temper r (fun b z _ => scaleCov (rho b z) (jCov (φ b) (c.c.chart z))) := by
  apply Temper.prodMk
  · exact Temper.pi (fun i => (hf.e_pd g i).tone_zero)
  · exact Temper.pi (fun i => Temper.pi fun j => ((hf.e_pd g j).e_pd g i).tone_one)

omit g in
lemma tone_two' (hf : Tone c r 2 f) :
    Temper r (fun b z θ => rho b z • rho b z • f b (c.c.chart z) θ) := by
  simpa only [smul_smul, sq] using hf.tone_two

omit g in
lemma tone_three (hf : Tone c r 3 f) :
    Temper r (fun b z θ => rho b z • rho b z ^ 2 • f b (c.c.chart z) θ) := by
  simp only [smul_smul, ← pow_succ']
  exact hf.temper

lemma fast (hf : Tone c r 1 (fun b x θ => F b (x,θ))) :
    Temper r (fun b z θ => scaleFast (rho b z) (jFast (F b) (c.c.chart z,θ))) := by
  have ht := hf.theta g
  apply Temper.prodMk
  · apply Temper.prodMk
    · apply Temper.prodMk hf.tone_one
      exact Temper.pi (fun i => (hf.space g i).tone_two')
    · exact Temper.pi (fun i => Temper.pi fun j => ((hf.space g j).space g i).tone_three)
  · apply Temper.prodMk
    · apply Temper.prodMk ht.tone_one
      exact Temper.pi (fun i => (ht.space g i).tone_two')
    · exact (ht.theta g).tone_one

end Tone

/-! ### Division and off-cap rapidity -/

namespace Ink.Quiet

variable {r : Ink} {f g : Hy (ℝ → V 4 → E)}

omit [NormedSpace ℝ E] in
lemma congr (hf : r.Quiet f)
    (h : Ev (∀ b, bOK r.a b → ∀ z, diamond r.d z → f b z = g b z)) : r.Quiet g := by
  intro z hz hc
  filter_upwards [hf z hz hc, h, hz, r.positive] with i hi h hz ha n
  exact (hi n).congr ((eventually_bOK ha).mono fun b hb => h b hb z hz.1)

omit [NormedSpace ℝ E] in
lemma zero : r.Quiet (fun _ _ => (0 : E)) := fun _ _ _ => .of_forall fun _ => .zero

omit [NormedSpace ℝ E] in
lemma add (hf : r.Quiet f) (hg : r.Quiet g) : r.Quiet (fun b z => f b z + g b z) := by
  intro z hz hc
  filter_upwards [hf z hz hc, hg z hz hc] with i hi hj n using (hi n).add (hj n)

omit [NormedSpace ℝ E] in
lemma sub (hf : r.Quiet f) (hg : r.Quiet g) : r.Quiet (fun b z => f b z - g b z) := by
  intro z hz hc
  filter_upwards [hf z hz hc, hg z hz hc] with i hi hj n using (hi n).sub (hj n)

lemma smul {k : Hy (ℝ → V 4 → ℝ)} (hf : r.Quiet f) (hk : B r.β r.a r.d k) :
    r.Quiet (fun b z => k b z • f b z) := by
  intro z hz hc
  filter_upwards [hf z hz hc, Ink.growth (r := r) hk, hz] with i hi h hz n
  simpa only [zero_add] using (h z hz).smul (hi n)

lemma divide (hf : r.Quiet f) (m : ℕ) : r.Quiet (fun b z => (b^m)⁻¹ • f b z) := by
  intro z hz hc
  filter_upwards [hf z hz hc] with i hi n
  refine Weak.cancel (m := m) ((hi (m+n)).congr ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [smul_inv_smul₀ (pow_ne_zero _ (show b ≠ 0 from hb))]

end Ink.Quiet

namespace Temper

variable [CompleteSpace E] {r : Ink} {f : Hy (ℝ → V 4 → ℝ → E)}

lemma divide {n : ℕ} (hf : Temper r f)
    (ho : ∀ θ : Hy ℝ, Ev (OutWeak r.d n (fun b z => f b z θ)))
    (hi : ∀ θ : Hy ℝ, Ev (InWeak r.d n (fun b z => f b z θ))) :
    Temper r (fun b z θ => (b^n)⁻¹ • f b z θ) where
  trig := by
    obtain ⟨m, hm⟩ := hf.trig
    exact ⟨m, hm.mono fun h b hb z hz => (h b hb z hz).const_smul _⟩
  slice θ := (hf.slice θ).divide_pow r.positive (ho θ) (hi θ)
  quiet θ τ := by
    simpa only [smul_sub] using (hf.quiet θ τ).divide n

lemma rapid (n : ℕ) (hf : Temper r f)
    (ho : ∀ θ : Hy ℝ, Ev (OutWeak r.d (4*n) (fun b z => f b z θ))) :
    Temper r (fun b z θ => (frac b z ^ n)⁻¹ • f b z θ) := by
  refine (((constant (B.radius.pow n)).smul hf).divide (n := 4*n) ?_ ?_).congr ?_
  · intro θ
    filter_upwards [ho θ, Ink.growth (r := r) (B.radius.pow n)] with i h k z hz
    simpa only [zero_add] using (k z hz).smul (h z hz)
  · intro θ
    filter_upwards [(hf.slice θ).shape r.positive] with i h z hz
    simp only [rho_inner, mul_pow, ← pow_mul, mul_smul]
    exact (Weak.mon _).smul ((h.inside_trace_zero hz).weak.const_smul _)
  · exact .of_forall fun b _ z _ θ => by rw [smul_smul, frac, div_pow, pow_mul, div_eq_mul_inv,
      mul_inv_rev, inv_inv, mul_comm]

/-- A factor which vanishes where not cold yields arbitrary gains in the fraction. -/
lemma gain {k : Hy (ℝ → V 4 → ℝ)} (hf : Temper r f)
    (hq : ∀ θ : Hy ℝ, r.Quiet (fun b z => f b z θ))
    (hk : B r.β r.a r.d k)
    (h : ∀ z : Hy (V 4), Ev (punct r.d z) → ¬ r.cold z →
      Ev (∀ᶠ b in 𝓝[≠] (0 : ℝ), k b z = 0))
    (n : ℕ) :
    Temper r (fun b z θ => (frac b z ^ n)⁻¹ • k b z • f b z θ) := by
  refine ((constant hk).smul hf).rapid _ fun θ => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  by_cases hc : r.cold z
  · exact ((hq θ).smul hk z hz hc).mono fun hi => hi _
  exact (h z hz hc).mono fun hi => Weak.zero.congr
    (hi.mono fun b hb => by simp only [hb, zero_smul])

end Temper

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

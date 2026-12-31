module

public import OAI.Analysis.AsymptoticField.Stress.Raw.Proof.Short

import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Stress.Raw

open Set Metric Filter Function Matrix
open scoped Topology Matrix.Norms.Elementwise FastCol

namespace Proof

variable [Scale]

private abbrev Path := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Vorticity transport with external force. -/
private structure Coil (S : Set 𝓡) (u w F : Path) : Prop where
  time : IsOpen S
  vel : RegularOn (fun p => u p.1 p.2) (S ×ˢ univ)
  reg : RegularOn (fun p => w p.1 p.2) (S ×ˢ univ)
  stress : RegularOn (fun p => F p.1 p.2) (S ×ˢ univ)
  loc (t) : t ∈ S → support (w t) ⊆ closedBall 0 1
  compact (t) : t ∈ S → support (F t) ⊆ closedBall 0 1
  div (t) : t ∈ S → ∀ x, cdiv univ (w t) x = 0
  eqn (t) : t ∈ S → ∀ x, Material.vort t (u t) w (F t) x

variable {S : Set 𝓡} {s t : 𝓡}
variable {u u' v w w' F F' : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {D B : ℝ}

/-- Stationary-frame Duhamel. -/
private theorem primitive (hs : IsOpen S) {Z : Set AsymptoticVector3} (hz : IsOpen Z)
    (hst : uIcc s t ⊆ S)
    (hF : RegularOn (uncurry F) (S ×ˢ Z)) (hw : RegularOn (uncurry w) (S ×ˢ Z))
    (he : ∀ r ∈ S, ∀ x ∈ Z, dirDerivWithin univ 1 (fun a => w a x) r = ccurl univ (F r) x) :
    let G x := intervalIntegral s t (fun r => F r x)
    RegularOn G Z ∧ ∀ x ∈ Z, ccurl univ G x = w t x - w s x := by
  intro G
  have h : RegularOn (fun p => (fun x r => F r x) p.1 p.2) (Z ×ˢ uIcc s t) :=
    hF.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ hp => ⟨hst hp.2, hp.1⟩)
  refine ⟨h.intervalIntegral_const_open hz, fun x hx => ?_⟩
  have d (i) : HasCI s t (fun r => dirDerivWithin univ (asymptoticUnitVec i) (F r) x)
    (dirDerivWithin univ (asymptoticUnitVec i) G x) :=
    ⟨((((hF.jacobianWithin_slice (hs.prod hz)).holdRight hx).col i).ni.mono hst),
      (h.cds_intervalIntegral_const_open hz hx [asymptoticUnitVec i]).symm⟩
  have c : HasCI s t (fun r => ccurl univ (F r) x) (ccurl univ G x) := by
    simp only [Material.curl_eq_sum]
    exact HasCI.total fun i => (d i).linear (crossProduct (asymptoticUnitVec i))
  have r : RegularOn (fun a => w a x) S := hw.holdRight hx
  refine c.eq.symm.trans (intervalIntegral_eq_sub (r.ni.mono hst) (fun a ha => ?_))
  rw [← he a (hst ha) x hx]
  exact (hasDerivAt_dirDerivWithin (r.regAt (hs.mem_nhds (hst ha))).diff).hasDerivWithinAt

private theorem based (hs : IsOpen S) (hu : RegularOn (uncurry u) (S ×ˢ univ))
    (h : Tight S u D) (ht : t ∈ S) :
    ∃ r : ℝ, 1 < r ∧ ∃ X, Chart S (ball 0 r) u X D ∧
      (∀ x ∈ ball 0 r, X t x = x ∧ jacobianWithin univ (X t) x = 1) ∧
      ∀ a ∈ S, ∀ x ∈ ball 0 r, max 1 ‖X a x‖ = max 1 ‖x‖ := by
  obtain ⟨r, hr, X, m, k⟩ := h t ht
  have e (x) (hx : x ∈ ball 0 r) := k x (mem_ball_zero_iff.mp hx)
  refine ⟨r, hr, X, ⟨hs, isOpen_ball, fun _ => hu.holdLeft, m,
    fun ha hx => ((e _ hx).2 _ ha).1, fun ha hx => ((e _ hx).2 _ ha).2.2.1,
    fun ha hx => ((e _ hx).2 _ ha).2.2.2⟩,
    fun x hx => ⟨(e _ hx).1, ?_⟩, fun _ ha _ hx => ((e _ hx).2 _ ha).2.1⟩
  exact (jacobianWithin_congr ((isOpen_ball.eventually_mem hx).mono fun _ hy => (e _ hy).1)).trans
    (jacobianWithin_id x)

private theorem budget (h : Tight S u D) (ht : t ∈ S) : 0 ≤ D := by
  obtain ⟨r, hr, X, -, k⟩ := h t ht
  exact (norm_nonneg _).trans (((k 0 (norm_zero.trans_lt (one_pos.trans hr))).2 t ht).2.2.2)

/-- On a buffered ball, a compact potential controls global induced velocity:
extend it by zero and use Leray projection. -/
private theorem from_potential [NearlyInternal.ColKernelTheory]
    {w G : AsymptoticVector3 → AsymptoticVector3} (hw : support w ⊆ closedBall 0 1)
    {r A : ℝ} (hr : 1 < r) (hg : RegularOn G (ball 0 r))
    (he : ∀ x ∈ ball 0 r, ccurl univ G x = w x)
    (hs : ∀ x ∈ ball 0 r, 1 < ‖x‖ → G x = 0)
    (ha : ∀ x ∈ ball 0 r, ‖G x‖ ≤ A) (x) : ‖NearlyInternal.cBs w x‖ ≤ A := by
  let Z := ball (0 : AsymptoticVector3) r
  let H := Z.indicator G
  obtain ⟨K, k, inner, outer⟩ := exists_kSet_between_balls (0 : AsymptoticVector3) hr
  let T := Kᶜ
  have ot : OpenRep T := k.cSet.openRep_compl
  have zo : OpenRep Z := .ball ..
  have hin : EqOn H G Z := fun _ hy => indicator_of_mem hy G
  have cover : (univ : Set AsymptoticVector3) ⊆ Z ∪ T := fun y _ =>
    (em (y ∈ K)).imp (fun hy => outer hy) id
  have far {y} (hy : y ∈ T) : 1 < ‖y‖ :=
    lt_of_not_ge (fun h => hy (inner (mem_closedBall_zero_iff.mpr h)))
  have hout : EqOn H (fun _ => 0) T := by
    intro y hy
    by_cases hz : y ∈ Z
    · exact (hin hz).trans (hs _ hz (far hy))
    · exact indicator_of_notMem hz _
  have curl : ccurl univ H = w := by
    funext y
    rcases cover (mem_univ y) with hz | ht
    · exact (ccurl_congr (hin.eventuallyEq_of_mem (zo.isOpen.mem_nhds hz))).trans (he _ hz)
    · rw [ccurl_congr (hout.eventuallyEq_of_mem (ot.isOpen.mem_nhds ht)), ccurl_const,
        off hw (far ht)]
  have reg : Regular H :=
    ((hg.congr hin).union ((RegularOn.const _).congr hout) zo ot).mono cover
  have compact : BoundedSupport H :=
    bounded ((show support H ⊆ Z from support_indicator_subset).trans ball_subset_closedBall)
  rw [← curl, NearlyInternal.cBs_ccurl reg compact]
  refine NearlyInternal.cLeray_op.contraction reg compact (fun y => ?_) x
  rcases cover (mem_univ y) with hz | ht
  · rw [hin hz]; exact ha _ hz
  · rw [hout ht, norm_zero]
    exact (norm_nonneg _).trans (ha 0 (mem_ball_self (one_pos.trans hr)))

/-- Negative order estimate for transported vorticity with source curl.
Only the *forward* deformation cost enters, linearly. -/
private theorem Coil.estimate [NearlyInternal.ColKernelTheory] (p : Coil S u w F)
    (tight : Tight S u D) (hst : uIcc s t ⊆ S) (hs : w s = 0)
    (h : ∀ a ∈ uIcc s t, ∀ x, ‖F a x‖ ≤ B) (x) :
    ‖NearlyInternal.cBs (w t) x‖ ≤ ‖t - s‖ * (D * B) := by
  have ht := hst right_mem_uIcc
  -- Flow based at the evaluation time, making the final pull trivial.
  obtain ⟨r, hr, X, c, idt, zone⟩ := based p.time p.vel tight ht
  let J a := jacobianWithin univ (X a)
  -- Pull force as covector, vorticity as two-form.
  let G a y := (J a y)ᵀ *ᵥ F a (X a y)
  let z a y := (J a y).adjugate *ᵥ w a (X a y)
  have g : RegularOn (uncurry G) (S ×ˢ ball 0 r) :=
    c.reg_jacobian.transpose.mulVec (c.reg_through p.stress)
  have zr : RegularOn (uncurry z) (S ×ˢ ball 0 r) :=
    c.reg_jacobian.adjugate.mulVec (c.reg_through p.reg)
  have e (a) (ha : a ∈ S) (y) (hy : y ∈ ball 0 r) :
      dirDerivWithin univ 1 (fun b => z b y) a = ccurl univ (G a) y := by
    have m : Material.vort a (fun _ => 0) z (G a) y :=
      ((c.change ha hy).vort_iff (by rw [c.det ha hy]; exact one_ne_zero)
        (spot p.reg p.time ha _) (p.div a ha _) ((p.stress.holdLeft ha).atPoint)
        (.of_forall fun _ => rfl) .rfl).mp (p.eqn a ha _)
    simpa [Material.vort] using m
  obtain ⟨reg, curl⟩ := primitive p.time c.zone hst g zr e
  refine from_potential (p.loc t ht) hr reg ?_ ?_ ?_ x
  · intro y hy
    simp only [curl y hy, z, J, (idt y hy).1, (idt y hy).2, adjugate_one, one_mulVec,
      hs, Pi.zero_apply, mulVec_zero, sub_zero]
  · intro y hy far
    refine (intervalIntegral_congr (g := fun _ => 0) ?_).trans
      (by rw [intervalIntegral_const, smul_zero])
    intro a ha
    have : 1 < ‖X a y‖ := by trop [zone a (hst ha) y hy, far]
    exact (show G a y = 0 by unfold G; rw [off (p.compact a (hst ha)) this, mulVec_zero])
  · intro y hy
    refine norm_intervalIntegral_le
      ((g.holdRight hy).ni.mono hst) fun a ha => (norm_mulVec_le ..).trans ?_
    rw [norm_transpose]
    exact mul_le_mul (c.jacobian (hst ha) hy) (h a ha _) (norm_nonneg _) (budget tight ht)

/-- Contraction criterion (negative order): estimate on the forcing in terms
of the induced velocity. -/
private theorem Coil.vanish [NearlyInternal.ColKernelTheory] (p : Coil S u w F)
    (tight : Tight S u D) (hst : uIcc s t ⊆ S) (hs : w s = 0)
    {L : ℝ} (hcost : ‖t - s‖ * D * L < 1) (hL : 0 ≤ L)
    (h : ∀ A : ℝ, (∀ a ∈ uIcc s t, ∀ x, ‖NearlyInternal.cBs (w a) x‖ ≤ A) →
      ∀ a ∈ uIcc s t, ∀ x, ‖F a x‖ ≤ L * A) :
    ∀ a ∈ uIcc s t, w a = 0 := by
  have D₀ := budget tight (hst left_mem_uIcc)
  have est {B : ℝ} (b : ∀ a ∈ uIcc s t, ∀ x, ‖F a x‖ ≤ B) (a) (ha : a ∈ uIcc s t) (x) :
      ‖NearlyInternal.cBs (w a) x‖ ≤ ‖t - s‖ * (D * B) :=
    (p.estimate tight ((uIcc_subset_uIcc_left ha).trans hst) hs
      (fun r hr => b r (uIcc_subset_uIcc_left ha hr)) x).trans
      (by trop [col_step ha, b a ha x, D₀])
  obtain ⟨M, hM, m⟩ := kSet_uIcc.tube_bound (p.stress.ni.mono (prod_mono hst Subset.rfl)) 1
  have bound (a) (ha : a ∈ uIcc s t) (x) : ‖F a x‖ ≤ M := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact m _ ha _ hx
    rw [off (p.compact a (hst ha)) hx, norm_zero]
    exact hM
  intro a ha
  have v : NearlyInternal.cBs (w a) = fun _ => 0 := by
    funext x
    apply norm_le_zero_iff.mp
    refine by_improvement (B := univ) (fun r hr y _ => est bound r hr y) ?_ a ha x trivial
    -- Feeding a velocity bound through force and back improves it, unless zero.
    intro A hA b
    refine ⟨_, ?_, fun r hr y _ => est (h A (fun r hr y => b r hr y trivial)) r hr y⟩
    trop [hA, hL, hcost, D₀]
  have r : Regular (w a) := p.reg.holdLeft (hst ha)
  have k := bounded (p.loc a (hst ha))
  rw [← NearlyInternal.cLeray_of_cdiv_zero r k
    (funext (p.div a (hst ha))), ← NearlyInternal.ccurl_cBs r k, v]
  exact funext fun _ => ccurl_const ..

/-! ## Comparing vorticity evolutions -/

/-- Subtract, writing difference as transported by the first velocity.
The added forcing uses the *other* vorticity. -/
private theorem Coil.sub (p : Coil S u w F) (q : Coil S u' w' F') :
    Coil S u (fun a x => w a x - w' a x)
      (fun a x => ((u a x - u' a x) ⨯₃ w' a x) + (F a x - F' a x)) where
  time := p.time
  vel := p.vel
  reg := p.reg.sub q.reg
  stress := ((p.vel.sub q.vel).cross q.reg).add (p.stress.sub q.stress)
  loc a ha := (support_sub _ _).trans (union_subset (p.loc a ha) (q.loc a ha))
  compact a ha := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hf
    exact hx (by simp [off (q.loc a ha) hf, off (p.compact a ha) hf, off (q.compact a ha) hf])
  div a ha x := by
    rw [((p.reg.holdLeft ha).atPoint).cdiv_sub ((q.reg.holdLeft ha).atPoint),
      p.div a ha, q.div a ha, sub_zero]
  eqn a ha x := by
    have rp := (((p.vel.holdLeft ha).cross (p.reg.holdLeft ha)).add
      (p.stress.holdLeft ha)).atPoint (x := x)
    have rq := (((q.vel.holdLeft ha).cross (q.reg.holdLeft ha)).add
      (q.stress.holdLeft ha)).atPoint (x := x)
    have hm := p.time.mem_nhds ha
    unfold Material.vort
    rw [((p.reg.holdRight trivial).regAt hm).cdr.dirDerivWithin_sub
      ((q.reg.holdRight trivial).regAt hm).cdr,
      p.eqn a ha x, q.eqn a ha x, ← rp.ccurl_sub rq]
    congr 2
    funext y
    simp only [map_sub, LinearMap.sub_apply]
    abel

variable {μ τ : 𝓡 → 𝓡} {δ c : ℝ}
variable [NearlyInternal.ColKernelTheory]

/-- Comparison by small other vorticity. Allows forcing sensitive to the
total velocity difference at the same cost. -/
private theorem compare
    (p : Coil S (field v μ w) w F) (q : Coil S (field v μ w') w' F')
    (tight : Tight S (field v μ w) D)
    (hst : uIcc s t ⊆ S) (hs : w s = w' s)
    (hcurl : ∀ a ∈ S, ∀ x, ‖w' a x‖ ≤ δ)
    (hc : ∀ a ∈ S, ‖μ a‖ ≤ c)
    (cost : D * δ * c * ‖t - s‖ < 1)
    (force : ∀ V : ℝ,
      (∀ a ∈ uIcc s t, ∀ x, ‖field v μ w a x - field v μ w' a x‖ ≤ V) →
      ∀ a ∈ uIcc s t, ∀ x, ‖F a x - F' a x‖ ≤ δ * V) :
    EqOn w w' (uIcc s t) := by
  have ht := hst right_mem_uIcc
  have c₀ := (norm_nonneg _).trans (hc t ht)
  have δ₀ := (norm_nonneg _).trans (hcurl t ht 0)
  have D₀ := budget tight ht
  suffices ∀ a ∈ uIcc s t, w a - w' a = 0 from fun _ ha => sub_eq_zero.mp (this _ ha)
  refine (p.sub q).vanish tight hst (show w s - w' s = 0 from sub_eq_zero.mpr hs)
    (L := δ * c) (by trop [c₀, δ₀, D₀, cost]) (mul_nonneg δ₀ c₀) ?_
  intro A h
  have b (a) (ha : a ∈ uIcc s t) (x) :
      ‖field v μ w a x - field v μ w' a x‖ ≤ c * A := by
    have k := hst ha
    have sub := NearlyInternal.cBs_op.sub (p.reg.holdLeft k) (q.reg.holdLeft k)
      (bounded (p.loc a k)) (bounded (q.loc a k))
    rw [field, field, add_sub_add_left_eq_sub, ← smul_sub, ← Pi.sub_apply, ← sub, norm_smul]
    exact mul_le_mul (hc a k) (h a ha x) (norm_nonneg _) c₀
  intro a ha x
  trop [b a ha x, force _ b a ha x, hcurl a (hst ha) x, h a ha x, c₀, δ₀,
    norm_crossProduct_le (field v μ w a x - field v μ w' a x) (w' a x)]

private theorem bare (hs : IsOpen S)
    (hv : RegularOn (uncurry v) (S ×ˢ univ)) (hμ : RegularOn μ S) (h : Vort S v μ w) :
    Coil S (field v μ w) w (fun _ _ => 0) where
  time := hs
  vel := by
    have i := NearlyInternal.cBs_op.regularOn_open hs h.reg ⟨1, fun a ha _ => off (h.support a ha)⟩
    exact hv.add (hμ.liftLeft.smul i)
  reg := h.reg
  stress := .const _
  loc := h.support
  compact _ _ _ hn := absurd rfl hn
  div := h.div
  eqn a ha x := by simp only [Material.vort, h.vort a ha, add_zero]

/-- Uniqueness for small vorticity × ambient stretch, without stress or tags. -/
public theorem small_vort_unique (hs : IsOpen S)
    (hv : RegularOn (uncurry v) (S ×ˢ univ)) (hμ : RegularOn μ S)
    (hf : Vort S v μ w) (hg : Vort S v μ w')
    (tight : Tight S (field v μ w) D)
    (curl : ∀ t ∈ S, ∀ x, ‖w' t x‖ ≤ δ)
    (hc : ∀ t ∈ S, ‖μ t‖ ≤ c)
    (hst : uIcc s t ⊆ S) (cost : D * δ * c * ‖t - s‖ < 1)
    (h : w s = w' s) : w t = w' t := by
  refine (compare (bare hs hv hμ hf) (bare hs hv hμ hg)
    tight hst h curl hc cost ?_) right_mem_uIcc
  intro V b a ha x
  rw [sub_zero, norm_zero]
  exact mul_nonneg ((norm_nonneg _).trans (curl a (hst ha) x))
    ((norm_nonneg _).trans (b a ha x))

/-! ## Weak stress -/

variable {C ε : ℝ} {f g : 𝓡 → Raw}

private abbrev drive (v : Path) (μ : 𝓡 → 𝓡) (f : 𝓡 → Raw) (t) := (f t).vel (v t) (μ t)

private theorem loaded (hs : IsOpen S)
    (hv : RegularOn (uncurry v) (S ×ˢ univ)) (hμ : RegularOn μ S) (hτ : RegularOn τ S)
    (hC : 1 ≤ C) (hf : Picture S v μ τ C f) (sf : Confined S f) :
    Coil S (field v μ (fun a => (f a).ω)) (fun a => (f a).ω)
      (fun a x => (μ a * τ a) • (f a).force x) where
  time := hs
  vel := velocity_regularOn hs hf.reg sf hv hμ
  reg := hf.reg.fst
  stress := (hμ.mul hτ).liftLeft.smul
    (regularOn_force hs hf.reg (inv_pos.mpr (one_pos.trans_le hC))
      (fun a ha => (hf.window a ha).safe))
  loc a ha := wsupport (sf a ha)
  compact a ha x hx := sf a ha fun e => hx (by simp [force, Raw.a, e])
  div a ha := (hf.window a ha).div
  eqn a ha := (hf.eqn a ha).vort

private theorem tag_deriv {Z : Set AsymptoticVector3} {X : Path} (d : Chart S Z u X D)
    (ht : t ∈ S) {x} (hx : x ∈ Z)
    (hf : Picture S v μ τ C f) (hv : Regular (v t)) :
    HasDerivAt (fun a => (pull (X a) (f a) x).2)
      (warp (jacobianWithin univ (X t) x).adjugate
        (act (drive v μ f t - u t) (f t) (X t x))).2 t := by
  have hd := d.deriv ht hx hf.reg (hf.window t ht) hv (hf.eqn t ht)
  have he (M : AsymptoticMatrix3) (u : AsymptoticVector3 → AsymptoticVector3) (r) (p : Raw) (x) :
      (warp M (act u p x)).2 = (warp M (rhs u r p x)).2 := by
    simp only [warp, rhs, Prod.snd_add, add_zero]
  rw [he _ _ (μ t * τ t)]
  exact (ContinuousLinearMap.snd 𝓡 AsymptoticVector3
    (AsymptoticVector3 × 𝓡)).hasFDerivAt.comp_hasDerivAt t hd

private theorem residual {f g : Raw} {v : AsymptoticVector3 → AsymptoticVector3} {μ : 𝓡}
    (hf : Window C f) (hg : Window C g)
    (h : ∀ x, ‖f.vel v μ x - g.vel v μ x‖ ≤ B) : CSymbol C⁻¹ (g.vel v μ - f.vel v μ) B := by
  have hi : ∀ x, ‖(g.vel v μ - f.vel v μ) x‖ ≤ B :=
    fun x => (norm_sub_rev ..).trans_le (h x)
  rw [velocity_sub] at hi ⊢
  exact ((CSymbol.const μ).smul ((induced hg).sub (induced hf))).improve hi

/-- Control tags by velocity discrepancy. -/
private theorem tags (hs : IsOpen S) (hv : RegularOn (uncurry v) (S ×ˢ univ))
    (hD : 1 ≤ D) (hDC : D ≤ C)
    (hf : Picture S v μ τ C f) (hg : Picture S v μ τ C g)
    (sf : Confined S f) (sg : Confined S g)
    (reg : RegularOn (uncurry (drive v μ f)) (S ×ˢ univ))
    (tight : Tight S (drive v μ f) D)
    (hst : uIcc s t ⊆ S) (ht : ‖t - s‖ ≤ 1) (h : f s = g s)
    (b : ∀ a ∈ uIcc s t, ∀ x, ‖drive v μ f a x - drive v μ g a x‖ ≤ B) (x) :
    ‖(f t x).2 - (g t x).2‖ ≤ C ^ 4 * B := by
  have hC := hD.trans hDC
  have ht' := hst right_mem_uIcc
  have B₀ := (norm_nonneg _).trans (b _ right_mem_uIcc x)
  rcases lt_or_ge 1 ‖x‖ with far | near
  · rw [off (sf t ht') far, off (sg t ht') far, sub_self, norm_zero]
    exact mul_nonneg (pow_nonneg (one_pos.trans_le hC).le _) B₀
  obtain ⟨r, hr, X, d, idt, -⟩ := based hs reg tight ht'
  have hx := mem_ball_zero_iff.mpr (near.trans_lt hr)
  let p a := (pull (X a) (f a) x).2 - (pull (X a) (g a) x).2
  have ni : NearlyInternalOn p (uIcc s t) :=
    (((d.reg_pull hf.reg).holdRight hx).snd.sub ((d.reg_pull hg.reg).holdRight hx).snd).ni.mono hst
  have inc : ‖p t - p s‖ ≤ ‖t - s‖ * (C ^ 4 * B) := by
    apply increment ni
    intro a ha'
    have ha := hst ha'
    refine ⟨_, (tag_deriv d ha hx hf (hv.holdLeft ha)).sub
      (tag_deriv d ha hx hg (hv.holdLeft ha)), ?_⟩
    have zero (M : AsymptoticMatrix3) : warp M 0 = 0 := by simp [warp]
    rw [sub_self, act_zero, zero, Prod.snd_zero, zero_sub, norm_neg]
    refine le_trans (norm_snd_le _) ?_
    apply (d.warp_adj_le ha hx hD _).trans
    have bw : CSymbol C⁻¹ (drive v μ g a - drive v μ f a) B :=
      residual (hf.window a ha) (hg.window a ha) (b a ha')
    trop [act_band_le (one_pos.trans_le hC) (windowBand (hg.window a ha)) bw (X a x),
      hC, hD, hDC, B₀]
  have ps : p s = 0 := by simp [p, h]
  rw [ps, sub_zero] at inc
  simp only [p, pull, (idt x hx).1, (idt x hx).2, adjugate_one, warp_one] at inc
  exact inc.trans (by trop [ht, B₀, hC])

/-- Small curl for one solution, times deformation of the other. -/
public theorem small_unique (hs : IsOpen S)
    (hv : RegularOn (uncurry v) (S ×ˢ univ))
    (hμ : RegularOn μ S) (hτ : RegularOn τ S)
    (hμ1 : ∀ t ∈ S, ‖μ t‖ ≤ 1)
    (hε : ε < C⁻¹ ^ 32) (smallτ : ∀ t ∈ S, ‖τ t‖ ≤ ε)
    (hf : Picture S v μ τ C f) (hg : Picture S v μ τ C g)
    (sf : Confined S f) (sg : Confined S g)
    (hD : 1 ≤ D) (hDC : D ≤ C)
    (tight : Tight S (fun t => (f t).vel (v t) (μ t)) D)
    (hcurl : ∀ t ∈ S, ∀ x, ‖(g t).ω x‖ ≤ δ)
    (cost : D * δ < 1)
    (hst : uIcc s t ⊆ S) (ht : ‖t - s‖ ≤ 1)
    (h : f s = g s) : f t = g t := by
  have hC := hD.trans hDC
  have p := loaded hs hv hμ hτ hC hf sf
  have q := loaded hs hv hμ hτ hC hg sg
  have ht' := hst right_mem_uIcc
  have ε₀ := (norm_nonneg _).trans (smallτ t ht')
  have δ₀ := (norm_nonneg _).trans (hcurl t ht' 0)
  have eq : EqOn (fun a => (f a).ω) (fun a => (g a).ω) (uIcc s t) := by
    -- Effective cost is max of other-vorticity bound and stress weakness × losses
    -- converting velocity to tag to force.
    refine compare p q tight hst (congrArg ω h) (δ := max δ (ε * C ^ 13))
      (fun a ha x => (hcurl a ha x).trans (le_max_left ..)) hμ1
      (by trop [ε₀, δ₀, hε, cost, ht, hC, hDC, hD]) ?_
    intro V b a ha x
    have sub := uIcc_subset_uIcc_left ha
    have tw (y) : ‖(f a y).2 - (g a y).2‖ ≤ C ^ 4 * V :=
      tags hs hv hD hDC hf hg sf sg p.vel tight (sub.trans hst) ((col_step ha).trans ht)
        h (fun _ ha => b _ (sub ha)) y
    simp only [Prod.norm_def, max_le_iff] at tw
    have m := force_le (hf.window a (hst ha)) (hg.window a (hst ha))
      (fun y => (tw y).1) (fun y => (tw y).2) x
    rw [← smul_sub, norm_smul, norm_mul]
    trop [m, hC, hμ1 a (hst ha), smallτ a (hst ha), δ₀, b a ha x]
  have b (a) (ha : a ∈ uIcc s t) (x) :
      ‖drive v μ f a x - drive v μ g a x‖ ≤ 0 := by
    have e : (f a).ω = (g a).ω := eq ha
    simp [drive, vel, Raw.b, e]
  funext x
  have z := tags hs hv hD hDC hf hg sf sg p.vel tight hst ht h b x
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at z
  exact Prod.ext (congrFun (eq right_mem_uIcc) x) z

end Proof

end Stress.Raw

end

end OAI.Analysis.AsymptoticField

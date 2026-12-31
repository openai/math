module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Lift

/-!
# The aligned soft response

Commutator and contraction lemmas for the speed estimate. We
trace the leading pp-current through the Maxwell primitive, gauge
adjustment and primitive in the frame equation. The two nonlocal
Cartan operators can commute with multiplication by a regular
coefficient to the accuracy we need.

Here we also identify the projected Maxwell source, so we can start
with an ordinary (unprojected) aligned source. The verification
that it's the right path when solving the equations is done with
the soft solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll PolyFamily RealArith
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

section
open scoped Ultra.Grow

/-! ## A commutator with the Cartan kernel -/

variable [Setup]
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {α : ℝ}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- A coefficient modification of improved size, agreeing with
the coefficient minus its value at x near x. -/
lemma gap (ha : Short α) {P : HF E} (hp : Firm 1 P) {x : Hy (V 4)} (hx : Ev (x ∈ slab)) :
    ∃ u : HF E, Spot slab q (α-q) u ∧
      Ev (∀ y ∈ slab, dist y x ≤ 2*w^α → u y = P y - P x) := by
  let b : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let cap (y : E) := b y • y
  have cd : ContDiff ℝ ∞ cap := b.contDiff.smul contDiff_id
  have safe (y : Hy E) : AllJetAt loss 1 cap y := by
    have hk : HasCompactSupport cap := b.hasCompactSupport.smul_right
    by_cases hy : Ev (y ∈ tsupport cap)
    · exact .of_compact hk (fun _ _ => cd.contDiffAt) hy
    · exact AllJetAt.zero.congr ((ev_not.mpr hy).mono fun h =>
        notMem_tsupport_iff_eventuallyEq.mp h)
  let c := α-q
  let d : HF E := fun y => (w^c)⁻¹ • (P y - P x)
  refine ⟨fun y => w^c • cap (d y), Spot.ofTilt ?_ (fun y hy => ?_), ?_⟩
  · filter_upwards [hp.fine] with _ hp
    refine hp.post (φ := fun z => w^c • cap ((w^c)⁻¹ • (z-P x))) (fun _ => ?_)
    exact (contDiff_const.smul (cd.comp
      (contDiff_const.smul (contDiff_id.sub contDiff_const)))).contDiffAt
  · have h := (hp.bounds hy).displacement_tilt (wp_bound (neg_le_neg qstep))
    have hc : (w^c)⁻¹ ≲[loss] w^(-q) := by
      simp only [inv_wp]
      exact wp_bound (neg_le_neg (by unfold c; have h := ha.hi; unfold q at *; linarith))
    have hu : TiltAt loss 1 (fun _ => w^(-q)) (fun z => cap (d z)) y := by
      refine TiltAt.post_centered ?_ (safe _)
      have he [UIdx] : w^(-q) * (w^(-q))⁻¹ = 1 := mul_inv_cancel₀ (wppos _).ne'
      simpa only [d, ← smul_sub, sub_sub_sub_cancel_right, he] using h.const_smul hc
    simpa only [mul_one] using hu.const_smul (.refl (w^c))
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hd => ?_
    have hg : Size α (y-x) := by
      refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
        (by simpa only [dist_eq_norm] using hd)) (by vgrow [])
    have s := tilt_mvt q₀_pos.le hg fun _ hz =>
      hp.spot.tilt (filter_all _ => convex_slabTo.segment_subset ¡hx ¡hy ¡hz)
    have hc : c < 0-q₀+α := by unfold c q q₀; linarith
    filter_upwards [s.test hc] with _ hs
    have eq : b (d y) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, show d y = _ from rfl, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr (wppos c)).le]
      exact (inv_mul_le_iff₀ (wppos c)).mpr (by simpa [b] using hs))
    show w^c • (b (d y) • d y) = _
    rw [eq, one_smul]
    exact smul_inv_smul₀ (wppos _).ne' _

section Commute
open Size.Extensions
variable {B : E → F → G} (hB : IsBilinearMap ℝ B)

include hB

omit [Setup] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma int_nat (P : E) (i : Fin 4) (u : Two F) :
    int₂ i (onTwo B P u) = onOne B P (int₂ i u) := by
  funext j
  have h := fixL hB P
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h.map_zero.symm | exact (h.map_neg _).symm

omit [FiniteDimensional ℝ E] in
lemma run_nat [UIdx] (P : E) {f : Fld (Two F)} (hf : Fine f) (d : ℝ) :
    H₂.run d (fun y => onTwo B P (f y)) =
      (fun x => onOne B P (H₂.run d f x)) := by
  let L := (fixL (bi_onTwo hB) P).tubeCL
  let M := (fixL (bi_onOne hB) P).tubeCL
  refine H₂.act_map (.range d) H₂ L M (fun v a => ?_) hf
  simp only [H₂, contract, sum_apply, smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact int_nat hB P i a

lemma local_nat [UIdx] {P g : Fld E} {f : Fld (Two F)} (hp : Fine P)
    (hf : Fine f) {d : ℝ} (hd : 0 ≤ d)
    {x : V 4} (hx : x ∈ slab) (h : ∀ y ∈ slab, dist y x ≤ 2*d → g y = P y - P x) :
    H₂.run d (fun y => onTwo B (g y) (f y)) x =
      H₂.run d (fun y => onTwo B (P y) (f y)) x - onOne B (P x) (H₂.run d f x) := by
  rw [← congrFun (run_nat hB (P x) hf d) x]
  have sub := H₂.act_sub (.range d) (hp.bi (bi_onTwo hB) hf)
    ((Fine.const (P x)).bi (bi_onTwo hB) hf)
  simp only [Wavelet.act_range] at sub
  rw [← Pi.sub_apply, ← sub]
  exact H₂.run_eq hd hx fun y hy => by
    rw [h y hy.1 hy.2]
    exact (fixR (bi_onTwo hB) _).map_sub ..

end Commute

variable [Ready] [Pick] {e s : Bool} {v : ℝ} {j : ℕ}

private lemma send_piece [KernelRodAPI] (W : Wavelet E F)
    (ha : Short α) (hv : 1.98 ≤ v) (hj : j ≤ 1)
    {u t : HF E} (hf : Puff α e s (j+1) v u) (hq : Ev (Quiet t))
    (hd : Spot slab α 1.975 (t-u)) :
    ∃ k : HF F, Puff α e s j v k ∧ Ev (slab.EqOn (W.run (w^α) u) k) ∧
      Spot slab α 1.975 (W.send t - k) := by
  obtain ⟨k,hk,he,hr⟩ := KernelRodAPI.on_puff W ha.lo ha.hi hj hf
  have b := hd.send W (filter_all _ => (¡hq).sub ¡hf.quiet)
  have fee : 1.975 ≤ v - 5*α := by
    have h := ha.hi
    unfold q at h
    linarith only [hv,h]
  refine ⟨k,hk,he, (b.add (hr.mono fee)).congr ?_⟩
  filter_upwards [hq,hf.fine] with _ hq hf
  rw [W.send_sub hq.toFine hf, sub_add_sub_cancel]

/-- A gain for a particular contraction passes through the H₂ primitive. -/
lemma through [KernelRodAPI] (ha : Short α) (hv : 1.98 ≤ v) (hj : j ≤ 1)
    {B : E → F → G} (hB : IsBilinearMap ℝ B) {P : HF E} (hp : Firm 1 P)
    {f : HF (Two F)} (hf : Mist α e s (j+1) v f)
    (hg : Mist α e s (j+1) (v+(α-q)) (fun x => onTwo B (P x) (f x))) :
    Mist α e s j (v+(α-q)) (fun x => onOne B (P x) (H₂.send f x)) := by
  let g : HF (Two G) := fun x => onTwo B (P x) (f x)
  let out (u : HF (Frm F)) : HF (Frm G) := fun x => onOne B (P x) (u x)
  have b := hp.spot.rate qstep
  have s₁ := hg.send H₂ ha (by rarith [ha.lo,hv]) hj
  suffices h : Mist α e s j (v+(α-q)) (H₂.send g - out (H₂.send f)) from
    (s₁.sub h).congr (.of_forall (sub_sub_cancel _ _))
  obtain ⟨u,hu,hd⟩ := hf.split
  let r : HF (Two G) := fun x => onTwo B (P x) (u x)
  have hr : Puff α e s (j+1) v r := (hu.bi (bi_onTwo hB) b).mono (by simp)
  have dr : Spot slab α 1.975 (g-r) :=
    (((b.rate ha.lo.le).bi (bi_onTwo hB) hd).mono (by simp)).congr
      (.of_forall (funext fun _ => (fixL (bi_onTwo hB) _).map_sub ..))
  obtain ⟨a,ua,ea,da⟩ := send_piece H₂ ha hv hj hu hf.quiet hd
  obtain ⟨c,uc,ec,dc⟩ := send_piece H₂ ha hv hj hr hg.quiet dr
  have s₂ := (hf.send H₂ ha hv hj).bi ha (bi_onOne hB) b
  refine ⟨filter_all _ => (¡s₁.quiet).sub ¡s₂.quiet,
    (fun [UIdx] => c - out a), ?_, ?_⟩
  · refine (uc.sub ((ua.bi (bi_onOne hB) b).mono (by simp))).sharpen fun z hz => ?_
    have hx := (RayPt.of_chart s hz).slabX
    obtain ⟨P',hp',he⟩ := gap ha hp hx
    obtain ⟨d,ud,ed,_⟩ := KernelRodAPI.on_puff H₂ ha.lo ha.hi hj
      (hu.bi (bi_onTwo hB) hp')
    refine Point.congr (point_val ud hz) ?_
    filter_upwards [ed,hx,ea,ec,hp.fine,hu.fine,he] with _ ed hx ea ec hp hu he
    change d _ = c _ - onOne B _ (a _)
    rw [← ea hx, ← ec hx, ← ed hx]
    exact local_nat hB hp hu (wppos α).le hx he
  · have ds : Spot slab α 1.975 (out (H₂.send f) - out a) :=
      (((b.rate ha.lo.le).bi (bi_onOne hB) da).mono (by simp)).congr
        (.of_forall (funext fun _ => (fixL (bi_onOne hB) _).map_sub ..))
    exact (dc.sub ds).congr (.of_forall (sub_sub_sub_comm ..))

omit [FiniteDimensional ℝ E] in
lemma Mist.eqOn {f g : HF E} (hf : Mist α e s j v f)
    (hq : Ev (Quiet g)) (he : Ev (slab.EqOn f g)) :
    Mist α e s j v g := by
  obtain ⟨a,ha,d⟩ := hf.split
  exact ⟨hq,a,ha, d.eqOn (filter_all _ => (¡span).start)
    (filter_all _ => (¡hq).toFine.sub ¡ha.fine)
    (filter_all _ => fun _ hx => congrArg (· - _) ((¡he) hx))⟩

omit [Setup] [Ready] [Pick] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] in
lemma two_edge {B : E → F → G} (hB : IsBilinearMap ℝ B) (p : E)
    (a : Frm (Frm F)) :
    onTwo B p (d₁ a) = d₁ (fun i => onOne B p (a i)) := by
  have h := (fixL hB p).map_sub
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    fin_cases i <;> exact h _ _

lemma killed (ha : Short α) {B : E → F → G} (hB : IsBilinearMap ℝ B)
    {P : HF E} (hp : Firm 1 P)
    {a : HF (Frm F)} (hf : Puff α e s 1 v a)
    (hz : Ev (slab.EqOn (fun x => onOne B (P x) (a x)) 0)) :
    Mist α e s 2 (v+(α-q)) (fun x => onTwo B (P x) (edge₁ a x)) := by
  have m := (Mist.ofPuff hf).raise ha
  have b i := (m.bi ha (bi_onOne hB) ((hp.pd i).spot.rate qstep)).neg
  refine (((Mist.pi b).map Rules.linear.d₁).mono (by rarith [qstep,q₀_pos])).eqOn
    ((hf.parts.map Rules.linear.d₁).bi (bi_onTwo hB) (hp.spot.rate qstep)).quiet ?_
  filter_upwards [span,hp.fine,hf.fine,hz] with _ H hp hf hz x hx
  change d₁ _ = onTwo B (P x) (edge₁ a x)
  rw [edge₁, two_edge hB]
  congr 1
  funext i
  have h : onOne B (pd i P x) (a x) + onOne B (P x) (pd i a x) = 0 :=
    (pd_bilinear (bi_onOne hB).toContinuousBilinearMap (hp.diff x) (hf.diff x)).symm.trans
      ((H.start.eq_pd (hp.bi (bi_onOne hB) hf) .zero hz i hx).trans (pd_zero ..))
  exact neg_eq_of_add_eq_zero_right h

variable [SymAPI]

lemma inside_firm (s : Bool) : Firm 1 (Lines.inside s) :=
  (Firm.ofStatic (SymAPI.inside s)).mono (by decide)

def gaugePot [UIdx] (a : Fld Pot) := H₂.send (edge₁ a)

/-- Maxwell lift for an aligned target. -/
lemma aligned [Sym.API] [KernelRodAPI] [Plates]
    (ha : Short α) {φ : HF ℝ} (hf : Puff α e s 2 2 φ) :
    ∃ a : HF Pot, Puff α e s 1 2 a ∧
      Mist α e s 2 (2+(α-q)) (fun x => zap a x - tap s x (φ x)) ∧
      Mist α e s 1 (2+(α-q)) (fun x =>
        onOne hit (Lines.inside s x) (gaugePot a x)) := by
  obtain ⟨X,Y,T,h⟩ := Primitives.exists_primitive ha hf
  have hm := (tap_firm s).spot.rate qstep
  have u := Lift.arc_profile h hm
  refine ⟨_, u, Lift.arc_mist ha le_rfl hf h hm,
    through ha (by norm_num) le_rfl bi_hit (inside_firm s)
      (Mist.ofPuff (u.parts.map Rules.linear.d₁))
      (killed ha bi_hit (inside_firm s) u ?_)⟩
  filter_upwards [u.supp,sound,SymAPI.illuminates, loaded] with _ hs L hi H x hx
  change onOne hit _ (Lift.arc s (tap s) X Y x) = 0
  by_cases hc : x ∈ closure (tube s (r/2))
  · have hz := hi s x ⟨hx,H.closure_tube (by linarith [Setup.r_pos]) hc⟩
    rw [Lift.arc,(bi_onOne bi_hit).add_right]
    funext i
    exact (congrArg₂ (·+·) (tap_pole hz (L.mem hx) _ _ i) (tap_pole hz (L.mem hx) _ _ i)).trans
      (zero_add _)
  · rw [hs x hc]
    exact zeroR (bi_onOne bi_hit) _

end

/-! ## Identifying the aligned Maxwell source from the panel equations -/

open Panel Rules

lemma low_eq (u v : Split) : lowDiff 0 u v = low₁ u v := by simp [lowDiff]

lemma drive_src (u : Fld Split) (f : Fld Res) : drive 0 u f 0 = f := by
  funext x
  rw [drive, show ((0 : Fld State) x).V = 0 from rfl, low_eq, (linear.low₁ _).map_zero, sub_zero]

lemma coframe_ref [Load] (s : Fld State) : coframe 0 refSol s = frame := by
  funext x
  simp only [coframe,zero_smul,add_zero,frame]

variable [Setup]

section
variable [UIdx] [Load] {f : Fld Res}

lemma wedge_src (x : V 4) : wedgeDM 0 refSol f 0 x = 0 :=
  zeroL bi.pack12 _

lemma report_src (hf : ∀ x, (f x).F = 0) (x : V 4) :
    report 0 refSol f 0 x = -packTrail (frame x) (f x).H := by
  have h : Res.F ∘ f = 0 := funext hf
  have d : newDM 0 refSol f 0 x = 0 := by
    funext i
    rw [newDM, drive_src, h, Wavelet.send_zero, pd_zero]
    rfl
  rw [report, coframe_ref, quietTerm,d,wedge_src,drive_src,
    show ((0 : Fld State) x).V.e = 0 from rfl, zeroL bi.hWedge]
  have h0 : curlLegs 0 = 0 :=
    (show IsLinearMap ℝ curlLegs by unfold curlLegs; poly_fam).map_zero
  have h1 : fileAt (frame x) 0 = 0 :=
    (show IsLinearMap ℝ (fileAt (frame x)) by poly_fam).map_zero
  rw [h0, zeroR bi.pack12, add_zero, sub_zero, sub_zero, h1, add_zero]
  exact (packTrail (frame x)).map_neg _

lemma max_src (f : Fld Res) (x : V 4) :
    driveA 0 refSol f 0 x =
      let r := report 0 refSol f 0
      checkCurrent (frame x) (unpack (frame x) (grout.send (edge₃ r) x - r x)) := by
  rw [driveA, wedge_src, add_zero, verdict, coframe_ref, show ((0 : Fld State) x).aux = 0 from rfl,
    add_zero]
  rfl

end

section Divergence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma beam_div [UIdx] [Load] (L : Loaded) (s : Bool)
    {u : Fld E} {J : Fld (Tri E)} (hu : Fine u) (hJ : Fine J)
    (he : slab.EqOn J (fun x => long4 (beam s x) (u x)))
    {z : V 4} (hz : z ∈ slab ∩ disc (0.9*r)) :
    edge₃ J (chart s z) =
      d₃ (parts (beam s) (chart s z)) • u (chart s z) + pd 0 (u ∘ chart s) z := by
  have pt := onRay_chart s (disc_mono collar_inner.le hz.2)
  let x := chart s z
  have hb : Fine (beam s) := L.along_fine s 0
  have hj (i : Fin 4) : pd i J x =
      long4 (pd i (beam s) x) (u x) + long4 (beam s x) (pd i u x) :=
    (L.start.eq_pd hJ (hb.bi bi.long4 hu) he i ((pt.inSlab L).mpr hz.1)).trans
      (pd_bilinear bi.long4.toContinuousBilinearMap (hb.diff x) (hu.diff x))
  rw [pd_comp (f := chart s) (hu.diff x) ((L.chartCd s).differentiable (by simp) z),
    ← pt.beam_eq L (le_of_lt hz.2), fderiv_apply_eq_sum_pd]
  show d₃ (parts J x) = _
  simp only [d₃,sum4,parts,hj,Pi.add_apply,long4,add_smul,Fin.sum_univ_four]
  abel

lemma puff_div [Ready] [Pick] {e s : Bool} {α v : ℝ} {j : ℕ} (ha : Short α)
    {u : HF E} {J : HF (Tri E)} (hu : Puff α e s j v u) (hJ : Puff α e s j v J)
    (he : Ev (slab.EqOn J (fun x => long4 (beam s x) (u x)))) :
    Puff α e s j (v-q) (edge₃ J) := by
  have h : Puff α e s (j+1) v (edge₃ J) := hJ.parts.map linear.d₃
  refine (h.reweight (h.toRod.shallower (by norm_num [q]))).sharpen fun z hz => ?_
  by_cases hn : Ev (edge₃ J (chart s z) ≠ 0)
  · have hc := smallDisc ha.pos (h.atRay ha hz hn)
      (show 0 < 0.9*r by linarith [Setup.r_pos])
    have fee := (((beam_spot s).rate qstep).parts.map linear.d₃).val (RayPt.of_chart s hz).slabX
    rw [zero_sub] at fee
    refine (((point_val hu hz).smul fee).add (point_tangent hu hz 0 (by decide))).congr ?_
    exact filter_all _ => (beam_div ¡loaded s ¡hu.fine ¡hJ.fine ¡he ⟨(¡hz).1,¡hc⟩).symm
  · exact .of_abs_le (filter_all _ => by
      rw [not_ne_iff.mp ¡(ev_not.mpr hn), norm_zero, abs_zero]
      exact abs_nonneg _)

end Divergence

private def rightCurrent (h : Tri HP) : Current := fun i => (h i).2
omit [Setup] in
private lemma rightLinear : IsLinearMap ℝ rightCurrent := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable [Ready] [Pick] {e s : Bool} {α : ℝ}

lemma pp_convert [Sym.API] [SymAPI] {h : HF (Tri HP)} (hf : Puff α e s 2 2 h)
    (h0 : Ev (∀ x ∈ slab, ∃ r : ℝ, h x = r • pp s x)) :
    ∃ φ : HF ℝ, Puff α e s 2 2 φ ∧
      Ev (∀ x ∈ slab,
        packTrail (frame x) (h x) = long4 (beam s x) (φ x • cap s x) ∧
        unpack (frame x) (packTrail (frame x) (h x)) = φ x • pp s x) := by
  refine ⟨fun x => Lines.readPP s x (rightCurrent (h x)),
    puff_app (((Firm.ofStatic (SymAPI.readPP s))).spot.rate qstep)
      (hf.map rightLinear), ?_⟩
  filter_upwards [h0,loaded,sound,hf.supp,SymAPI.illuminates] with _ h0 L S hs I x hx
  by_cases hc : x ∈ closure (tube s (r/2))
  · have hi := I s x ⟨hx,L.closure_tube (by linarith [Setup.r_pos]) hc⟩
    obtain ⟨_,hr⟩ := h0 x hx
    rw [hr,rightLinear.map_smul, map_smul, map_smul,
      show rightCurrent (pp s x) = Lines.whole s x from rfl, hi.readPP_whole,
      smul_eq_mul, mul_one, map_smul, unpack_pp hi (S.mem hx), pack_pp hi,
      bi.long4.smul_right]
    exact ⟨rfl,rfl⟩
  · rw [hs x hc, rightLinear.map_zero, map_zero,map_zero,map_zero,zero_smul,zero_smul]
    exact ⟨(zeroR (bi.long4 (E := HP)) _).symm,rfl⟩

variable [Sym.API] [SymAPI] [KernelRodAPI] [Plates]

/-- In the Maxwell RHS, an aligned source contributes a
special Maxwell source: through the lifting step it
gives a primitive with (after gauge adjustment) a gain on
contraction with the ray. Only the primitive and error gain
are used in answering this contribution up to a power
improvement; the contraction gain is for speed variations.

To see this, notice a leading Maxwell source with pp-algebra
in that RHS. The other term involves the symmetric primitive
and divergence of a current. But this divergence is cheaper
because that current is tangent. -/
lemma aligned_error (ha : Short α) {f : HF Res}
    (hf : Puff α e s 2 2 f) (hF : Ev (∀ x, (f x).F = 0))
    (hH : Ev (∀ x ∈ slab, ∃ r : ℝ, (f x).H = r • pp s x))
    (hq : Ev (Quiet (driveA 0 refSol f 0))) :
    ∃ a : HF Pot, Puff α e s 1 2 a ∧
      Mist α e s 2 (2+(α-q)) (zap a - driveA 0 refSol f 0) ∧
      Mist α e s 1 (2+(α-q)) (fun x =>
        onOne hit (Lines.inside s x) (gaugePot a x)) := by
  have hc := hf.map linear.Res.H
  obtain ⟨φ,hφ,h⟩ := pp_convert hc hH
  obtain ⟨a,hp,he,hh⟩ := aligned ha hφ
  let r : HF (Tri HP) := report 0 refSol f 0
  have hr : Puff α e s 2 2 r :=
    (puff_app ((firm_frame.post packTrail_cd).spot.rate qstep) hc).neg.congr
      (filter_all _ => funext fun _ => (report_src ¡hF _).symm)
  let u : HF HP := fun x => -(φ x • cap s x)
  have hu : Puff α e s 2 2 u := by
    have b : IsBilinearMap ℝ (fun (c : HP) (r : ℝ) => r • c) := by poly_fam
    exact ((hφ.bi b ((cap_firm s).spot.rate qstep)).mono (by simp)).neg
  have div : Puff α e s 2 (2-q) (edge₃ r) := by
    refine puff_div ha hu hr ?_
    filter_upwards [hF,h] with _ hF h x hx
    change report _ _ _ _ x = long4 _ (- _)
    rw [report_src hF, (h x hx).1, (fixL (bi.long4 (E := HP)) _).map_neg]
  let w : HF MaxA := fun x =>
    checkCurrent (frame x) (unpack (frame x) (grout.send (edge₃ r) x))
  have c := ((Mist.ofPuff div).send grout ha (by norm_num [q]) le_rfl).raise ha
  have d := c.bi ha bi_app ((firm_frame.post unpack_cd).spot.rate qstep)
  have dw : Mist α e s 2 (2+(α-q)) w :=
    (d.bi ha bi_app ((firm_frame.post checkCurrent_cd).spot.rate qstep)).mono (by rarith)
  refine ⟨a,hp, (he.sub dw).eqOn
    (filter_all _ => (¡(zap_profile hp).quiet).sub ¡hq) ?_, hh⟩
  filter_upwards [hF,h] with _ hF h x hx
  have eq : checkCurrent (frame x) (unpack (frame x) (r x)) = -tap s x (φ x) := by
    rw [show r x = _ from report_src hF x, map_neg,map_neg,(h x hx).2,map_smul]
    rfl
  rw [Pi.sub_apply, Pi.sub_apply, max_src]
  show _ = zap a x -
    checkCurrent (frame x) (unpack (frame x) (grout.send (edge₃ r) x - r x))
  rw [map_sub,map_sub,eq, sub_neg_eq_add, add_comm, sub_add_eq_sub_sub]

omit [Sym.API] [Plates] in
lemma frame_gain (ha : Short α) {y : HF State}
    (h0 : Ev (∀ x, (y x).V.I = 0 ∧ (y x).V.U = 0))
    (h : Mist α e s 1 (2+(α-q)) (fun x =>
      onOne hit (Lines.inside s x) (y x).V.a))
    (hf : Mist α e s 1 2 (Res.F ∘ drive 0 refSol 0 y)) :
    Mist α e s 0 (2+(α-q)) (fun x =>
      onOne flash (Lines.inside s x) (H₂.send (Res.F ∘ drive 0 refSol 0 y) x)) := by
  have r := spotRef.rate qstep
  have r₁ := r.map linear.Split.e
  have r₂ := r.map (show IsLinearMap ℝ (fun u : Split => u.I.Ω) by poly_fam)
  have sm : IsBilinearMap ℝ (fun (a : ℝ) (v : Two ℝ) => a • v) := by poly_fam
  refine through ha (by norm_num) (by decide) bi_flash (inside_firm s) hf ?_
  have l : Mist α e s 1 (2+(α-q)) (fun x =>
      link (onOne hit (Lines.inside s x) (y x).V.a) (refSol x).e) :=
    h.bi ha (reverse_bi (L := link) bi_link) r₁
  refine (l.bi ha sm r₂).congr ?_
  filter_upwards [h0] with _ h0
  funext x
  rw [Function.comp_apply, drive,low_eq, Pi.zero_apply,zero_sub,
    linear.Res.F.map_neg, low_flash _ _ _ (h0 x).1 (h0 x).2]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft

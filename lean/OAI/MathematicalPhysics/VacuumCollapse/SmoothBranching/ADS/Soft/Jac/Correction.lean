module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Gauging
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAdapterRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Linear retarded gauge correction

On global smooth fields (smooth extensions are part of our data) define
a response to gauge violations and three step correction. Applying an
empty infinitesimal gauge to a response reproduces the same response;
thus the residual gauge error is cubic in the difference
between the actual gauge action and its empty counterpart.
No exact gauge equation on a perturbed history or iterative convergence
is needed here.

This file handles exact operations on smooth fields of the cylinder,
with doubling at the equator entering in the response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped PolyFamily

open Action Action.Adapter Reflection CEFE RM Filter Set WGeo
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {p : ESU}

/-! ## Through the equator -/

section
variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : S3 → E → E} {U : S3 → F → F} {H : PhysicalOp E F} {f g : ESU → E}

lemma turns_neg (h : Turns T d) : Turns (-T) d where
  lin q := (-(h.lin q).mk').isLinear
  inv r q x := by
    change -T q (-T _ x) = _
    rw [(h.lin _).map_neg, h.inv, neg_neg]
  smooth x := (h.smooth x).neg
  degree x l := by simp only [Pi.neg_apply, map_neg]; exact h.degree x (-l)

lemma reflects_neg (h : Reflects H T U) : Reflects H (-T) (-U) := by
  intro v hv r
  change H (-r.pull T v) = -r.pull U (H v)
  rw [map_neg, h hv]

lemma doubled_sub (ht : Turns T d) (f g) :
    doubled T (f-g) = doubled T f - doubled T g := by
  funext q; simp only [doubled, Pi.sub_apply]; split
  · rfl
  · exact (ht.lin _).map_sub ..

lemma doubled_zero (ht : Turns T d) : doubled T 0 = 0 := by
  simpa only [sub_self] using doubled_sub ht 0 0

lemma memory_eq {A} (h : HalfGain (E := E) (F := F) A)
    (e : EqOn f g ESU.half) :
    A f = A g :=
  funext fun _ => h.memory (fun _ hp => e hp.2)

lemma halfExt_eq [HalfTheory] (e : EqOn f g ESU.half) : halfExt f = halfExt g := by
  funext q
  exact (halfExtension (lt_add_one q.1)).congr (fun _ hp => e hp.2) ⟨le_rfl, (lt_add_one _).le⟩

lemma cm_halfExt [HalfTheory] (hf : ∀ p ∈ ESU.half, CmAt ESU ∞ f p) :
    Cm ESU ∞ (halfExt f) :=
  fun q => (halfExtension (lt_add_one q.1)).cmAt le_rfl
    (fun _ hp => hf _ hp.2) q ⟨le_rfl, (lt_add_one _).le⟩

lemma halfExt_time (f : ESU → E) (s : ℝ) :
    halfExt (f ∘ ESU.shift s) = halfExt f ∘ ESU.shift s := rfl

variable [ReflectionAPI]

lemma z_wall (p) : ESU.z (wall.map p) = -ESU.z p := by
  rw [ReflectionAPI.map_z, connSign, neg_one_mul]

lemma wall_in (h : ¬0 ≤ ESU.z p) : 0 ≤ ESU.z (wall.map p) := by
  rw [z_wall]; exact neg_nonneg.mpr (lt_of_not_ge h).le

lemma doubled_even (ht : Turns T d) (f) (hp : ESU.z p ≠ 0) :
    wall.pull T (doubled T f) p = doubled T f p := by
  rw [doubled, Reflection.pull, doubled]
  by_cases h : 0 ≤ ESU.z p
  · have hp' : ¬0 ≤ ESU.z (wall.map p) := by rw [z_wall]; exact not_le_of_gt (neg_lt_zero.mpr (h.lt_of_ne hp.symm))
    rw [ite_eq_right hp', ite_eq_left h]
    exact congrFun (ReflectionAPI.pull_inv ht wall f) p
  · rw [ite_eq_left (wall_in h), ite_eq_right h]
    rfl

variable [FiniteDimensional ℝ E]

lemma doubled_twin (ht : Turns T d) (hf : Cm ESU ∞ f) :
    Twin univ (doubled T f) f (wall.pull T f) where
  plus _ hp := ite_eq_left (le_of_lt hp.2)
  minus _ hp := ite_eq_right (not_le_of_gt hp.2)
  plus_smooth _ _ := .of_forall hf
  minus_smooth _ _ := .of_forall fun _ => ReflectionAPI.pull_smooth le_rfl ht _ (hf _)

lemma doubled_action (hr : Retarded H) (he : Reflects H T U)
    (ht : Turns T d) (hf : Cm ESU ∞ f) :
    H (doubled T f) = doubled U (oneSide H T f) := by
  let v := doubled T f
  have ev : wall.pull U (H v) = H v := by
    have hv : PW univ v := (doubled_twin ht hf).pw
    rw [← he hv]
    exact funext fun _ => hr.memory (fun _ h => doubled_even ht f h.2)
  funext q
  rw [doubled, oneSide]
  split
  · exact (halfExt_half ‹_›).symm
  · rename_i h
    rw [Reflection.pull, halfExt_half (wall_in h)]
    exact (congrFun ev q).symm

lemma oneSide_time (hr : Retarded H) (ht : Turns T d) (hf : Cm ESU ∞ f) (s : ℝ) :
    oneSide H T (f ∘ ESU.shift s) = oneSide H T f ∘ ESU.shift s := by
  rw [oneSide, oneSide, ← halfExt_time]
  exact congrArg halfExt (funext (hr.shift (doubled_twin ht hf).pw s))

end

lemma viaConn_wall : viaConn wall = -turnOne turnAlg :=
  funext fun _ => funext fun _ => neg_one_smul _ _

section
variable [ReflectionAPI]

lemma turns_σ : Turns (-turnAlg) 2 :=
  turns_neg ReflectionAPI.turnAlg_unit.toTurns

lemma turns_aw : Turns (viaConn wall) 4 := (ReflectionAPI.viaConn_unit wall).toTurns

lemma turns_c : Turns (turnOne turnLor) 4 :=
  ReflectionAPI.turnOne_turns ReflectionAPI.turnLor_unit.toTurns

lemma turns_f : Turns (turnTwo turnLor) 6 :=
  ReflectionAPI.turnTwo_turns ReflectionAPI.turnLor_unit.toTurns
end

/-! ## Recovering a vertical generator from its derivative -/

lemma conn_neg {f : ESU → TAlg} (hf : CmAt ESU 1 f p) :
    connDiff₀ (-f) p = -connDiff₀ f p := by
  let x : Knot := fun q => (f q,0)
  have h := conn_scale (x := x) (hf.prodMk cmAt_const) (-1)
  simpa only [neg_one_smul, show kσ (-x) = -f from rfl] using! h

section
variable [ReflectionAPI] {σ : ESU → TAlg}

local notation "DS" => doubled (-turnAlg)

lemma dσ_derivative [GeoExterior] (hf : Cm ESU ∞ σ) (hp : ESU.z p ≠ 0) :
    doubled (viaConn wall) (connDiff₀ σ) p = connDiff₀ (DS σ) p := by
  have c : ContinuousAt ESU.z p := SlabLaw.continuous_z.continuousAt
  rcases hp.lt_or_gt with h|h
  · rw [doubled, ite_eq_right (not_le_of_gt h), viaConn_wall]
    change -(wall.pull (turnOne turnAlg) (connDiff₀ σ) p) = _
    have hh := (hf (wall.map p)).of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)
    rw [← GeoExterior.connDiff₀_reflect wall hh,
        ← conn_neg (ReflectionAPI.pull_smooth (by decide)
          ReflectionAPI.turnAlg_unit.toTurns wall hh)]
    apply connDiff₀_germ
    filter_upwards [c.eventually (gt_mem_nhds h)] with q hq
    exact (ite_eq_right (not_le_of_gt hq)).symm
  · rw [doubled, ite_eq_left h.le]
    apply connDiff₀_germ
    filter_upwards [c.eventually (lt_mem_nhds h)] with q hq
    exact (ite_eq_left (le_of_lt hq)).symm

lemma dσ_mends (hf : Cm ESU ∞ σ) (hw : ∀ p, ESU.z p = 0 → σ p = 0) (I) :
    Mends₀ I (DS σ) := by
  refine ⟨_,_,doubled_twin turns_σ hf, fun q _ h => ?_⟩
  dsimp only [id_eq]
  rw [ Reflection.pull, ReflectionAPI.fixed h, hw q h, (turns_σ.lin _).map_zero]

variable [CovarianceAPI]

lemma dσ_fix (h : ∀ p ∈ ESU.half, Fixes p (σ p)) :
    Fixes p (DS σ p) := by
  rw [doubled]
  split
  · exact h p ‹_›
  · rename_i hz
    let a := σ (wall.map p)
    have b := CovarianceAPI.act_turn p.2 a (ESU.I₀ (wall.map p))
    rw [CovarianceAPI.turn_I wall p, h _ (wall_in hz),
        (ReflectionAPI.turnTcr_turns.lin _).map_zero, connSign, neg_one_smul] at b
    have e : ∀ (v : TAlg) (z : Tcr), (-v).act z = v.act (-z) := by
      have j : IsBilinearMap ℝ TAlg.act := by poly_fam
      intro v z
      change j.toLinearMap (-v) z = j.toLinearMap v (-z)
      rw [map_neg, LinearMap.neg_apply, map_neg]
    exact (e _ _).trans b

variable [GeoExterior] [Primitive] [PrimitivePhysical] [Recovery]

lemma halfA₁_dσ (hf : Cm ESU ∞ σ)
    (hw : ∀ p, ESU.z p = 0 → σ p = 0) (h : ∀ p ∈ ESU.half, Fixes p (σ p)) :
    EqOn (halfA₁ (connDiff₀ σ)) σ ESU.half := by
  rw [← SlabLaw.closure_phys]
  refine EqOn.closure ?_ (gain_halfA₁.cm (connDiff₀_cm hf)).continuous hf.continuous
  intro q hq
  change 0 < ESU.z q at hq
  have odd : EqOn (wall.pull turnAlg (DS σ)) (-(DS σ)) (splitSlab (lagPast q)) :=
    fun _ hp => neg_eq_iff_eq_neg.mp (doubled_even turns_σ σ hp.2)
  rw [halfA₁_eq _ hq.le]
  calc
    _ = ha₁ (connDiff₀ (DS σ)) q :=
      retarded_ha₁.memory (fun _ hp => dσ_derivative hf hp.2)
    _ = DS σ q := ha_exact₀ hq.ne' (dσ_mends hf hw _) (fun _ _ => dσ_fix h) odd
    _ = _ := ite_eq_left hq.le
end

/-! ## Response -/

abbrev Thread := ESU → Phase

variable {u v P : Thread}

abbrev braidMap (q : ESU) := insertJ₁ (ESU.I₀ q)

def braid : (ESU → Rly) →ₗ[ℝ] (ESU → Frm TAlg) where
  toFun r q := braidMap q (r q)
  map_add' _ _ := funext fun _ => (insert_lin _).map_add ..
  map_smul' _ _ := funext fun _ => (insert_lin _).map_smul ..

lemma braid_cd : ContDiff ℝ ∞ (Function.uncurry insertJ₁) := by poly_fam

lemma braid_cm {r} (hr : Cm ESU ∞ r) : Cm ESU ∞ (braid r) :=
  (I₀_cm.prodMk hr).postcomp braid_cd

lemma high_zero : high 0 = 0 := by
  funext q
  change highDiff 0 q + 0 = 0
  rw [highDiff_bird, jet_zero, map_zero, add_zero]

lemma high_time (u : Thread) (s : ℝ) : high (u ∘ ESU.shift s) = high u ∘ ESU.shift s := by
  funext q
  change highDiff (cw u ∘ ESU.shift s) q + _ = _
  rw [highDiff_bird, jet_shift s (cw u)]
  rfl

variable [Primitive]

def hem (u : Thread) := cw u - halfC₂ (high u)
def welt (u : Thread) := aw u + braid (hem u)
def response (u : Thread) : Knot := fun q => (halfA₁ (welt u) q, hem u q)

lemma hem_rsp (u : Thread) : hem u = kc (response u) := rfl

variable [Recovery]

lemma ha_rsp (u : Thread) :
    halfA₁ (aw u) = kσ (response u) - halfA₁ (braid (hem u)) :=
  (eq_sub_iff_add_eq.mpr (gain_halfA₁.add _ _).symm)

lemma hem_cm (hu : Cm ESU ∞ u) : Cm ESU ∞ (hem u) :=
  hu.snd.snd.fst.sub (gain_halfC₂.cm (cm_high hu))

lemma welt_cm (hu : Cm ESU ∞ u) : Cm ESU ∞ (welt u) :=
  hu.fst.add (braid_cm (hem_cm hu))

lemma response_cm (hu : Cm ESU ∞ u) : Cm ESU ∞ (response u) :=
  (gain_halfA₁.cm (welt_cm hu)).prodMk (hem_cm hu)

lemma response_zero : response 0 = 0 := by
  have hc : hem 0 = 0 := by rw [hem, high_zero, gain_halfC₂.zero, sub_zero]; rfl
  have ha : welt 0 = 0 := by rw [welt, hc, map_zero, add_zero]; rfl
  funext q
  rw [response, ha, hc, gain_halfA₁.zero]; rfl

lemma response_sub [SplitAPI] (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) :
    response (u-v) = response u - response v := by
  have hc : hem (u-v) = hem u - hem v := by
    unfold hem; rw [Action.high_sub hu hv, gain_halfC₂.sub, show cw (u-v) = cw u - cw v from rfl]
    abel
  have ha : welt (u-v) = welt u - welt v := by
    unfold welt; rw [hc, map_sub]
    exact sub_add_sub_comm (aw u) (aw v) _ _
  funext q
  rw [response, ha, hc, gain_halfA₁.sub]; rfl

lemma response_smul (u) (t : ℝ) : response (t • u) = t • response u := by
  have hc : hem (t • u) = t • hem u := by
    unfold hem; rw [high_smul, gain_halfC₂.smul, smul_sub]; rfl
  have ha : welt (t • u) = t • welt u := by
    unfold welt; rw [hc, map_smul, smul_add]; rfl
  funext q
  rw [response, ha, hc, gain_halfA₁.smul]; rfl

section
variable [PrimitivePhysical] [ReflectionAPI]

lemma r_hem (hu : Cm ESU ∞ u) :
    entryR u = doubled (turnOne turnLor) (hem u) := by
  rw [hem, doubled_sub turns_c]
  rw [r_eq, doubled_action retarded_hc₂ reflects_hc₂ turns_f (cm_high hu)]
  rfl

omit [Recovery] in
lemma ha_aw (hu : Cm ESU ∞ u) :
    entryHa u = doubled (-turnAlg) (halfA₁ (aw u)) := by
  rw [ha_eq]
  exact doubled_action retarded_ha₁ (viaConn_wall.symm ▸ reflects_neg reflects_ha₁)
    turns_aw hu.fst

lemma response_time (hu : Cm ESU ∞ u) (s : ℝ) :
    response (u ∘ ESU.shift s) = response u ∘ ESU.shift s := by
  have hc : hem (u ∘ ESU.shift s) = hem u ∘ ESU.shift s := by
    rw [hem, high_time, halfC₂, oneSide_time retarded_hc₂ turns_f (cm_high hu)]; rfl
  have ha : welt (u ∘ ESU.shift s) = welt u ∘ ESU.shift s := by
    rw [welt, hc]; rfl
  funext q
  rw [response, ha, hc, halfA₁, oneSide_time retarded_ha₁ turns_aw (welt_cm hu)]
  rfl

lemma per_rsp [Period] (hu : Cm ESU ∞ u) (hp : Per u) : Per (response u) := by
  have e := response_time hu Period.len
  rw [show u ∘ ESU.shift Period.len = u from funext hp] at e
  exact congrFun e.symm
end

section
variable [Period] [EdgeAPI]

lemma hem_trace (hu : Entry u) (h : ESU.z p = 0) : traceOne p (hem u p) :=
  EdgeAPI.traceOne_sub (hu.wall p h).c (traceOne_halfC₂ (cm_high hu.smooth) p h)

variable [SplitAPI]

lemma welt_conn (hu : Entry u) (t) : ConnVariation t (welt u) := by
  have va : PhaseVariation t u :=
    ⟨hu.smooth, fun q h => (hu.adm q h.2).a, fun q _ => hu.wall q⟩
  refine ⟨welt_cm hu.smooth, fun q h i => ?_, fun q h hz => ?_⟩
  · change TAlg.act (aw u q i + braid (hem u) q i) (ESU.I₀ q) = 0
    have k : Fixes q (braid (hem u) q i) := fixes_insert q _
    exact ((fixes_lin q).map_add ..).trans ((congrArg₂ (· + ·) (va.fixes q h i) k).trans (zero_add _))
  · have l : IsLinearMap ℝ (fun a : Frm TAlg => pull₁ (tangent q) a) := by poly_fam
    exact (l.map_add (aw u q) (braid (hem u) q)).trans
      ((congrArg₂ (· + ·) ((conn_variation va).wall q h hz)
        ((EdgeAPI.traceOne_iff hz _).mp (hem_trace hu hz))).trans (zero_add _))

lemma response_hoop (hu : Entry u) : Hoop (response u) where
  smooth := response_cm hu.smooth
  fixes q h := halfA₁_fixes (welt_conn hu q.1) q ⟨le_refl q.1,h⟩
  wall q := halfA₁_wall (welt_conn hu q.1) q le_rfl
  trace _ := hem_trace hu
end

omit [Primitive] [Recovery] in
lemma both_halfExt [HalfTheory] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ESU → E} (h : EqOn (halfExt a) (halfExt b) ESU.half) :
    halfExt a = halfExt b :=
  halfExt_eq (fun _ hp => (halfExt_half hp).symm.trans ((h hp).trans (halfExt_half hp)))

variable [Kinematics]

section
variable [PrimitivePhysical] [ReflectionAPI] [CovarianceAPI] [GeoExterior] [HalfTheory]
  [Ray.GaugeTheory] [SplitAPI] [ChangeAPI] [EdgeAPI] [Period]

/-- Empty gauge reproducing identity. -/
lemma response_empty (hu : Entry u) :
    response (stitch 0 (response u)) = response u := by
  let x := response u
  have hx : Hoop x := response_hoop hu
  have hi : halfC₂ (high (stitch 0 x)) = 0 :=
    (memory_eq gain_halfC₂ (g := 0) (fun _ hp => stitch_empty_high hx hp)).trans gain_halfC₂.zero
  have hc : hem (stitch 0 x) = kc x := by
    rw [hem, hi, sub_zero, stitch_c (P := 0) rfl cm_const hx.smooth]
  have ha : EqOn (welt (stitch 0 x)) (connDiff₀ (kσ x)) ESU.half := by
    intro q h
    rw [welt, hc, Pi.add_apply, stitch_empty_a hx h]
    exact sub_add_cancel ..
  have e := halfA₁_dσ hx.smooth.fst hx.wall hx.fixes
  have s : halfA₁ (welt (stitch 0 x)) = kσ x :=
    (memory_eq gain_halfA₁ ha).trans (both_halfExt e)
  exact funext fun q => Prod.ext (congrFun s q) (congrFun hc q)
end

/-! ## Iteration -/

/-- Finite gauge correction. -/
def lace (P u : Thread) : ℕ → Thread
  | 0 => u
  | n+1 => lace P u n - stitch P (response (lace P u n))

/-- Accumulated gauge. -/
def weft (P u : Thread) : ℕ → Knot
  | 0 => 0
  | n+1 => weft P u n - response (lace P u n)

lemma lace_zero (P) (n) : lace P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lace, ih, response_zero, stitch_zero, sub_zero]

lemma weft_zero (P) (n) : weft P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weft, ih, lace_zero, response_zero, sub_zero]

variable [SplitAPI] [ChangeAPI]

lemma lace_cm (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (n) : Cm ESU ∞ (lace P u n) := by
  induction n with
  | zero => exact hu
  | succ n h => exact h.sub (stitch_cm hP (response_cm h))

lemma weft_cm (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (n) : Cm ESU ∞ (weft P u n) := by
  induction n with
  | zero => exact cm_const
  | succ n h => exact h.sub (response_cm (lace_cm hP hu _))

lemma lace_eq (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (n) :
    lace P u n = u + stitch P (weft P u n) := by
  induction n with
  | zero => rw [weft, stitch_zero, add_zero]; rfl
  | succ n h =>
    rw [weft, stitch_sub (weft_cm hP hu _) (response_cm (lace_cm hP hu _)),
      ← add_sub_assoc, ← h]
    rfl

lemma lace_sub (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) (n) :
    lace P (u-v) n = lace P u n - lace P v n := by
  induction n with
  | zero => rfl
  | succ n h =>
    have a := lace_cm hP hu n
    have b := lace_cm hP hv n
    simp only [lace]
    rw [h, response_sub a b,
        stitch_sub (response_cm a) (response_cm b)]
    exact sub_sub_sub_comm ..

lemma lace_add (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) (n) :
    lace P (u+v) n = lace P u n + lace P v n := by
  rw [← sub_eq_iff_eq_add, ← lace_sub (u := u+v) hP (hu.add hv) hv n, add_sub_cancel_right]

lemma lace_smul (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (t : ℝ) (n) :
    lace P (t • u) n = t • lace P u n := by
  induction n with
  | zero => rfl
  | succ n h =>
    simp only [lace]
    rw [h, response_smul, stitch_smul (response_cm (lace_cm hP hu _)), smul_sub]

variable [PrimitivePhysical] [ReflectionAPI]

lemma lace_time (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (s : ℝ) (n) :
    lace (P ∘ ESU.shift s) (u ∘ ESU.shift s) n = lace P u n ∘ ESU.shift s := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [lace, h, response_time (lace_cm hP hu _), stitch_time]
    rfl

lemma weft_time (hP : Cm ESU ∞ P) (hu : Cm ESU ∞ u) (s : ℝ) (n) :
    weft (P ∘ ESU.shift s) (u ∘ ESU.shift s) n = weft P u n ∘ ESU.shift s := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [weft, h, lace_time hP hu, response_time (lace_cm hP hu _)]
    rfl

variable [Period]

lemma lace_per (hP : Background P) (hu : Day P u) (n) : Per (lace P u n) := by
  have e := lace_time hP.smooth hu.smooth Period.len n
  rw [show P ∘ ESU.shift Period.len = P from funext hP.per,
      show u ∘ ESU.shift Period.len = u from funext hu.per] at e
  exact congrFun e.symm

variable [Ray.GaugeTheory] [EdgeAPI] [StabilizerAPI]

lemma Day.lace (hu : Day P u) (hP : Background P) (n) : Day P (lace P u n) := by
  induction n with
  | zero => exact hu
  | succ n h =>
    refine ⟨lace_per hP hu _, lace_cm hP.smooth hu.smooth _, fun p hp => ?_⟩
    exact (h.dawn p hp).sub (dawn_stitch hP (response_hoop h.entry) hp)

lemma Day.weft (hu : Day P u) (hP : Background P) (n) : Hoop (weft P u n) := by
  induction n with
  | zero => exact Hoop.zero
  | succ n h => exact h.sub (response_hoop (hu.lace hP n).entry)

variable [CovarianceAPI] [GeoExterior] [HalfTheory]

lemma response_lace (hP : Background P) (hu : Day P u) (n) :
    response (lace P u (n+1)) =
      response (stitch 0 (response (lace P u n)) - stitch P (response (lace P u n))) := by
  have ha := hu.lace hP n
  have hb := response_cm ha.smooth
  rw [lace, response_sub ha.smooth (stitch_cm hP.smooth hb),
      response_sub (stitch_cm (P := 0) cm_const hb) (stitch_cm hP.smooth hb),
      response_empty ha.entry]

lemma response_lace_empty (hP : Background 0) (hu : Day 0 u) (n) :
    response (lace 0 u (n+1)) = 0 := by
  rw [response_lace hP hu, sub_self, response_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.PathSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut.Ray
import OAI.MathematicalPhysics.NewtonianGravity.Estimate
import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.At

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Flight

open Two Final Filter Asymptotics CK NC Set
open scoped Topology FastCore

section

/-! ## Analytic estimates -/

variable {ι E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {z : ι → E} {v : ι → ℝ}

variable {D : Dim} {t : TerminalSite D} {S : Setup D} {k : Knobs}
  {a : Access D.d} {W : ℕ → Crossing D}
  {n : ι → ℕ} {x : ι → E → Loc D.d}

/-! ## Isolated endpoint estimates -/

lemma start (ht : t.Spec S k) {w : ι → ℝ} (hx : AMov l z v x w) :
    AMov l z v (fun i y => t.start a (n i) (x i y)) w := by
  obtain ⟨c, hc⟩ := ht.translation a.out
  have hτ : (fun i => t.τ (n i)) =O[l] (1 : ι → ℝ) := by
    refine (isBigO_one_iff _).mpr ⟨1, eventually_map.mpr (.of_forall fun i => ?_)⟩
    have : 0 < t.τ (n i) := t.plant.τ_pos _
    rw [Real.norm_of_nonneg this.le]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ one_le_two))
  have hy : AMov l z v (fun i y => t.τ (n i) • (x i y).2.2) w := by
    have he := (AEst.const hx.pos hτ).smul hx.snd.snd.est
    simpa only [AMov, Pi.one_apply, one_mul, smul_sub] using he
  refine (hx.fst.prodMk ((hx.snd.fst.add (.const hx.pos (fun _ => c))).prodMk hy)).congr ?_
  exact .of_forall fun _ => Prod.ext rfl (hc _).1

abbrev pow (n : ι → ℕ) (e : ℝ) (i : ι) := scaleL (n i) ^ e
abbrev u (k : Knobs) := 0.00001 * k.A

def wing (t : TerminalSite D) (a : Access D.d) (n : ι → ℕ)
    (q : ι → E → Loc D.d) (i : ι) (y : E) :=
  t.wingOut a (n i) (q i y)

/-- Controls on wing values. Output size: at most L^u scale. Motion:
at most constant scale. Endpoint lands compactly in the chart. -/
structure Inside (l : Filter ι) (z : ι → E) (v : ι → ℝ) (n : ι → ℕ)
    (k : Knobs) (a : Access D.d) (f : ι → E → Loc D.d × ℝ × ℝ) : Prop where
  size : AEst l z v f (pow n (u k))
  move : AMov l z v f 1
  land : Lands (fun i => (f i (z i)).1) l a.chart.source

section

variable (ht : t.Spec S k) (hw : t.WingSpec a S.idx k W) (hn : Tendsto n l atTop)
  (hx : ∀ᶠ i in l, x i (z i) ∈ t.patch a)
  (hm : AMov l z v x (pow n (-0.0001 * k.A)))

include ht hw hn hx hm

lemma nominal [k.Strong] :
    let s i y := t.start a (n i) (x i y)
    AEst l (fun i => s i (z i)) (pow n (-0.00001 * k.A))
      (fun i => t.wingOut a (n i)) (pow n (u k)) ∧
    Inside l z v n k a (wing t a n s) := by
  intro s
  have hL := scaleL.tendsto.comp hn
  have hw0 : AEst l (fun i => s i (z i)) (pow n (-0.00001 * k.A))
      (fun i => t.wingOut a (n i)) (pow n (u k)) := by
    refine AEst.of_bound (by rates hL) zero_lt_one (isBigO_refl ..) ?_
    filter_upwards [hx, hn.eventually hw.est] with i hi hj
    rw [one_mul]
    exact hj _ hi
  have hs : AMov l z v s (pow n (-0.0001 * k.A)) := start ht hm
  refine ⟨hw0, ?_, ?_, ?_⟩
  · exact hw0.comp_mov (hs.mono (by rates hL))
  · refine ((hw0.mov.variation ?_ ?_).comp hs).mono ?_
    all_goals rates hL
  · obtain ⟨_, hc, hs, hi⟩ := hw.image
    refine (Lands.of_mem hc ?_).mono hs
    exact (hx.and (hn.eventually hi)).mono fun _ h => h.2 _ h.1

lemma nominal_read [k.Strong] :
    AEst l z v (fun i y => t.read a (n i) (x i y)) (pow n (u k)) := by
  have h := (nominal ht hw hn hx hm).2
  have hle : (1 : ι → ℝ) =O[l] pow n (u k) := by rates (scaleL.tendsto.comp hn)
  have hl := h.land.aEst fun _ hx => (a.chart.nc_label hx).1
  have hy := h.land.aEst fun _ hx => (a.chart.nc_yaw hx).1
  exact (((hl.comp_mov (x := z) h.move.fst).mono hle).prodMk
    (h.size.snd.snd.add ((hy.comp_mov (x := z) h.move.fst).mono hle)) :)

end

lemma read [k.Strong] (ht : t.Spec S k) (hw : t.WingSpec a S.idx k W) :
    ∀ᶠ n in atTop, ∀ x ∈ t.patch a,
      ABound (scaleL n ^ (-0.001 * k.A)) (t.read a n) x (scaleL n ^ (0.001 * k.A)) := by
  let n : ℕ × t.patch a → ℕ := Prod.fst
  let z : ℕ × t.patch a → Loc D.d := fun i => i.2.val
  let l := comap n atTop
  have hn : Tendsto n l atTop := tendsto_comap
  have hL := scaleL.tendsto.comp hn
  obtain ⟨d, hd, C, hc, he⟩ :=
    (nominal_read (z := z) (x := fun _ x => x) ht hw hn (.of_forall fun i => i.2.property)
      (AMov.id (by rates hL))).bound
  have hd' : ∀ᶠ m in atTop, scaleL m ^ (-0.001 * k.A) ≤ d * scaleL m ^ (-0.0001 * k.A) := by
    rates scaleL.tendsto [hd]
  have hc' : ∀ᶠ m in atTop, C * |scaleL m ^ u k| ≤ scaleL m ^ (0.001 * k.A) := by
    rates scaleL.tendsto [hc]
  filter_upwards [hd', hc', eventually_comap.mp he] with m h1 h2 e x hx
  exact ((e (m, ⟨x, hx⟩) rfl).shrink h1).mono h2

lemma perturbed [k.Strong] (ht : t.Spec S k) (hw : t.WingSpec a S.idx k W)
    (hn : Tendsto n l atTop)
    (hx : ∀ᶠ i in l, x i (z i) ∈ t.patch a)
    (hm : AMov l z v x (pow n (-0.5 * k.A)))
    {q : ι → E → Loc D.d}
    (hd : AErr l z v (pow n (-6 * k.A)) q (fun i y => t.start a (n i) (x i y))) :
    AMov l z v q (pow n (-u k)) ∧
    Inside l z v n k a (wing t a n q) ∧
    AErr l z v (pow n (-5 * k.A)) (wing t a n q)
      (wing t a n (fun i y => t.start a (n i) (x i y))) := by
  have hL := scaleL.tendsto.comp hn
  let s i y := t.start a (n i) (x i y)
  have hs : AMov l z v s (pow n (-0.5 * k.A)) := start ht hm
  obtain ⟨hw0, h⟩ := nominal ht hw hn hx (hm.mono (by rates hL))
  have hδ : AErr l z v (pow n (-5 * k.A)) (wing t a n q) (wing t a n s) :=
    (hw0.mov.comp_sub (x := z) (hs.mono (by rates hL)) hd (by rates hL)).mono (by rates hL)
  refine ⟨(hs.mono (by rates hL)).sub_in (hd.weaken (by rates hL)), ⟨?_, ?_, ?_⟩, hδ⟩
  · exact h.size.sub_in (hδ.weaken (by rates hL))
  · exact h.move.sub_in (hδ.weaken (by rates hL))
  · exact (hδ.left.land h.land (by rates hL) :)

/-! ## Slot validity -/

variable {I : D.Idx} {K : D.Env}

abbrev invL (m : ℕ) := (scaleL m)⁻¹

def field (D : Dim) (m : ℕ) : D.Field :=
  (invL m, invL m • 1, invL m)

lemma phys (m : ℕ) (p : D.WArgs) : Slot.Phys (Arms.args m p).1 :=
  ⟨inv_pos_of_pos (pow_pos zero_lt_two _), rfl⟩

lemma field_bound (D : Dim) (m : ℕ) : ‖field D m‖ ≤ invL m := by
  have hm : 0 ≤ invL m := (inv_pos_of_pos (pow_pos zero_lt_two _)).le
  rw [field, Prod.norm_mk, Prod.norm_mk, norm_smul, Real.norm_of_nonneg hm]
  exact max_le le_rfl (max_le (mul_le_of_le_one_right hm ContinuousLinearMap.norm_id_le) le_rfl)

lemma valid [k.Strong] : ∀ᶠ m in atTop, ∀ p, Valid t I k a K m p →
    Slot.Valid I K (scaleL m ^ (-u k)) (t.wingMove a m) (Arms.args m p) := by
  have hf : ∀ᶠ m in atTop, invL m ≤ scaleL m ^ (-u k) := by rates scaleL.tendsto
  have hr : ∀ᶠ m in atTop, scaleL m ^ (-6 * k.A) < scaleL m ^ (-u k) := by rates scaleL.tendsto
  filter_upwards [hf, hr] with m hf hr p hv
  obtain ⟨x, hx⟩ := hv
  exact ⟨hx.env, (field_bound D m).trans hf, Metric.mem_thickening_iff.mpr
    ⟨t.start a m x, ⟨x, hx.patch, rfl⟩, hx.near.trans_lt hr⟩⟩

/-! ## Last chart -/

abbrev Out (D : Dim) := Loc D.d × ℝ × ℝ

/-- Virtual epoch arguments. -/
def virtual (θ : D.Inputs) (b : D.Base) (r : Out D) : D.Args :=
  (θ, D.yaw r.2.2 b, (pairsPC _).symm r.1.2)

def score (a : Access D.d) (b : D.Base) (r : Out D) : RayCut.Pt D :=
  (D.yaw (r.2.2 + a.chart.yaw r.1) b, a.chart.label r.1)

def post (I : D.Idx) (a : Access D.d) (w : D.Args) : RayCut.Pt D :=
  (RayCut.read I a.chart w).2

lemma post_virtual (θ : D.Inputs) (b : D.Base) (r : Out D)
    (h : (virtual θ b r).loc I = r.1) :
    post I a (virtual θ b r) = score a b r := by
  rw [post, RayCut.read, h, score, add_comm, D.yaw_add]; rfl

/-- Score using the **yawed** base as argument, so only yaw *differences* are needed. -/
def tweak (a : Access D.d) (p : Loc D.d × ℝ × D.Base) : RayCut.Pt D :=
  (D.yaw (p.2.1 + a.chart.yaw p.1) p.2.2, a.chart.label p.1)

lemma tweak_score (r : Out D) (y : ℝ) (b : D.Base) :
    score a b r = tweak a (r.1, r.2.2 - y, D.yaw y b) := by
  refine Prod.ext ?_ rfl
  rw [score, tweak]; dsimp only
  rw [← D.yaw_add, add_right_comm, sub_add_cancel]

lemma tweak_analytic (p : Loc D.d × ℝ × D.Base) (hp : p.1 ∈ a.chart.source) :
    AnalyticAt ℝ (tweak a) p := by
  have hy := (D.analyticAt_yaw _).comp
    ((AnalyticAt.ngFst analyticAt_snd).add ((a.chart.nc_yaw hp).1.comp analyticAt_fst))
  exact ((AnalyticAt.ngClmApply hy (AnalyticAt.ngSnd analyticAt_snd)).prod
    ((a.chart.nc_label hp).1.comp analyticAt_fst) :)

/-- Estimate for varying wing values in the score. -/
lemma Inside.score_diff {r s : ι → E → Out D} (hr : Inside l z v n k a r)
    {w : ι → ℝ} (hd : AErr l z v w r s) (hw : w =o[l] (1 : ι → ℝ))
    {b : ι → E → D.Base}
    (hm : AMov l z v (fun i y => D.yaw (r i y).2.2 (b i y)) 1)
    {B : Set D.Base} (hc : Lands (fun i => D.yaw (r i (z i)).2.2 (b i (z i))) l B) :
    AErr l z v w (fun i y => score a (b i y) (r i y)) (fun i y => score a (b i y) (s i y)) := by
  let p i y := D.yaw (r i y).2.2 (b i y)
  let f i y := ((r i y).1, (0 : ℝ), p i y)
  let g i y := ((s i y).1, (s i y).2.2 - (r i y).2.2, p i y)
  have mf : AMov l z v f 1 :=
    hr.move.fst.prodMk ((AMov.zero hm.pos).prodMk hm)
  have cf : Lands (fun i => f i (z i)) l (a.chart.source ×ˢ univ ×ˢ B) :=
    hr.land.prodMk ((Lands.of_tendsto tendsto_const_nhds (mem_univ _)).prodMk hc)
  have cd : AErr l z v w g f := by
    have hδ : AErr l z v w (fun i y => (s i y).2.2 - (r i y).2.2) (fun _ _ => (0 : ℝ)) :=
      (AEst.snd hd.symm).snd.congr (.of_forall fun _ => sub_zero _)
    exact (hd.symm.left.pair (hδ.pair (.refl hm.pos p)) :)
  have h := cd.map mf cf hw (tweak a) (fun q hq => tweak_analytic q hq.1)
  refine AEst.congr h.symm (.of_forall ?_)
  rintro ⟨i, y⟩
  dsimp only
  rw [tweak_score _ (r i y).2.2, tweak_score (s i y) (r i y).2.2, sub_self]

/-- Locus to land compactly in, for raw epoch arguments. -/
def zero (I : D.Idx) (a : Access D.d) : Set D.Args :=
  {w | w.1.Good I w.2.1 ∧ w.loc I ∈ a.chart.source ∧ w.1.1 = 0}

lemma zero_land {w : ι → D.Args} (hK : Dim.Bounded I K)
    (hc : Lands (fun i => ((w i).1, (w i).2.1)) l K)
    (hl : Lands (fun i => (w i).loc I) l a.chart.source)
    (hf : Tendsto (fun i => (w i).1.1) l (𝓝 0)) :
    Lands w l (zero I a) := by
  intro j hj
  obtain ⟨e, he, te⟩ := hc j hj
  obtain ⟨q, hq, tq⟩ := hl j hj
  let w₀ : D.Args := (e.1, e.2, (pairsPC _).symm q.2)
  have tp : Tendsto (fun i => (w i).2.2) j (𝓝 w₀.2.2) :=
    (((pairsPC _).symm.continuous.tendsto _).comp tq.snd_nhds).congr fun _ =>
      (pairsPC _).symm_apply_apply _
  have tw : Tendsto w j (𝓝 w₀) := te.fst_nhds.prodMk_nhds (te.snd_nhds.prodMk_nhds tp)
  have hg : w₀.1.Good I w₀.2.1 := hK.good _ he
  have eq : w₀.loc I = q :=
    tendsto_nhds_unique ((analytic_loc (a := w₀) hg).continuousAt.tendsto.comp tw) tq
  exact ⟨w₀, ⟨hg, by rw [eq]; exact hq,
    tendsto_nhds_unique tw.fst_nhds.fst_nhds (hf.mono_left hj)⟩, tw⟩

/-- Two errors: endpoint against virtual arguments (weight `w`),
and nominal-input variation in isolated wing values (larger `w'`).
Transfer to readings; observable transport sees only the first. -/
lemma Inside.transfer {r s : ι → E → Out D} (hr : Inside l z v n k a r)
    {θ : ι → E → D.Inputs} {b : ι → E → D.Base}
    (hK : Dim.Bounded I K)
    (hc : ∀ᶠ i in l, (θ i (z i), b i (z i)) ∈ K)
    (he : AEst l z v (fun i y => (θ i y, b i y)) 1)
    (hf : Tendsto (fun i => (θ i (z i)).1) l (𝓝 0))
    (hl : ∀ i y, (virtual (θ i y) (b i y) (r i y)).loc I = (r i y).1)
    {w w' : ι → ℝ} (hw : w =O[l] w') (hw' : w' =o[l] (1 : ι → ℝ))
    {endpt : ι → E → D.Args}
    (hd : AErr l z v w endpt (fun i y => virtual (θ i y) (b i y) (r i y)))
    (hd' : AErr l z v w' r s) :
    Lands (fun i => endpt i (z i)) l (zero I a) ∧
    AErr l z v w' (fun i y => post I a (endpt i y)) (fun i y => score a (b i y) (s i y)) ∧
    AErr l z v w (fun i y => D.slowData (post I a (endpt i y)).1) (fun i y => D.slowData (b i y)) := by
  let p i y := virtual (θ i y) (b i y) (r i y)
  let base i y := D.yaw (r i y).2.2 (b i y)
  -- Base estimates, uniform despite the yaw.
  have mb : AMov l z v base 1 := by
    have h := (hr.move.snd.snd.yawBase D).clm_apply he.snd
    simp only [Pi.one_apply, mul_one] at h
    exact h.mov
  have cb : Lands (fun i => (θ i (z i), base i (z i))) l (D.yawImage K) :=
    Lands.of_mem hK.yawImage.compact (hc.mono fun _ h => D.mem_yawImage h _)
  -- Virtual endpoint.
  have cp : Lands (fun i => p i (z i)) l (zero I a) :=
    zero_land hK.yawImage cb (hr.land.congr (.of_forall fun i => (hl i _).symm)) hf
  have mp : AMov l z v p 1 := by
    let e := (pairsPC D.d).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (he.fst.mov.prodMk (mb.prodMk (hr.move.fst.snd.clm e)) :)
  have hw0 := hw.trans_isLittleO hw'
  have hp : ∀ x ∈ zero I a, AnalyticAt ℝ (post I a) x :=
    fun _ hx => (RayCut.ncAt_read hx.1 hx.2.1).snd.analyticAt
  have eq i y : post I a (p i y) = score a (b i y) (r i y) :=
    post_virtual _ _ _ (hl i y)
  refine ⟨(hd.land cp ((isLittleO_one_iff ℝ).mp hw0) :), ?_, ?_⟩
  · have cb' : Lands (fun i => base i (z i)) l univ :=
      cb.map (fun _ _ => continuousAt_snd) (fun _ _ => mem_univ _)
    refine AErr.trans ?_ (hr.score_diff hd' hw' mb cb')
    rw [← show (fun i y => post I a (p i y)) = _ from funext fun i => funext (eq i)]
    exact AEst.mono (hd.map mp cp hw0 _ hp) hw
  · have h := hd.map mp cp hw0 (fun x => D.slowData (post I a x).1)
      (fun _ hx => (D.ncAt_slowData _).analyticAt.comp (AnalyticAt.ngFst (hp _ hx)))
    have e : (fun i y => D.slowData (post I a (p i y)).1) = (fun i y => D.slowData (b i y)) := by
      funext i y; rw [eq]; exact D.slowData_yaw ..
    rw [← e]; exact h

/-! ## From the slot realization to the flight -/

def raw (r : ℕ → Realization D) (m : ℕ) (p : D.WArgs) : D.Args :=
  (r m).out (Arms.args m p)

def fly (I : D.Idx) (a : Access D.d) (r : ℕ → Realization D) : Flight D :=
  fun m p => post I a (raw r m p)

variable [k.Strong] {r : ℕ → Realization D}
  (ht : t.Spec S k)
  (hw : t.WingSpec a S.idx k W)
  (hs : SlotSpec k (u k) S.idx W (fun _ => epochCrossing S.idx a.chart.cut) (t.wingMove a) r)
  (hK : D.Bounded S.idx K)

include ht hw hs hK

/-- Analytic estimates for any test; compact landing of slot outputs. -/
lemma test [CompleteSpace E] {p : ι → E → D.WArgs}
    (hn : Tendsto n l atTop)
    (hv : ∀ᶠ i in l, ValidAt t S.idx k a K (n i) (p i (z i)) (x i (z i)))
    (hp : AMov l z v p (pow n (-0.5 * k.A))) (hx : AMov l z v x (pow n (-0.5 * k.A)))
    (hd : AErr l z v (pow n (-6 * k.A)) (fun i y => (Arms.args (n i) (p i y)).loc S.idx)
      (fun i y => t.start a (n i) (x i y))) :
    let f := fly S.idx a r
    Lands (fun i => raw r (n i) (p i (z i))) l (zero S.idx a) ∧
    AErr l z v (pow n (-5 * k.A)) (fun i y => f (n i) (p i y))
      (fun i y => target t a (n i) (p i y) (x i y)) ∧
    AErr l z v (pow n (-1 + k.A)) (fun i y => D.slowData (f (n i) (p i y)).1)
      (fun i y => D.slowData (p i y).2.1) := by
  have hL := scaleL.tendsto.comp hn
  let w := pow n (-1 + k.A)
  let arg i y := Arms.args (n i) (p i y)
  let θ i y := (arg i y).1
  let b i y := (arg i y).2.1
  let q i y := (arg i y).loc S.idx
  let out := wing t a n q

  have hc : ∀ᶠ i in l, (θ i (z i), b i (z i)) ∈ K := hv.mono fun _ h => h.env
  have hf : AEst l z v (fun i y => (θ i y).1) (invL ∘ n) :=
    AEst.const (c := field D ∘ n) hp.pos (.of_bound' (.of_forall fun _ =>
      (field_bound ..).trans (le_abs_self _)))
  have hf0 := hf.isBigO.trans_tendsto (by rates hL)
  have he : AEst l z v (fun i y => (θ i y, b i y)) 1 := by
    have h : AMov l z v p 1 := hp.mono (by rates hL)
    exact (((hf.mov.mono (by rates hL)).prodMk h.fst).prodMk h.snd.fst).toEst
      (Lands.of_mem hK.compact hc).isBigO_one
  obtain ⟨hq, ho, hd'⟩ :=
    perturbed (q := q) ht hw hn (hv.mono fun _ h => h.patch) hx hd
  have htst : Slot.Test (u k) S.idx K (t.wingMove a) l n z v arg :=
    ⟨hn, (hv.and (hn.eventually valid)).mono fun _ h => h.2 _ ⟨_, h.1⟩,
      he, hf.mono (by rates hL), hq⟩
  let virt i y := virtual (θ i y) (b i y) (out i y)
  have err : AErr l z v w (fun i y => raw r (n i) (p i y)) virt := by
    let c i y := (out i y).2.1
    let Y i y := (out i y).2.2
    let mid i y : D.Box := ((θ i y).advance S.idx (b i y) (c i y) (Y i y), (virt i y).2.2)
    -- Slot error against full lift
    have h1 : AErr l z v w (fun i y => (r (n i)).F (arg i y)) mid :=
      (hs.error hK htst (.of_forall fun _ _ => rfl)).mono (by rates hL)
    -- Cost of exterior advancement
    have h2 : AErr l z v w mid (fun i y => (virt i y).2) := by
      have hc' : AEst l z v (fun i y => (θ i y).lam * c i y) w :=
        (hf.fst.mul ho.size.snd.fst).mono (by rates hL)
      have hm : Dim.Ambient S.idx l z v (fun i y => (θ i y, b i y)) :=
        ⟨he, hK.lands hc⟩
      refine AErr.pair (f := fun i y => (mid i y).1) (g := fun i y => (virt i y).2.1)
        ?_ (.refl he.pos (fun i y => (virt i y).2.2))
      exact hm.displacement hc' (by rates hL) Y
    exact ((AErr.refl he.pos θ).pair (h1.trans h2) :)
  have hl (i y) : (virt i y).loc S.idx = (out i y).1 :=
    Prod.ext (Dim.Inputs.α_yaw ..) rfl
  exact (ho.transfer hK hc he hf0 hl (by rates hL) (by rates hL) err hd' :)

/-! ## Correctness and prediction -/

section

omit ht hw hs hK

lemma deck_cont : Continuous (deckRead (D := D)) :=
  continuous_fst.prodMk ((D.deckBase.continuous.comp continuous_snd.fst).prodMk
    continuous_snd.snd)

def safe (I : D.Idx) (a : Access D.d) : Set D.Args :=
  {w | w.1.Good I w.2.1 ∧ w.loc I ∈ a.chart.source ∧
    RayCut.read I a.chart w ∈ RayCut.dom I a.chart ∧
    deckRead (RayCut.read I a.chart w) ∈ RayCut.dom I a.chart}

lemma safe_zero (h : CrossingAPI) : zero I a ⊆ interior (safe I a) := by
  rintro w ⟨hg, hl, he⟩
  let r := RayCut.read I a.chart w
  have hr : r ∈ RayCut.dom I a.chart :=
    RayCut.mem_read (h.mem hg (a.chart.at_cut hl) he) hl
  have hd : deckRead r ∈ RayCut.dom I a.chart := by
    refine RayCut.mem_zero h hr.1.deck ?_ he
    rw [show deckRead r = _ from RayCut.deck_act.symm, RayCut.target_act _ hr.1]
    exact hr.2.1
  have op := RayCut.isOpen_dom I a.chart
  have hc := (RayCut.ncAt_read hg hl).continuousAt
  apply mem_interior_iff_mem_nhds.mpr
  exact ((continuousAt_fst.prodMk continuousAt_snd.fst).eventually hg.eventually).and <|
    (((analytic_loc hg).continuousAt.eventually (a.chart.open_source.mem_nhds hl)).and
      ((hc.eventually (op.mem_nhds hr)).and
        (hc.eventually (deck_cont.continuousAt.eventually (op.mem_nhds hd)))))

end

/-- All slot outputs land in a compact safe set. -/
lemma compact (h : CrossingAPI) :
    ∃ J, IsCompact J ∧ J ⊆ safe S.idx a ∧
      ∀ᶠ m in atTop, ∀ p, Valid t S.idx k a K m p → raw r m p ∈ J := by
  let ι := {i : ℕ × D.WArgs × Loc D.d // ValidAt t S.idx k a K i.1 i.2.1 i.2.2}
  let n (i : ι) := i.val.1
  let l := comap n atTop
  let z (_ : ι) := (0 : ℝ)
  let p (i : ι) := i.val.2.1
  let x (i : ι) := i.val.2.2
  have hn : Tendsto n l atTop := tendsto_comap
  have hv : ∀ᶠ _ in l, (0 : ℝ) < 1 := .of_forall fun _ => one_pos
  have hl : Lands (fun i => raw r (n i) (p i)) l (zero S.idx a) := by
    refine (test (z := z) ht hw hs hK hn (.of_forall fun i => i.prop)
      (.const hv p) (.const hv x) ?_).1
    refine AEst.const hv (.of_bound' (.of_forall fun i => ?_))
    exact le_trans (by rw [← dist_eq_norm]; exact i.prop.near) (le_abs_self _)
  obtain ⟨C, hC, hs, hl⟩ := Lands.iff_compact.mp hl
  obtain ⟨J, hJ, hi, hj⟩ := exists_compact_between hC isOpen_interior (hs.trans (safe_zero h))
  refine ⟨J, hJ, hj.trans interior_subset, ?_⟩
  have hm : ∀ᶠ i in l, raw r (n i) (p i) ∈ J := hl (mem_nhdsSet_iff_forall.mpr fun _ h =>
    mem_interior_iff_mem_nhds.mp (hi h))
  filter_upwards [eventually_comap.mp hm] with m he p hv
  obtain ⟨x, hx⟩ := hv
  exact he ⟨(m, p, x), hx⟩ rfl

-- Prediction uses the same slot predictor followed by ray conversion.
lemma computable (h : CrossingAPI) :
    Computable t S.idx k a (fly S.idx a r) K := by
  obtain ⟨J, hJ, hj, hm⟩ := compact ht hw hs hK h
  have nc : ∀ w ∈ J, NCAt (post S.idx a) w := fun w hw =>
    (RayCut.ncAt_read (hj hw).1 (hj hw).2.1).snd
  refine ⟨_, _, J, hJ, nc, hs.predict hK, ?_⟩
  filter_upwards [hm, @valid D t k a S.idx K _] with m hm hv p hp
  exact ⟨_, ⟨hv p hp, rfl⟩, hm p hp, rfl⟩

lemma correct (h : CrossingAPI) :
    ∃ J, IsCompact J ∧ J ⊆ RayCut.dom S.idx a.chart ∧
      ∀ᶠ m in atTop, ∀ p, Valid t S.idx k a K m p →
        Correct t S.idx k W a (fly S.idx a r) K J m p := by
  obtain ⟨J, hJ, hj, hm⟩ := compact ht hw hs hK h
  let J₁ := RayCut.read S.idx a.chart '' J
  have hc : IsCompact J₁ := hJ.image_of_continuousOn (fun w hw =>
    (RayCut.ncAt_read (hj hw).1 (hj hw).2.1).continuousAt.continuousWithinAt)
  refine ⟨J₁ ∪ deckRead '' J₁, hc.union (hc.image deck_cont), ?_, ?_⟩
  · rintro _ (⟨_, hw, rfl⟩ | ⟨_, ⟨_, hw, rfl⟩, rfl⟩)
    exacts [(hj hw).2.2.1, (hj hw).2.2.2]
  have hle : ∀ᶠ m in atTop, scaleL m ^ u k ≤ scaleL m ^ k.A := by rates scaleL.tendsto
  filter_upwards [hm, @valid D t k a S.idx K _, hs.good hK, hle] with m hm hv hs hle p hp
  have hr := hj (hm p hp)
  let x := RayCut.read S.idx a.chart (raw r m p)
  have hx : x ∈ J₁ := ⟨_, hm p hp, rfl⟩
  refine ⟨.inl hx, .inr ⟨_, hx, rfl⟩, ?_, ?_, ?_⟩
  · have e : RayCut.act D.deck x = deckRead x := RayCut.deck_act
    have hs := RayCut.state_act (x := x) h D.deck D.deck_diag (phys m p) hr.2.2.1
      (by rw [e]; exact hr.2.2.2)
    rw [e, D.deck_state] at hs
    exact hs
  · have e : RayCut.state S.idx a.chart (lift (fly S.idx a r) m p) =
        (epochCrossing S.idx a.chart.cut).emb (raw r m p) :=
      (congrArg (epochCrossing S.idx a.chart.cut).emb (RayCut.args_read hr.2.1) :)
    rw [e]
    exact ((hs.point (hv p hp)).pass (phys m p)).mono hle
  · intro g hg hd
    have e : Arms.args m (g.coords p) = g.vargs (Arms.args m p) :=
      Prod.ext (g.inputs_phys hg ..).symm rfl
    have hd' := hv _ hd
    rw [e] at hd'
    have eq : raw r m (g.coords p) = g.vargs (raw r m p) := by
      rw [raw, e]
      exact Prod.ext rfl (hs.equivariant g (hv p hp) hd').1
    rw [fly, post, eq, RayCut.read_vargs g hr.1]
    rfl

end

public theorem solve (api : CrossingAPI) {D : Dim} {t : TerminalSite D}
    {S : Setup D} {k : Knobs} [k.Strong] {W : ℕ → Crossing D} {a : Access D.d}
    (ht : t.Spec S k) (hw : t.WingSpec a S.idx k W) :
    ∃ f, Spec t S.idx k W a f := by
  obtain ⟨r, hs⟩ := hw.slot
  refine ⟨fly S.idx a r, read ht hw, fun hK => correct ht hw hs hK api, ?_,
    fun hK => computable ht hw hs hK api⟩
  intro K hK ι E _ _ _ l n z v p x hn hv hp hx hd
  exact (test ht hw hs hK hn hv hp hx hd).2

end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Flight

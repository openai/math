module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Track
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# One-packet analysis — recovery

For ADS bchirp, completing the `Solo.Theory` calculation.
On a quiet plateau, with flat inputs, the exact tested equations
plus Bianchi give **all** density equations in positive proper
degrees to an error determined by background accuracy.
At the top degree we use Bianchi once more to control the divergence.

* Ward identity: the divergence of $F$ sees only strictly lower $F$.
* On proper channels, $F p \approx 0$ by stripping phases and
  using that divergence. This uses the width bounds.
* On those channels the test vanishes exactly by construction,
  so in fact $F \approx 0$; we can iterate the estimate until reaching
  the accuracy already known in lower degrees, minus a cost.

We also give basic estimates involving integration over a lane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false

noncomputable section

open scoped RealArith

open ZoomCalc
open scoped Matrix

variable [Zoom]
variable {σ : Type} [Fintype σ] {l : Line σ} {c : Scene} {b : Band σ}
  {I : Finset σ} {z : K4}

namespace Line.Good

/-! ## Ward identity -/

section

open EE.Formal
open Filter

theorem near_bg (h : l.Good c b) (hz : z ∈ c.D) :
    l.series 0 =ᶠ[Cal.hood z] c.bg := by
  have n : c.D ∈ Cal.hood z := h.scene.wide.near hz
  rw [series, ← MI.mark_empty, Series.squarefree_mark]
  exact eventually_of_mem n fun _ hx => h.bg hx

variable [RecipeTheory] [Cal.ZoomTheory]

theorem symm_F (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) :
    (l.F c I z).IsSymm :=
  ((h.exact.metric hz).density_isSymmAt _ (h.exact.vol hz).nice (MI.mark I)).isSymm

theorem head_F (h : l.Good c b) (hz : z ∈ c.D) :
    l.F c ∅ z = c.nom z := by
  have nice := (h.exact.metric hz).zero.nice
  have e := h.near_bg hz
  rw [F, MI.mark_empty]
  change (packM (l.density c) z).map Series.head = _
  rw [Line.density, packM_density, EE.map_density]
  change EE.density (Series.C c.Λ (0 : MI σ)) (l.vol c 0 z) (l.series 0 z)
    (upper l.series 0 z) (EE.Spot.dm (l.series 0) z) (EE.Spot.ddm (l.series 0) z) = _
  rw [Series.C_zero, Line.vol, vol_zero, upper_zero, Cal.hood_self e,
    EE.Spot.dm_congr nice e, EE.Spot.ddm_congr nice e]
  rfl

def conn (l : Line σ) (z : K4) : Fin 4 → Fin 4 → Fin 4 → Series σ KC :=
  EE.christ (packM (upper l.series) z) (packDM l.series z)

theorem conn_bg (h : l.Good c b) (hz : z ∈ c.D) (i a d) :
    conn l z i a d 0 = EE.Spot.christ c.bg z i a d := by
  change Series.head (conn l z i a d) = _
  rw [conn, EE.map_christ]
  change EE.christ (upper l.series 0 z) (EE.Spot.dm (l.series 0) z) _ _ _ = _
  have e := h.near_bg hz
  rw [upper_zero, Cal.hood_self e, EE.Spot.dm_congr (h.exact.metric hz).zero.nice e]
  rfl

omit [Cal.ZoomTheory] in
theorem conn_price [BuilderTheory] (h : l.Good c b) (hz : z ∈ c.D) (i a d) (I : Finset σ) :
    Price (-4 * c.N) (conn l z i a d (MI.mark I)) := by
  rw [conn, ← Coffer.form_upperSeries c.Λ c.μ]
  exact (((h.receipt.christ I hz).apply i).apply a).apply d

omit [RecipeTheory] [Cal.ZoomTheory] in
theorem mul_error {r s : ℝ} (a b : Series σ KC) (ha : ∀ J, Price r (a (MI.mark J)))
    (hb : ∀ J, J ⊂ I → Price s (b (MI.mark J))) :
    Price (r+s) (a 0 * b (MI.mark I) - (a*b) (MI.mark I)) := by
  classical
  rw [mul_comm, mul_comm a, Series.mul_mark,
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl I)),
    Finset.sdiff_self, MI.mark_empty, sub_add_cancel_left]
  refine (Price.sum (fun J hJ => ?_)).neg
  rw [mul_comm]
  exact (ha _).mul (hb J (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2, (Finset.mem_erase.mp hJ).1⟩))

/-- Bianchi: divergence sees strictly lower densities only. -/
theorem div_price [BuilderTheory] [EE.Theory] (h : l.Good c b) {r : ℝ} (hz : z ∈ c.D)
    (lo : ∀ J, J ⊂ I → Price r (l.F c J z)) :
    Price (-4 * c.N + r) (EE.Spot.divDen c.bg (l.F c I) z) := by
  refine price_pi_iff.mpr fun i => ?_
  have e := (h.exact.metric hz).divDen_density (Series.C c.Λ) (h.exact.vol hz)
  have g : EE.divDen (conn l z) (packM (l.density c) z) (packDM (l.density c) z)
      i (MI.mark I) = 0 :=
    congrArg (fun u => u i (MI.mark I)) e
  rw [← sub_zero (EE.Spot.divDen ..), ← g, EE.Spot.divDen]
  simp only [EE.divDen, Series.add_apply, Series.sum_apply]
  change Price _ ((∑ a, EE.Spot.dm (l.F c I) z a a i) + _ -
    ((∑ a, EE.Spot.dm (l.F c I) z a a i) + _))
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Price.sum fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun d _ => ?_
  rw [← h.conn_bg hz]
  exact mul_error _ (packM (l.density c) z a d) (h.conn_price hz i a d)
    (fun J hJ => (lo J hJ).entry a d)

end

/-! ## Tests on the plateau -/

variable {A : Set K4} {q : ℝ}

theorem total_rest (h : b.Good c) (hz : z ∈ c.D) (i : σ) :
    b.total c (rest i) z = -b.mom c z i := by
  classical
  have e := h.conserve hz
  rw [Band.total, Tree.mom] at e
  rw [Band.total, Tree.mom, rest_eq, eq_neg_iff_add_eq_zero,
    ← Finset.sum_singleton (b.mom c z) i, add_comm,
    Finset.sum_add_sum_compl _ (b.mom c z), e]

theorem gauge_price {w : KC} {r : ℝ} (hw : Price r w) :
    Price r (SW.Rosen.gauge w) :=
  Meter.price.gauge (a := fun _ => w) (fun _ => hw) ()

theorem mom_tune (h : l.Good c b) (hz : z ∈ c.D) (i : σ) :
    Price (c.N - 2 * c.p) (c.mom (b.v i) (l.tune i) z - b.mom c z i) := by
  rw [Band.mom, ← Scene.mom_sub]
  have k := (h.scene.room_cyan Swatch.dot hz).mom
    (Cyan.const (h.band.v i)) (Cyan.const (h.pitch.tune_sub i))
  exact (Cyan.price k ()).mono (by sfee h.scene.tariff)

/-- The test vanishes for an inexpensive gauge and a good approximate
momentum. -/
theorem test [BuilderTheory] [RecipeTheory] [FineTheory] [SW.Theory] [IntegrationTheory]
    (h : l.Good c b) (a : c.Quiet A q) (flat : l.Flat A)
    (proper : Proper I) (hzA : z ∈ A) :
    ∃ p v, Price (c.N - 2 * c.p) (p - l.kSum I z) ∧ Price (-c.g) v ∧
      SW.test p v (l.F c I z) = 0 := by
  have hz := a.sub hzA
  suffices ∃ p v, Price (c.N - 2 * c.p) (p - b.total c I z) ∧ Price (-c.g) v ∧
      SW.test p v (l.f c I z) = 0 by
    obtain ⟨p, v, ep, ev, test⟩ := this
    refine ⟨p, v, ?_, ev, ?_⟩
    · rw [← sub_sub_sub_cancel_right p _ (b.total c I z)]
      exact ep.sub (((h.inked Swatch.dot).tone hz).near I |>.price ())
    · rw [← h.factor_f hz, (SW.lin_test ..).map_smul, test, smul_zero]
  have t := a.taper hzA
  have nt : NearZ z {x | c.taper x = 1} := (a.stable.near hzA).mono fun _ hx => a.taper hx
  rcases proper.cases h.band.size with v|⟨i, rfl⟩|⟨size, i, rfl⟩
  · exact ⟨_, _, by rw [sub_self]; exact Price.zero, (h.band.gauge v).price hz,
      (h.virt v hz).test t⟩
  · have test := (h.single_null hz i).test t
      ((h.playback.drive i hz nt).difZ.symm.trans (flat i hzA))
    rw [Band.total, Tree.mom, Finset.sum_singleton]
    exact ⟨_, _, h.mom_tune hz i, gauge_price (h.pitch.tune_low i).inv, test⟩
  · have test := (h.opp_null size hz i).test t (h.opp_drive size i hz nt)
    rw [fOpp, (SW.lin_test ..).map_smul, smul_eq_zero] at test
    refine ⟨_, _, ?_, gauge_price ?_, test.resolve_left (h.payment hz).ne_zero⟩
    · rw [total_rest h.band hz, Scene.mom_neg, ← neg_sub']
      exact (h.mom_tune hz i).neg
    rw [inv_neg]
    exact (h.pitch.tune_low i).inv.neg

/-! ## Divergence test against the actual momentum -/

theorem diff_phase [ArcTheory] (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) (j : Fin 4) :
    HasDifZ (l.phase I) z (Pi.single j 1)
      (KC.I * c.n * l.kSum I z j * l.phase I z) := by
  classical
  unfold Line.phase Line.kSum
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Pi.zero_apply, mul_zero, zero_mul]
    exact HasDifZ.const _
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, Pi.add_apply]
    have d := (h.pitch.hol i hz).hasDifZ (Pi.single j 1)
    rw [← Cal.D_zoom, h.pitch.diff i hz] at d
    convert! d.mul ih using 1
    ring

/-- Density with the phase stripped but not the frequency factors. -/
def bare (l : Line σ) (c : Scene) (I : Finset σ) (z : K4) : KM :=
  (c.enh I * c.n ^ 2) • l.f c I z

theorem phase_bare (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) :
    l.phase I z • bare l c I z = l.F c I z := by
  rw [bare, smul_smul, ← mul_assoc]
  exact h.factor_f hz I

variable [BuilderTheory] [RecipeTheory]

theorem bare_quality (h : l.Good c b) (p : Proper I) :
    Quality c.D c.R c.w (-4 * c.N) (bare l c I) := by
  have enh : Price (-c.N) (c.enh I) := by
    unfold Scene.enh
    split
    · exact h.scene.n.price
    · exact Price.one.mono (neg_nonpos.mpr h.scene.tariff.N_pos.le)
  exact ((Quality.const (enh.mul (h.scene.n.price.pow 2))).smul (h.receipt.f p.ne_univ)).mono
    (by push_cast; sfee h.scene.tariff)

theorem bare_dm [ArcTheory] (h : l.Good c b) (hz : z ∈ c.D)
    (p : Proper I) (j a i) :
    EE.Spot.dm (l.F c I) z j a i =
      KC.I * c.n * l.kSum I z j * l.F c I z a i +
      l.phase I z * EE.Spot.dm (bare l c I) z j a i := by
  conv_rhs => rw [← h.phase_bare hz, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
  have d := (((h.bare_quality p).width.entry a i).atZ hz).hasDifZ (Pi.single j 1)
  have d' := (h.diff_phase hz I j).mul d
  refine (d'.congr (g := fun x => l.F c I x a i) ?_).difZ
  exact Filter.eventually_of_mem (h.scene.wide.near hz) fun _ hx =>
    congrArg (fun M : KM => M a i) (h.phase_bare hx I)

variable [ArcTheory]

omit [BuilderTheory] [RecipeTheory] in
theorem christ_price (g : c.Good) (hz : z ∈ c.D) (i a d) :
    Price (-c.w) (EE.Spot.christ c.bg z i a d) := by
  have h := g.tariff
  have hdm := (g.bg.dm g.slab.stable (by sfee h)).price hz
  have p j k m := (hdm.apply j).entry k m
  refine Price.mono (Meter.price_half.mul (Price.sum (fun e _ =>
    ((g.bg_inv.price hz).entry i e).mul (((p a d e).add (p d a e)).sub (p e a d))))) ?_
  sfee h

variable [Cal.ZoomTheory]
variable {r : ℝ}

theorem div_rem (h : l.Good c b) (a : c.Quiet A q) (hz : z ∈ A)
    (p : Proper I) (pr : ∀ ⦃x⦄, x ∈ A → Price r (l.F c I x)) :
    Price (r - c.w) (EE.Spot.divDen c.bg (l.F c I) z -
      (KC.I * c.n) • (l.F c I z *ᵥ l.kSum I z)) := by
  have g := h.scene.tariff
  have bareq : Quality A c.R c.w r (bare l c I) := by
    have rough := (h.bare_quality p).subset a.sub
    refine ⟨rough.width, rough.lifts, fun x hx => ?_⟩
    have ep := h.phase (a.sub hx) I
    rw [← inv_smul_smul₀ ep.ne_zero (bare l c I x), h.phase_bare (a.sub hx)]
    exact (ep.inv.price.smul (pr hx)).mono (by simp)
  have dm := (bareq.dm a.stable (by sfee g)).price hz
  refine price_pi_iff.mpr fun i => ?_
  have x := a.sub hz
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EE.Spot.divDen, EE.divDen,
    Matrix.mulVec, dotProduct, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine Price.add (Price.sum fun j _ => ?_) (Price.sum fun j _ => Price.sum fun k _ => ?_)
  · rw [h.bare_dm x p, (h.symm_F x I).apply i j,
      mul_assoc (KC.I * c.n), mul_comm (l.kSum I z j), add_sub_cancel_left]
    exact ((h.phase x I).price.mul ((dm.apply j).entry j i)).mono (by simp)
  · exact ((christ_price h.scene x i j k).mul ((pr hz).entry j k)).mono (by rarith)

variable [FineTheory] [SW.Theory] [IntegrationTheory]

/-- If both the coefficient and its divergence have price `r`, then
the coefficient actually has price `r + N/2`. -/
theorem gain (h : l.Good c b) (a : c.Quiet A q) (flat : l.Flat A)
    (proper : Proper I) (pr : ∀ ⦃x⦄, x ∈ A → Price r (l.F c I x))
    (hz : z ∈ A) (div : Price r (EE.Spot.divDen c.bg (l.F c I) z)) :
    Price (r + c.N/2) (l.F c I z) := by
  let X := l.F c I z
  let k := l.kSum I z
  let n := KC.I * c.n
  have hn : ExactPrice (-c.N) n := zero_add (-c.N) ▸ ExactPrice.I.mul h.scene.n
  have g := h.scene.tariff
  have main : Price (r - c.w) (n • (X *ᵥ k)) := by
    rw [← sub_sub_cancel (EE.Spot.divDen c.bg (l.F c I) z) (_ • _)]
    exact (div.mono (by sfee g)).sub (h.div_rem a hz proper pr)
  obtain ⟨p, v, near, hv, test⟩ := h.test a flat proper hz
  change Price _ (p - k) at near
  have xp : Price (r + c.N - c.w) (X *ᵥ p) := by
    rw [← sub_add_cancel p k, Matrix.mulVec_add,
      ← inv_smul_smul₀ hn.ne_zero (X *ᵥ k)]
    exact (((pr hz).mulVec near).mono (by sfee g)).add ((hn.inv.price.smul main).mono (by rarith))
  have hp : Price (-10 * c.g) p := by
    rw [← sub_add_cancel p k]
    exact (near.mono (by sfee g)).add ((h.fine.kSum I).price (a.sub hz))
  have sq : Price (-10 * c.g + (r + c.N - c.w)) (SW.sq X p) :=
    Price.sum (s := Finset.univ) fun i _ => (hp.apply i).mul (xp.apply i)
  let w := X *ᵥ p - (EE.half * SW.sq X p) • v
  have hw : Price (r + 3*c.N/4) w :=
    (xp.mono (by sfee g)).sub (((Meter.price_half.mul sq).smul hv).mono (by sfee g))
  rw [← SW.Theory.test_decomp p v _ (h.symm_F (a.sub hz) I), test, zero_add]
  exact Price.mono (Meter.price.sym (v := fun _ => v) (w := fun _ => w)
    (fun _ => hv) (fun _ => hw) ()) (by sfee g)

/-- Iterate the improvement up to the known divergence price. -/
theorem up_to (h : l.Good c b) (a : c.Quiet A q) (flat : l.Flat A)
    (proper : Proper I)
    (div : ∀ ⦃z⦄, z ∈ A → Price r (EE.Spot.divDen c.bg (l.F c I) z)) :
    ∀ ⦃z⦄, z ∈ A → Price r (l.F c I z) := by
  have pos := half_pos h.scene.tariff.N_pos
  obtain ⟨n, hn⟩ := Archimedean.arch (r + 4*c.N) pos
  let P (i : ℕ) := ∀ ⦃z⦄, z ∈ A → Price (r - i • (c.N/2)) (l.F c I z)
  have high : P n := by
    intro z hz
    rw [← h.phase_bare (a.sub hz)]
    exact ((h.phase (a.sub hz) I).price.smul
      ((h.bare_quality proper).price (a.sub hz))).mono (by linarith only [hn])
  suffices P 0 by simpa only [P, zero_smul, sub_zero]
  clear hn
  induction n with
  | zero => exact high
  | succ n ih =>
    refine ih fun z hz => ?_
    have step := h.gain a flat proper high hz
      ((div hz).mono (sub_le_self _ (nsmul_nonneg pos.le _)))
    rwa [succ_nsmul, ← sub_sub, sub_add_cancel] at step

variable [EE.Theory]

def slot (c : Scene) (q : ℝ) (I : Finset σ) : ℝ :=
  q - I.card * (4*c.N)

theorem recover (h : l.Good c b) (a : c.Quiet A q) (flat : l.Flat A) :
    l.Recovered c A q := by
  have pos := h.scene.tariff.N_pos
  have both (I : Finset σ) :
      (∀ ⦃z⦄, z ∈ A → Price (slot c q I) (EE.Spot.divDen c.bg (l.F c I) z)) ∧
      (I ≠ Finset.univ → ∀ ⦃z⦄, z ∈ A → Price (slot c q I) (l.F c I z)) := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      refine fork ?_ ?_
      · intro z hz
        rw [show slot c q I = -4*c.N + (slot c q I + 4*c.N) by ring]
        refine h.div_price (a.sub hz) fun J hJ => ?_
        have jb : J ≠ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mp (hJ.trans_subset (Finset.subset_univ I)) |>.2
        have lt : (J.card : ℝ) + 1 ≤ I.card := by exact_mod_cast Finset.card_lt_card hJ
        apply ((ih J hJ).2 jb hz).mono
        unfold slot; linarith only [mul_le_mul_of_nonneg_right lt pos.le]
      · intro div ne
        obtain rfl | j := eq_or_ne I ∅
        · intro z hz
          rw [h.head_F (a.sub hz)]
          simpa [slot] using a.nom hz
        · exact h.up_to a flat (proper_iff.mpr ⟨j, ne⟩) div
  have budget (I : Finset σ) : q - 10^6 * c.N ≤ slot c q I := by
    have hc : I.card ≤ 24 := (Finset.card_le_univ I).trans (by have := h.band.size; omega)
    have cr : (I.card : ℝ) ≤ 24 := by exact_mod_cast hc
    unfold slot
    linarith only [pos, mul_le_mul_of_nonneg_right cr pos.le]
  exact
    ⟨fun I _ p hz => ((both I).2 p.ne_univ hz).mono (budget I),
     fun _ hz => ((both _).1 hz).mono (budget _)⟩
where
  fork {p q : Prop} (x : p) (f : p → q) : p ∧ q := ⟨x, f x⟩

end Line.Good

/-! ## Lanes -/

namespace Line

/-- Integrand in the lane mean. -/
def charge (l : Line σ) (c : Scene) (z : K4) : KM :=
  (c.n ^ 2)⁻¹ • (l.F c Finset.univ z)

namespace Good

variable [BuilderTheory] [RecipeTheory]

theorem charge_quality (h : l.Good c b) :
    Quality c.D c.R c.w (-c.N - 10^60 * c.p) (l.charge c) := by
  have e := (h.gold_pay.narrow le_rfl h.scene.tariff.p_lt_w.le).smul h.receipt.top
  rw [zero_add] at e
  refine e.congr h.scene.stable_w ?_
  intro z hz
  have f : l.factor c Finset.univ z = l.payment z := by
    rw [factor, Scene.enh, Finset.card_univ, ite_eq_right, mul_one]
    · rfl
    · have := h.band.size; omega
  change l.payment z • _ = _
  rw [charge, ← h.factor_f hz, f, mul_comm, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ h.scene.n.ne_zero)]

omit [BuilderTheory] in
theorem div_charge [Cal.ZoomTheory] (h : l.Good c b) (hz : z ∈ c.D) :
    EE.Spot.divDen c.bg (l.charge c) z =
      (c.n ^ 2)⁻¹ • EE.Spot.divDen c.bg (l.F c Finset.univ) z := by
  have nice : Cal.niceM (l.F c Finset.univ) z :=
    (h.exact.metric hz).nice_density (Series.C c.Λ) (h.exact.vol hz).nice _
  unfold EE.Spot.divDen charge
  rw [EE.Spot.dm_const_smul _ nice, (EE.divDen_linear _).smul]

end Good
end Line

section Blend

def blend (μ : MeasureZ K) (f : K → MF) (z : K4) : KM :=
  ∫ᶻ t, f t z ∂μ

structure Blend (D : Set K4) (T S p q : ℝ) (μ : MeasureZ K) (f : K → MF) : Prop where
  stable : Stable D T S
  mass : Price p μ.mass
  each : ∀ t ∈ μ.set, Quality D T S q (f t)
  lifts : LiftsOn (fun x => f x.1 x.2) (μ.set ×ˢ D)

variable {μ : MeasureZ K} {D : Set K4} {T S p q : ℝ} {f : K → MF}

theorem entry_int (g : K → KM) (i j) :
    integralZ μ g i j = ∫ᶻ t, g t i j ∂μ :=
  map_integralZ μ g (Matrix.entryLinearMap K KC i j)

theorem symm_blend
    (h : ∀ t ∈ μ.set, (f t z).IsSymm) : (blend μ f z).IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, blend, entry_int, entry_int]
  exact integralZ_congr' (fun t ht => (h t ht).apply i j)

namespace Blend

theorem slice (h : Blend D T S p q μ f) (hz : z ∈ D) :
    LiftsOn (fun t => f t z) μ.set :=
  h.lifts.comp (LiftsOn.id.pair (.const z)) (fun _ ht => ⟨ht, hz⟩)

variable [IntegrationTheory]

theorem quality_box [GenericTheory] {a b : K} (h : Blend D T S p q (boxZ a b) f) :
    Quality D T S (p + q) (blend (boxZ a b) f) where
  width _ hz :=
    hol_integralZ (fun _ ht => (h.each _ ht).width hz)
      (fun _ hx => (h.slice (h.stable hz hx)).integrableZ)
  lifts :=
    liftsOn_boxZ (.const _) (.const _)
      (h.lifts.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ hx => ⟨hx.2, hx.1⟩))
  price _ hz :=
    price_integralZ_finite h.mass (h.slice hz) (fun _ ht => (h.each _ ht).price hz)

variable [μ.Finite]

theorem dm (h : Blend D T S p q μ f) (hz : z ∈ D) (a i j : Fin 4) :
    LiftsOn (fun t => EE.Spot.dm (f t) z a i j) μ.set ∧
    EE.Spot.dm (blend μ f) z a i j = ∫ᶻ t, EE.Spot.dm (f t) z a i j ∂μ := by
  let g := fun x t => f t x i j
  have hol (t) (ht : t ∈ μ.set) : Hol (fun x => g x t) (patch T S z) :=
    (h.each t ht).width.entry i j hz
  have int (x) (hx : x ∈ patch T S z) : IntegrableZ (g x) μ :=
    ((h.slice (h.stable hz hx)).entry i j).integrableZ
  have near : NearZ z (patch T S z) := (WideZ.box ..).near mem_box_self
  refine ⟨(integrableZ_difZ_hol hol int near (Pi.single a 1)).lifts, ?_⟩
  change Cal.D a (fun x => blend μ f x i j) z = _
  simp only [blend, entry_int]
  exact (hasDifZ_integralZ_hol hol int near (Pi.single a 1)).difZ

theorem div_price [GenericTheory] (h : Blend D T S p q μ f) (hz : z ∈ D)
    {bg : MF} {r : ℝ} (each : ∀ t ∈ μ.set, Price r (EE.Spot.divDen bg (f t) z)) :
    Price (p + r) (EE.Spot.divDen bg (blend μ f) z) := by
  refine price_pi_iff.mpr fun i => ?_
  have eq : EE.Spot.divDen bg (blend μ f) z i = ∫ᶻ t, EE.Spot.divDen bg (f t) z i ∂μ := by
    unfold EE.Spot.divDen EE.divDen
    rw [integralZ_add, integralZ_sum, integralZ_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => (h.dm hz a a i).2)
      (Finset.sum_congr rfl fun a _ => ?_)
    rw [integralZ_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [blend, entry_int]
    exact map_integralZ μ (fun t => f t z a b)
      (LinearMap.mulLeft K (EE.Spot.christ bg z i a b))
  rw [eq]
  refine price_integralZ_finite h.mass ?_ (fun t ht => (each t ht).apply i)
  unfold EE.Spot.divDen EE.divDen
  exact (LiftsOn.sum fun a _ => (h.dm hz a a i).1).add (LiftsOn.sum fun a _ =>
    LiftsOn.sum fun b _ => (LiftsOn.const _).mul ((h.slice hz).entry a b))

end Blend
end Blend

namespace Lane

abbrev bank (L : Lane σ) := boxZ (-L.rad) L.rad

namespace Good

variable {L : Lane σ}

theorem mass (h : L.Good c b) : Price (-c.g) L.bank.mass := by
  rw [bank, boxZ_mass_k]
  exact h.rad.sub h.rad.neg

theorem line (h : L.Good c b) {t} (ht : t ∈ L.bank.set) :
    (L.line t).Good c b :=
  h.good (h.box_set ▸ ht)

variable [BuilderTheory] [RecipeTheory]

theorem lifts_charge (h : L.Good c b) :
    LiftsOn (fun x => (L.line x.1).charge c x.2) (L.bank.set ×ˢ c.D) := by
  rw [bank, h.box_set]
  exact (LiftsOn.const _).smul (h.receipt.F _)

theorem mix (h : L.Good c b) :
    Blend c.D c.R c.w (-c.g) (-c.N - 10^60 * c.p) L.bank
      (fun t => (L.line t).charge c) :=
  ⟨h.scene.stable_w, h.mass, fun _ ht => (h.line ht).charge_quality, h.lifts_charge⟩

omit [BuilderTheory] [RecipeTheory] in
theorem mean_blend : L.mean c = blend L.bank (fun t => (L.line t).charge c) := rfl

theorem bounds [Tree.Theory] [FineTheory] [SW.Theory] [EE.Theory]
    [IntegrationTheory] [ArcTheory] [Cal.ZoomTheory] [GenericTheory]
    (h : L.Good c b) : L.Bounds c b where
  y := h.receipt.y
  f := h.receipt.f
  F := h.receipt.F
  build := h.lifts_build
  call := h.lifts_call
  mean := by
    rw [mean_blend]
    exact h.mix.quality_box.mono (by sfee h.scene.tariff)
  symm _ hz := by
    rw [mean_blend]
    exact symm_blend fun _ ht => ((h.line ht).symm_F hz Finset.univ).smul _
  div {A q} a flat _ hz := by
    rw [mean_blend]
    have g := h.scene.tariff
    refine (h.mix.div_price (r := q - 10^6 * c.N + c.g) (a.sub hz)
      (fun t ht => ?_)).mono (by rarith)
    have line := h.line ht
    rw [line.div_charge (a.sub hz)]
    exact ((h.scene.n.pow 2).inv.price.smul
      ((line.recover a (flat t (h.box_set ▸ ht))).div hz)).mono (by push_cast; sfee g)

end Good
end Lane

omit [Zoom] in
/-- One-packet estimates, playback, leading tree, and recovery. -/
public theorem makeTheory
    [BuilderTheory] [RecipeTheory] [FineTheory] [Tree.Theory] [EE.Theory] [SW.Theory]
    [IntegrationTheory] [GenericTheory] [ArcTheory] [Cal.ZoomTheory] : Theory where
  bounds := Line.Good.bounds
  playback := Line.Good.playback
  leading := Line.Good.leading
  recover := Line.Good.recover
  regular := Inked.regular
  lane := Lane.Good.bounds

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Solo.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

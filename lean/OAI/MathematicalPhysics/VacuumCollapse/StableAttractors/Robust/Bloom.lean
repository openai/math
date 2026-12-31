module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Rotation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.SupplyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod

-- internal

/-!
# Building polynomial stability for augmentation

Main result `Seed.polyWave`; cf. V L7 (especially L7.1 and L7.3).

Input on a fixed stage (periodic spacetime domain):

* A seed: reference L and perturbed a, with barriers; contrast
  after potential replacement; extra smallness at boundary monads.
* Base-energy bound for a — here we keep the **actual** potential.
* Reference transport decay at test levels.

Output `PolyWave`: energy clause (immediate), paradifferential
estimates (`ParaOK`: polynomial control and high-pass decay, robust
under nearby perturbations; see Para), transport decay for changes
as in its `decay` clause. “Nearby” requires negligible difference
through six derivatives; see `Nearby` for para testing and
`Aug.Unchanged` in the energy/decay clauses.

The bulk of the file builds the hypotheses of the para theorem
`Supply.paraOK` (the theorem itself via SupplyAPI):

* `seed_jacket` (Shell): extend L, a to ambient periodic equations
  B, A on the spatial torus, preserving replaced contrast. Thus
  `Ambient`.
* `Ambient.market`: find one polynomial budget for `Low`
  and `Cap` (with and without potential replacement), covering tests
  globally negligibly close (through six derivatives) to A, on bounded
  windows with outflow (`Test`). Use Uniform to set that
  budget: regularity and margins from ambient hypotheses leave
  space for such perturbations; amendment lemmas to keep contrast.
* `Ambient.extend`: on a one-period stage slab a nearby change
  re-extends to such a test. Use Shell's `send` (CK extension and
  spatial periodization) on the difference, with uniform cones for
  these slabs; outflow by congruence. Thus on slabs in the supply test
  (starting in first period) we can meet the budget after modifying outside.
* `gain`: transfer reference decay to decay of high-frequency gain
  (bounded endpoint penalties). The ambient rays to test land in
  the closed cell after n periods. Outflow forces them to stay in
  translated copies; so we can use decay on the original domain.
* `para`: assembly. For A, use the barriers to get outflow, so
  A itself is also covered by the budget on the windows in question.
  And similarly get outflow for B, for use in `gain`. Base energy
  transfers by congruence to A. Thus get a supply and apply the
  para theorem on A. Transfer back to a by congruence.

For the transport clause itself, appeal instead to persistence
(Rotation): contrast after replacement (hence after erasing both
potentials) suffices, and remains true for the changes tested here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

noncomputable section

open Wave Aug Torus Set Filter MeasureTheory
open scoped Accelerate

-- begin internal

namespace Construction
open scoped Dominance

variable {ι : Type} [Fintype ι] {K : Scale} {s : Stage}
variable {L B : LinearEq ι} {a A b : ℋ (LinearEq ι)} {t : ℋ ℝ}

/-! ### Negligible changes -/

variable {D : Set (X 4)}

lemma amend_regular (h : Amendment K D a b) (ha : Ev (COn 6 a D)) :
    Ev (COn 6 b D) := by
  evt [h.reg, ha] with g ha
  rw [← sub_add_cancel b a]
  exact fun x hx => (g x hx).add (ha x hx)

lemma amend_replace (h : Amendment K D a b) (L : LinearEq ι) :
    Amendment K D (replacePot a L) (replacePot b L) := by
  let M := Mask.wave ι
  have e : ∀ [Cur], replacePot b L - replacePot a L = (fun y => M.grab ((b-a) y)) :=
    funext fun y => M.blend_sub (b y) (a y) (L y)
  refine ⟨?_, fun x hx w hw => ?_⟩
  · simp only [e]
    exact h.reg.mono fun g x hx => (g x hx).clm M.grab
  have hp : K.Negl (M.grab (pds w (b-a) x)) :=
    fun d => .of_dom ((h.close x hx w hw d).dom.clm M.grab)
  refine hp.congr ?_
  evt [h.reg, hx] with g hx
  rw [← pds_clm M.grab w ((g x hx).lower (by exact_mod_cast hw)), e]

lemma amend_quiet (h : Amendment K D a b) (ha : Ev (COn 6 a D))
    (x : ℋ (X 4)) (hx : Ev (x ∈ D)) : Quiet K b a x := by
  have reg {f : ℋ (LinearEq ι)} (g : Ev (COn 6 f D)) : Ev (CAt 1 f x) := by
    evt [g, hx]
    exact (g x hx).lower (by decide)
  have hh := (Mask.all ι).quiet (K := K) (reg (amend_regular h ha)) (reg ha)
  have p (w : List (Fin 4)) (hw : w.length ≤ 1) : Pw K (pds w (b-a) x) :=
    Scale.not_lo_iff.mpr ⟨-1, by norm_num, h.close x hx w (hw.trans (by decide)) _⟩
  refine hh.mpr ⟨p [] (by decide), fun w hw => (p w hw).fst.congr ?_⟩
  evt [reg h.reg] with g
  let T : Coeff ι →L[ℝ] WP := ContinuousLinearMap.fst ℝ _ _
  exact (pds_clm T w (g.lower (by exact_mod_cast hw))).symm

/-! ### Budgets on an ambient pair -/

/-- Output of Shell for ambient analysis (ignoring how obtained). -/
structure Ambient (K : Scale) (s : Stage) (B : LinearEq ι) (A : ℋ (LinearEq ι)) : Prop where
  valid : s.Valid
  ref : Global s.L 102 B
  globalA : Ev (Global s.L 6 A)
  modt (x : ℋ (X 4)) : CMod K 6 A x
  contrast : Contrast K univ (replacePot A B) B

/-- Changes of A to be covered; negligible difference *globally*. -/
structure Test (K : Scale) (s : Stage) (I : ℋ (Set ℝ)) (A b : ℋ (LinearEq ι)) : Prop where
  amendment : Amendment K univ A b
  sym : Ev (∀ x, Sym (b.wp x))
  tiles : Ev (∀ t, Per (slice b t))
  out : Ev (Outflow b.wp I s.slice)

/-- Budget M covers every test on a window. -/
def Market (K : Scale) (s : Stage) (M : ℋ ℝ) (B : LinearEq ι) (A : ℋ (LinearEq ι)) : Prop :=
  ∀ {I : ℋ (Set ℝ)} {b : ℋ (LinearEq ι)}, Window I → Test K s I A b → Lined K s M B I b

/-- Apply a fare to a negligible change, leaving one unit of margin in the jet ticket. -/
lemma Fare.test {r M : ℋ ℝ} {I : ℋ (Set ℝ)} (h : Fare ι K 6 (r+1) M)
    (ha : Ev (COn 6 A univ)) (f : Amendment K univ A b)
    {u : ℋ ℝ} (ht : Ev (Ticket 6 A univ u)) (hle : Ev (u ≤ r))
    (hp : Ev (∀ t, Per (slice b t))) (hy : Ev (∀ x, Sym (b.wp x))) (hs : Safe I b) :
    Cost K 6 I b ∧ Ev (b.Low I M) ∧ Ev (Cap 6 I b M) := by
  have hb := amend_regular f ha
  refine h ?_ (hb.mono fun g x _ => g x trivial)
    (hp.mono fun g t _ => g t) (hy.mono fun g x _ => g x) hs
  refine ticket_ev ?_ ?_
  · evt [ht, hle]
    exact add_nonneg (ht.1.trans hle) zero_le_one
  · intro x _ w hw
    have hsmall : Ev (‖pds w (b-A) x‖ ≤ 1) := by
      simpa only [Real.rpow_zero] using f.close x (Ev.all trivial) w hw (-1) 0 (by norm_num)
    evt [ht, hle, hsmall, ha, hb]
    have hw' : (w.length : ℕ∞) ≤ 6 := by exact_mod_cast hw
    change ‖pds w (fun y => b y - A y) x‖ ≤ 1 at hsmall
    rw [pds_sub w ((hb x trivial).lower hw') ((ha x trivial).lower hw')] at hsmall
    exact (norm_le_insert' ..).trans (add_le_add ((ht.2 x trivial w hw).trans hle) hsmall)

lemma Ambient.market (h : Ambient K s B A) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Market K s M B A := by
  have hr (x : ℋ (X 4)) : CMod K 6 (replacePot A B) x :=
    replacePot_mod (h.modt x) ((h.ref.modt h.valid.pos x).lower (by decide))
  obtain ⟨m, mm, hm⟩ := ticket_modt (D := univ) fun x _ => (h.modt x).bound
  obtain ⟨n, mn, hn⟩ := ticket_modt (D := univ) fun x _ => (hr x).bound
  have hc : K.Modt (max m n + 1) := by dominance only [mm, mn]
  obtain ⟨M, hM, fare⟩ := fare ι (by decide : 5 ≤ 6) hc
  refine ⟨M, hM, ?_⟩
  intro I b hi g
  have ha := h.globalA.mono fun g => g.smooth
  have ha' : Ev (COn 6 (replacePot A B) univ) := ha.mono fun g x hx =>
    replacePot_cAt (g x hx) (h.ref.smooth.lower (by decide) x hx)
  have f := amend_replace g.amendment B
  have p : Ev (∀ t, Per (slice (replacePot b B) t)) := by
    evt [g.tiles] with hp
    exact (tiled _).mpr fun z =>
      replacePot_periodic ((tiled _).mp hp z) ((tiled _).mp h.ref.per z)
  have d : Contrast K (slab I) (replacePot b B) B :=
    contrast_mono (contrast_change h.contrast (amend_quiet f ha')) (Ev.all fun _ => trivial)
  have hs := safe hi h.ref.toReference (p.mono fun p t _ => p t) d
  obtain ⟨-, l, c⟩ := fare.test ha g.amendment hm (Ev.all (le_max_left ..)) g.tiles g.sym hs
  obtain ⟨cost, l', c'⟩ := fare.test ha' f hn (Ev.all (le_max_right ..)) p g.sym hs
  exact ⟨l, c, g.out, ⟨hi, h.ref.toReference, cost, d⟩, l', c'⟩

lemma Test.cap {I : ℋ (Set ℝ)} (g : Test K s I A b) (hp : Ev (∀ t, Per (slice A t))) :
    ∃ δ : ℋ ℝ, K.Negl δ ∧ Ev (Cap 6 I (b-A) δ) := by
  refine cap_negl (g.amendment.reg.mono fun h x _ => h x trivial) ?_
    (fun x _ => g.amendment.close x (Ev.all trivial))
  evt [g.tiles, hp] with hb hp
  exact fun t _ => (hb t).sub (hp t)

/-! ### Re-extension -/

def span (s : Stage) (t : ℝ) : Set ℝ := Icc t (t+s.L)

lemma out_congr {I} {p q : LinearEq ι} {M} (hp : p.Low I M)
    (hq : COn 6 q univ) (ht : ∀ t, Per (slice q t))
    (ho : Outflow p.wp I s.slice) (he : EqOn q p (region s.slice I)) :
    Outflow q.wp I s.slice := by
  refine ho.congr hp.c1.continuousOn
    ((hq.continuousOn.mono (subset_univ _)).fst) ?_
  rintro x ⟨hx, k, hk⟩
  have e := he (show X.cons (x 0) (x.tail + step k) ∈ region s.slice I from
    ⟨hx, by rw [X.tail_cons]; exact interior_subset hk⟩)
  have f : Per (slice p (x 0)) := (hp.bd _ hx).1.per
  have g := (f x.tail k).symm.trans (e.symm.trans (ht _ x.tail k))
  simp only [slice, X.cons_tail] at g
  exact congrArg Coeff.p g

lemma Ambient.extend (h : Ambient K s B A)
    {p : ℋ (LinearEq ι)} (hp : Nearby K s.slice (span s t) A p) :
    ∃ b : ℋ (LinearEq ι), Test K s (span s t) A b ∧
      Ev (EqOn b p (region s.slice (span s t))) := by
  obtain ⟨r, -, hr⟩ := frame_stage h.valid
  let U : ℋ (Set (X 4)) := region s.slice (span s t)
  have hs : Ev (Sending U r r) := by
    simp only [U, Stage.region_eq]; exact Ev.all (hr t).sending
  let b : ℋ (LinearEq ι) := send U r (p-A) + A
  have plate : Ev (Plate U 6 p b) := by
    evt [hs, hp.reg, hp.valid, h.globalA] with hs g v hg
    obtain ⟨_, _, v⟩ := v
    exact hs.plate hg.toReference g (fun x hx => v.low.good x hx.1)
  refine ⟨b, ⟨?_, plate.mono (fun h => h.sym), plate.mono (fun h => h.tiles), ?_⟩,
    plate.mono (fun h => h.agrees)⟩
  · constructor
    · simp only [b, add_sub_cancel_right]
      evt [hs, hp.reg] with hs g
      exact hs.reg g
    · intro x _
      simpa only [b, add_sub_cancel_right] using send_tiny hs (by dominance) hp.reg hp.close x
  · evt [hp.out, hp.valid, plate] with ho v plate
    obtain ⟨_, _, v⟩ := v
    exact out_congr v.low plate.reg plate.tiles ho plate.agrees

lemma window_span (ht : Ev (t ∈ Icc 0 s.L)) : Window (span s t) :=
  ⟨by evt []; exact isCompact_Icc, Ev.all ordConnected_Icc,
    s.L+s.L, ht.mono fun h _ hu => (abs_of_nonneg (h.1.trans hu.1)).trans_le
      (hu.2.trans (add_le_add_left h.2 _))⟩

lemma out_global (h : s.Valid) {m k : ℕ} (hl : Shaped s m L)
    (hb : Global s.L k B) (he : EqOn B L s.D) (I : Set ℝ) :
    Outflow B.prin I s.slice := by
  obtain ⟨δ, hd, hc⟩ := h.cones
  refine hc.outflow hd (fun t _ x z => congrArg Coeff.p (hb.per t x z)) (fun x hx _ => ?_)
  have e : B.prin x = (L x).p := congrArg Coeff.p (he (h.closed.closure_subset hx.1))
  rw [e]
  exact hl.barrier x hx

/-! ### Reference gain -/

lemma gain [DecidableEq ι] (hs : s.Valid) (hb : Global s.L 102 B)
    (ho : ∀ I, Outflow B.prin I s.slice)
    {j} (hd : Decay s.D s.L B j)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Ray.Phase 3, z.2 ≠ 0 →
      (traj B.prin true 0 (n*s.L) z).1 ∈ closure (cell (s.slice 0)) →
      HF.gain B j 0 (n*s.L) z ≤ ε := by
  have g : B.Backdrop 25 univ := ⟨hb.smooth.lower (by decide),
    fun t _ => hb.per t, fun x _ => hb.good x⟩
  have ready : HF.Ready B univ := ⟨_, isOpen_univ, subset_univ _, g⟩
  obtain ⟨C, _, hc⟩ := ready.endpoint (isCompact_singleton (x := 0)) (subset_univ _)
  have left := hc 0 rfl
  obtain ⟨b, hb', small⟩ := exists_pos_mul_lt hε (C*C)
  refine (hd b hb').mono fun n hn z hz hy => ?_
  let T := (n : ℝ) * s.L
  have ht : 0 ≤ T := mul_nonneg (by positivity) hs.pos.le
  have right : HF.Endpoint B T C := by
    intro x ξ hξ
    have e : B (X.cons T x) = B (X.cons 0 x) := by
      simpa [← X.cons_add, T] using per_n hb.periodic n (X.cons 0 x)
    change HF.penalty ι (B (X.cons T x)).p ξ ≤ C
    rw [e]
    exact left x ξ hξ
  refine le_trans ((ready.mono (subset_univ _)).gain_le left right hz ?_) small.le

  -- Translate the ray to apply domain decay.
  let y (t : ℝ) := (traj B.prin true 0 t z).1
  have hm : ∀ t ∈ Icc 0 T, y t ∈ closure (cell (s.slice t)) := by
    refine (ready.mono (subset_univ _)).ray_back ht (ho _) true hz ?_
    rwa [show s.slice T = s.slice 0 by simpa [T] using hs.echo.nsmul n 0]
  obtain ⟨k, hk⟩ := (existsUnique_cube (y 0)).exists
  have per (t : ℝ) := g.periodic (by decide) (subset_univ (uIcc 0 t)) hz true k
  have stay : Stays s.D B.prin 0 T true (z.1 + step k, z.2) := by
    have tr (z : Ray.Phase 3) (hz : z.2 ≠ 0) (t) : Track B true 0 t z :=
      g.track (by decide) (subset_univ _) hz true
    refine ⟨hz, (tr (z.1 + step k, z.2) hz _).flows, fun t h => ?_⟩
    rw [(per t).1]
    have c : ContinuousOn y (Icc 0 T) := fun t _ =>
      (tr z hz t).toRayPath.deriv.continuousAt.fst.continuousWithinAt
    exact path_copy hs.closed hs.small ordConnected_Icc c hm (left_mem_Icc.mpr ht)
      ((norm_le_of_mem_cube hk).trans (le_add_of_nonneg_right (by norm_num))) t h
  rw [← (per _).2.2 j]
  exact hn true _ stay

/-! ### Congruence on the domain -/

lemma energy_congr (hs : s.Valid) (he : BaseEnergy K s.L s.slice a)
    (ha : Ev (EqOn A a s.D)) : BaseEnergy K s.L s.slice A := by
  obtain ⟨C, hm, hc⟩ := he
  refine ⟨C, hm, ?_⟩
  evt [ha, hc]
  intro t t' h h' u hu
  refine (hc t t' h h' u hu).trans_eq ?_
  refine congrArg (fun a => C * (eSq s.slice t u + a)) (integral_congr_ae ?_)
  have sub : spaceTime s.slice (Icc t t') ⊆ s.D := by
    intro x hx
    have : x.tail ∈ s.slice (x 0) := interior_subset hx.2
    simpa [Stage.slice] using this
  apply ae_mono (Measure.restrict_mono sub le_rfl)
  filter_upwards [ae_restrict_mem hs.closed.measurableSet] with x hx
  unfold residual
  rw [ha hx]

lemma amend_eq (hs : s.Valid) (ha : Ev (COn 6 a s.D)) (hb : Ev (COn 6 b s.D))
    (e : Ev (EqOn a b s.D)) : Amendment K s.D a b := by
  refine .by_jets ha hb fun x hx w hw => Scale.Negl.zero.congr ?_
  evt [ha, hb, e, hx]
  have hw' : (w.length : ℕ∞) ≤ 6 := by exact_mod_cast hw
  exact (sub_eq_zero.mpr (pds_eq_boundary ((posture_stage hs).thick hx)
    e.symm.eventuallyEq_nhdsWithin w ((hb x hx).lower hw') ((ha x hx).lower hw'))).symm

/-! ### Assembly -/

/-- Build a supply for extended equations to get the para conclusion. -/
lemma para [DecidableEq ι] (h : Seed K s L a) {levels : Set ℕ}
    (hmin : ∀ k ∈ levels, 3 ≤ k) (hd : ∀ k ∈ levels, Decay s.D s.L L k)
    (he : BaseEnergy K s.L s.slice a) :
    ParaOK K s.L s.slice s.cover a levels := by
  obtain ⟨B, A, j⟩ := seed_jacket h
  have hb : Global s.L 102 B :=
    ⟨⟨j.ref.smooth.lower (by decide), j.ref.per, j.ref.good⟩, j.ref.periodic⟩
  have g : Ambient K s B A := ⟨h.valid, hb, j.globalA, j.modt, j.contrast⟩
  obtain ⟨M, hm, hmkt⟩ := g.market
  have htiles : Ev (∀ t, Per (slice A t)) := j.globalA.mono fun g => g.per
  have hreg : Ev (COn 6 A univ) := j.globalA.mono fun g => g.smooth
  refine (amend_eq h.valid (hreg.mono fun g x _ => g x trivial)
    (h.ready.mono fun g => g.reg) j.agrees).paraOK ?_
  apply Supply.paraOK (M := M) (L := B)
  refine ⟨h.valid, hmin, hreg, j.globalA.mono (fun g => g.periodic),
    energy_congr h.valid he j.agrees, hm, ?_, ?_, hb.toReference, hb.periodic, ?_⟩
  · intro t ht
    refine hmkt (window_span ht) ⟨Amendment.refl .., j.globalA.mono (fun g x => (g.good x).1),
      htiles, ?_⟩
    evt [j.globalA, h.ready, j.agrees] with hA ha he
    exact out_global h.valid ha hA he _
  · intro t p ht hp
    obtain ⟨q, hq, eq⟩ := g.extend hp
    exact ⟨q, hmkt (window_span ht) hq, eq, hq.cap htiles⟩
  · intro k hk
    exact gain h.valid hb (out_global h.valid h.ref hb j.equal)
      (decay_congr (posture_stage h.valid)
        ⟨h.ref.reg.lower (by decide), h.ref.periodic, h.ref.good⟩
        ⟨fun x _ => (hb.smooth x trivial).lower (by decide), hb.periodic, fun x _ => hb.good x⟩
        j.equal.symm (hd k hk))

end Construction

open Construction

-- end internal

/-- From seed, reference decay and base energy, obtain wave hypotheses
for polynomial-cost augmentation. -/
public theorem Seed.polyWave {K : Scale} {s : Stage} {L : LinearEq ER.IdS}
    {a : ℋ (LinearEq ER.IdS)} (h : Seed K s L a)
    {c : Source.Config} (hr : 2 ≤ c.r)
    (hd : ∀ k ∈ testLevels c, Decay s.D s.L L k)
    (he : BaseEnergy K s.L s.slice a) :
    PolyWave K c s a := /-impl-/ by
  refine ⟨⟨a, Amendment.refl .., he⟩, para h (fun k hk => le_trans ?_ hk.1) hd he, ?_⟩
  · omega
  · intro b hu hb
    have ha : Ev (COn 6 (replacePot a L) s.D) := h.ready.mono fun g x hx =>
      replacePot_cAt (g.reg x hx) (h.ref.reg.lower (by decide) x hx)
    have hc := contrast_erase (contrast_change h.contrast (amend_quiet (amend_replace hu L) ha))
    apply (eventually_all_finite (show (testLevels c).Finite from finite_Icc ..)).mpr
    intro k hk
    exact persist_decay (posture_stage h.valid)
      ⟨h.ref.reg.lower (by decide), h.ref.periodic, h.ref.good⟩
      (hb.mono fun g => ⟨g.2.1.lower (by decide), g.1, g.2.2⟩) hc (hd k hk)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

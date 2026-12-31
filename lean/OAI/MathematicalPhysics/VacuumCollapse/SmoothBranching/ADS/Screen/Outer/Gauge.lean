module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Near
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory

/-!
# Centering the outer correction

Finishing the first-order problem of ADS.
The global correction made to the area mode has space-constant
corner; here we use spatial diffeomorphism gauge, compactly supported
near the center, to leave only its temporal component.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Gauge

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear Tip Kin Matrix Ext Filter HearWork

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {S : Scope X}

/-! ### The gauge field

Generator: Z times a cutoff linear shear. Apply the physical Lie
derivative (as compact variation) on each stamped orbit.
-/

abbrev Shear := KV 4 → KV 4
abbrev Corner := K → KMat 4 4

def move (y : Shear) : Shear := fun x => kZ x • y x

def rate (y : Shear) (x : KV 4) : K := y x ⬝ᵥ WAction.dz K kZ x

def lie (y : Shear) (g : KV 4 → KMat 4 4) :=
  WAction.wLie .ric (move y) (rate y) g

def field (ν : Phase) (y : Shear) (g : LabTen) : LabTen :=
  unstamp ν (fun θ => lie y (stamp ν g θ))

lemma stamp_field (ν y g θ) :
    stamp ν (field ν y g) θ = lie y (stamp ν g θ) := by
  rw [field, stamp_unstamp]

omit [Loom] in
lemma lie_apply (y g x i j) :
    lie y g x i j =
      (∑ k, (move y x k * Cal.D k (fun z => g z i j) x +
        Cal.D i (fun z => move y z k) x * g x k j +
        Cal.D j (fun z => move y z k) x * g x i k)) -
      2 * rate y x * g x i j := rfl

omit [Loom] in
lemma rate_apply (y x) : rate y x = ∑ k, y x k * Cal.D k kZ x := rfl

lemma fixed (ν i) (f : KV 4 → K) (θ x) :
    Lab.D ν i (fun _ => f) θ x = Cal.D i f x := rfl

lemma field_apply (ν y g θ x i j) :
    rhoDisk x * field ν y g θ x i j =
      (∑ k,
        (move y x k * (rhoDisk x * Lab.D ν k (fun v z => g v z i j) θ x) +
         (rhoDisk x * Cal.D i (fun z => move y z k) x) * g θ x k j +
         (rhoDisk x * Cal.D j (fun z => move y z k) x) * g θ x i k)) -
      ((∑ k, y x k * (rhoDisk x * Cal.D k kZ x)) +
        (∑ k, y x k * (rhoDisk x * Cal.D k kZ x))) * g θ x i j := by
  rw [field, unstamp_apply, lie_apply]
  have e : stamp ν g (θ - x 0 • ν) x = g θ x := by rw [stamp_apply, sub_add_cancel]
  simp only [e]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    have r : Lab.D ν k (fun v z => g v z i j) θ x =
        Cal.D k (fun z => stamp ν g (θ - x 0 • ν) z i j) x := rfl
    rw [r]; ring
  · have r : (∑ k, y x k * (rhoDisk x * Cal.D k kZ x)) = rhoDisk x * rate y x := by
      rw [rate_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    rw [r]; ring

abbrev factor : K := -(8 : K)⁻¹

def tilt (C : Corner) : Shear :=
  fun x i => factor * ∑ j : Fin 3, C (x 0) i j.succ * x j.succ

def vector (s : Strip) (C : Corner) : Shear :=
  fun x => (1 - mask s simmer x) • tilt C x

def fix (s : Strip) (ν : Phase) (g : LabTen) (C : Corner) : LabTen :=
  field ν (vector s C) g

abbrev vec (S : Scope X) (C : X → Corner) : X → Shear :=
  fun a => vector (S.F.strip a) (C a)

def gauge (S : Scope X) (g : X → LabTen) (C : X → Corner) : X → LabTen :=
  fun a => fix (S.F.strip a) (S.σ a).ν (g a) (C a)

/-! ### Profile bounds

First bound ρ times this field. This is just an application
of front profile calculus. We will use smoothness through
the center to get rid of this ρ factor.
-/

omit [Loom] in
lemma mass : Mass 0 := .inr rfl

variable [HearTheory] {C : X → Corner} {v : ℝ}

lemma mul {w} {f p : X → TField K} (s : S.Valid simmer)
    (hf : S.Front simmer v f) (hp : S.Front simmer w p)
    {q} (l : q ≤ v+w) :
    S.Front simmer q (fun a θ x => f a θ x * p a θ x) :=
  (hf.smul hp s mass).mono l

lemma sum {ι : Type} [Fintype ι] {f : ι → X → TField K} (s : S.Valid simmer)
    (hf : ∀ i, S.Front simmer v (f i)) :
    S.Front simmer v (fun a θ x => ∑ i, f i a θ x) := by
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Scope.FieldOK.zero s mass
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih s mass

lemma spatial (s : S.Valid simmer) :
    S.Front simmer 0 (fun _ _ => space) := by
  have h := (Scope.FieldOK.rho s mass).smul (Scope.FieldOK.dir s mass) s mass
  rw [add_zero] at h
  exact h.congr s mass fun _ _ _ _ hx => smul_inv_smul₀ hx.1.1.ne' _

lemma vec_coord (s : S.Valid simmer) (c : S.Bell v C) (i) :
    S.Front simmer v (fun a _ x => vec S C a x i) := by
  have p := Scope.FieldOK.cut s mass (Scope.Mantle.of_bell s mass c)
  let k a (x : KV 4) := 1 - mask (S.F.strip a) simmer x
  have r : S.Front simmer v (fun a _ x =>
      factor * ∑ j : Fin 3, (k a x * C a (x 0) i j.succ) * x j.succ) := by
    have P : Price 0 factor := by simpa [factor, map_ofNat] using Price.real (-8⁻¹)
    refine mul s (Scope.FieldOK.const s mass P) (sum s (v := v) ?_) (by simp)
    intro j
    exact mul s (p.coord s mass ⟨i,j.succ,()⟩)
      ((spatial s).coord s mass ⟨j,()⟩) (by simp)
  apply r.congr s mass
  intro a _ _ x _
  change _ = k a x * tilt (C a) x i
  rw [tilt, mul_left_comm (k a x) factor, Finset.mul_sum (a := k a x)]
  simp only [mul_assoc]

lemma fixed_diff {f : X → KV 4 → K} (s : S.Valid simmer)
    (h : S.Front simmer v (fun a _ => f a)) (i) :
    S.Front simmer (v - 2*S.F.k) (fun a _ x => rhoDisk x * Cal.D i (f a) x) :=
  (h.rhoD s mass le_rfl (by simp) i).congr s mass fun _ _ _ _ _ => by rw [fixed]; rfl

variable {g : X → LabTen}

lemma bound (s : S.Valid simmer) (bg : S.Front simmer 0 g) (c : S.Bell v C) :
    S.Front simmer (v - 2*S.F.k) (fun a θ x => rhoDisk x • gauge S g C a θ x) := by
  apply Scope.FieldOK.of_coord s mass
  rintro ⟨i,j,_⟩
  change S.Front _ _ (fun a θ x =>
    rhoDisk x * field (S.σ a).ν (vec S C a) (g a) θ x i j)
  simp only [field_apply]
  have z := Scope.FieldOK.zCoord s mass
  have G (p q) : S.Front simmer 0 (fun a θ x => g a θ x p q) :=
    bg.coord s mass ⟨p,q,()⟩
  apply Scope.FieldOK.sub _ _ s mass
  · apply sum s
    intro k
    have Xk : S.Front simmer v (fun a _ x => move (vec S C a) x k) :=
      mul s z (vec_coord s c k) (by simp)
    refine Scope.FieldOK.add (Scope.FieldOK.add ?_ ?_ s mass) ?_ s mass
    · exact mul s Xk ((G i j).rhoD s mass le_rfl (by simp) k) (by linarith)
    · exact mul s (fixed_diff s Xk i) (G k j) (by simp)
    · exact mul s (fixed_diff s Xk j) (G i k) (by simp)
  · have p := sum s (v := v - 2*S.F.k) (fun k => mul s (vec_coord s c k) (fixed_diff s z k) (by linarith))
    exact mul s (p.add p s mass) (G i j) (by simp)

/-! ### Support geometry -/

-- As for the local comparisons, keep the common pocket prerequisites.

set_option linter.unusedSectionVars false
variable [ArcTheory] [AxK.Theory] [BridgeTheory] [GermTheory] [EarTheory] [ElemTheory]
  [Neck.NeckTheory] [Cal.ZoomTheory] [KGeom]

def Warm (x : KV 4) : Prop := High 0 (rhoDisk x)
abbrev ctr (t : K) : KV 4 := ktx t 0

variable {x : KV 4}

lemma high_rho {p : ℝ} : High p (rhoDisk x) ↔ High p (space x) := by
  rw [rhoDisk, ← high_krad_iff (x := space x)]
  constructor
  · intro h
    have P : Price 0 ((2:K)⁻¹) := by simpa [map_ofNat] using Price.real (2⁻¹)
    simpa [← mul_assoc] using P.mul_high h
  · intro h; simpa using (Price.ofNat 2).mul_high h

lemma Warm.tube (h : Warm x) : x ∈ kTube := tube_high h

lemma Warm.small (h : Warm x) : rhoDisk x < 1 := by
  apply lt_of_le_of_lt (le_abs_self _)
  simpa using High.abs_lt_mon h

lemma Warm.shell (h : Warm x) : x ∈ Lab.shell 0 1 :=
  ⟨krad_nonneg _, by linarith [show 2 * krad (space x) < 1 from h.small]⟩

lemma Warm.z (h : Warm x) : kZ x ≠ 0 := by
  rw [kZ_equation, Ne, sub_eq_zero, div_eq_iff (by positivity)]
  nlinarith [rho_nonneg x, h.small]

lemma Warm.around (h : Warm x) : ∀ᶠ y in Cal.hood x, Warm y := by
  rw [Cal.hood_zoom]
  filter_upwards [eventually_high_nhdsZ 0] with y hy
  exact high_rho.mpr (by simpa using (space_high hy).add (high_rho.mp h))

lemma Warm.nice (h : Warm x) : Cal.nice kZ x := by
  rw [Cal.nice_zoom]
  apply tightZ_kZ.hol.atZ
  rw [← mem_nhdsZ, ← Cal.hood_zoom]
  exact h.around.mono (fun _ p => subset_kThick p.tube)

lemma rho_ctr (t) : rhoDisk (ctr t) = 0 := by simp [rhoDisk, ctr, space_eq]
lemma Warm.ctr (t) : Warm (Gauge.ctr t) := by rw [Warm, rho_ctr]; exact .zero
lemma z_ctr (t) : kZ (ctr t) = 1 := by rw [kZ_equation, rho_ctr]; norm_num

lemma rho_parity (x) : rhoDisk (parity x) = rhoDisk x := by rw [rho, rho x, srad_parity]

lemma warm_parity : Warm (parity x) ↔ Warm x := by rw [Warm, rho_parity]; rfl

lemma vector_cold {r : Range} (s : r.Valid simmer) (c : Corner) (n : ¬ Warm x) :
    vector r.P.s c =ᶠ[Cal.hood x] 0 := by
  have l : ¬ Price 0 (xRat r.P.s simmer x) :=
    fun p => n ((rho_bill s p).high (by norm_num [simmer]))
  rw [Cal.hood_zoom]
  filter_upwards [eventually_high_nhdsZ (2 * r.k)] with y hy
  rw [vector, outer_mask s l hy, sub_self, zero_smul]; rfl

/-! ### A single metric -/

structure Station where
  r : Range
  σ : Speed
  g : LabTen
  c : Corner
  v : ℝ
  s : r.Valid simmer
  speed : Price 0 σ.ν
  fit : FitG σ 0 g
  vac : Vac σ g
  ctrMetric : Centered g
  bell : Bell r.P v c
  sym (t) : (c t).IsSymm
  mixed (t) (i : Fin 3) : c t 0 i.succ = 0
  profile (i) : r.Front simmer v (fun _ x => vector r.P.s c x i)

open Ext.EE.Spot

namespace Station

variable (P : Station)

abbrev y := vector P.r.P.s P.c
abbrev G := stamp P.σ.ν P.g
abbrev h := field P.σ.ν P.y P.g
abbrev H := stamp P.σ.ν P.h

lemma formula (θ) : P.H θ = lie P.y (P.G θ) := stamp_field ..

lemma timeNice : Cal.niceM (fun x : KV 4 => P.c (x 0)) x := by
  rw [Cal.niceM_zoom]
  apply HolAt.comp _ (Cal.nice_zoom.mp (Cal.nice_proj 0))
  apply (P.bell.hol _).atZ
  rw [← mem_nhdsZ]
  obtain ⟨d,e⟩ := exists_price (P.r.P.s.L (x 0))⁻¹
  apply (eventually_high_nhdsZ (P.r.P.p - d)).mono
  intro t ht
  rw [div_eq_mul_inv]
  simpa using ht.mul_price e

lemma tiltNice : Cal.niceV (tilt P.c) x :=
  fun i => (Cal.nice_const factor).mul
    (Cal.nice_sum (fun j => (P.timeNice i j.succ).mul (Cal.nice_proj j.succ)))

lemma vector_ctr (t) : P.y =ᶠ[Cal.hood (ctr t)] tilt P.c := by
  rw [Cal.hood_zoom]
  filter_upwards [eventually_high_nhdsZ (simmer + P.r.k)] with z hz
  have e := space_high hz
  rw [show space (ctr t) = 0 by simp [space_eq, ctr], sub_zero] at e
  have p : High 0 (xRat P.r.P.s simmer z) := by
    rw [xRat, div_eq_mul_inv]
    exact ((high_rho.mpr e).mul_price (P.s.inv_b _)).mono (by linarith)
  rw [y, vector, mask_zero p, sub_zero, one_smul]

lemma nice (w : Warm x) : Cal.niceV P.y x := by
  by_cases z : space x = 0
  · have e : x = ctr (x 0) := by rw [ctr, ← z, space_eq, ktx_ksp]
    rw [e]; exact P.tiltNice.congr (P.vector_ctr _).symm
  have h : x ∈ fieldSet 0 := by
    have : 0 < rhoDisk x := mul_pos (by norm_num) (krad_pos_iff.mpr z)
    exact ⟨this, by simpa using this.le, w.tube⟩
  intro i
  obtain ⟨d,_,p⟩ := (P.profile i).germ P.s mass x (field_thru _ _ h)
  have f := (p 0).atZ ((NearZ.disc d 0).prod (NearZ.disc d x))
  exact Cal.nice_zoom.mpr (f.comp_of_cont ((HolAt.const 0).pair HolAt.id)
    (contAtZ_iff_limZ.mpr ((LimZ.const 0).pair .id)))

lemma moving (w : Warm x) : Cal.niceV (move P.y) x :=
  fun i => w.nice.mul (P.nice w i)

lemma rating (w : Warm x) : Cal.nice (rate P.y) x :=
  Cal.nice_sum (s := Finset.univ) (fun k => (P.nice w k).mul (w.nice.diff k))

lemma orbit (θ : Phase) (x : KV 4) :
    HolAt (fun z => (θ + z 0 • P.σ.ν,z)) x ∧ ContAtZ (fun z => (θ + z 0 • P.σ.ν,z)) x := by
  constructor
  · apply HolAt.pair _ .id
    apply Hol.atZ_of_univ
    intro u hu _
    rw [Phase.arc_iff]
    intro i
    exact (Arc.const (θ i)).add ((hu.apply 0).smul (.const (P.σ.ν i)))
  · rw [contAtZ_iff_limZ]
    obtain ⟨_,q⟩ := exists_price (x 0)
    exact ((LimZ.const θ).add ((LimZ.id.apply 0).smul_of_price (.const _) q P.speed)).pair .id

lemma clean (w : Warm x) (θ) : Cal.niceM (P.G θ) x := by
  rw [Cal.niceM_zoom]
  obtain ⟨_,_,p⟩ := P.fit.smooth.exists_regularZ_ge 0
  have f := p.hol (θ + x 0 • P.σ.ν,x) ⟨trivial,w.shell⟩
  rw [kBall_eq_disc] at f

  have e := (f.atZ (NearZ.disc ..)).comp_of_cont
    (f := fun z : KV 4 => (θ + z 0 • P.σ.ν,z)) (x := x) (P.orbit θ x).1 (P.orbit θ x).2
  exact e

lemma symmetric (w : Warm x) (θ) : WAction.SymAt (P.G θ) x :=
  ⟨P.clean w θ, w.around.mono fun _ h => P.fit.symm _ _ h.shell⟩

lemma metric (w : Warm x) (θ) : IsMetricAt (P.G θ) x :=
  ⟨P.clean w θ, (P.symmetric w θ).symm, P.fit.det _ _ w.shell⟩

lemma sym_fix (w : Warm x) (θ) : WAction.SymAt (P.H θ) x := by
  rw [formula]
  exact (P.symmetric w θ).wLie .ric (P.moving w) (P.rating w)

/-! ### The compact Jacobi field -/

abbrev vacuum (θ) := WAction.S kZ (vol (P.G θ)) (P.G θ)
abbrev variation (θ) := WAction.dS kZ (vol (P.G θ)) (P.G θ) (P.H θ)

lemma strip (w : Warm x) (f : KV 4 → KMat 4 4) :
    FG.stripM 4 f x = 0 ↔ f x = 0 := by
  have e : FG.stripM 4 f x = (kZ x ^ 4)⁻¹ • f x := by
    ext i j
    rw [FG.stripM, of_apply, FG.strip, ite_eq_right (show ADS.Collar.z x ≠ 0 from w.z)]
    rfl
  rw [e, smul_eq_zero, or_iff_right (inv_ne_zero (pow_ne_zero _ w.z))]

lemma vac_zero (w : Warm x) (θ) : P.vacuum θ x = 0 := by
  rw [← strip w]
  change FG.res (vol (stamp P.σ.ν P.g θ)) (stamp P.σ.ν P.g θ) x = 0
  rw [← stamp_res, stamp_apply]
  exact P.vac.res.eqOn _ w.tube

lemma zero_diff {f : KV 4 → K} (h : f =ᶠ[Cal.hood x] fun _ => 0) (k) :
    Cal.D k f x = 0 :=
  (Cal.D_congr (Cal.nice_const 0) h.symm _).symm.trans (Cal.D_const ..)

lemma transport (w : Warm x) (θ) :
    WAction.wLie .den (move P.y) (rate P.y) (P.vacuum θ) x = 0 := by
  have d : dm (P.vacuum θ) x = 0 := by
    funext k
    ext i j
    refine zero_diff (f := fun z => P.vacuum θ z i j) ?_ k
    filter_upwards [w.around] with z hz using by rw [vac_zero P hz]; rfl
  rw [WAction.wLie, lieDen]
  rw [d, vac_zero P w]
  simp [EE.lieDen]
  rfl

variable [WAction.Theory]

lemma solves (w : Warm x) (θ) : P.variation θ x = 0 := by
  have m := P.metric w θ
  have int := WAction.Theory.interior (by simp) w.nice m w.z
  have dot z : move P.y z ⬝ᵥ WAction.dz K kZ z = kZ z • rate P.y z :=
    smul_dotProduct ..
  have l := (int.motion m.isVolumeAt (P.moving w) (P.rating w)
    (.of_forall dot)).lie_T .den
  rw [variation, formula]
  exact l.symm.trans (P.transport w θ)

lemma warm_eq (w : Warm x) (θ) : Lab.linRes P.σ.ν P.g P.h θ x = 0 := by
  rw [← unstamp_stamp P.σ.ν (Lab.linRes _ _ _), unstamp_apply, stamp_linRes]
  exact (strip w _).mpr (P.solves w _)

lemma quiet {z} (hy : P.y =ᶠ[Cal.hood z] 0) (θ) : P.H θ z = 0 := by
  have e : move P.y z = 0 := by rw [move, Cal.hood_self hy]; simp
  have r : rate P.y z = 0 := by rw [rate, Cal.hood_self hy]; simp
  have d i k : Cal.D i (fun t => move P.y t k) z = 0 := by
    apply zero_diff
    filter_upwards [hy] with t ht
    rw [move, ht]
    simp
  rw [formula]
  ext
  simp [lie_apply, e, d, r]

lemma read (θ) (x) : P.h θ x = P.H (θ - x 0 • P.σ.ν) x := by
  rw [H, stamp_apply, sub_add_cancel]

lemma cold (n : ¬ Warm x) (θ) : P.h θ x = 0 :=
  (P.read θ x).trans (P.quiet (vector_cold P.s _ n) _)

lemma match_cold (n : ¬ Warm x) (θ) :
    MatchAt P.σ.ν θ x P.σ.ν θ x P.h 0 := by
  refine MatchAt.iff.mpr ⟨rfl, ?_⟩
  have u : Tendsto (fun d => x + d) (nhdsZ 0) (Cal.hood x) := by
    rw [Cal.hood_zoom]
    simpa using ((LimZ.const x).add (LimZ.id (x := 0))).tendsto
  filter_upwards [u.eventually (Cal.hood_hood (vector_cold P.s P.c n))] with d hd
  exact (P.read _ _).trans (P.quiet hd _)

lemma jacobi [LinearTheory] (θ) (hx : x ∈ fieldSet 0) :
    Lab.linRes P.σ.ν P.g P.h θ x = 0 := by
  by_cases w : Warm x
  · exact P.warm_eq w θ
  have m : MatchAt P.σ.ν θ x P.σ.ν θ x P.g P.g :=
    MatchAt.iff.mpr ⟨rfl, Eventually.of_forall fun _ => rfl⟩
  rw [(m.linRes (P.match_cold w θ)).eq]
  have r := tube_radius.mp hx.2.2
  rw [rhoDisk] at r
  exact (linRes_linear P.fit θ ⟨krad_nonneg _, by linarith⟩).zero

lemma symmetric_field (θ x) : (P.h θ x).IsSymm := by
  by_cases w : Warm x
  · rw [read]
    have s := Cal.hood_self (P.sym_fix w (θ - x 0 • P.σ.ν)).symm
    exact s
  · rw [cold P w]; exact isSymm_zero

/-! ### Spatial symmetry -/

open Ext.G.Tide

def Signed (s : K) (f : KV 4 → K) : Prop := ∀ ⦃x⦄, Warm x → f (parity x) = s * f x

lemma Signed.diff {s f} (sg : Signed s f) (h : ∀ {x}, Warm x → Cal.nice f x) (k) :
    Signed (signP k * s) (Cal.D k f) := by
  intro x w
  have e := Cal.D_congr ((Cal.nice_const s).mul (h w))
    (g := fun x => f (parity x)) (w.around.mono fun _ a => (sg a).symm) k
  rw [Cal.D_mul (Cal.nice_const s) (h w), Cal.D_const, zero_mul, zero_add,
    D_parity (h (warm_parity.mpr w))] at e
  rw [mul_assoc, e, signP_cancel]

lemma time_mirror (x) : parity x 0 = x 0 := by rw [parity, ktx_zero]

lemma neg_slot (x) (j : Fin 3) : parity x j.succ = -x j.succ := by
  rw [parity, ktx_succ]; rfl

lemma y_sign (k) : Signed (signP k) (fun x => P.y x k) := by
  intro x _
  have m : mask P.r.P.s simmer (parity x) = mask P.r.P.s simmer x := by
    simp only [mask, xRat, rho_parity, time_mirror]
  simp only [y, vector, m, Pi.smul_apply, tilt, time_mirror, neg_slot, smul_eq_mul]
  induction k using Fin.cases
  · simp [P.mixed]
  · rename_i i
    have : signP i.succ = -1 := by simp [signP, sgn]
    simp [this]

lemma move_sign (k) : Signed (signP k) (fun x => move P.y x k) := by
  intro x w
  simp only [move, Pi.smul_apply, smul_eq_mul, kZ_parity]
  rw [show P.y (parity x) k = _ from P.y_sign k w]
  ring

lemma rate_sign (w : Warm x) : rate P.y (parity x) = rate P.y x := by
  rw [rate_apply, rate_apply]
  have z : Signed 1 kZ := fun _ _ => by rw [kZ_parity, one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show P.y (parity x) k = _ from P.y_sign k w, z.diff Warm.nice k w, mul_one, mul_mul_mul_comm,
    signP_mul_self, one_mul]

lemma reflect (g : KMat 4 4) (i j) :
    (mirDisk * g * mirDisk) i j = signP i * signP j * g i j := by
  rw [Truck.mirDisk_eq, parityM_diag, mul_diagonal, diagonal_mul]; ring

lemma metric_sign (θ i j) : Signed (signP i * signP j) (fun x => P.G θ x i j) := by
  intro x w
  simp only [G, stamp_apply, time_mirror]
  rw [← reflect, parity, P.fit.invt _ _ _ (by rw [ktx_ksp]; exact w.shell), ktx_ksp]

lemma fix_sign (θ i j) : Signed (signP i * signP j) (fun x => P.H θ x i j) := by
  intro x w
  have g p q : P.G θ (parity x) p q = _ := P.metric_sign θ p q w
  have dg k := (P.metric_sign θ i j).diff (fun h => P.clean h θ i j) k w
  have dy k l := (P.move_sign k).diff (fun h => P.moving h k) l w
  change P.H θ (parity x) i j = _ * P.H θ x i j
  rw [formula, lie_apply, lie_apply, mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [show move P.y (parity x) k = _ from P.move_sign k w,
      dg, dy, dy, g, g]
    -- Insert a neutral double sign.
    conv => rhs; rw [← one_mul (signP i), ← signP_mul_self k]
    ring
  · rw [rate_sign P w, g]; ring

lemma invt : InvtT P.h (fieldSet 0) := by
  have e (θ x) : P.h θ (parity x) = mirDisk * P.h θ x * mirDisk := by
    by_cases w : Warm x
    · rw [read, read, time_mirror]
      ext i j
      rw [reflect]
      exact P.fix_sign _ i j w
    · rw [cold P (warm_parity.not.mpr w), cold P w, mul_zero, zero_mul]
  intro θ t y _
  rw [← e, parity, ktx_zero, ksp_ktx]

/-! ### Center computation -/

lemma center_y (t) : P.y (ctr t) = 0 := by
  rw [Cal.hood_self (P.vector_ctr t)]
  ext; simp [tilt, ctr]

lemma center_jac (t i j) :
    Cal.D i (fun x => move P.y x j) (ctr t) =
      factor * (if i = 0 then 0 else P.c t j i) := by
  have w := Warm.ctr t
  have p (k : Fin 3) := (P.timeNice (x := ctr t) j k.succ).mul (Cal.nice_proj k.succ)
  change Cal.D i (fun x => kZ x * P.y x j) (ctr t) = _
  rw [Cal.D_mul w.nice (P.nice w j), center_y, Pi.zero_apply, mul_zero, z_ctr, one_mul, zero_add]
  have e : (fun x => P.y x j) =ᶠ[Cal.hood (ctr t)] fun x =>
      factor * ∑ k : Fin 3, P.c (x 0) j k.succ * x k.succ :=
    (P.vector_ctr t).mono fun _ h => congrFun h j
  rw [Cal.D_congr (P.nice w j) e, Cal.D_const_mul factor (Cal.nice_sum p), Cal.D_sum p]
  congr 1
  calc
    _ = ∑ k : Fin 3, if i = k.succ then P.c t j k.succ else 0 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Cal.D_mul (P.timeNice j k.succ) (Cal.nice_proj _), Cal.D_proj]
      simp [ctr]
    _ = _ := by
      induction i using Fin.cases
      · simp [Ne.symm (Fin.succ_ne_zero _)]
      · simp

abbrev diagVal := ![-(Screen.lapse P.g)^2, (4:K), 4, 4]
abbrev sync (t : K) := -(t • P.σ.ν)

lemma center_metric (t) : P.G (P.sync t) (ctr t) = diagonal P.diagVal := by
  rw [G, stamp_apply, sync, show ctr t 0 = t from rfl, neg_add_cancel]
  have e : centerMetric P.g (ctr t) = diagonal P.diagVal := P.ctrMetric.value t
  simpa [centerMetric, z_ctr] using e

lemma value (t) : P.H (P.sync t) (ctr t) = temporal (P.c t) - P.c t := by
  ext i j
  rw [formula, lie_apply, center_metric, rate, center_y,
    show move P.y (ctr t) = 0 by rw [move, center_y, smul_zero]]
  simp only [Pi.zero_apply, zero_mul, zero_add, zero_dotProduct, mul_zero, sub_zero, center_jac]
  rw [Finset.sum_add_distrib]
  simp only [diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [temporal, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have d (k : Fin 3) : P.diagVal k.succ = 4 := by fin_cases k <;> rfl
  have u : dt 0 = 1 := rfl
  have v (k : Fin 3) : dt k.succ = 0 := by fin_cases k <;> rfl
  rw [(P.sym t).apply i j]
  have m (k : Fin 3) : P.c t k.succ 0 = 0 := ((P.sym t).apply ..).trans (P.mixed t k)
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [d, u, v, P.mixed, m]
  ring

/-! ### Corner via regularity at zero -/

variable [HearMatchTheory]

lemma limit (t) :
    LimZ (nhdsZ (ctr t)) (P.H (P.sync t)) (temporal (P.c t) - P.c t) := by
  rw [← value]
  exact contAtZ_iff_limZ.mp (Cal.niceM_zoom.mp (P.sym_fix (.ctr t) _).nice).contAtZ

lemma sync_eq (t) (e : x 0 = t) : P.h 0 x = P.H (P.sync t) x := by
  rw [read, e, zero_sub]

lemma at_zero {v : ℝ} {f : LabTen} {t : K} {b : KMat 4 4} {F : KV 4 → KMat 4 4}
    (p : P.r.Front simmer v f) (l : LimZ (nhdsZ (ctr t)) F b)
    (e : ∀ x : KV 4, x 0 = t → f 0 x = F x) :
    ∀ y ∈ punctured, corner P.r.Q f t y = b := by
  intro y hy
  apply eq_of_price
  intro w
  obtain ⟨d,h⟩ := eventually_nhdsZ_iff.mp (l.tendsto.eventually (eventually_high_nhdsZ w))
  refine p.mantle.test_corner P.s (Note.const b) (d := max d 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right ..)) t ?_ y hy
  intro x _ xt bill
  rw [e x xt]
  have r : High d (rhoDisk x) :=
    (rho_bill P.s bill.price).high (by unfold simmer; linarith [le_max_left d 1])
  refine (h x (High.price ?_)).price
  nth_rw 1 [← ktx_ksp x]
  rw [ctr, ← ktx_sub, xt, sub_self, sub_zero, ← space_eq]
  exact High.ktx .zero (high_rho.mp r)

lemma corner_value {v} (p : P.r.Front simmer v P.h) (t) :
    ∀ y ∈ punctured, corner P.r.Q P.h t y = temporal (P.c t) - P.c t :=
  P.at_zero p (P.limit t) (fun _ => P.sync_eq t)

lemma corner_zero {v} (p : P.r.Front simmer v (fun θ x => rhoDisk x • P.h θ x)) (t) :
    ∀ y ∈ punctured, corner P.r.Q (fun θ x => rhoDisk x • P.h θ x) t y = 0 := by
  have r : LimZ (nhdsZ (ctr t)) rhoDisk 0 := by
    intro d
    filter_upwards [eventually_high_nhdsZ d] with x hx
    have e := space_high hx
    rw [show space (ctr t) = 0 by simp [space_eq, ctr], sub_zero] at e
    simpa using (high_rho.mpr e).price
  have l := r.smul (P.limit t)
  rw [zero_smul] at l
  exact P.at_zero p l (fun _ e => by rw [P.sync_eq t e])

end Station

/-! ### Return under all profile conditions -/

variable [HearMatchTheory] [ToneTheory] [AFTheory] [FrameTheory] [KottTheory]
  [KmanTheory] [Neck.ExpansionTheory] [DetuneTheory] [WAction.Theory] [LinearTheory]

lemma center_undo {h : X → LabTen} (G : Base S 12 g)
    (u : Undo S g (quoteFee S.F.k) h C) :
    Undo S g (mid S.F.k) (h + gauge S g C) (fun a t => temporal (C a t)) := by
  have b := G.hot
  have s := b.toValid
  have c := u.bell G
  let P (a) (ha : a ∈ S.F.dom) : Station :=
    { r := S.range a
      σ := S.σ a
      g := g a
      c := C a
      v := quoteFee S.F.k
      s := s.range a ha
      speed := (Speed.price_iff.mp (s.speed.price _ ha)).2.2
      fit := (G.metric.ready _ ha).toFitG
      vac := G.vac _ ha
      ctrMetric := G.centered _ ha
      bell := c.rings.bell _ ha
      sym := u.symm G ha
      mixed := u.mixed G ha
      profile := fun i => (vec_coord s c i).eval s mass _ ha }
  have l : mid S.F.k ≤ quoteFee S.F.k ∧
      mid S.F.k ≤ quoteFee S.F.k - 2*S.F.k - simmer - S.F.k := by
    unfold mid quoteFee loss bid simmer
    constructor <;> linarith only [k_big s]
  have front : S.Front simmer (mid S.F.k) (gauge S g C) := by
    have p := bound s (b.T.song_lyric b.song).field_zero c
    have q := p.remove_front s (fun a ha => (P a ha).corner_zero (p.eval s mass a ha))
    exact (q.mono l.2).congr s mass fun _ _ _ _ hx => inv_smul_smul₀ hx.1.1.ne' _
  have lyric : S.Lyric 0 simmer 0 (mid S.F.k) (gauge S g C) :=
    { field := by rwa [pitch_zero]
      symm := fun a ha θ x _ => (P a ha).symmetric_field θ x
      invt := fun a ha => (P a ha).invt }
  have ch := b.T.child lyric (fun a ha θ _ _ p =>
    (P a ha).cold (fun w => w.small.not_ge p) θ) g
  refine ⟨b.T.add_hold (u.hold.mono l.1) ch.1, ?_, ?_, ?_⟩
  · intro a ha
    rw [b.mom_add u.hold.toLyric lyric ha, (ch.2 _ ha).1, add_zero, u.mom ha]
  · intro a ha θ x hx
    have e : S.linRes g (gauge S g C) a θ x = 0 := (P a ha).jacobi θ hx
    rw [b.A_add u.hold.toLyric lyric ha θ hx, e, add_zero, u.eq ha θ x hx]
  · intro a ha t y hy
    refine ((u.field.mantle.mantle _ ha).add_corner (front.mantle.mantle _ ha)
      (s.range a ha) t y hy).trans ?_
    change corner (S.Q a) _ _ _ + corner (S.Q a) _ _ _ = _
    have e : corner (S.Q a) (gauge S g C a) t y = temporal (C a t) - C a t :=
      (P a ha).corner_value (front.eval s mass _ ha) _ _ hy
    rw [u.center ha t y hy, e]
    abel

def massField : Starter :=
  fun s σ Q g =>
    let u := correction s σ Q g
    let c := offset Q u
    (start s σ g - (u + fix s σ.ν g c), clockAdjust g (fun t => temporal (c t)))

lemma starts (solve : Feeds feed) : Starts massField := by
  intro _ _ _ _ _ G
  apply (center_undo G (G.undo solve)).started G
  intro _ _ _
  apply Eq.symm
  suffices ∀ c, temporal (temporal c) = temporal c from this _
  intro c
  have e : dt 0 = 1 := rfl
  simp [temporal, vecMulVec_apply, e]

omit [KGeom] in
theorem outerTheory [Neck.TateTheory] [Neck.FamilyTheory] [EE.Theory]
    [SecNorm] [SolverOps] [SolverTheory] : OuterTheory where
  feeds := Outer.feeds
  starts := Classical.epsilon_spec (p := Starts) ⟨massField, starts Outer.feeds⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Outer.Gauge.outerTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Gauge

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Exact identities for the ray launcher

Internal proof file for the `Geod` API. Includes:

* Tangent equation: use arc variation of the data, to differentiate
  on an interval without assuming derivative liftability.
* `Action`: energy conservation, Wronskians and the pull of the canonical
  one-form. Uses pointwise Hamiltonian computations and then conservation
  for solutions of the tangent equation.
* Coordinate changes (including `ConformalAux.law`) via preservation of
  that form and energy comparison.
* Linear algebra and the quadratic formula at a launch.
* `fire_laws`: exact launch identities with a germ condition at launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Ext.Relay.Geod.Proof

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

section
variable [Zoom]

section
variable {n : Type} [Fintype n]

theorem vm_comm {M : Matrix n n K} (hM : M.IsSymm) (x y : n → K) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [← Matrix.dotProduct_transpose_mulVec M x y, hM]

theorem bil_comm {M : Matrix n n K} (hM : M.IsSymm) (x y : n → K) :
    bil M x y = bil M y x := vm_comm hM x y

variable [DecidableEq n]

theorem vec_eq_sum (x : n → K) :
    x = ∑ i, x i • (Pi.single i 1 : n → K) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem dif_eq_sum [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f : (n → K) → A} {x} (h : HolAt f x) (v) :
    difZ f x v = ∑ i, v i • difZ f x (Pi.single i 1) := by
  nth_rw 1 [vec_eq_sum v]
  simp only [h.difZ_dir_sum, h.difZ_dir_smul]

theorem vm_cancel {M : Matrix n n K} (h : M.det ≠ 0) (x) :
    M *ᵥ M⁻¹ *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv h.isUnit, Matrix.one_mulVec]

theorem vm_inv {M : Matrix n n K} (h : M.det ≠ 0) (x) :
    M⁻¹ *ᵥ M *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, M.nonsing_inv_mul h.isUnit, Matrix.one_mulVec]

end

/-! ## Local calculus of the Hamiltonian -/

theorem near_ne [ArcTheory] {X A : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : X → A} {x} (h : HolAt f x) (hne : f x ≠ 0) :
    ∀ᶠ y in nhdsZ x, f y ≠ 0 := by
  obtain ⟨p,hp⟩ := exists_low hne
  filter_upwards [h.contAtZ.tendsto.eventually (eventually_high_nhdsZ p)] with y hy
  simpa only [add_sub_cancel] using (hp.add hy).ne_zero

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.HasDifZ.divConstGeo
    {X : Type} [Add X] [SMul K X] {f : X → K} {x v} {a} (hf : HasDifZ f x v a) (c : K) :
    HasDifZ (fun y => f y / c) x v (a / c) := by
  simpa only [mul_zero, add_zero, div_eq_mul_inv] using hf.mul (HasDifZ.const c⁻¹)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.HolAt.divConstGeo
    {X : Type} [Sub X] [Prices X] [Arcs X] {f : X → K} {x} (hf : HolAt f x) (c : K) :
    HolAt (fun y => f y / c) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (.const _)

structure Regular (g : Background K) (z : Phase K) : Prop where
  hol : HolAt g z.1
  det : (g z.1).det ≠ 0

namespace Regular

variable {g : Background K} {z : Phase K} (h : Regular g z)

include h

theorem gv : g z.1 *ᵥ vel g z = -z.2 := by
  rw [vel, Matrix.mulVec_neg, vm_cancel h.det]

theorem bil_v (w) : bil (g z.1) w (vel g z) = -(z.2 ⬝ᵥ w) := by
  rw [bil, h.gv, dotProduct_neg, dotProduct_comm]

variable [ArcTheory]

theorem eventually : ∀ᶠ y in nhdsZ z, Regular g y := by
  exact ((HolAt.id (x := z)).fst.contAtZ.tendsto.eventually
    (h.hol.eventually.and (near_ne h.hol.detZ h.det))).mono fun _ k => ⟨k.1,k.2⟩

theorem hol_vel : HolAt (vel g) z :=
  (((h.hol.matrix_invZ h.det).comp HolAt.id.fst).mulVecZ HolAt.id.snd).neg

theorem hol_energy : HolAt (energy g) z :=
  (HolAt.id.snd.dotZ h.hol_vel).divConstGeo _

theorem hol_ham : HolAt (ham g) z :=
  h.hol_vel.pair (holAt_pi_iff.mpr fun _ =>
    (h.hol_vel.dotZ (((h.hol.holAt_difZ_const _).comp HolAt.id.fst).mulVecZ
      h.hol_vel)).neg.divConstGeo _)

theorem dvel_relation (η : Phase K) :
    difZ g z.1 η.1 *ᵥ vel g z + g z.1 *ᵥ difZ (vel g) z η = -η.2 := by
  have id := HasDifZ.id (x := z) (v := η)
  exact (((id.fst.comp h.hol).mulVecZ (h.hol_vel.hasDifZ η)).congr
    (g := fun y => -y.2) (h.eventually.mono fun _ k => k.gv)).difZ.symm.trans id.snd.neg.difZ

theorem ham_snd_dot (x : K4) :
    (ham g z).2 ⬝ᵥ x = -bil (difZ g z.1 x) (vel g z) (vel g z) / 2 := by
  rw [dif_eq_sum h.hol, bil, Matrix.sum_mulVec, dotProduct_sum,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-bil _ _ _ / 2 * _) = -(vel g z ⬝ᵥ _ *ᵥ _) / 2
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, bil]
  ring

theorem denergy (hg : (g z.1).IsSymm) (η : Phase K) :
    HasDifZ (energy g) z η (wr η (ham g z)) := by
  refine ((HasDifZ.id.snd.dotZ (h.hol_vel.hasDifZ η)).divConstGeo 2).congr_value ?_
  rw [wr, h.ham_snd_dot, bil]
  change (_ + _) / 2 = η.2 ⬝ᵥ vel g z - _
  have k := congrArg (vel g z ⬝ᵥ ·) (h.dvel_relation η)
  rw [dotProduct_add, vm_comm hg, h.gv, dotProduct_neg, dotProduct_neg,
    dotProduct_comm _ z.2, dotProduct_comm _ η.2] at k
  linear_combination -k/2

theorem cartan (hg : (g z.1).IsSymm) (η : Phase K) :
    (ham g z).2 ⬝ᵥ η.1 + z.2 ⬝ᵥ (difZ (ham g) z η).1 = wr η (ham g z) := by
  have k : wr η (ham g z) = _ := (h.denergy hg η).difZ.symm.trans
    (((HasDifZ.id.snd).dotZ (h.hol_ham.hasDifZ η).fst).divConstGeo 2).difZ
  unfold wr at *
  linear_combination -2*k

end Regular

theorem wr_swap (η ρ : Phase K) : wr η ρ = -wr ρ η := by
  unfold wr
  rw [neg_sub]

theorem wr_self (η : Phase K) : wr η η = 0 := sub_self _

theorem wr_zero (η : Phase K) : wr η 0 = 0 := by simp [wr]
theorem zero_wr (η : Phase K) : wr 0 η = 0 := by simp [wr]

theorem wr_add (η ρ θ : Phase K) : wr η (ρ + θ) = wr η ρ + wr η θ := by
  simp only [wr, Prod.snd_add, Prod.fst_add, add_dotProduct, dotProduct_add]
  abel

theorem add_wr (η ρ θ : Phase K) : wr (η + ρ) θ = wr η θ + wr ρ θ := by
  rw [wr_swap, wr_add, neg_add, ← wr_swap, ← wr_swap]

theorem wr_smul (η : Phase K) (c : K) (ρ) : wr η (c • ρ) = c * wr η ρ := by
  simp [wr, dotProduct_smul, smul_dotProduct, mul_sub]

theorem smul_wr (c : K) (η ρ : Phase K) : wr (c • η) ρ = c * wr η ρ := by
  rw [wr_swap, wr_smul, ← mul_neg, ← wr_swap]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.HasDifZ.wrGeo
    {X : Type} [Add X] [SMul K X] {f g : X → Phase K} {x v} {a b}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun y => wr (f y) (g y)) x v (wr a (g x) + wr (f x) b) := by
  refine ((hf.snd.dotZ hg.fst).sub (hg.snd.dotZ hf.fst)).congr_value ?_
  unfold wr
  abel

/-- Infinitesimal symplectic property of Hamiltonian vector field. -/
theorem Regular.wr_dham [ArcTheory] {g : Background K} {z}
    (h : Regular g z) (hs : ∀ᶠ x in nhdsZ z.1, (g x).IsSymm) (η ρ) :
    wr (difZ (ham g) z η) ρ + wr η (difZ (ham g) z ρ) = 0 := by
  have aux (v t) : difZ (fun y => difZ (energy g) y v) z t =
      wr v (difZ (ham g) z t) := by
    have e := (HasDifZ.const v).wrGeo (h.hol_ham.hasDifZ t)
    rw [zero_wr, zero_add] at e
    refine (e.congr ?_).difZ
    filter_upwards [h.eventually, (HolAt.id (x := z)).fst.contAtZ.tendsto.eventually hs]
      with y hy hs'
    exact (hy.denergy hs' v).difZ.symm
  rw [wr_swap, ← aux, ← aux, h.hol_energy.difZ_comm, neg_add_cancel]

variable {g : Background K} {h : ℝ} {w : Scale} {z : Phase K} {s : K}

/-- Regularity through a Safe path. -/
theorem regularTrack [GenericTheory] (S : Safe h w g z s) {t} (ht : t ∈ Icc (0 : K) 1) :
    Regular g (track g z s t) := by
  obtain ⟨_,_,_,T,_⟩ := S.tank
  refine ⟨(S.hol t ht).at_disc ?_, (T.bounds ht ?_).det_ne⟩
  · exact mem_disc_self
  · simpa only [sub_self, Cart.size_zero] using mul_nonneg T.pos_r.le T.pos_x.le

theorem regularEnd [GenericTheory] (S : Safe h w g z s) :
    Regular g (sail g z s) := by simpa using regularTrack S (right_mem_Icc.mpr zero_le_one)

/-! ## Linearizing the trajectory -/

theorem price_unit {t} (ht : t ∈ Icc (0 : K) 1) : Price 0 t := by
  apply Price.one.of_abs_le
  rw [abs_of_nonneg ht.1, abs_one]
  exact ht.2

theorem endpoint_hol [TravelAPI] (S : Safe h w g z s) :
    Hol (endpoint g) (disc (100*h) (z,s)) :=
  (S.perturb.1.hol.add (Hol.const _)).congr fun _ _ => sub_add_cancel _ _

theorem endpoint_time [ArcTheory] [TravelAPI] (S : Safe h w g z s) :
    difZ (endpoint g) (z,s) (0,1) = ham g (endpoint g (z,s)) := by
  have id := HasDifZ.id (x := s) (v := 1)
  exact (((HasDifZ.const z).pair id).comp S.ode.1).difZ.symm.trans S.ode.2

def variation (g : Background K) (z : Phase K) (s : K) (v : Data) (t : K) : Phase K :=
  tangent g (z,s*t) (v.1,v.2*t)

theorem variation_one (v : Data) : variation g z s v 1 = tangent g (z,s) v := by
  simp [variation]

section
variable [TravelAPI] [ArcTheory]

theorem variation_zero (S : Safe h w g z s) (v : Data) :
    variation g z s v 0 = v.1 := by
  have S₀ := S.subtime (left_mem_Icc.mpr zero_le_one)
  rw [mul_zero] at S₀
  simp only [variation, tangent, mul_zero]
  have eq : (fun y => endpoint g (y, 0)) = (fun y => y) := funext fun y => sail_zero ..
  have hd := ((HasDifZ.id (x := z) (v := v.1)).pair (HasDifZ.const (0 : K))).comp S₀.ode.1
  rw [eq] at hd
  exact hd.difZ.symm.trans HasDifZ.id.difZ

variable [StabilityAPI] [SolveTheory] [GenericTheory]

/-- Variational equation. The vector v varies both launch phase and time;
evaluating at 1 gives the actual tangent. -/
theorem variation_solves (S : Safe h w g z s) (v : Data) :
    SolvesZ (fun t ρ => v.2 • ham g (track g z s t) +
                       s • difZ (ham g) (track g z s t) ρ)
      (variation g z s v) (Icc 0 1) := by
  -- arc of data
  obtain ⟨p,hp⟩ := exists_price v
  let c : K := mon (100*h-p)
  have hv : Price (100*h) (c • v) := by
    simpa only [sub_add_cancel] using (Price.mon (100*h-p)).smul hp
  let b (q : K) := (z,s) + q • (c • v)
  have bm : MapsTo b delta (disc (100*h) (z,s)) := mapsTo_line_disc _ hv
  have ba : Arc b := Arc.line ..
  have b0 : b 0 = (z,s) := by simp only [b, zero_smul, add_zero]
  have bd : HasDifZ b 0 c⁻¹ v := by
    refine ((HasDifZ.const (z,s)).add (HasDifZ.id.smul (.const (c • v)))).congr_value ?_
    rw [zero_smul, add_zero, zero_add, inv_smul_smul₀ (mon_pos _).ne']
  let b' (t q : K) := ((b q).1, (b q).2*t)
  have b'a (t) : Arc (b' t) := ba.fst.pair (ba.snd.mul (.const _))
  have b'm {t} (ht : t ∈ Icc (0 : K) 1) :
      MapsTo (b' t) delta (disc (100*h) (z,s*t)) := by
    intro q hq
    have k := mem_disc.mp (bm hq)
    exact mem_disc.mpr (k.fst.pair (by
      simpa only [Prod.snd_sub, sub_mul, add_zero] using k.snd.mul_price (price_unit ht)))
  -- paths
  let y (q t) := endpoint g (b' t q)
  have y0 (t) : y 0 t = track g z s t := by unfold y b'; rw [b0]; rfl
  have dy {t} (ht : t ∈ Icc (0 : K) 1) :
      HasDifZ (fun q => y q t) 0 c⁻¹ (variation g z s v t) := by
    have e : b' t 0 = (z,s*t) := by simp only [b', b0]
    unfold y variation tangent
    rw [← e]
    exact (bd.fst.pair ((bd.snd.mul (.const t)).congr_value
      (by rw [mul_zero, add_zero]))).comp ((endpoint_hol (S.subtime ht)).at_disc
        (b'm ht zero_mem_delta))
  rw [← uIcc_of_le zero_le_one]
  apply solvesZ_variation (F := fun q _ z => (b q).2 • ham g z) (y := y) (p := 0) (v := c⁻¹)
  · rw [uIcc_of_le zero_le_one]
    exact fun q hq => (S.perturb.2 _ (bm hq)).1.reach.trackFlow.toSolvesZ
  · rw [uIcc_of_le zero_le_one]
    exact fun t ht => endpoint_hol (S.subtime ht) (b'a t) (b'm ht)
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    refine ba.snd.smul ?_
    refine (((endpoint_hol (S.subtime ht)).hol_difZ_const (.disc ..) (0,1))
      (b'a t) (b'm ht)).congr ?_
    intro q hq
    exact endpoint_time ((S.subtime ht).perturb.2 _ (b'm ht hq)).1
  · exact zero_mem_delta
  · rw [uIcc_of_le zero_le_one]
    exact fun _ => dy
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    have ho : HolAt (ham g) (y 0 t) := y0 t ▸ (regularTrack S ht).hol_ham
    exact (bd.snd.smul ((dy ht).comp ho)).congr_value (by rw [b0, y0])

end

/-! ## Action -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.dotGeo
    {X R n : Type} [Reps X R] [Fintype n] {I : Set X} {f g : X → n → K}
    (hf : LiftsOn f I) (hg : LiftsOn g I) :
    LiftsOn (fun t => f t ⬝ᵥ g t) I :=
  LiftsOn.sum fun _ _ => (hf.apply _).mul (hg.apply _)

/-- Conservation test. -/
private theorem conserve [SolveTheory] {f : K → K}
    (hf : LiftsOn f (Icc 0 1)) (hd : ∀ t, NearZ t (Icc 0 1) → HasDifZ f t 1 0)
    {t} (ht : t ∈ Icc (0 : K) 1) :
    f t = f 0 := by
  have S : SolvesZ (fun _ _ => 0) f (Icc 0 1) :=
    SolvesZ.of_hasDifZ hf (.const _) hd
  rw [← sub_eq_zero,
    S.sub (ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr zero_le_one) ht),
    integralZ_const, smul_zero]

theorem lifts_ham [StabilityAPI] (S : Reaches g z s) :
    LiftsOn (fun t => ham g (track g z s t)) (Icc 0 1) := by
  by_cases hs : s = 0
  · simp only [hs, track, zero_mul]
    exact .const _
  exact ((LiftsOn.const s⁻¹).smul S.trackFlow.lifts_rhs).congr
    (fun _ _ => inv_smul_smul₀ hs _)

variable [TravelAPI] [ArcTheory] [StabilityAPI] [SolveTheory] [GenericTheory]

theorem action (S : Safe h w g z s)
    (H : ∀ t ∈ Icc (0 : K) 1, ∀ x ∈ disc h (track g z s t).1, (g x).IsSymm) :
    Action g z s := by
  let y := track g z s
  let X := fun t => ham g (y t)
  let J := fun η => variation g z s (η,0)
  let I := Icc (0 : K) 1
  have y0 : y 0 = z := track_zero ..
  have y1 : y 1 = sail g z s := track_one ..
  have J0 η : J η 0 = η := variation_zero S (η,0)
  have J1 η : J η 1 = move g z η s := variation_one (η,0)
  have one : (1:K) ∈ I := right_mem_Icc.mpr zero_le_one
  have sym {t} (ht : t ∈ I) : (g (y t).1).IsSymm := H _ ht _ mem_disc_self
  have reg {t} (ht : t ∈ I) : Regular g (y t) := regularTrack S ht
  have ly : LiftsOn y I := S.reach.trackFlow.lifts
  have lx : LiftsOn X I := lifts_ham S.reach
  have lj η : LiftsOn (J η) I := (variation_solves S (η,0)).lifts
  have dy {t} (ht : NearZ t I) : HasDifZ y t 1 (s • X t) :=
    S.reach.trackFlow.hasDifZ ht
  let D (W : K → Phase K) := ∀ t, NearZ t I →
    HasDifZ W t 1 (s • difZ (ham g) (y t) (W t))
  have dx : D X := by
    intro t ht
    have ho := (reg ht.mem).hol_ham
    exact ((dy ht).comp ho).congr_value (ho.difZ_dir_smul ..)
  have dj η : D (J η) := by
    intro t ht
    exact ((variation_solves S (η,0)).hasDifZ ht).congr_value
      (by simp only [zero_smul, zero_add]; rfl)
  have cw η {W} (lw : LiftsOn W I) (dw : D W) {t} (ht : t ∈ I) :
      wr (J η t) (W t) = wr η (W 0) := by
    rw [show wr η (W 0) = wr (J η 0) (W 0) by rw [J0]]
    refine conserve (f := fun t => wr (J η t) (W t)) ?_ ?_ ht
    · exact ((lj η).snd.dotGeo lw.fst).sub (lw.snd.dotGeo (lj η).fst)
    · intro t ht
      refine ((dj η t ht).wrGeo (dw t ht)).congr_value ?_
      have hs : ∀ᶠ x in nhdsZ (y t).1, (g x).IsSymm :=
        Eventually.mono (eventually_high_nhdsZ h) (H _ ht.mem)
      rw [smul_wr, wr_smul, ← mul_add, (reg ht.mem).wr_dham hs, mul_zero]
  have mixed η {t} (ht : t ∈ I) : wr (J η t) (X t) = wr η (ham g z) := by
    rw [cw η lx dx ht]
    unfold X
    rw [y0]
  constructor
  · have eq := conserve (f := fun t => energy g (y t))
        ((ly.snd.dotGeo lx.fst).div (.const _) (fun _ _ => two_ne_zero))
        (fun t ht => ((dy ht).comp (reg ht.mem).hol_energy).congr_value (by
          rw [((reg ht.mem).denergy (sym ht.mem) _).difZ, smul_wr]
          show s * wr (X t) (X t) = 0
          rw [wr_self, mul_zero])) one
    rwa [y1, y0] at eq
  · intro η
    let c := s * wr η (ham g z)
    let f t := (y t).2 ⬝ᵥ (J η t).1 - t * c
    suffices f 1 = f 0 by
      unfold f at this
      rw [y1, J1, y0, J0, one_mul, zero_mul, sub_zero] at this
      exact sub_eq_iff_eq_add.mp this
    refine conserve ((ly.snd.dotGeo (lj η).fst).sub (LiftsOn.id.mul (.const c))) ?_ one
    intro t ht
    refine (((dy ht).snd.dotZ (dj η t ht).fst).sub
      (HasDifZ.id.mul (.const c))).congr_value ?_
    rw [Prod.smul_snd, Prod.smul_fst, smul_dotProduct, dotProduct_smul, ← smul_add]
    change s • ((ham g (y t)).2 ⬝ᵥ _ + _) - _ = 0
    rw [(reg ht.mem).cartan (sym ht.mem)]
    rw [mul_zero, one_mul, add_zero]
    exact sub_eq_zero.mpr (congrArg (s * ·) (mixed η ht.mem))
  · intro η ρ
    rw [← J1, ← J1, cw η (lj ρ) (dj ρ) one, J0]
  · intro η
    rw [← J1, ← y1]
    exact mixed η one

end

theorem actionAPI [TravelAPI] [ArcTheory] [StabilityAPI] [SolveTheory] [GenericTheory] :
    ActionAPI where
  energy_deriv hg hs hd := by
    rename_i g z
    have r : Regular g z := ⟨hg,hd⟩
    exact ⟨r.hol_energy, fun η => (r.denergy hs η).difZ⟩
  action := action
  move_lifts S η := by
    refine (variation_solves S (η,0)).lifts.congr ?_
    intro t _
    simp only [variation, zero_mul, move]

/-! ## Cotangent lifts and conformal coordinate change -/

section

variable [Zoom] [ArcTheory]

/-- Exterior derivative of a pullback of the canonical one-form. -/
theorem wr_pull {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {F : A → Phase K} {x} (h : HolAt F x) (u v) :
    wr (difZ F x u) (difZ F x v) =
      difZ (fun y => (F y).2 ⬝ᵥ (difZ F y v).1) x u -
      difZ (fun y => (F y).2 ⬝ᵥ (difZ F y u).1) x v := by
  have d (u v) := ((h.hasDifZ u).snd.dotZ ((h.holAt_difZ_const v).hasDifZ u).fst).difZ
  rw [d, d, h.difZ_comm, add_sub_add_right_eq_sub]
  rfl

namespace ConformalAux

variable {f : K4 → K4}

theorem dv {x} (hf : HolAt f x) (v) : difZ f x v = jac4 f x *ᵥ v := by
  rw [dif_eq_sum hf]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem hol_jac {x} (hf : HolAt f x) : HolAt (jac4 f) x :=
  holAt_matrix_iffZ.mpr fun _ _ => (hf.holAt_difZ_const _).apply _

variable {z : Phase K} (hf : HolAt f z.1) (hd : (jac4 f z.1).det ≠ 0)

section
include hf hd

theorem hol_cot : HolAt (cotangent f) z :=
  (hf.comp HolAt.id.fst).pair
    ((((hol_jac hf).matrix_invZ hd).transposeZ.comp HolAt.id.fst).mulVecZ HolAt.id.snd)

theorem fst_dcot (v) : (difZ (cotangent f) z v).1 = jac4 f z.1 *ᵥ v.1 := by
  rw [← (hol_cot hf hd).difZ_fst, ← dv hf]
  exact (HasDifZ.id.fst.comp hf).difZ

theorem cot_oneform (v) : (cotangent f z).2 ⬝ᵥ (difZ (cotangent f) z v).1 = z.2 ⬝ᵥ v.1 := by
  rw [fst_dcot hf hd, cotangent]
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, vm_inv hd]

theorem symplectic (u v) :
    wr (difZ (cotangent f) z u) (difZ (cotangent f) z v) = wr u v := by
  have d (u v) :
      HasDifZ (fun y => (cotangent f y).2 ⬝ᵥ (difZ (cotangent f) y v).1) z u (u.2 ⬝ᵥ v.1) := by
    refine ((HasDifZ.id.snd.dotZ (.const v.1)).congr_value (by
      rw [dotProduct_zero, add_zero])).congr ?_
    filter_upwards [(HolAt.id (x := z)).fst.contAtZ.tendsto.eventually
      (hf.eventually.and (near_ne (hol_jac hf).detZ hd))] with y hy
    exact (cot_oneform hy.1 hy.2 v).symm
  rw [wr_pull (hol_cot hf hd), (d u v).difZ, (d v u).difZ]
  rfl

end

variable {w : K4 → K} {g h : Background K} (c : Conformal f w g h z.1)
include c

omit [ArcTheory] in
theorem pull : h z.1 = w z.1 • ((jac4 f z.1)ᵀ * g (f z.1) * jac4 f z.1) := c.pull.mem

theorem reg : Regular h z := by
  constructor
  · have hj := hol_jac c.hol_f
    have eq : h =ᶠ[nhdsZ z.1] (fun y => w y • ((jac4 f y)ᵀ * g (f y) * jac4 f y)) :=
      mem_nhdsZ.mpr c.pull
    exact (c.hol_w.smul ((hj.transposeZ.matMulZ
      (c.hol_g.comp c.hol_f)).matMulZ hj)).congr eq.symm
  · rw [pull c, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ c.weight)
      (mul_ne_zero (mul_ne_zero c.det c.regular) c.det)

omit [ArcTheory] in
theorem symm : (h z.1).IsSymm := by
  have hs : (g (f z.1)).IsSymm := c.symm.mem
  rw [pull c]
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    hs, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem velocity : vel g (cotangent f z) = w z.1 • (jac4 f z.1 *ᵥ vel h z) := by
  have k := (reg c).gv
  rw [pull c, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_smul] at k
  have dt : ((jac4 f z.1)ᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact c.det
  change -((g (f z.1))⁻¹ *ᵥ ((jac4 f z.1)⁻¹)ᵀ *ᵥ z.2) = _
  rw [← Matrix.mulVec_neg, ← Matrix.mulVec_neg, ← k, Matrix.transpose_nonsing_inv,
    vm_inv dt, vm_inv c.regular]

theorem energy_eq : energy g (cotangent f z) = w z.1 * energy h z := by
  unfold energy
  rw [velocity c, dotProduct_smul, dotProduct_comm]
  rw [cotangent, Matrix.dotProduct_transpose_mulVec, vm_inv c.det, smul_eq_mul, mul_div_assoc]

theorem near : ∀ᶠ y in nhdsZ z, Conformal f w g h y.1 := by
  suffices ∀ᶠ x in nhdsZ z.1, Conformal f w g h x from
    (HolAt.id (x := z)).fst.contAtZ.tendsto.eventually this
  have t := c.hol_f.contAtZ.tendsto
  have ek {a : K4} {S} (h : NearZ a S) : ∀ᶠ x in nhdsZ a, NearZ x S :=
    (eventually_eventually_nhdsZ (P := (· ∈ S)) (mem_nhdsZ.mpr h)).mono
      fun _ e => mem_nhdsZ.mp e
  filter_upwards [c.hol_f.eventually, c.hol_w.eventually, t.eventually c.hol_g.eventually,
    near_ne (hol_jac c.hol_f).detZ c.det, near_ne c.hol_w c.weight,
    t.eventually (near_ne c.hol_g.detZ c.regular), t.eventually (ek c.symm), ek c.pull]
  exact fun _ => Conformal.mk

theorem field (hn : ∀ v, difZ w z.1 v * energy h z = 0) :
    ham g (cotangent f z) = w z.1 • difZ (cotangent f) z (ham h z) := by
  let X := ham g (cotangent f z)
  let Y := w z.1 • difZ (cotangent f) z (ham h z)
  have wr_eq (η) : wr (difZ (cotangent f) z η) X = wr (difZ (cotangent f) z η) Y := by
    have rg : Regular g (cotangent f z) := ⟨c.hol_g,c.regular⟩
    have e := (((hol_cot c.hol_f c.det).hasDifZ η).comp rg.hol_energy).congr
      ((near c).mono fun _ k => energy_eq k) (g := fun y => w y.1 * energy h y)
    have r := (HasDifZ.id.fst.comp c.hol_w).mul ((reg c).denergy (symm c) η)
    have eq := e.difZ.symm.trans r.difZ
    rw [(rg.denergy c.symm.mem _).difZ, hn, zero_add] at eq
    rw [show Y = _ from rfl, wr_smul, symplectic c.hol_f c.det]
    exact eq
  have ef : X.1 = Y.1 := by
    rw [show Y = _ from rfl, Prod.smul_fst, fst_dcot c.hol_f c.det]
    exact velocity c
  refine Prod.ext ef ?_
  change X.2 = Y.2
  funext i
  have k := wr_eq ((jac4 f z.1)⁻¹ *ᵥ Pi.single i 1, 0)
  unfold wr at k
  rw [ef, fst_dcot c.hol_f c.det, vm_cancel c.det, dotProduct_single, dotProduct_single,
    mul_one, mul_one] at k
  exact sub_right_injective k

theorem law : Conformal.Law f w g h z where
  det := (reg c).det
  hol := (reg c).hol
  symm := symm c
  energy_eq := energy_eq c
  velocity := by rw [velocity c, dv c.hol_f]
  field hz := field c (fun v => by rw [hz, mul_zero])
  hol_cotangent := hol_cot c.hol_f c.det
  symplectic := symplectic c.hol_f c.det

end ConformalAux

end

section
variable [Zoom]

/-! ## Local affine motion -/

variable {m : Motion}

def lin (m : Motion) (z : Phase K) : Phase K :=
  (m.A *ᵥ z.1, (m.A⁻¹)ᵀ *ᵥ z.2)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.HasDifZ.leftMulVecGeo
    {n j X : Type} [Fintype n] [Finite j] [Add X] [SMul K X]
    {f : X → n → K} {x v} {y} (hf : HasDifZ f x v y) (M : Matrix j n K) :
    HasDifZ (fun t => M *ᵥ f t) x v (M *ᵥ y) := by
  have h := (HasDifZ.const M).mulVecZ hf
  rwa [Matrix.zero_mulVec, zero_add] at h

theorem d_phase {X : Type} [Add X] [SMul K X] {y : X → Phase K} {x v} {dy}
    (hy : HasDifZ y x v dy) (m : Motion) :
    HasDifZ (fun t => m.phase (y t)) x v (lin m dy) :=
  (((hy.fst.leftMulVecGeo _).add (.const _)).congr_value (add_zero _)).pair
    (hy.snd.leftMulVecGeo _)

/-- No regularity assumed on the metric g' outside the matched germ. -/
theorem phase_ham [ArcTheory] {g g' : Background K} (hd : m.A.det ≠ 0) {z : Phase K}
    (r : Regular g z) (hs : ∀ᶠ x in nhdsZ z.1, (g x).IsSymm)
    (eq : ∀ᶠ x in nhdsZ z.1, g x = m.Aᵀ * g' (m.pos x) * m.A) :
    ham g' (m.phase z) = lin m (ham g z) := by
  let q (x : K4) := m.A⁻¹ *ᵥ (x - m.c)
  have pq (x) : m.pos (q x) = x := by
    unfold q; rw [Motion.pos, vm_cancel hd, sub_add_cancel]
  let z' := m.phase z
  have qz : q z'.1 = z.1 := by
    change m.A⁻¹ *ᵥ (m.pos z.1 - m.c) = _
    rw [Motion.pos, add_sub_cancel_right, vm_inv hd]
  have dq {X : Type} [Add X] [SMul K X] {f : X → K4} {x v} {y} (h : HasDifZ f x v y) :
      HasDifZ (fun t => q (f t)) x v (m.A⁻¹ *ᵥ y) :=
    ((h.sub (.const _)).congr_value (sub_zero _)).leftMulVecGeo _
  have jac (x) : jac4 q x = m.A⁻¹ := by
    ext i j
    change difZ q x _ i = _
    rw [(dq HasDifZ.id).difZ, Matrix.mulVec_single_one]; rfl
  have ho : HolAt q z'.1 := (HolAt.const _).mulVecZ (HolAt.id.sub (.const _))
  have c : Conformal q (fun _ => 1) g g' z'.1 := by
    refine ⟨ho, .const _, qz.symm ▸ r.hol, ?_, one_ne_zero, qz.symm ▸ r.det, ?_, ?_⟩
    · rw [jac, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hd
    · rw [qz]; exact mem_nhdsZ.mp hs
    · have t := ho.contAtZ.tendsto
      rw [qz] at t
      apply mem_nhdsZ.mp
      apply mem_of_superset (t.eventually eq)
      intro x (hx : g (q x) = _)
      simp only [mem_ofPred, jac, hx, pq, one_smul]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, m.A.mul_nonsing_inv hd.isUnit, Matrix.mul_one,
        ← Matrix.mul_assoc, ← Matrix.transpose_mul, m.A.mul_nonsing_inv hd.isUnit,
        Matrix.transpose_one, Matrix.one_mul]
  have ct : cotangent q = fun p => (q p.1, m.Aᵀ *ᵥ p.2) := by
    funext p
    rw [cotangent, jac, m.A.nonsing_inv_nonsing_inv hd.isUnit]
  have cz : cotangent q z' = z := by
    simp only [ct, qz]
    change (_, m.Aᵀ *ᵥ (m.A⁻¹)ᵀ *ᵥ z.2) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, m.A.nonsing_inv_mul hd.isUnit,
      Matrix.transpose_one, Matrix.one_mulVec]
  have k := ConformalAux.field c (by intro; rw [difZ_const, zero_mul])
  have id := HasDifZ.id (x := z') (v := ham g' z')
  rw [cz, one_smul, ct, ((dq id.fst).pair (id.snd.leftMulVecGeo _)).difZ] at k
  rw [k, lin, vm_cancel hd, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    m.A.mul_nonsing_inv hd.isUnit, Matrix.transpose_one, Matrix.one_mulVec]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.constMulVecGeo
    {n j X R : Type} [Reps X R] [Fintype n] {I : Set X} {f : X → n → K}
    (hf : LiftsOn f I) (M : Matrix j n K) :
    LiftsOn (fun t => M *ᵥ f t) I :=
  .pi fun i => (LiftsOn.const (M i)).dotGeo hf

theorem track_match [ArcTheory] [StabilityAPI] [GenericTheory] [SolveTheory]
    {g g' : Background K} {h : ℝ} {w : Scale} {z z' : Phase K} {s}
    (hd : m.A.det ≠ 0) (hz : z' = m.phase z)
    (S : Safe h w g z s) (R : Reaches g' z' s)
    (H : ∀ t ∈ Icc (0 : K) 1, ∀ᶠ x in nhdsZ (track g z s t).1,
      (g x).IsSymm ∧ g x = m.Aᵀ * g' (m.pos x) * m.A) :
    ∀ t ∈ Icc (0 : K) 1, track g' z' s t = m.phase (track g z s t) := by
  have L := S.reach.trackFlow
  let y t := m.phase (track g z s t)
  have eq {t} (ht : t ∈ Icc (0 : K) 1) :
      lin m (s • ham g (track g z s t)) = s • ham g' (y t) := by
    obtain ⟨hs, he⟩ := eventually_and.mp (H _ ht)
    simp only [y, phase_ham hd (regularTrack S ht) hs he,
      lin, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul]
    rfl
  have sol : SolvesZ (fun _ v => s • ham g' v) y (Icc 0 1) := by
    apply SolvesZ.of_hasDifZ
    · exact ((L.lifts.fst.constMulVecGeo _).add (.const _)).pair
        (L.lifts.snd.constMulVecGeo _)
    · refine LiftsOn.congr (f := fun t => lin m (s • ham g (track g z s t))) ?_
        (fun _ => eq)
      exact (L.lifts_rhs.fst.constMulVecGeo _).pair (L.lifts_rhs.snd.constMulVecGeo _)
    · exact fun _ ht => (d_phase (L.hasDifZ ht) m).congr_value (eq ht.mem)
  intro t ht
  have sub := ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr zero_le_one) ht
  exact (R.trackFlow.unique sub (sol.mono sub) (by simp [y,hz])).symm

/-! ## Affine retiming -/

namespace Retime

variable {g : Background K}

theorem ret_field {a b k : K} (eq : a = b * k) (z : Phase K) :
    retime k (a • ham g z) = b • ham g (retime k z) := by
  subst a
  have v : vel g (retime k z) = k • vel g z := by
    simp only [retime, vel, Matrix.mulVec_smul, smul_neg]
  rw [ham, ham, v]
  simp only [retime, Prod.smul_mk, smul_smul]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, bil, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul]
  ring

theorem ret_lift {I : Set K} {y : K → Phase K} (hy : LiftsOn y I) (k) :
    LiftsOn (fun t => retime k (y t)) I :=
  hy.fst.pair ((LiftsOn.const _).smul hy.snd)

variable [SolveTheory]

theorem ret_sol {a b k : K} (eq : a = b * k) {I : Set K} {y}
    (hy : SolvesZ (fun _ z => a • ham g z) y I) :
    SolvesZ (fun _ z => b • ham g z) (fun t => retime k (y t)) I := by
  refine SolvesZ.of_hasDifZ (ret_lift hy.lifts k)
    ((ret_lift hy.lifts_rhs k).congr fun _ _ => ret_field eq _) ?_
  intro t ht
  have d := hy.hasDifZ ht
  rw [← ret_field eq]
  exact d.fst.pair (((HasDifZ.const k).smul d.snd).congr_value (by rw [zero_smul, zero_add]))

theorem scale_match {z : Phase K} {s k : K} (hy : Reaches g z s) (hk : k ≠ 0) :
    Reaches g (retime k z) (s/k) ∧ sail g (retime k z) (s/k) = retime k (sail g z s) := by
  have m : MapsTo (· * k) (uIcc 0 (s/k)) (uIcc (0*k) (s/k*k)) := by
    rcases le_total 0 k with h|h
    · exact Monotone.mapsTo_uIcc (f := (· * k)) fun _ _ e => mul_le_mul_of_nonneg_right e h
    · exact Antitone.mapsTo_uIcc (f := (· * k)) fun _ _ e => mul_le_mul_of_nonpos_right e h
  rw [zero_mul, div_mul_cancel₀ s hk] at m
  let y t := sail g z (0+t*k)
  let y' t := retime k (y t)
  have l : FlowZ (fun _ u => k • ham g u) y (uIcc 0 (s/k)) :=
    hy.flow.affine (by simpa only [zero_add])
  have r : FlowZ (fun _ u => (1:K) • ham g u) y' (uIcc 0 (s/k)) := by
    refine ⟨ret_sol (one_mul k).symm l.toSolvesZ, ?_⟩
    intro a b u hs sol init
    have e := l.unique hs (ret_sol (mul_inv_cancel₀ hk).symm sol)
      (by rw [init]; simp [y',retime,inv_smul_smul₀ hk])
    unfold y'
    rw [← e]
    simp [retime, smul_inv_smul₀ hk]
  simp only [one_smul] at r
  have eq : EqOn (sail g (retime k z)) y' (uIcc 0 (s/k)) := by
    rw [sail_def, show retime k z = y' 0 by simp [y',y]]
    exact r.eqOn ordConnected_uIcc left_mem_uIcc
  exact ⟨r.congr eq.symm, (eq right_mem_uIcc).trans (by simp [y', y, hk])⟩

end Retime

end

/-! ## Section algebra -/

section

theorem pack_cast {A : Type} (k : Launch A) (s : A) (i : Fin 3) :
    pack k s i.castSucc = k i := Fin.snoc_castSucc ..

theorem pack_last {A : Type} (k : Launch A) (s : A) :
    pack k s (Fin.last 3) = s := Fin.snoc_last ..

attribute [local simp] pack_cast pack_last

theorem basis_cast {A : Type} (J : Fin 3 → Vec4 A) (L) (i) (j : Fin 3) :
    basis4 J L i j.castSucc = J j i := pack_cast (fun j => J j i) (L i) j

theorem basis_last {A : Type} (J : Fin 3 → Vec4 A) (L) (i) :
    basis4 J L i (Fin.last 3) = L i := pack_last (fun j => J j i) (L i)

attribute [local simp] basis_cast basis_last

variable [Zoom]

theorem pack_unpack (x : K4) : pack (unpack x).1 (unpack x).2 = x := by
  funext i
  cases i using Fin.lastCases <;> simp only [unpack, pack_last, pack_cast]

theorem unpack_pack (k : Launch K) (s : K) : unpack (pack k s) = (k,s) := by
  simp only [unpack, pack_last, pack_cast]

theorem dot_pack (x : K4) (k : Launch K) (s : K) :
    x ⬝ᵥ pack k s =
      (fun i : Fin 3 => x i.castSucc) ⬝ᵥ k + x (Fin.last 3) * s := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [pack_cast, pack_last]
  rfl

theorem basis_pack (J : Fin 3 → K4) (L k s) :
    basis4 J L *ᵥ pack k s = (∑ i, k i • J i) + s • L := by
  funext i
  change basis4 J L i ⬝ᵥ _ = _
  rw [dot_pack]
  simp only [basis_cast, basis_last, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [dotProduct_comm, mul_comm _ s]
  rfl

theorem frame_pack [ArcTheory] {d : Guide K} {ℓ} (hq : HolAt d.q ℓ) (k) :
    d.frame ℓ *ᵥ pack k 0 = difZ d.q ℓ k := by
  rw [Guide.frame, basis_pack, zero_smul, add_zero, dif_eq_sum hq k]

theorem jac_pack [ArcTheory] {d : Guide K} {a} (hz : HolAt d.Z a) (k s) :
    d.jac a *ᵥ pack k s = difZ d.Z a (k,s) := by
  have e : (k,s) =
      (∑ i, k i • ((Pi.single i 1,0) : Coord K)) + s • ((0,1) : Coord K) := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using vec_eq_sum k
    · simp [Prod.snd_sum]
  rw [Guide.jac, basis_pack, e, hz.difZ_dir_add, hz.difZ_dir_sum]
  simp only [hz.difZ_dir_smul, Guide.heading]

theorem to_chart [ArcTheory] {d : Guide K} {a} (hz : HolAt d.Z a)
    (hd : (d.jac a).det ≠ 0) :
    Function.LeftInverse (d.toChart a) (difZ d.Z a) ∧
      Function.RightInverse (d.toChart a) (difZ d.Z a) := by
  constructor
  · rintro ⟨k,s⟩
    rw [Guide.toChart, ← jac_pack hz, vm_inv hd, unpack_pack]
  · intro x
    rw [← (jac_pack hz (d.toChart a x).1 (d.toChart a x).2 :
      _ = difZ d.Z a (d.toChart a x)), Guide.toChart, pack_unpack, vm_cancel hd]

/-- Replace last column by velocity; multiplier is conormal velocity. -/
theorem basis_det {J : Fin 3 → K4} {L} (hd : (basis4 J L).det ≠ 0) (V) :
    (basis4 J V).det =
      (basis4 J L).det * ((((basis4 J L)⁻¹)ᵀ *ᵥ pack 0 1) ⬝ᵥ V) := by
  let E := basis4 J L
  let p := E⁻¹ *ᵥ V
  have sum : (fun i => ∑ j, p j • E i j) = V := by
    simp only [smul_eq_mul]
    refine Eq.trans ?_ (vm_cancel hd V)
    exact funext fun i => dotProduct_comm p (E i)
  have k := E.det_updateCol_sum (Fin.last 3) p
  rw [sum, smul_eq_mul] at k
  have e : basis4 J V = E.updateCol (Fin.last 3) V := by
    ext i j
    cases j using Fin.lastCases with
    | last => rw [basis_last, Matrix.updateCol_self]
    | cast j => rw [basis_cast, Matrix.updateCol_ne j.castSucc_ne_last]; exact (basis_cast ..).symm
  rw [e, k, dotProduct_comm, Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
    dot_pack, dotProduct_zero, zero_add, mul_one, mul_comm]

namespace Root

variable {d : Socket K} (h : d.Valid)

include h

theorem coeffs (t : K) : d.Eᵀ *ᵥ (d.P + t • d.n) = pack d.k t := by
  have hd : (d.Eᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact h.section_ne
  rw [Socket.P, Socket.n, Matrix.transpose_nonsing_inv, Matrix.mulVec_add,
    Matrix.mulVec_smul, vm_cancel hd, vm_cancel hd]
  funext i
  cases i using Fin.lastCases <;>
    simp only [Pi.add_apply, Pi.smul_apply, pack_last, pack_cast, Pi.zero_apply,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]

omit h in
theorem n_dot (t : K) :
    -(d.n ⬝ᵥ d.g⁻¹ *ᵥ (d.P + t • d.n)) = d.b - d.a * t := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, mul_comm t]
  exact neg_add' ..

theorem quadratic (t : K) :
    bil d.g⁻¹ (d.P + t • d.n) (d.P + t • d.n) =
      d.c - (d.b + (d.b - d.a*t)) * t := by
  unfold Socket.a Socket.b Socket.c bil
  rw [add_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    vm_comm h.symm.inv d.P d.n]
  simp only [smul_eq_mul]
  ring

theorem valid : d.Correct d.root ∧
    -(d.n ⬝ᵥ d.g⁻¹ *ᵥ d.root) = d.delta.sqrt := by
  rw [Socket.root_def, Socket.rootWith]
  let r := d.delta.sqrt
  let t := d.c / (d.b + r)
  have hr : 0 < r := K.sqrt_pos.mpr h.pos_delta
  have hn := (add_pos h.pos_b hr).ne'
  have sq : r^2 = d.b^2 - d.a*d.c := K.sq_sqrt h.pos_delta.le
  have tx : (d.b + r)*t = d.c := mul_div_cancel₀ _ hn
  have e : d.b - d.a*t = r := by
    apply mul_left_cancel₀ hn
    linear_combination -d.a*tx - sq
  change d.Correct (d.P + t • d.n) ∧ _
  exact ⟨⟨fun i => by rw [coeffs h, pack_cast],
    by rw [quadratic h, e, tx, sub_self],
    by rw [n_dot, e]; exact hr⟩, by rw [n_dot]; exact e⟩

theorem witness {p} (hp : d.Correct p) : ∃ t,
    p = d.P + t • d.n ∧ 0 < d.b - d.a*t ∧ d.c - (d.b + (d.b - d.a*t)) * t = 0 := by
  let t := (d.Eᵀ *ᵥ p) (Fin.last 3)
  have e : d.Eᵀ *ᵥ p = d.Eᵀ *ᵥ (d.P + t • d.n) := by
    rw [coeffs h]
    funext i
    cases i using Fin.lastCases with
    | last => rw [pack_last]
    | cast j => rw [hp.restrict, pack_cast]
  have hd : (d.Eᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact h.section_ne
  have eq : p = d.P + t • d.n := by rw [← vm_inv hd p, e, vm_inv hd]
  rw [eq] at hp
  exact ⟨t, eq, n_dot t ▸ hp.pos, (quadratic h t).symm.trans hp.null⟩

theorem unique {p} (hp : d.Correct p) : p = d.root := by
  obtain ⟨t,e,k,q⟩ := witness h hp
  obtain ⟨t',e',k',q'⟩ := witness h (valid h).1
  have eq : t = t' := by
    apply mul_left_cancel₀ (add_pos k k').ne'
    linear_combination q' - q
  rw [e,e',eq]

end Root

theorem root_motion {d d' : Socket K} {A : Mat4 K}
    (g : d.g = Aᵀ * d'.g * A) (e : d'.E = A * d.E) (k : d'.k = d.k) :
    d'.root = (A⁻¹)ᵀ *ᵥ d.root := by
  have pg (v u) : bil d'.g⁻¹ ((A⁻¹)ᵀ *ᵥ v) ((A⁻¹)ᵀ *ᵥ u) = bil d.g⁻¹ v u := by
    rw [bil, dotProduct_comm, Matrix.dotProduct_transpose_mulVec, bil,
        Matrix.mulVec_mulVec _ (d'.g⁻¹), Matrix.mulVec_mulVec,
        g, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have n : d'.n = (A⁻¹)ᵀ *ᵥ d.n := by
    rw [Socket.n, Socket.n, e, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have p : d'.P = (A⁻¹)ᵀ *ᵥ d.P := by
    rw [Socket.P, Socket.P, k, e, Matrix.mul_inv_rev, Matrix.transpose_mul,
      Matrix.mulVec_mulVec]
  simp only [Socket.root_def, Socket.rootWith, Socket.delta, Socket.a, Socket.b, Socket.c,
    p, n, pg, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem start_motion [ArcTheory] {m : Motion} {d d' : Guide K} {ℓ e}
    (h : HolAt d.q ℓ) (h' : HolAt d'.q (ℓ+e))
    (q : ∀ᶠ l in nhdsZ ℓ, d'.q (l+e) = m.pos (d.q l))
    (lead : d'.lead (ℓ+e) = m.A *ᵥ d.lead ℓ)
    (g : d.g (d.q ℓ) = m.Aᵀ * d'.g (m.pos (d.q ℓ)) * m.A) (k) :
    d'.start (ℓ+e) k = m.phase (d.start ℓ k) := by
  have eq := of_eventually_nhdsZ q
  rw [← eq] at g
  have dv (v) : difZ d'.q (ℓ+e) v = m.A *ᵥ difZ d.q ℓ v := by
    have add : HasDifZ (fun l => l+e) ℓ v v :=
      (HasDifZ.id.add (.const e)).congr_value (add_zero _)
    rw [← (add.comp h').difZ, difZ_congr q]
    exact (((h.hasDifZ v).leftMulVecGeo _).add
      (.const _)).difZ.trans (add_zero _)
  have E : d'.frame (ℓ+e) = m.A * d.frame ℓ := by
    ext i j
    rw [Guide.frame, Guide.frame, Matrix.mul_apply]
    cases j using Fin.lastCases <;>
      simp only [basis_cast, basis_last, lead, dv] <;> rfl
  exact Prod.ext eq (root_motion g E rfl)

/-! ## The pullback along a family of shots -/

abbrev Label := Launch K × Launch K

def start (d : Guide K) (l : Label) := d.start l.1 l.2

variable {d : Guide K}

theorem start_energy {l : Label} (v : (d.socket l.1 l.2).Valid) :
    energy d.g (start d l) = 0 := by
  have e : bil (d.g (start d l).1)⁻¹ (start d l).2 (start d l).2 = 0 :=
    (Root.valid v).1.null
  rw [bil] at e
  rw [energy, vel, dotProduct_neg, e, neg_zero, zero_div]

variable [ArcTheory]

theorem start_pull {l : Label} (v : (d.socket l.1 l.2).Valid)
    (hq : HolAt d.q l.1) (hs : HolAt (start d) l) (u) :
    (start d l).2 ⬝ᵥ (difZ (start d) l u).1 = l.2 ⬝ᵥ u.1 := by
  have e : (difZ (start d) l u).1 = difZ d.q l.1 u.1 :=
    (hs.hasDifZ u).fst.difZ.symm.trans (HasDifZ.id.fst.comp hq).difZ
  rw [e, ← frame_pack hq, ← Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm, dot_pack, mul_zero, add_zero]
  exact congrArg (· ⬝ᵥ u.1) (funext (Root.valid v).1.restrict)

variable [TravelAPI] {h : ℝ} {w : Scale} {b : Cast}

theorem fire_hol (hs : HolAt (start d) b.1)
    (S : Safe h w d.g (start d b.1) b.2) : HolAt d.fire b :=
  S.ode.1.comp (f := fun x : Cast => (start d x.1, x.2))
     ((hs.comp HolAt.id.fst).pair HolAt.id.snd)

theorem fire_dif (hs : HolAt (start d) b.1)
    (S : Safe h w d.g (start d b.1) b.2) (v) :
    difZ d.fire b v =
      move d.g (start d b.1) (difZ (start d) b.1 v.1) b.2 + v.2 • ham d.g (d.fire b) := by
  have id := HasDifZ.id (x := b) (v := v)
  refine (((id.fst.comp hs).pair id.snd).comp S.ode.1).difZ.trans ?_
  have e (η : Phase K) : (η,v.2) = (η,0) + v.2 • ((0,1) : Data) := by
    simp
  rw [e, S.ode.1.difZ_dir_add, S.ode.1.difZ_dir_smul, endpoint_time S]
  rfl

/-- Criterion for all exact launch-to-shot identities. -/
theorem fire_laws [ActionAPI] [GenericTheory]
    (v : ∀ᶠ l : Label in nhdsZ b.1, (d.socket l.1 l.2).Valid)
    (hq : HolAt d.q b.1.1) (hs : HolAt (start d) b.1)
    (S : Safe h w d.g (start d b.1) b.2)
    (sym : ∀ t ∈ Icc (0 : K) 1, ∀ x ∈ disc h (track d.g (start d b.1) b.2 t).1,
      (d.g x).IsSymm) :
    d.Laws h w b := by
  have A := S.action sym
  have vb := of_eventually_nhdsZ v
  have ef : energy d.g (d.fire b) = 0 := A.energy_eq.trans (start_energy vb)
  let z := start d b.1
  have null (u) : wr (difZ (start d) b.1 u) (ham d.g z) = 0 := by
    have r : Regular d.g z := by
      simpa using regularTrack S (left_mem_Icc.mpr zero_le_one)
    have p := ((hs.hasDifZ u).comp r.hol_energy).congr
      (g := fun _ => 0) (v.mono fun _ => start_energy)
    exact (r.denergy vb.symm _).difZ.symm.trans
      (p.difZ.symm.trans (HasDifZ.const 0).difZ)
  refine ⟨vb, S, ef, ?_, hs, fire_hol hs S, ?_, ?_, ?_⟩
  · have g := sym 1 (right_mem_Icc.mpr zero_le_one)
    rw [track_one] at g
    exact g
  · rw [fire_dif hs S]
    simp only [move, tangent, difZ_dir_zero, one_smul, Prod.mk_zero_zero, zero_add]
  · intro u
    have hv : (d.fire b).2 ⬝ᵥ (ham d.g (d.fire b)).1 = 0 :=
      (div_eq_zero_iff.mp ef).resolve_right two_ne_zero
    rw [fire_dif hs S, Prod.fst_add, Prod.smul_fst, dotProduct_add, dotProduct_smul, hv,
      smul_zero, add_zero]
    refine (A.pull _).trans ?_
    rw [null, mul_zero, add_zero, start_pull vb hq hs]
  · intro u u'
    rw [fire_dif hs S, fire_dif hs S]
    have mixed (x) : wr (move d.g (start d b.1) (difZ (start d) b.1 x) b.2)
        (ham d.g (d.fire b)) = 0 := (A.mixed _).trans (null x)
    rw [add_wr, wr_add, wr_smul, mixed, mul_zero, add_zero,
      smul_wr, wr_swap (ham _ _), add_wr, mixed, smul_wr, wr_self, mul_zero, zero_add,
      neg_zero, mul_zero, add_zero,
      A.symplectic, wr_pull hs]
    have eq (u v' : Label) :
        HasDifZ (fun l => (start d l).2 ⬝ᵥ (difZ (start d) l v').1) b.1 u (u.2 ⬝ᵥ v'.1) := by
      refine ((HasDifZ.id.snd.dotZ (.const v'.1)).congr_value
        (by rw [dotProduct_zero, add_zero])).congr ?_
      filter_upwards [v, hs.eventually, (HolAt.id (x := b.1)).fst.contAtZ.tendsto.eventually
        hq.eventually] with l vl hs hq
      exact (start_pull vl hq hs v').symm
    rw [(eq ..).difZ, (eq ..).difZ]

end

end Ext.Relay.Geod.Proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

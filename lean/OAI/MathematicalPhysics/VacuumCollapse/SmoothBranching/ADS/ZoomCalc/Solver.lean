module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# Ordinary differential equations

Proofs for the ODE API:

* Basic calculus of solutions, including first-exit uniqueness test via IVT
  for the running maximum.
* Gronwall control where the exponential factor is available (in particular,
  the integrating factor is not zero). Lossless version at the price level.
* IVP existence given the Peano result.
* Analytic propagation with Gronwall stability at the price level.
* Peano: tying symbolic solutions to Euler paths in the raw
  coordinates. This gives existence theorems, and also a rendering
  theorem under uniqueness, without stability assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Solver

set_option autoImplicit false

-- Internal lemmas share the cartesian and theory hypotheses throughout.

set_option linter.unusedSectionVars false

noncomputable section

open scoped FastAdd Fast
open Ultra Set
open Cart (size)

section
variable [Zoom] [GenericTheory] [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {I J : Set K} {a b : K} {y z : K → A} {F G : K → A → A}

/-! ## FTC for solutions -/

theorem compact_seg (a b : K) : CompactZ (uIcc a b) :=
  boxZ_set_k a b ▸ (boxZ a b).compact_set

theorem near_inside {x : K} (h : x ∈ Ioo a b) : NearZ x (Icc a b) := by
  obtain ⟨p,hp⟩ := exists_mon_lt (lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2))
  refine ⟨p, fun y hy => ?_⟩
  have ⟨hl,hu⟩ := lt_min_iff.mp ((mem_disc.mp hy).abs_lt_mon.trans hp)
  rw [abs_sub_comm] at hl
  exact ⟨((sub_lt_sub_iff_left x).mp ((le_abs_self _).trans_lt hl)).le,
    ((sub_lt_sub_iff_right x).mp ((le_abs_self _).trans_lt hu)).le⟩

theorem interval_inside {x : K} (h : NearZ x I) : ∃ a b, x ∈ Ioo a b ∧ Icc a b ⊆ I := by
  obtain ⟨p,hp⟩ := mem_nhdsZ_iff.mp (mem_nhdsZ.mpr h)
  exact ⟨_,_,⟨sub_lt_self x (mon_pos p), lt_add_of_pos_right x (mon_pos p)⟩,
    fun y hy => hp y (.of_mon (abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr hy.2, sub_le_comm.mp hy.1⟩))⟩

theorem derivative {t} (h : SolvesZ F y I) (ht : NearZ t I) : HasDifZ y t 1 (F t (y t)) := by
  have d := (hasDifZ_primitive h.lifts_rhs
    (show uIcc t t ⊆ I by rw [uIcc_self]; exact singleton_subset_iff.mpr ht.mem)
    ht).add (.const (y t))
  rw [add_zero] at d
  obtain ⟨a,b,hm,hi⟩ := interval_inside ht
  refine d.congr (Filter.mem_of_superset (mem_nhdsZ.mpr (near_inside hm)) ?_)
  intro x hx
  exact eq_sub_iff_add_eq.mp (h.sub
    ((ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hm) hx).trans hi)).symm

theorem of_derivative (hy : LiftsOn y I) (h : LiftsOn (fun t => F t (y t)) I)
    (hd : ∀ t, NearZ t I → HasDifZ y t 1 (F t (y t))) : SolvesZ F y I :=
  ⟨hy, h, fun hs => (integralZ_eq_sub (hy.mono hs) (h.mono hs)
    fun t ht => hd t ((near_inside ht).mono hs)).symm⟩

theorem of_sub (hi : I.OrdConnected) (ha : a ∈ I)
    (hy : LiftsOn y I) (h : LiftsOn (fun t => F t (y t)) I)
    (hs : ∀ t ∈ I, y t - y a = ∫ᶻ s in a..t, F s (y s)) : SolvesZ F y I := by
  refine ⟨hy,h,?_⟩
  intro b c hb
  have h' := boxZ_add_k (h.mono (union_subset
    (hi.uIcc_subset ha (hb left_mem_uIcc)) hb))
  rw [← hs b (hb left_mem_uIcc), ← hs c (hb right_mem_uIcc)] at h'
  rw [eq_sub_iff_add_eq'.mpr h', sub_sub_sub_cancel_right]

/-! ## Affine time changes (allow reversed, constant) -/

variable {d c : K}

theorem lifts_affine (d c : K) : LiftsOn (fun t => d + t*c) I :=
  (LiftsOn.const _).add (.mul .id (.const _))

theorem maps_affine (d c : K) :
    MapsTo (fun t => d + t*c) (uIcc a b) (uIcc (d+a*c) (d+b*c)) := by
  rcases le_total 0 c with hc|hc
  · exact Monotone.mapsTo_uIcc (f := fun t => d + t*c)
      (fun _ _ h => by simpa using mul_le_mul_of_nonneg_right h hc)
  · exact Antitone.mapsTo_uIcc (f := fun t => d + t*c)
      (fun _ _ h => by simpa using mul_le_mul_of_nonpos_right h hc)

theorem sub_affine (hm : MapsTo (fun t => d + t*c) J I) (hs : uIcc a b ⊆ J) :
    uIcc (d+a*c) (d+b*c) ⊆ I := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := intermediate_valueZ (lifts_affine d c) hx
  exact hm (hs ht)

theorem lifts_box (h : LiftsOn y (uIcc a b)) : LiftsOn y (boxZ a b).set := by
  rwa [boxZ_set_k]

theorem integral_affine (h : LiftsOn y (uIcc (d+a*c) (d+b*c))) :
    ∫ᶻ t in a..b, c • y (d + t*c) = integralZ (boxZ (d+a*c) (d+b*c)) y := by
  rw [integralZ_smul,
    boxZ_eq_unitZ (lifts_box (h.comp (lifts_affine d c) (maps_affine d c))),
    boxZ_eq_unitZ (lifts_box h), smul_smul, Cart.content_k, Cart.content_k,
    add_sub_add_left_eq_sub, ← sub_mul, mul_comm c]
  have map (x y z : K) : Cart.boxMap x y z = x + (y-x)*z :=
    Cart.coord_boxMap x y z ()
  refine congrArg _ (integralZ_congr' fun x _ => congrArg y ?_)
  rw [map, map, add_sub_add_left_eq_sub, ← sub_mul, add_mul, add_assoc, mul_right_comm _ x]

theorem affine (h : SolvesZ F y I) (hm : MapsTo (fun t => d + t*c) J I) :
    SolvesZ (fun t x => c • F (d+t*c) x) (fun t => y (d+t*c)) J :=
  ⟨h.lifts.comp (lifts_affine d c) hm,
    (LiftsOn.const c).smul (h.lifts_rhs.comp (lifts_affine d c) hm), fun hs =>
      (h.sub (sub_affine hm hs)).trans
        (integral_affine (h.lifts_rhs.mono (sub_affine hm hs))).symm⟩

theorem flow_affine (h : FlowZ F y I) (hm : MapsTo (fun t => d + t*c) J I) :
    FlowZ (fun t x => c • F (d+t*c) x) (fun t => y (d+t*c)) J := by
  refine ⟨affine h.toSolvesZ hm, ?_⟩
  intro a b z hs hz ha
  by_cases hc : c = 0
  · subst c
    have h' := hz.sub (show uIcc a b ⊆ _ from .rfl)
    simp only [zero_smul, integralZ_zero, sub_eq_zero] at h'
    simpa only [h', mul_zero] using ha
  let k := -(d*c⁻¹)
  have cancel t : k + (d+t*c)*c⁻¹ = t := by
    rw [add_mul, mul_inv_cancel_right₀ hc]
    exact neg_add_cancel_left ..
  have m := maps_affine (a := d+a*c) (b := d+b*c) k c⁻¹
  rw [cancel,cancel] at m
  have hsol : SolvesZ F (fun t => z (k+t*c⁻¹)) (uIcc (d+a*c) (d+b*c)) := by
    refine (affine hz m).congr_field fun t _ => ?_
    have back : d + (k+t*c⁻¹)*c = t := by
      rw [add_mul, show k*c = -d by rw [show k = -(d*c⁻¹) from rfl, neg_mul, inv_mul_cancel_right₀ hc],
        inv_mul_cancel_right₀ hc, add_neg_cancel_left]
    rw [back, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hu := h.unique (sub_affine hm hs) hsol (by rw [cancel, ha])
  rwa [cancel] at hu

/-! ## Splitting -/

theorem lifts_split (hc : c ∈ I) (hl : LiftsOn y (I ∩ Iic c)) (hr : LiftsOn y (I ∩ Ici c)) :
    LiftsOn y I := by
  have l : MapsTo (fun t => min t c) I (I ∩ Iic c) := by
    intro t ht
    refine ⟨?_, min_le_right ..⟩
    dsimp only
    rcases le_total t c with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have r : MapsTo (fun t => max t c) I (I ∩ Ici c) := by
    intro t ht
    refine ⟨?_, le_max_right ..⟩
    dsimp only
    rcases le_total t c with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine (((hl.comp (.min .id (.const c)) l).add
    (hr.comp (.max .id (.const c)) r)).sub (.const (y c))).congr fun t _ => ?_
  dsimp only
  rcases le_total t c with h|h
  · rw [min_eq_left h, max_eq_right h, add_sub_cancel_right]
  · rw [min_eq_right h, max_eq_left h, add_sub_cancel_left]

theorem across (c : K) (P : K → K → Prop)
    (ht : ∀ a b, uIcc a c ⊆ I → uIcc c b ⊆ I → c ∈ uIcc a b → P a c → P c b → P a b)
    (hl : ∀ a b, uIcc a b ⊆ I ∩ Iic c → P a b)
    (hr : ∀ a b, uIcc a b ⊆ I ∩ Ici c → P a b)
    (hs : uIcc a b ⊆ I) : P a b := by
  have L {x y} (h : uIcc x y ⊆ I) (hx : x ≤ c) (hy : y ≤ c) : P x y :=
    hl x y (subset_inter h (ordConnected_Iic.uIcc_subset hx hy))
  have R {x y} (h : uIcc x y ⊆ I) (hx : c ≤ x) (hy : c ≤ y) : P x y :=
    hr x y (subset_inter h (ordConnected_Ici.uIcc_subset hx hy))
  by_cases hc : c ∈ uIcc a b
  · have h₁ := (uIcc_subset_uIcc_left hc).trans hs
    have h₂ := (uIcc_subset_uIcc_right hc).trans hs
    rcases mem_uIcc.mp hc with h|h
    · exact ht a b h₁ h₂ hc (L h₁ h.1 le_rfl) (R h₂ le_rfl h.2)
    · exact ht a b h₁ h₂ hc (R h₁ h.2 le_rfl) (L h₂ le_rfl h.1)
  rcases le_total a c with h|h
  · exact L hs h (le_of_not_ge fun h' => hc (mem_uIcc.mpr (.inl ⟨h,h'⟩)))
  · exact R hs h (le_of_not_ge fun h' => hc (mem_uIcc.mpr (.inr ⟨h',h⟩)))

theorem of_split (hl : SolvesZ F y (I ∩ Iic c)) (hr : SolvesZ F y (I ∩ Ici c))
    (hc : c ∈ I) : SolvesZ F y I := by
  have h := lifts_split hc hl.lifts_rhs hr.lifts_rhs
  refine ⟨lifts_split hc hl.lifts hr.lifts, h, fun hs => across c
    (fun a b => y b - y a = ∫ᶻ t in a..b, F t (y t)) ?_
    (fun _ _ => hl.sub) (fun _ _ => hr.sub) hs⟩
  intro a b h₁ h₂ _ e g
  rw [← boxZ_add_k (h.mono (union_subset h₁ h₂)), ← e, ← g, add_comm, sub_add_sub_cancel]

theorem flow_of_split (hl : FlowZ F y (I ∩ Iic c)) (hr : FlowZ F y (I ∩ Ici c))
    (hc : c ∈ I) : FlowZ F y I := by
  refine ⟨of_split hl.toSolvesZ hr.toSolvesZ hc, ?_⟩
  intro _ _ z hs
  refine across c (fun a b => SolvesZ F z (uIcc a b) → z a = y a → z b = y b)
    ?_ (fun _ _ => hl.unique) (fun _ _ => hr.unique) hs
  intro a b _ _ h e g hz ha
  exact g (hz.mono (uIcc_subset_uIcc_right h))
    (e (hz.mono (uIcc_subset_uIcc_left h)) ha)

/-! ## Exit test and uniqueness -/

theorem maps_unit (a b : K) :
    MapsTo (fun t => a + t*(b-a)) (uIcc 0 1) (uIcc a b) := by
  simpa using maps_affine (a := 0) (b := 1) a (b-a)

theorem first_exit {f : K → K} (hf : LiftsOn f (uIcc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ c ∈ uIcc a b, f c = 0 ∧ ∀ t ∈ uIcc a c, f t ≤ 0 := by
  have ex t (ht : t ∈ uIcc a b) := (compact_seg a t).exists_isMaxOn nonempty_uIcc
    (hf.mono (uIcc_subset_uIcc_left ht))
  choose! m hm mg using ex
  -- f(m(t)) the running maximum
  have lift : LiftsOn (fun t => f (m t)) (uIcc a b) := by
    refine LiftsOn.maxOn (f := fun t s => f (a+s*(t-a))) ?_ (compact_seg 0 1) ?_
    · exact hf.comp ((LiftsOn.const a).add
        (.mul (.snd .id) (.sub (.fst .id) (.const a))))
        fun p hp => uIcc_subset_uIcc_left hp.1 (maps_unit a p.1 hp.2)
    intro t ht
    obtain ⟨s,hs,e⟩ := intermediate_valueZ (a := (0 : K)) (b := 1)
      (lifts_affine a (t-a)) (y := m t) (by simpa using hm t ht)
    refine ⟨⟨s,hs,congrArg f e⟩, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact mg t ht (maps_unit a t hu)
  have ma : m a = a := by simpa using hm a left_mem_uIcc
  obtain ⟨t,ht,he⟩ := intermediate_valueZ lift (y := 0)
    (mem_uIcc.mpr (.inl ⟨by rwa [ma], hb.trans (mg b right_mem_uIcc right_mem_uIcc)⟩))
  have h := hm t ht
  exact ⟨m t, uIcc_subset_uIcc_left ht h, he, fun _ hx =>
    (mg t ht (uIcc_subset_uIcc_left h hx)).trans he.le⟩

theorem of_near (hy : SolvesZ F y I)
    (hu : ∀ a b, uIcc a b ⊆ I → ∃ r : K, 0 < r ∧
      ∀ c ∈ uIcc a b, ∀ z, SolvesZ F z (uIcc a c) → z a = y a →
        (∀ t ∈ uIcc a c, size (z t - y t) ≤ r) → z c = y c) :
    FlowZ F y I := by
  refine ⟨hy, ?_⟩
  intro a b z hs hz ha
  obtain ⟨r,hp,h⟩ := hu a b hs
  refine h b right_mem_uIcc z hz ha fun t ht => le_of_not_gt fun gt => ?_
  obtain ⟨c,hc,he,hm⟩ := first_exit
    ((((hz.lifts.sub (hy.lifts.mono hs)).post Cart.lifts_size).sub (.const r)).mono
      (uIcc_subset_uIcc_left ht))
    (by rw [ha, sub_self, Cart.size_zero]; exact sub_nonpos.mpr hp.le)
    (sub_nonneg.mpr gt.le)
  have hc' := uIcc_subset_uIcc_left ht hc
  have := h c hc' z (hz.mono (uIcc_subset_uIcc_left hc')) ha
    (fun x hx => sub_nonpos.mp (hm x hx))
  rw [this, sub_self, Cart.size_zero, sub_eq_zero] at he
  exact hp.ne he

theorem congr_field (hy : FlowZ F y I)
    (hu : ∀ a b, uIcc a b ⊆ I → ∃ r : K, 0 < r ∧
      ∀ t ∈ uIcc a b, ∀ x, size (x - y t) ≤ r → F t x = G t x) :
    FlowZ G y I := by
  refine of_near (hy.toSolvesZ.congr_field ?_) ?_
  · intro t ht
    obtain ⟨r,hp,h⟩ := hu t t (by simpa using ht)
    exact h t left_mem_uIcc _ (by rw [sub_self, Cart.size_zero]; exact hp.le)
  · intro a b hs
    obtain ⟨r,hp,h⟩ := hu a b hs
    refine ⟨r, hp, fun c hc z hz he hm => ?_⟩
    have sub := uIcc_subset_uIcc_left hc
    exact hy.unique (sub.trans hs) (hz.congr_field fun t ht =>
      (h t (sub ht) _ (hm t ht)).symm) he

theorem room_ball (hi : CompactZ I) {r : K → K}
    (hz : LiftsOn z I) (hy : LiftsOn y I) (hr : LiftsOn r I)
    (h : ∀ t ∈ I, size (y t - z t) < r t) :
    TubeRoomZ I (fun t => {x | size (x - z t) ≤ r t}) y := by
  by_cases he : I.Nonempty
  · obtain ⟨u,hu,hm⟩ := hi.exists_isMinOn he (hr.sub ((hy.sub hz).post Cart.lifts_size))
    refine ⟨_, sub_pos.mpr (h u hu), fun t ht x hx => ?_⟩
    change size (x-z t) ≤ r t
    rw [← sub_add_sub_cancel x (y t) (z t)]
    exact (Cart.size_add_le ..).trans (le_sub_iff_add_le.mp (hx.trans (hm ht)))
  · exact ⟨1,zero_lt_one, fun _ ht => (he ⟨_,ht⟩).elim⟩

theorem room_disc {p : ℝ} (h : ∀ t ∈ I, y t ∈ disc p (z t)) :
    TubeRoomZ I (fun t => disc p (z t)) y := by
  obtain ⟨q,hq⟩ := exists_gt p
  exact ⟨_, mon_pos q, fun t ht _ hx => disc_subset (h t ht)
    (mem_disc.mpr (Cart.high_size.mp
      (((Price.mon q).of_le (Cart.size_nonneg _) hx).high hq)))⟩

end

theorem basic [GenericTheory] [IntegrationTheory] : SolveAPI.Basic where
  hasDifZ := derivative
  of_hasDifZ := of_derivative
  of_sub := of_sub
  affine := affine
  flow_affine := flow_affine
  first_exit := first_exit
  of_near := of_near
  congr_field_near := congr_field
  of_split := of_split
  flow_of_split := flow_of_split
  room_ball h := room_ball h
  room_disc := room_disc

/-! ## Unsigned integrals -/

section
variable [Zoom] [GenericTheory] [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {I J : Set K} {a b : K} {y z : K → A} {F G : K → A → A}
variable {f L : K → K} {c d M : K}

/-- Accumulated (oriented). -/
def acc (a : K) (y : K → A) (b : K) : A := integralZ (boxZ a b) y

theorem acc_self (a : K) (y : K → A) : acc a y a = 0 := by
  rw [acc, integralZ_congr' (g := fun _ => y a)]
  · rw [integralZ_const, boxZ_mass_k, sub_self, zero_smul]
  · rw [boxZ_set_k, uIcc_self]
    exact fun _ h => congrArg y h

theorem lifts_acc (hi : I.OrdConnected) (ha : a ∈ I) (h : LiftsOn y I) :
    LiftsOn (acc a y) I :=
  liftsOn_boxZ (f := fun _ => y) (.const a) (show LiftsOn (fun t => t) I from .id)
    (h.comp (.snd .id) fun _ hp =>
      hi.uIcc_subset ha hp.1 ((boxZ_set_k ..).subset hp.2))

theorem add_acc (hi : I.OrdConnected) (h : LiftsOn y I)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    acc a y b + acc b y c = acc a y c :=
  boxZ_add_k (h.mono (union_subset (hi.uIcc_subset ha hb) (hi.uIcc_subset hb hc)))

theorem nonneg (hab : a ≤ b) (h : LiftsOn L (uIcc a b)) (p : ∀ t ∈ uIcc a b, 0 ≤ L t) :
    0 ≤ acc a L b := by
  let : (boxZ a b).Pos := boxZ_pos_of_le (fun _ => hab)
  exact integralZ_nonneg (lifts_box h).integrableZ (by rwa [boxZ_set_k])

theorem abs_acc (h : LiftsOn L (uIcc a b)) (p : ∀ t ∈ uIcc a b, 0 ≤ L t) :
    |acc a L b| = acc (min a b) L (max a b) := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab, abs_of_nonneg (nonneg hab h p)]
  · rw [uIcc_comm] at h p
    rw [min_eq_right hab, max_eq_left hab,
      show acc a L b = -acc b L a from boxZ_symm_k h, abs_neg, abs_of_nonneg (nonneg hab h p)]

theorem abs_acc_mono (h : LiftsOn L (uIcc a b)) (p : ∀ t ∈ uIcc a b, 0 ≤ L t)
    (hs : uIcc c d ⊆ uIcc a b) : |acc c L d| ≤ |acc a L b| := by
  have lo (a b : K) : min a b ∈ uIcc a b :=
    ⟨le_rfl,(min_le_left ..).trans (le_max_left ..)⟩
  have hi (a b : K) : max a b ∈ uIcc a b := ⟨(lo ..).2,le_rfl⟩
  have pos {x y} (hxy : x ≤ y) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) : 0 ≤ acc x L y :=
    nonneg hxy (h.mono (uIcc_subset_uIcc hx hy)) fun t ht =>
      p t (uIcc_subset_uIcc hx hy ht)
  have l := hs (lo c d)
  have r := hs (hi c d)
  rw [abs_acc h p, abs_acc (h.mono hs) (fun t ht => p t (hs ht)),
    ← add_acc ordConnected_uIcc h (lo ..) l (hi ..),
    ← add_acc ordConnected_uIcc h l r (hi ..)]
  exact (le_add_of_nonneg_right (pos r.2 r (hi ..))).trans
    (le_add_of_nonneg_left (pos l.1 (lo ..) l))

theorem growth_mono (h : LiftsOn L (uIcc a b)) (p : ∀ t ∈ uIcc a b, 0 ≤ L t)
    (hok : ExpOK |acc a L b|)
    (hs : uIcc c d ⊆ uIcc a b) : growthZ L c d ≤ growthZ L a b :=
  K.exp_le_exp hok (abs_acc_mono h p hs)

theorem acc_mul (a b c : K) (f : K → K) :
    acc a (fun t => c * f t) b = c * acc a f b :=
  integralZ_smul _ c f

theorem affine_abs (h : LiftsOn L (uIcc (d+a*c) (d+b*c))) :
    |acc a (fun t => |c| * L (d+t*c)) b| = |acc (d+a*c) L (d+b*c)| := by
  have e : acc a (fun t => c * L (d+t*c)) b = acc (d+a*c) L (d+b*c) := integral_affine h
  rw [← e, acc_mul, acc_mul, abs_mul, abs_abs, abs_mul]

theorem size_acc_le (hy : LiftsOn y (uIcc a b)) (hf : LiftsOn f (uIcc a b))
    (h : ∀ t ∈ uIcc a b, size (y t) ≤ f t) : size (acc a y b) ≤ |acc a f b| := by
  have forward {a b} (hab : a ≤ b)
      (hy : LiftsOn y (uIcc a b)) (hf : LiftsOn f (uIcc a b))
      (h : ∀ t ∈ uIcc a b, size (y t) ≤ f t) : size (acc a y b) ≤ |acc a f b| := by
    let : (boxZ a b).Pos := boxZ_pos_of_le (fun _ => hab)
    exact (size_integralZ_le_integralZ_size (lifts_box hy).integrableZ).trans
      ((integralZ_mono ((lifts_box hy).post Cart.lifts_size).integrableZ
          (lifts_box hf).integrableZ (by rwa [boxZ_set_k])).trans (le_abs_self _))
  rcases le_total a b with hab | hab
  · exact forward hab hy hf h
  · rw [uIcc_comm] at hy hf h
    rw [acc, acc, boxZ_symm_k hy, boxZ_symm_k hf, Cart.size_neg, abs_neg]
    exact forward hab hy hf h

/-! ## Gronwall -/

theorem end_le_start (hab : a ≤ b) (hf : LiftsOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d, HasDifZ f t 1 d ∧ d ≤ 0) : f b ≤ f a := by
  rcases hab.eq_or_lt with rfl|lt
  · exact le_rfl
  choose! d hd hp using h
  obtain ⟨t,ht,e⟩ := mean_valueZ lt hf hd
  exact sub_nonpos.mp (e.le.trans
    (mul_nonpos_of_nonpos_of_nonneg (hp _ ht) (sub_nonneg.mpr hab)))

variable [ElemTheory]

theorem gronwall_diff (hab : a ≤ b) (hf : LiftsOn f (Icc a b))
    (hl : LiftsOn L (Icc a b)) (p : ∀ t ∈ Icc a b, 0 ≤ L t)
    (hok : ExpOK |acc a L b|)
    (h : ∀ t ∈ Ioo a b, ∃ d, HasDifZ f t 1 d ∧ d ≤ L t * f t) :
    f b ≤ f a * growthZ L a b := by
  have ha := left_mem_Icc.mpr hab
  have pos {t} (ht : t ∈ Icc a b) : 0 ≤ acc a L t :=
    have hs := ordConnected_Icc.uIcc_subset ha ht
    nonneg ht.1 (hl.mono hs) (fun _ hx => p _ (hs hx))
  have ok t (ht : t ∈ Icc a b) : ExpOK (acc a L b - acc a L t) :=
    hok.of_le ((sub_le_self _ (pos ht)).trans (le_abs_self _))
  have mv : f b * K.exp (acc a L b - acc a L b) ≤ f a * K.exp (acc a L b - acc a L a) := by
    refine end_le_start hab (hf.mul (((LiftsOn.const (acc a L b)).sub
      (lifts_acc ordConnected_Icc ha hl)).exp ok)) fun t ht => ?_
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨d, hd, hle⟩ := h t ht
    have prim : HasDifZ (acc a L) t 1 (L t) :=
      hasDifZ_primitive hl (ordConnected_Icc.uIcc_subset ha ht') (near_inside ht)
    refine ⟨_, hd.mul (((HasDifZ.const _).sub prim).exp (ok t ht')), ?_⟩
    rw [zero_sub, mul_neg, mul_neg, ← sub_eq_add_neg,
      mul_comm _ (L t), ← mul_assoc, mul_comm (f t), ← sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (K.exp_nonneg (ok t ht'))
  rw [sub_self, K.exp_zero, mul_one, acc_self, sub_zero] at mv
  change f b ≤ f a * K.exp |acc a L b|
  rwa [abs_of_nonneg (pos (right_mem_Icc.mpr hab))]

theorem gronwall_forward (hab : a ≤ b)
    (hf : LiftsOn f (Icc a b)) (pf : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hl : LiftsOn L (Icc a b)) (p : ∀ t ∈ Icc a b, 0 ≤ L t)
    (hok : ExpOK |acc a L b|)
    (h : ∀ t ∈ Icc a b, f t ≤ M + |acc a (fun s => L s * f s) t|) :
    f b ≤ M * growthZ L a b := by
  let g := fun t => L t * f t
  have ha := left_mem_Icc.mpr hab
  have hg : LiftsOn g (Icc a b) := hl.mul hf
  have bound t (ht : t ∈ Icc a b) : f t ≤ M + acc a g t := by
    have hs := ordConnected_Icc.uIcc_subset ha ht
    have pos := nonneg ht.1 (hg.mono hs) (fun _ hx => mul_nonneg (p _ (hs hx)) (pf _ (hs hx)))
    rw [← abs_of_nonneg pos]
    exact h t ht
  apply (bound b (right_mem_Icc.mpr hab)).trans
  have gr := gronwall_diff hab ((LiftsOn.const M).add (lifts_acc ordConnected_Icc ha hg))
    hl p hok (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      refine ⟨_, (HasDifZ.const M).add
        (hasDifZ_primitive hg (ordConnected_Icc.uIcc_subset ha ht') (near_inside ht)), ?_⟩
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (bound t ht') (p t ht'))
  rwa [acc_self, add_zero] at gr

theorem gronwall (hf : LiftsOn f (uIcc a b)) (pf : ∀ t ∈ uIcc a b, 0 ≤ f t)
    (hl : LiftsOn L (uIcc a b)) (p : ∀ t ∈ uIcc a b, 0 ≤ L t)
    (hok : ExpOK |acc a L b|)
    (h : ∀ t ∈ uIcc a b, f t ≤ M + |acc a (fun s => L s * f s) t|) :
    f b ≤ M * growthZ L a b := by
  let L' t := |b-a| * L (a+t*(b-a))
  have map : MapsTo (fun t => a+t*(b-a)) (Icc 0 1) (uIcc a b) :=
    uIcc_of_le (zero_le_one (α := K)) ▸ maps_unit a b
  have mass : |acc 0 L' 1| = |acc a L b| := by
    unfold L'
    rw [affine_abs, zero_mul, add_zero, one_mul, add_sub_cancel]
    rwa [zero_mul, add_zero, one_mul, add_sub_cancel]
  have g := gronwall_forward (L := L') (M := M) zero_le_one
    (hf.comp (lifts_affine ..) map) (fun _ ht => pf _ (map ht))
    ((LiftsOn.const _).mul (hl.comp (lifts_affine ..) map))
    (fun _ ht => mul_nonneg (abs_nonneg _) (p _ (map ht))) (mass.symm ▸ hok) (fun t ht => by
      have lf := (hl.mul hf).mono (uIcc_subset_uIcc_left (map ht))
      have e := affine_abs (d := a) (a := 0) (b := t) (c := b-a) (L := fun s => L s * f s)
        (by rw [zero_mul, add_zero]; exact lf)
      simp only [L', mul_assoc]
      rw [e, zero_mul, add_zero]
      exact h _ (map ht))
  change f (a+1*(b-a)) ≤ M * K.exp |acc 0 L' 1| at g
  rw [one_mul, add_sub_cancel, mass] at g
  exact g

/-! ## Stability and uniqueness -/

theorem size_symm (x y : A) : size (x-y) = size (y-x) := by
  rw [← neg_sub y x, Cart.size_neg]

theorem lifts_defect {x : A} (hi : I.OrdConnected) (ha : a ∈ I)
    (hz : LiftsOn z I) (hz' : LiftsOn (fun t => F t (z t)) I) :
    LiftsOn (defectZ F a x z) I :=
  (hz.sub (.const x)).sub (lifts_acc hi ha hz')

theorem identity (hy : SolvesZ F y I) (hs : uIcc a b ⊆ I) (z : K → A) :
    defectZ F a (y a) z b + (y b - z b) =
      acc a (fun s => F s (y s) - F s (z s)) b := by
  rw [defectZ, acc, integralZ_sub, ← hy.sub hs]
  rw [sub_add_eq_add_sub, add_comm (z b - y a), sub_add_sub_cancel]

theorem le_defect (hy : SolvesZ F y (uIcc a b))
    (hz : LiftsOn z (uIcc a b)) (hz' : LiftsOn (fun t => F t (z t)) (uIcc a b))
    (hl : LiftsOn L (uIcc a b)) (p : ∀ t ∈ uIcc a b, 0 ≤ L t)
    (hok : ExpOK |acc a L b|)
    (h : ∀ t ∈ uIcc a b, size (F t (y t) - F t (z t)) ≤ L t * size (y t - z t))
    (hm : ∀ t ∈ uIcc a b, size (defectZ F a (y a) z t) ≤ M) :
    size (y b - z b) ≤ M * growthZ L a b := by
  have lf := (hy.lifts.sub hz).post Cart.lifts_size
  refine gronwall lf (fun _ _ => Cart.size_nonneg _) hl p hok fun t ht => ?_
  have hs := uIcc_subset_uIcc_left ht
  have e := identity hy hs z
  have he := Cart.size_add_le (-(defectZ F a (y a) z t))
    (acc a (fun s => F s (y s) - F s (z s)) t)
  rw [Cart.size_neg, ← e, neg_add_cancel_left, e] at he
  exact he.trans (add_le_add (hm t ht) (size_acc_le
    ((hy.lifts_rhs.sub hz').mono hs) ((hl.mul lf).mono hs) (fun s h' => h s (hs h'))))

theorem le_initial (hy : SolvesZ F y (uIcc a b)) (hz : SolvesZ F z (uIcc a b))
    (hl : LiftsOn L (uIcc a b)) (p : ∀ t ∈ uIcc a b, 0 ≤ L t)
    (hok : ExpOK |acc a L b|)
    (h : ∀ t ∈ uIcc a b, size (F t (y t) - F t (z t)) ≤ L t * size (y t - z t)) :
    size (y b - z b) ≤ size (y a - z a) * growthZ L a b := by
  refine le_defect hy hz.lifts hz.lifts_rhs hl p hok h fun t ht => ?_
  rw [defectZ, ← hz.sub (uIcc_subset_uIcc_left ht), sub_sub_sub_cancel_left, size_symm]

variable {D : K → Set A}

theorem flow_of_solves (h : FlowLipZ F I D L) (hy : SolvesZ F y I)
    (hd : ∀ a b, uIcc a b ⊆ I → TubeRoomZ (uIcc a b) D y) : FlowZ F y I := by
  refine of_near hy fun a b hs => ?_
  obtain ⟨r,hp,hr⟩ := hd a b hs
  refine ⟨r,hp, fun c hc z hz he hm => ?_⟩
  have hs' := uIcc_subset_uIcc_left hc
  have sub := hs'.trans hs
  have cmp := le_initial hz (hy.mono sub) (h.liftsL.mono sub)
    (fun _ ht => h.nonneg _ (sub ht)) (h.expOK sub)
    (fun t ht => h.lip t (sub ht) _ (hr t (hs' ht) _ (hm t ht)) _
      (hr t (hs' ht) _ (by rw [sub_self, Cart.size_zero]; exact hp.le)))
  rw [he, sub_self, Cart.size_zero, zero_mul] at cmp
  exact sub_eq_zero.mp (Cart.size_eq_zero.mp (cmp.antisymm (Cart.size_nonneg _)))

theorem peak {y : K → A} (h : LiftsOn y (uIcc a b)) :
    ∃ s ∈ uIcc a b, ∀ t ∈ uIcc a b, size (y t) ≤ size (y s) := by
  obtain ⟨s,hs,hm⟩ := (compact_seg a b).exists_isMaxOn nonempty_uIcc (h.post Cart.lifts_size)
  exact ⟨s, hs, fun _ ht => hm ht⟩

theorem cost_growth {x : A} {p : ℝ} (h : FlowSoftZ F I D L)
    (hs : uIcc a b ⊆ I) (hp : Price p x) :
    Price p (size x * growthZ L a b) := by
  simpa only [add_zero] using (Cart.price_size.mpr hp).mul (h.price_growth hs)

theorem price_defect {p : ℝ} (h : FlowSoftZ F I D L)
    (hi : I.OrdConnected) (ha : a ∈ I)
    (hy : SolvesZ F y I) (my : ∀ t ∈ I, y t ∈ D t)
    (hz : LiftsOn z I) (mz : ∀ t ∈ I, z t ∈ D t) :
    (∀ t ∈ I, Price p (defectZ F a (y a) z t)) ↔
      ∀ t ∈ I, Price p (y t - z t) := by
  have hz' := h.lifts_rhs hz mz
  have lip t (ht : t ∈ I) := h.lip t ht _ (my t ht) _ (mz t ht)
  constructor
  · intro hp b hb
    have hs := hi.uIcc_subset ha hb
    obtain ⟨s,hs',hm⟩ := peak ((lifts_defect (x := y a) hi ha hz hz').mono hs)
    have bound := le_defect (hy.mono hs) (hz.mono hs) (hz'.mono hs)
      (h.liftsL.mono hs) (fun t ht => h.nonneg t (hs ht)) (h.expOK hs)
      (fun t ht => lip t (hs ht)) hm
    exact Cart.price_size.mp ((cost_growth h hs (hp s (hs hs'))).of_le
      (Cart.size_nonneg _) bound)
  · intro hp b hb
    have hs := hi.uIcc_subset ha hb
    obtain ⟨s,hs',hm⟩ := peak ((hy.lifts.sub hz).mono hs)
    rw [eq_sub_iff_add_eq.mpr (identity hy hs z)]
    refine Price.sub (Cart.price_size.mp ((cost_growth h hs (hp s (hs hs'))).of_le
      (Cart.size_nonneg _) ?_)) (hp b hb)
    have bound := size_acc_le ((hy.lifts_rhs.sub hz').mono hs)
      ((LiftsOn.const (size (y s - z s))).mul (h.liftsL.mono hs)) fun t ht =>
        (lip t (hs ht)).trans ((mul_le_mul_of_nonneg_left (hm t ht)
          (h.nonneg t (hs ht))).trans (mul_comm ..).le)
    rw [acc_mul, abs_mul, abs_of_nonneg (Cart.size_nonneg ..)] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (K.add_one_le_exp (h.expOK hs)))
      (Cart.size_nonneg _))

end

theorem stability [GenericTheory] [IntegrationTheory] [ElemTheory] : SolveAPI.Gronwall where
  gronwallZ := gronwall
  growthZ_mono := growth_mono
  le_defect := le_defect
  le_initial := le_initial
  price_defect_iff := price_defect
  flow_of_solves := flow_of_solves
  gronwallZ_diff := gronwall_diff
  abs_int_mono := abs_acc_mono

/-! ## IVPs -/

section
variable [SolveAPI.Peano] [ElemTheory]
variable [Zoom] [GenericTheory] [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {I J : Set K} {a b : K} {y z : K → A} {F G : K → A → A}
variable {D : K → Set A} {L : K → K} {c : K → A} {x : A}

theorem room_sub (hd : TubeRoomZ I D y) (hs : J ⊆ I) :
    TubeRoomZ J D y :=
  let ⟨r,p,h⟩ := hd
  ⟨r,p,fun t ht => h t (hs ht)⟩

theorem room_union (hi : TubeRoomZ I D y) (hj : TubeRoomZ J D y) :
    TubeRoomZ (I ∪ J) D y :=
  let ⟨r,p,h⟩ := hi
  let ⟨r',p',h'⟩ := hj
  ⟨min r r', lt_min p p', fun t ht x hx => ht.elim
    (fun h₁ => h t h₁ x (hx.trans (min_le_left ..)))
    (fun h₁ => h' t h₁ x (hx.trans (min_le_right ..)))⟩

/-- Sew solutions on the segments from a base point into one on the
full interval, retaining an arbitrary endpoint property. Use the uniform
renderer to lift on the whole interval, even if no compactness there. -/
theorem sew (h : FlowLipZ F I D L) (hi : I.OrdConnected) (ha : a ∈ I)
    (P : K → A → Prop)
    (ex : ∀ b ∈ I, ∃ z, SolvesZ F z (uIcc a b) ∧ z a = x ∧
      TubeRoomZ (uIcc a b) D z ∧ P b (z b)) :
    FlowZ F (flowZ F a x) I ∧ ∀ t ∈ I, P t (flowZ F a x t) := by
  let y := flowZ F a x
  have seg b (hb : b ∈ I) :
      FlowZ F y (uIcc a b) ∧ TubeRoomZ (uIcc a b) D y ∧ P b (y b) := by
    obtain ⟨z,hz,e,hd,hp⟩ := ex b hb
    have f := flow_of_solves (h.restrict_time (hi.uIcc_subset ha hb)) hz
      (fun _ _ hs => room_sub hd hs)
    have eq : EqOn y z (uIcc a b) := by
      unfold y
      rw [← e]
      exact f.eqOn ordConnected_uIcc left_mem_uIcc
    obtain ⟨r,p,g⟩ := hd
    exact ⟨f.congr eq.symm, ⟨r,p,fun t ht => by rw [eq ht]; exact g t ht⟩,
      (eq right_mem_uIcc).symm ▸ hp⟩
  have m t (ht : t ∈ I) : y t ∈ D t := by
    obtain ⟨r,p,g⟩ := (seg t ht).2.1
    exact g t right_mem_uIcc _ (by rw [sub_self, Cart.size_zero]; exact p.le)
  have ly : LiftsOn y I := liftsOn_flowZ (F := fun _ => F) (D := fun _ => D)
    (y := fun _ => y) (a := fun _ => a) (b := fun t => t)
    (fun t ht => (seg t ht).1)
    (h.lifts.comp (.snd .id) fun _ hp =>
      ⟨hi.uIcc_subset ha hp.1 hp.2.1, hp.2.2⟩)
    (fun t ht => (seg t ht).2.1) (.const _) (.const _) .id
  have s := of_sub hi ha ly (h.lifts_rhs ly m) (fun t ht => (seg t ht).1.sub .rfl)
  refine ⟨flow_of_solves h s ?_, fun t ht => (seg t ht).2.2⟩
  intro b c hs
  have d := (seg b (hs left_mem_uIcc)).2.1
  rw [uIcc_comm] at d
  exact room_sub (room_union d (seg c (hs right_mem_uIcc)).2.1)
    uIcc_subset_uIcc_union_uIcc

/-- Construct solutions on each prefix by Peano in a ball. -/
theorem sew_ball (h : FlowLipZ F I D L) (hi : I.OrdConnected) (ha : a ∈ I)
    (P : K → A → Prop) (hc : LiftsOn c I)
    (radius : ∀ b ∈ I, ∃ r : K → K, LiftsOn r (uIcc a b) ∧
      (∀ t ∈ uIcc a b, ∀ z, size (z - c t) ≤ r t → z ∈ D t) ∧
      (∀ t ∈ uIcc a b, ∀ s ∈ uIcc a t, size (defectZ F a x c s) * growthZ L a t < r t) ∧
      ∀ z, size (z - c b) < r b → P b z) :
    FlowZ F (flowZ F a x) I ∧ ∀ t ∈ I, P t (flowZ F a x t) := by
  let := stability
  refine sew h hi ha P fun b hb => ?_
  obtain ⟨r,hr,m,hh,hp⟩ := radius b hb
  have hs := hi.uIcc_subset ha hb
  have pos t (ht : t ∈ uIcc a b) : 0 < r t :=
    (mul_nonneg (Cart.size_nonneg _) (zero_le_one.trans
      (h.one_le_growth (hi.uIcc_subset ha (hs ht))))).trans_lt (hh t ht t right_mem_uIcc)
  have mc t (ht : t ∈ uIcc a b) := m t ht (c t) (by
    rw [sub_self, Cart.size_zero]; exact (pos t ht).le)
  have ld := lifts_defect (x := x) ordConnected_uIcc left_mem_uIcc (hc.mono hs)
    ((h.restrict_time hs).lifts_rhs (hc.mono hs) mc)
  have start : size (x - c a) < r a := by
    have e : defectZ F a x c a = c a - x := by
      rw [defectZ, ← acc, acc_self, sub_zero]
    have g := h.one_le_growth (hi.uIcc_subset ha ha)
    have := hh a left_mem_uIcc a left_mem_uIcc
    rw [e,size_symm] at this
    exact (le_mul_of_one_le_right (Cart.size_nonneg _) g).trans_lt this
  obtain ⟨z,hz,e,g⟩ := exists_solvesZ (F := F) (hc.mono hs) hr pos
    (h.lifts.mono fun _ ht => ⟨hs ht.1,m _ ht.1 _ ht.2⟩)
    start (fun t ht y hy he hm => by
      have sub := uIcc_subset_uIcc_left ht
      obtain ⟨s,hss,g⟩ := peak (ld.mono sub)
      refine lt_of_le_of_lt ?_ (hh t ht s hss)
      exact (h.restrict_time (sub.trans hs)).bound hy
        (fun u hu => m u (sub hu) _ (hm u hu)) (hc.mono (sub.trans hs))
        (fun u hu => mc u (sub hu)) .rfl (by rwa [he]))
  obtain ⟨d,p,q⟩ := room_ball (compact_seg a b) (hc.mono hs) hz.lifts hr g
  exact ⟨z,hz,e,⟨d,p,fun t ht v hv => m t ht v (q t ht v hv)⟩,
    hp _ (g b right_mem_uIcc)⟩

theorem ivp_ball {r : K → K}
    (h : FlowLipZ F I (fun t => {z | size (z - c t) ≤ r t}) L)
    (hi : I.OrdConnected) (ha : a ∈ I) (hc : LiftsOn c I) (hr : LiftsOn r I)
    (hh : ∀ b ∈ I, ∀ t ∈ uIcc a b, size (defectZ F a x c t) * growthZ L a b < r b) :
    FlowZ F (flowZ F a x) I ∧ ∀ t ∈ I, size (flowZ F a x t - c t) < r t :=
  sew_ball h hi ha (fun t z => size (z - c t) < r t) hc fun _ hb =>
    have hs := hi.uIcc_subset ha hb
    ⟨r,hr.mono hs,fun _ _ _ e => e,fun t ht => hh t (hs ht),fun _ e => e⟩

/-- Use one sufficiently large ball per segment. -/
theorem sew_inside (h : FlowLipZ F I D L) (hi : I.OrdConnected) (ha : a ∈ I)
    (hc : LiftsOn c I) (mc : ∀ t ∈ I, c t ∈ D t)
    (margin : ∀ b ∈ I, ∀ s ∈ I, ∃ r, size (defectZ F a x c s) * growthZ L a b < r ∧
      ∀ t, ∀ z, size (z - c t) ≤ r → z ∈ D t) :
    FlowZ F (flowZ F a x) I ∧ ∀ t ∈ I, flowZ F a x t ∈ D t := by
  refine sew_ball h hi ha (fun t z => z ∈ D t) hc fun b hb => ?_
  have hs := hi.uIcc_subset ha hb
  obtain ⟨s,hss,g⟩ := peak ((lifts_defect (x := x) hi ha hc (h.lifts_rhs hc mc)).mono hs)
  obtain ⟨r,p,m⟩ := margin b hb s (hs hss)
  refine ⟨fun _ => r, .const _, fun t _ => m t, ?_, fun z hz => m b z hz.le⟩
  intro t ht u hu
  have sub := uIcc_subset_uIcc_left ht
  exact (mul_le_mul (g u (sub hu))
    (growth_mono (h.liftsL.mono hs) (fun t ht => h.nonneg t (hs ht)) (h.expOK hs) sub)
    (zero_le_one.trans (h.one_le_growth (sub.trans hs))) (Cart.size_nonneg _)).trans_lt p

theorem ivp_all (h : FlowLipZ F I (fun _ => univ) L) (hi : I.OrdConnected) (ha : a ∈ I)
    (x : A) : FlowZ F (flowZ F a x) I :=
  (sew_inside h hi ha (.const x) (fun _ _ => mem_univ _)
    (fun _ _ _ _ => ⟨_, lt_add_one _, fun _ _ _ => mem_univ _⟩)).1

theorem ivp_disc {d : ℝ} (h : FlowSoftZ F I (fun t => disc d (c t)) L)
    (hi : I.OrdConnected) (ha : a ∈ I) (hc : LiftsOn c I)
    (hp : ∀ t ∈ I, High d (defectZ F a x c t)) :
    FlowZ F (flowZ F a x) I ∧ ∀ t ∈ I, flowZ F a x t ∈ disc d (c t) := by
  refine sew_inside h.toFlowLipZ hi ha hc (fun _ _ => mem_disc_self) fun b hb s hs => ?_
  obtain ⟨p,hp',g⟩ := hp s hs
  obtain ⟨q,l,r⟩ := exists_between hp'
  exact ⟨mon q, (le_abs_self _).trans_lt
    (((cost_growth h (hi.uIcc_subset ha hb) g).high r).abs_lt_mon),
    fun _ _ hz => mem_disc.mpr (Cart.high_size.mp
      (((Price.mon q).of_le (Cart.size_nonneg _) hz).high l))⟩

end

theorem ivp [SolveAPI.Peano] [GenericTheory] [IntegrationTheory] [ElemTheory] :
    SolveAPI.IVP where
  ivp_ball := ivp_ball
  ivp := ivp_all
  ivp_disc := ivp_disc

/-! ## Analyticity -/

section
variable [ArcTheory] [ElemTheory]
variable [Zoom] [GenericTheory] [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem arc {F : K → K → A → A} {y c : K → K → A} {a b : K} {d : ℝ}
    (hy : ∀ p ∈ delta, SolvesZ (F p) (y p) (uIcc a b))
    (h : ∀ p ∈ delta, ∃ L, FlowSoftZ (F p) (uIcc a b) (fun t => disc d (c p t)) L)
    (hc : ∀ p ∈ delta, LiftsOn (c p) (uIcc a b))
    (my : ∀ p ∈ delta, ∀ t ∈ uIcc a b, y p t ∈ disc d (c p t))
    (ac : ∀ t ∈ uIcc a b, Arc (fun p => c p t))
    (hf : ∀ t ∈ uIcc a b, ∀ z, Arc z → (∀ p ∈ delta, z p ∈ disc d (c p t)) →
      Arc (fun p => F p t (z p)))
    (ha : Arc (fun p => y p a)) : Arc (fun p => y p b) := by
  choose L h using h
  -- Trial arcs, allowed corrections, residual probes
  let trial (z : K → K → A) :=
    (∀ t ∈ uIcc a b, Arc (fun p => z p t)) ∧
    (∀ p ∈ delta, LiftsOn (z p) (uIcc a b)) ∧
      ∀ p ∈ delta, ∀ t ∈ uIcc a b, z p t ∈ disc d (c p t)
  let directions := {v : K → A | LiftsOn v (uIcc a b) ∧ ∀ t ∈ uIcc a b, Price d (v t)}
  let probe (t : uIcc a b) (p : K) (z : K → A) :=
    defectZ (F p) a (y p a) z t
  have hprice z (hz : trial z) p (hp : p ∈ delta) q :=
    price_defect (p := q) (h p hp) ordConnected_uIcc left_mem_uIcc
      (hy p hp) (my p hp) (hz.2.1 p hp) (hz.2.2 p hp)
  have implicit : ArcImplicitZ y directions trial probe (fun _ => d) := {
    seed := ⟨fun p => c p + (y 0 - c 0), ⟨
      fun t ht => (ac t ht).add (.const _),
      fun p hp => (hc p hp).add ((hy 0 zero_mem_delta).lifts.sub (hc 0 zero_mem_delta)),
      fun _ _ t ht => add_mem_disc (my 0 zero_mem_delta t ht)⟩, add_sub_cancel ..⟩
    step := by
      intro z hz v hv u hu mu _
      refine ⟨fun t ht => (hz.1 t ht).add (hu.smul (.const _)),
        fun p hp => (hz.2.1 p hp).add (.smul (.const _) hv.1),
        fun p hp t ht => disc_subset (hz.2.2 p hp t ht) (add_mem_disc ?_)⟩
      change High d (u p • v t)
      simpa only [zero_add] using (mem_delta.mp (mu hp)).smul_price (hv.2 t ht)
    solution t p hp := (hy p hp).defect (uIcc_subset_uIcc_left t.property)
    residual z hz t := by
      have hs := uIcc_subset_uIcc_left t.property
      refine ((hz.1 _ t.property).sub ha).sub
        (arc_integralZ_finite (f := fun p s => F p s (z p s)) ?_ ?_)
      · rw [boxZ_set_k]
        exact fun s ht => hf s (hs ht) _ (hz.1 s (hs ht)) (fun p hp => hz.2.2 p hp s (hs ht))
      · exact fun p hp => lifts_box (((h p hp).lifts_rhs (hz.2.1 p hp) (hz.2.2 p hp)).mono hs)
    price z hz t p hp := (hprice z hz p hp d).mpr
      (fun s ht => (mem_disc.mp ((disc_eq (hz.2.2 p hp s ht)).symm.subset (my p hp s ht))).price)
      _ t.property
    inverse z hz p hp q _ hr := by
      refine ⟨.smul (.const _) ((hy p hp).lifts.sub (hz.2.1 p hp)), fun t ht => ?_⟩
      have g := (Price.mon (-q)).smul
        ((hprice z hz p hp (d+q)).mp (fun s hs => hr ⟨s,hs⟩) t ht)
      rw [add_comm d, neg_add_cancel_left] at g
      exact g
  }
  exact implicit.arc_linear (LinearMap.proj b) (fun _ hz => hz.1 b right_mem_uIcc)
    (fun _ hv => hv.2 b right_mem_uIcc)

theorem soft_affine {F : K → A → A} {I J : Set K} {D : K → Set A} {L : K → K} {d c : K}
    (h : FlowSoftZ F I D L) (m : MapsTo (fun t => d+t*c) J I) :
    FlowSoftZ (fun t x => c • F (d+t*c) x) J (fun t => D (d+t*c))
      (fun t => |c| * L (d+t*c)) where
  lifts := (LiftsOn.const c).smul (h.lifts.comp
    (.pair (.add (.const d) (.mul (.fst .id) (.const c))) (.snd .id))
    (fun _ hp => ⟨m hp.1,hp.2⟩))
  lip t ht x hx y hy := by
    rw [← smul_sub, Cart.size_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip _ (m ht) _ hx _ hy) (abs_nonneg _)
  liftsL := (LiftsOn.const _).mul (h.liftsL.comp (lifts_affine d c) m)
  nonneg _ ht := mul_nonneg (abs_nonneg _) (h.nonneg _ (m ht))
  expOK hs := by
    have sub := sub_affine m hs
    rw [← acc, affine_abs (h.liftsL.mono sub)]
    exact h.expOK sub
  price_growth hs := by
    have sub := sub_affine m hs
    rw [growthZ, ← acc, affine_abs (h.liftsL.mono sub)]
    exact h.price_growth sub

theorem moving {F : K → K → A → A} {y c : K → K → A} {a b : K → K} {d : ℝ}
    (hy : ∀ p ∈ delta, SolvesZ (F p) (y p) (uIcc (a p) (b p)))
    (h : ∀ p ∈ delta, ∃ L, FlowSoftZ (F p) (uIcc (a p) (b p)) (fun t => disc d (c p t)) L)
    (hc : ∀ p ∈ delta, LiftsOn (c p) (uIcc (a p) (b p)))
    (my : ∀ p ∈ delta, ∀ t ∈ uIcc (a p) (b p), y p t ∈ disc d (c p t))
    (ac : ∀ u ∈ Icc (0 : K) 1, Arc (fun p => c p (a p + u * (b p - a p))))
    (hf : ∀ u ∈ Icc (0 : K) 1, ∀ z, Arc z →
      (∀ p ∈ delta, z p ∈ disc d (c p (a p + u * (b p - a p)))) →
      Arc (fun p => (b p - a p) • F p (a p + u * (b p - a p)) (z p)))
    (ha : Arc (fun p => y p (a p))) : Arc (fun p => y p (b p)) := by
  choose L h using h
  rw [← uIcc_of_le (zero_le_one (α := K))] at ac hf
  have m p := maps_unit (a p) (b p)
  have g := arc
    (c := fun p t => c p (a p+t*(b p-a p)))
    (fun p hp => affine (hy p hp) (m p))
    (fun p hp => ⟨_,soft_affine (h p hp) (m p)⟩)
    (fun p hp => (hc p hp).comp (lifts_affine ..) (m p))
    (fun p hp _ ht => my p hp _ (m p ht))
    ac hf (by simpa using ha)
  simpa using g

theorem hol {F : K → A → A} {y c : K → A} {L : K → K} {I : Set K} {d : ℝ}
    (h : FlowSoftZ F I (fun t => disc d (c t)) L) (hi : I.OrdConnected)
    (hy : SolvesZ F y I) (my : ∀ t ∈ I, y t ∈ disc d (c t))
    (hc : LiftsOn c I) (ac : Hol c I)
    (hf : Hol (Function.uncurry F) (tubeZ I (fun t => disc d (c t)))) :
    Hol y I := by
  intro b hb mb
  have sub p hp := hi.uIcc_subset (mb zero_mem_delta) (@mb p hp)
  have g (u : K) := (Arc.const (b 0)).add ((Arc.const u).mul (hb.sub (.const (b 0))))
  have map u (hu : u ∈ Icc (0 : K) 1) : MapsTo (fun p => b 0+u*(b p-b 0)) delta I :=
    fun p hp => sub p hp (maps_unit _ _ (by rwa [uIcc_of_le zero_le_one]))
  exact moving (F := fun _ => F) (y := fun _ => y) (c := fun _ => c) (a := fun _ => b 0)
    (fun p hp => hy.mono (sub p hp))
    (fun p hp => ⟨_, h.restrict_time (sub p hp)⟩)
    (fun p hp => hc.mono (sub p hp))
    (fun p hp _ ht => my _ (sub p hp ht))
    (fun u hu => ac (g u) (map u hu))
    (fun u hu _ az mz => (hb.sub (.const _)).smul
      (hf ((g u).pair az) (fun p hp => ⟨map u hu hp, mz p hp⟩)))
    (.const _)

theorem lift_dif {y : K → K → A} {z : K → A} {p v a b : K}
    (h : ∀ q ∈ delta, LiftsOn (y q) (uIcc a b))
    (ay : ∀ t ∈ uIcc a b, Arc (fun q => y q t)) (hp : p ∈ delta)
    (dy : ∀ t ∈ uIcc a b, HasDifZ (fun q => y q t) p v (z t)) :
    LiftsOn z (uIcc a b) := by
  have g := (integrableZ_difZ_arc (μ := boxZ a b) (f := y) v
    (by rwa [boxZ_set_k]) (fun q hq => (lifts_box (h q hq)).integrableZ) hp).lifts
  rw [boxZ_set_k] at g
  exact g.congr fun t ht => (dy t ht).difZ

theorem variation {F : K → K → A → A} {y : K → K → A} {a b : K}
    {G : K → A → A} {z : K → A} {p v : K}
    (h : ∀ q ∈ delta, SolvesZ (F q) (y q) (uIcc a b))
    (ay : ∀ t ∈ uIcc a b, Arc (fun q => y q t))
    (af : ∀ t ∈ uIcc a b, Arc (fun q => F q t (y q t)))
    (hp : p ∈ delta)
    (dy : ∀ t ∈ uIcc a b, HasDifZ (fun q => y q t) p v (z t))
    (df : ∀ t ∈ uIcc a b, HasDifZ (fun q => F q t (y q t)) p v (G t (z t))) :
    SolvesZ G z (uIcc a b) := by
  refine ⟨lift_dif (fun q hq => (h q hq).lifts) ay hp dy,
    lift_dif (fun q hq => (h q hq).lifts_rhs) af hp df, ?_⟩
  intro s t hs
  have left := (dy t (hs right_mem_uIcc)).sub (dy s (hs left_mem_uIcc))
  have right := hasDifZ_integralZ_arc (μ := boxZ s t) (f := fun q x => F q x (y q x)) v
    (by rw [boxZ_set_k]; exact fun x hx => af x (hs hx))
    (fun q hq => (lifts_box ((h q hq).lifts_rhs.mono hs)).integrableZ) hp
  have e := (right.congr (g := fun q => y q t - y q s) (Filter.mem_of_superset
    (mem_nhdsZ.mpr (WideZ.delta.near hp)) (fun q hq => ((h q hq).sub hs).symm))).difZ
  refine left.difZ.symm.trans (e.trans (integralZ_congr' ?_))
  rw [boxZ_set_k]
  exact fun x hx => (df x (hs hx)).difZ

end

theorem analytic [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory] :
    SolveAPI.Analytic where
  arc_solution := arc
  arc_solution_moving := moving
  hol_solution := hol
  solvesZ_variation := variation

/-! ## Euler paths -/

namespace Euler

/-! First, deterministic facts about the time grid and a scalar walk on it. -/

def T (s h : ℝ) (i : ℕ) := s + i * h

theorem step (s h : ℝ) (i : ℕ) : T s h (i+1) - T s h i = h := by
  rw [T, T, add_sub_add_left_eq_sub, Nat.cast_add_one, add_mul, add_sub_cancel_left, one_mul]

theorem secant_aux (s h : ℝ) (f g : ℕ → ℝ) (i j : ℕ)
    (eq : ∀ i, f (i+1) - f i = h * g i) :
    ∃ k ∈ uIcc i j, |f j - f i| ≤ |T s h j - T s h i| * |g k| := by
  have forward (i j) (he : i ≤ j) : ∃ k ∈ uIcc i j,
      |f j - f i| ≤ |T s h j - T s h i| * |g k| := by
    obtain ⟨k,hk,p⟩ := (Finset.Icc i j).exists_max_image (fun k => |g k|)
      ⟨i,Finset.mem_Icc.mpr ⟨le_rfl,he⟩⟩
    rw [uIcc_of_le he]
    refine ⟨k, Finset.mem_Icc.mp hk, ?_⟩
    have e : ∑ l ∈ Finset.Ico i j, (f (l+1)-f l) = f j - f i := by
      rw [Finset.sum_Ico_eq_sub _ he, Finset.sum_range_sub, Finset.sum_range_sub,
        sub_sub_sub_cancel_right]
    rw [← e]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g := fun _ => |h| * |g k|)
      fun l hl => ?_).trans (le_of_eq ?_))
    · rw [eq, abs_mul]
      exact mul_le_mul_of_nonneg_left (p l (Finset.Ico_subset_Icc_self hl)) (abs_nonneg _)
    · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, T, T,
        add_sub_add_left_eq_sub, ← sub_mul, ← Nat.cast_sub he, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ ↑(j - i) from Nat.cast_nonneg _), mul_assoc]
  rcases le_total i j with he | he
  · exact forward i j he
  · rw [uIcc_comm, abs_sub_comm, abs_sub_comm (T ..)]
    exact forward j i he

theorem secant_raw (s h : ℝ) (f g : ℕ → ℝ) (i j : ℕ) (d : ℝ)
    (eq : ∀ i, f (i+1) - f i = h * g i) :
    ∃ k ∈ uIcc i j,
      |f j - f i - (T s h j - T s h i) * d| ≤ |T s h j - T s h i| * |g k - d| := by
  rw [sub_mul, sub_sub_sub_comm]
  exact secant_aux s h (fun i => f i - T s h i * d) (fun i => g i - d) i j
    fun l => by rw [sub_sub_sub_comm, eq, ← sub_mul, step, mul_sub]

theorem between (s h : ℝ) {i j k : ℕ} (hk : k ∈ uIcc i j) :
    T s h k ∈ uIcc (T s h i) (T s h j) := by
  rcases le_total 0 h with hp|hp
  · exact Monotone.mapsTo_uIcc (f := T s h) (fun _ _ he =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hp)) hk
  · exact Antitone.mapsTo_uIcc (f := T s h) (fun _ _ he =>
      add_le_add le_rfl (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr he) hp)) hk

theorem net (s h : ℝ) (m : ℕ) (z : ℝ) (hz : z ∈ uIcc (T s h 0) (T s h m)) :
    ∃ i ≤ m, |T s h i - z| ≤ |h| := by
  induction m with
  | zero =>
    rw [uIcc_self, mem_singleton_iff] at hz
    exact ⟨0,le_rfl, by rw [hz, sub_self, abs_zero]; exact abs_nonneg _⟩
  | succ m ih =>
    rcases uIcc_subset_uIcc_union_uIcc (b := T s h m) hz with hz|hz
    · obtain ⟨i,p,q⟩ := ih hz
      exact ⟨i,p.trans (Nat.le_succ _),q⟩
    · exact ⟨m+1,le_rfl,
        (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_right hz)).trans
          (by rw [step])⟩

def clip {α : Type} [LinearOrder α] (l r z : α) :=
  min (max z (min l r)) (max l r)

theorem net' (s h : ℝ) (m : ℕ) (z : ℝ) :
    ∃ i ≤ m, |T s h i - clip (T s h 0) (T s h m) z| ≤ |h| :=
  net s h m _ ⟨le_min (le_max_right ..) ((min_le_left ..).trans (le_max_left ..)),
    min_le_right ..⟩

def snap (s h : ℝ) (m : ℕ) (z : ℝ) : ℕ := (net' s h m z).choose

variable [Zoom] [GenericTheory] [IntegrationTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {I J : Set K} {a b : K} {y z : K → A} {F G : K → A → A}

theorem snap_reads {s h : Hy ℝ} {m : Hy ℕ} (hf : Flat h)
    (ha : Reads a (T s h 0)) (hb : Reads b (T s h m))
    {u : K} (hu : u ∈ uIcc a b) {z : Hy ℝ} (hz : Reads u z) :
    Ev (snap s h m z ≤ m) ∧ Reads u (T s h (snap s h m z)) := by
  have g := (hz.max (ha.min hb)).min (ha.max hb)
  rw [max_eq_left hu.1, min_eq_left hu.2] at g
  exact ⟨.of_forall (net' s h m z).choose_spec.1, g.of_flat (hf.of_bound
    (.of_abs_le (.of_forall (net' s h m z).choose_spec.2)))⟩

theorem reads_between {s t z : Hy ℝ} {u : K} (hs : Reads a s) (ht : Reads b t)
    (hz : Reads u z) (hm : Ev (z ∈ uIcc s t)) : u ∈ uIcc a b :=
  ⟨(hs.min ht).le hz (hm.mono fun g => g.1),
    hz.le (hs.max ht) (hm.mono fun g => g.2)⟩

theorem exists_between_read {s t z : Hy ℝ} (hs : Reads a s) (ht : Reads b t)
    (hm : Ev (z ∈ uIcc s t)) : ∃ u ∈ uIcc a b, Reads u z := by
  have bound := ((hs.min ht).abs.max (hs.max ht).abs).moderate
  have hz : Moderate z := bound.of_bound (.of_abs_le (hm.mono fun g =>
    (abs_le_max_abs_abs g.1 g.2).trans (le_abs_self _)))
  exact ⟨_, reads_between hs ht hz.reads hm, hz.reads⟩

theorem grid_read {s h : Hy ℝ} {m i : Hy ℕ}
    (ha : Reads a (T s h 0)) (hb : Reads b (T s h m))
    (hi : Ev (i ≤ m)) : ∃ u ∈ uIcc a b, Reads u (T s h i) :=
  exists_between_read ha hb (hi.mono fun p =>
    between s h (mem_uIcc.mpr (.inl ⟨Nat.zero_le _,p⟩)))

/-! Lift an internal walk from readings on the grid. The uniform mesh may be
either sign, or zero. -/

variable {s h : Hy ℝ} {m : Hy ℕ} {X V : Hy (ℕ → R)}

/-- A grid reading through index `m`. -/
structure Node (s h : Hy ℝ) (X : Hy (ℕ → R)) (m i : Hy ℕ) (u : K) (x : A) : Prop where
  le : Ev (i ≤ m)
  time : Reads u (T s h i)
  val : Reads x (X i)

/-- Pass the scalar secant bound to symbolic coordinates. -/
theorem secant (recurrence : Ev (∀ i, X (i+1) - X i = h • V i))
    (cover : ∀ k : Hy ℕ, Ev (k ≤ m) →
      ∃ u x, Node s h X m k u x ∧ Reads (F u x) (V k))
    {i j : Hy ℕ} {u w : K} {x y : A}
    (hi : Node s h X m i u x) (hj : Node s h X m j w y)
    (l : Cart.Index A) (d : K) :
    ∃ v ∈ uIcc u w, ∃ z, (∃ k : Hy ℕ, Node s h X m k v z) ∧
      |Cart.coord y l - Cart.coord x l - (w-u) * d| ≤ |w-u| * |Cart.coord (F v z) l - d| := by
  obtain ⟨D,hD⟩ := Reps.exists_reads d
  let B := RepsCart.coord (A := A) (R := R)
  have bound : Ev (∃ k ∈ uIcc i j,
      |B (X j) l - B (X i) l - (T s h j - T s h i) * D| ≤
        |T s h j - T s h i| * |B (V k) l - D|) :=
    recurrence.mono fun e => secant_raw s h (fun k => B (X k) l)
      (fun k => B (V k) l) i j D (fun k => by rw [← Pi.sub_apply, ← map_sub, e, map_smul]; rfl)
  obtain ⟨k,hk⟩ := ev_exists.mp bound
  obtain ⟨v,z,n,g⟩ := cover k (((hi.le.and hj.le).and hk).mono fun p =>
    p.2.1.2.trans (max_le p.1.1 p.1.2))
  have t := hj.time.sub hi.time
  exact ⟨v, reads_between hi.time hj.time n.time (hk.mono fun p => between s h p.1),
    z, ⟨k,n⟩, (((RepsCart.reads_iff.mp hj.val l).sub (RepsCart.reads_iff.mp hi.val l)).sub
      (t.mul hD)).abs.le (t.abs.mul ((RepsCart.reads_iff.mp g l).sub hD).abs)
      (hk.mono fun p => p.2)⟩

theorem of_secant (hy : LiftsOn y (uIcc a b))
    (hf : LiftsOn (fun t => F t (y t)) (uIcc a b))
    (test : ∀ u ∈ uIcc a b, ∀ w ∈ uIcc a b, ∀ l d, ∃ v ∈ uIcc u w,
      |Cart.coord (y w) l - Cart.coord (y u) l - (w-u) * d| ≤
        |w-u| * |Cart.coord (F v (y v)) l - d|) :
    SolvesZ F y (uIcc a b) := by
  refine of_derivative hy hf (fun u hu p => ?_)
  obtain ⟨q,hq⟩ := (compact_seg a b).uniform hf p
  obtain ⟨r,hr⟩ := mem_nhdsZ_iff.mp (mem_nhdsZ.mpr hu)
  refine ⟨max q r, fun t ht ne => ?_⟩
  rw [smul_eq_mul, mul_one]
  have hw := hr (u+t) (by rw [add_sub_cancel_left]; exact ht.mono (le_max_right ..))
  refine Cart.price_iff.mpr fun l => ?_
  obtain ⟨v,hv,g⟩ := test u hu.mem _ hw l (Cart.coord (F u (y u)) l)
  have pv := hq v (uIcc_subset_uIcc hu.mem hw hv) u hu.mem
    ((ht.mono (le_max_left ..)).of_abs_le (by
      have := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hv)
      rwa [add_sub_cancel_left] at this))
  refine (Cart.price_iff.mp pv l).of_abs_le ((mul_le_mul_iff_right₀ (abs_pos.mpr ne)).mp ?_)
  rw [← abs_mul, map_sub, map_smul, map_sub, map_sub,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.sub_apply,
    mul_sub, mul_inv_cancel_left₀ ne]
  rwa [add_sub_cancel_left] at g

theorem trajectory (hf : Flat h)
    (ha : Reads a (T s h 0)) (hb : Reads b (T s h m))
    (recurrence : Ev (∀ i, X (i+1) - X i = h • V i))
    (D : K → Set A)
    (all : ∀ k : Hy ℕ, Ev (k ≤ m) →
      ∃ u x, Node s h X m k u x ∧ Reads (F u x) (V k) ∧ x ∈ D u) :
    ∃ y, SolvesZ F y (uIcc a b) ∧ (∀ t ∈ uIcc a b, y t ∈ D t) ∧
      (∀ t ∈ uIcc a b, ∀ k : Hy ℕ, Ev (k ≤ m) → Reads t (T s h k) →
        Reads (y t) (X k) ∧ Reads (F t (y t)) (V k)) := by
  have cover (k : Hy ℕ) (hk : Ev (k ≤ m)) :
      ∃ u x, Node s h X m k u x ∧ Reads (F u x) (V k) :=
    let ⟨u,x,n,g,_⟩ := all k hk
    ⟨u,x,n,g⟩
  -- Equal node times force equal positions by the secant inequality.
  have uniq {i j : Hy ℕ} {u} {x z : A}
      (hi : Node s h X m i u x) (hj : Node s h X m j u z) : z = x := by
    apply Cart.coord.injective
    funext l
    obtain ⟨_,_,_,_,g⟩ := secant recurrence cover hi hj l 0
    simpa [sub_eq_zero] using g
  have ex u (hu : u ∈ uIcc a b) : ∃ x ∈ D u, ∃ k, Node s h X m k u x := by
    obtain ⟨r,hr⟩ := Reps.exists_reads u
    obtain ⟨hk,hk'⟩ := snap_reads hf ha hb hu hr
    obtain ⟨t,x,n,_,hx⟩ := all _ hk
    obtain rfl := hk'.uniq n.time
    exact ⟨x,hx,_,n⟩
  choose! y my nodes using ex
  have read u (hu : u ∈ uIcc a b) (k : Hy ℕ) (hk : Ev (k ≤ m)) (rt : Reads u (T s h k)) :
      Reads (y u) (X k) ∧ Reads (F u (y u)) (V k) := by
    obtain ⟨t,x,n,g⟩ := cover k hk
    obtain rfl := rt.uniq n.time
    obtain ⟨i,ni⟩ := nodes u hu
    rw [uniq n ni]
    exact ⟨n.val,g⟩
  refine ⟨y, of_secant ⟨fun r => X (snap s h m r), ?_⟩
    ⟨fun r => V (snap s h m r), ?_⟩ ?_, my, read⟩
  · intro u hu r hr
    obtain ⟨hk,hk'⟩ := snap_reads hf ha hb hu hr
    exact (read u hu _ hk hk').1
  · intro u hu r hr
    obtain ⟨hk,hk'⟩ := snap_reads hf ha hb hu hr
    exact (read u hu _ hk hk').2
  · intro u hu w hw l d
    obtain ⟨i,ni⟩ := nodes u hu
    obtain ⟨j,nj⟩ := nodes w hw
    obtain ⟨v,hv,z,⟨k,n⟩,p⟩ := secant recurrence cover ni nj l d
    obtain ⟨_,n'⟩ := nodes v (uIcc_subset_uIcc hu hw hv)
    exact ⟨v,hv,uniq n' n ▸ p⟩

/-! ## Continuing by barrier -/

theorem ball_out {y : A} {r : K} {z : Hy R} {p : Hy ℝ}
    (hy : Reads y z) (hr : Reads r p) (h : size y < r) :
    Ev (∀ i, |RepsCart.coord (A := A) z i| ≤ p) :=
  Filter.eventually_all.mpr fun i =>
    ((RepsCart.reads_iff.mp hy i).abs.ev_lt hr ((Cart.abs_coord_le_size ..).trans_lt h)).mono
      fun g => g.le

theorem ball_in {r : K} {z : Hy R} {p : Hy ℝ}
    (hr : Reads r p) (hp : 0 ≤ r)
    (h : Ev (∀ i, |RepsCart.coord (A := A) z i| ≤ p)) :
    ∃ y : A, Reads y z ∧ size y ≤ r := by
  have ex i : ∃ x : K, Reads x (RepsCart.coord (A := A) z i) := by
    have hm : Moderate (RepsCart.coord (A := A) z i) :=
      hr.moderate.of_bound (.of_abs_le (h.mono fun g => (g i).trans (le_abs_self _)))
    exact ⟨_,hm.reads⟩
  choose x hx using ex
  refine ⟨Cart.coord.symm x, RepsCart.reads_iff.mpr ?_, Cart.size_le_iff.mpr ⟨hp,?_⟩⟩
  · rw [LinearEquiv.apply_symm_apply]; exact hx
  · rw [LinearEquiv.apply_symm_apply]
    exact fun i => (hx i).abs.le hr (h.mono fun g => g i)

theorem longest (P : ℕ → Prop) (n : ℕ) (hp : P 0) :
    ∃ m ≤ n, (∀ i ≤ m, P i) ∧ (P (m+1) → m = n) := by
  classical
  let m := Nat.findGreatest (fun j => ∀ i ≤ j, P i) n
  have le : m ≤ n := Nat.findGreatest_le _
  have good : ∀ i ≤ m, P i := Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, P i)
    (Nat.zero_le _) (fun i h => (Nat.eq_zero_of_le_zero h).symm ▸ hp)
  refine ⟨m,le,good, fun step => le.eq_or_lt.resolve_right fun lt => ?_⟩
  exact Nat.findGreatest_is_greatest (show m < m+1 from Nat.lt_succ_self _) lt (fun i h =>
    h.eq_or_lt.elim (fun e => e.symm ▸ step) (fun g => good i (Nat.lt_succ_iff.mp g)))

variable {c : K → A} {x : A} {r : K → K}

theorem barrier {n : Hy ℕ}
    (hf : Flat h)
    (ha : Reads a (T s h 0)) (hb : Reads b (T s h n))
    (recurrence : Ev (∀ i, X (i+1) - X i = h • V i))
    (hc : LiftsOn c (uIcc a b)) (hr : LiftsOn r (uIcc a b))
    (pos : ∀ t ∈ uIcc a b, 0 < r t)
    (model : ∀ i : Hy ℕ, ∀ t ∈ uIcc a b, ∀ z,
      Reads t (T s h i) → Reads z (X i) → size (z - c t) ≤ r t → Reads (F t z) (V i))
    (hx : Reads x (X 0)) (start : size (x - c a) < r a)
    (guard : ∀ t ∈ uIcc a b, ∀ y, SolvesZ F y (uIcc a t) → y a = x →
      (∀ u ∈ uIcc a t, size (y u - c u) ≤ r u) →
      size (y t - c t) < r t) :
    ∃ y, SolvesZ F y (uIcc a b) ∧ y a = x ∧
      (∀ t ∈ uIcc a b, size (y t - c t) < r t) ∧ Reads (y b) (X n) := by
  obtain ⟨C,hc⟩ := hc
  obtain ⟨R',hr⟩ := hr
  let P : Hy (ℕ → Prop) := fun i =>
    ∀ l, |RepsCart.coord (A := A) (X i - C (T s h i)) l| ≤ R' (T s h i)
  have good (i : Hy ℕ) {t z} (ht : t ∈ uIcc a b) (rt : Reads t (T s h i))
      (rz : Reads z (X i)) (g : size (z - c t) < r t) : Ev (P i) :=
    ball_out (rz.sub (hc ht rt)) (hr ht rt) g
  obtain ⟨m,hm⟩ := ev_exists.mp ((good 0 left_mem_uIcc ha hx start).mono fun g =>
    longest P n g)
  -- On the longest good prefix all nodes have readings.
  obtain ⟨e,he,re⟩ := grid_read ha hb (hm.mono fun g => g.1)
  have sub := uIcc_subset_uIcc_left he
  obtain ⟨y,hy,gy,read⟩ := trajectory (F := F) hf ha re recurrence
    (fun t => {z | size (z - c t) ≤ r t}) (fun i hi => by
      obtain ⟨t,ht',rt⟩ := grid_read ha re hi
      have ht := sub ht'
      have hpi : Ev (P i) := (hm.and hi).mono fun g => g.1.2.1 i g.2
      obtain ⟨v,rv,gv⟩ := ball_in (hr ht rt) (pos t ht).le hpi
      have rz : Reads (v+c t) (X i) :=
        (rv.add (hc ht rt)).congr (.of_forall (sub_add_cancel ..))
      have gz : size (v + c t - c t) ≤ r t := by rwa [add_sub_cancel_right]
      exact ⟨t,v+c t,⟨hi,rt,rz⟩,model i t ht _ rt rz gz,gz⟩)
  have ya := (read a left_mem_uIcc 0 (.of_forall (Nat.zero_le _)) ha).1.uniq hx
  have bound t (ht : t ∈ uIcc a e) :=
    guard t (sub ht) y (hy.mono (uIcc_subset_uIcc_left ht)) ya
      (fun u hu => gy u (uIcc_subset_uIcc_left ht hu))
  -- Strict inequality at the end lets us take one more step.
  obtain ⟨rz,rv⟩ := read e right_mem_uIcc m (.of_forall le_rfl) re
  have rh : Reads (0 : K) h := reads_zero_iff.mpr hf
  have rt' := (rh.add re).congr (.of_forall (sub_eq_iff_eq_add.mp (step s h m)).symm)
  have rz' := ((rh.smul rv).add rz).congr
    (recurrence.mono fun g => (sub_eq_iff_eq_add.mp (g m)).symm)
  rw [zero_add] at rt'
  rw [zero_smul, zero_add] at rz'
  have next := good (m+1) he rt' rz' (bound e right_mem_uIcc)
  have eq : Ev (m = n) := (hm.and next).mono fun g => g.1.2.2 g.2
  obtain rfl := (re.congr (eq.mono fun g => congrArg (T s h) g)).uniq hb
  exact ⟨y,hy,ya,bound,rz.congr (eq.mono fun g => congrArg X g)⟩

theorem path {g : Hy (ℝ → R → R)} {t : Hy ℝ} {z : Hy R} {n : Hy ℕ}
    (hc : LiftsOn c (uIcc a b)) (hr : LiftsOn r (uIcc a b))
    (pos : ∀ u ∈ uIcc a b, 0 < r u)
    (model : ModelsOn (Function.uncurry F) (Function.uncurry g)
      (tubeZ (uIcc a b) (fun u => {v | size (v - c u) ≤ r u})))
    (ha : Reads a s) (hx : Reads x z) (hb : Reads b t)
    (hf : ZBox.Fine n)
    (start : size (x - c a) < r a)
    (guard : ∀ u ∈ uIcc a b, ∀ y, SolvesZ F y (uIcc a u) → y a = x →
      (∀ w ∈ uIcc a u, size (y w - c w) ≤ r w) →
      size (y u - c u) < r u) :
    ∃ y, SolvesZ F y (uIcc a b) ∧ y a = x ∧
      (∀ u ∈ uIcc a b, size (y u - c u) < r u) ∧
      Reads (y b) (Render.euler g s z ((t-s)/n) n) := by
  let dt : Hy ℝ := (t-s)/n
  let posn : Hy (ℕ → R) := Render.euler g s z dt
  have flat : Flat dt :=
    (hf.2.mul_left (hb.sub ha).moderate).congr (.of_forall (mul_one_div ..))
  refine barrier (X := posn) (s := s) (V := fun i => g (T s dt i) (posn i)) flat
    ?_ ?_ ?_ hc hr pos
    (fun _ u hu v rt rz hz => @model (u,v) ⟨hu,hz⟩ _ (rt.pair rz))
    (hx.congr (.of_forall (by intro; unfold posn; rw [Render.euler]))) start guard
  · exact ha.congr (.of_forall (by intro; rw [T,Nat.cast_zero,zero_mul,add_zero]))
  · exact hb.congr (hf.1.mono fun p => by
      unfold dt; rw [T,mul_div_cancel₀ _ (Nat.cast_pos.mpr p).ne', add_sub_cancel])
  · exact .of_forall (fun i => by unfold posn; rw [Render.euler, add_sub_cancel_left]; rfl)

theorem fine : ∃ n : Hy ℕ, ZBox.Fine n := by
  obtain ⟨ε,hp,hf⟩ := Render.exists_pos_flat
  let n : Hy ℕ := ⌈1 / ε⌉₊
  have hn : Ev (0 < (n : ℝ)) :=
    hp.mono fun p => (one_div_pos.mpr p).trans_le (Nat.le_ceil _)
  refine ⟨n,hn.mono (fun p => Nat.cast_pos.mp p), hf.of_bound
    (.of_le (hn.mono fun p => (one_div_pos.mpr p).le) ?_)⟩
  filter_upwards [hn, hp] with i hi pe
  rw [div_le_iff₀ hi, mul_comm, ← div_le_iff₀ pe]
  exact Nat.le_ceil _

end Euler

theorem peano [GenericTheory] [IntegrationTheory] : SolveAPI.Peano where
  exists_solvesZ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ F _ a b x _ hc hr pos lift start guard
    obtain ⟨f,model⟩ := lift
    obtain ⟨_,ha⟩ := Reps.exists_reads a
    obtain ⟨_,hb⟩ := Reps.exists_reads b
    obtain ⟨_,hx⟩ := Reps.exists_reads x
    obtain ⟨_,hf⟩ := Euler.fine
    obtain ⟨y,hy,ya,gy,_⟩ := Euler.path (F := F) (g := fun u v => f (u,v))
      hc hr pos model ha hx hb hf start guard
    exact ⟨y,hy,ya,gy⟩
  euler_reads := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ F _ _ _ _ g _ _ _ _ h hu model room ha hx hb hf
    obtain ⟨r,p,hr⟩ := room
    obtain ⟨z,hz,za,_,rz⟩ := Euler.path (F := F) (g := g)
      h.lifts (.const r) (fun _ _ => p)
      (model.mono fun _ m => ⟨m.1,hr _ m.1 _ m.2⟩)
      ha hx hb hf (by rwa [sub_self, Cart.size_zero])
      (fun t ht z hz za _ => by rwa [hu t ht z hz za,sub_self, Cart.size_zero])
    rwa [hu _ right_mem_uIcc z hz za] at rz

public theorem provide [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory] :
    SolveTheory := by
  let := peano
  exact ⟨basic, peano, stability, ivp, analytic⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.Solver.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Solver

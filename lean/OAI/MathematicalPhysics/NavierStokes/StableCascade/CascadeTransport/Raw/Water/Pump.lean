module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.Water.Optic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketJourneySegments

/-!
# Local water

Assemble emissions before posing, and local deliveries (before pose
scale and rate factors). Including raw fees and continuity. Here we
work at a fixed sufficiently late index; cradles and all packet
supports have ample room. We work mostly one instant at a time
(`feed` vorticity → `wake` velocity → `localFlow` in each cradle's
coordinates), with `flood` on histories.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport.Raw.Water
open Set Filter Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel MemoryGeometry
open Ribbon
open scoped FastNormed FastVector

abbrev Clock (l : Leg) := Icc l.start l.stop

/-! ## History assembly tools -/

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

theorem clip_cad [Zero F] {l : Leg} {k : Clock l → E → F}
    (hk : Continuous (fun x : Clock l × E => k x.1 x.2))
    {f : ℝ → E} (hf : IsCad f) :
    IsCad (fun t => if h : t ∈ Ico l.start l.stop
      then k ⟨t, Ico_subset_Icc_self h⟩ (f t) else 0) := by
  let proj := projIcc l.start l.stop l.start_lt_stop.le
  have hp : IsCad proj := IsCad.projIcc ..
  have h := (IsCad.const 0).splice (((hp.prod hf).map hk).splice (.const 0) l.stop) l.start
  convert h using 1
  funext t
  by_cases ht : t ∈ Ico l.start l.stop
  · simp [ht, ht.1, ht.2, proj, projIcc_of_mem _ (Ico_subset_Icc_self ht)]
  · simp [ht]
    exact fun a b => (ht ⟨a, b⟩).elim

end

variable [Scale] [p : Params] {l : Leg} {k : Crew} {i : ℕ}

lemma Lpos : 0 < AmbientField.P i := scalePower_pos ..

variable [Width]

abbrev grade : ℕ := 1000000
abbrev tick {t : ℝ} (ht : t ∈ l.spin) : Clock l :=
  ⟨t, Ico_subset_Icc_self ht⟩

abbrev Trail (l k i) := (Track l k).raw i

lemma tracks_cad (w : Trail l k i) (m : ℕ) : IsCad (tracksAt m w) :=
  IsCad.pi fun j => (w j).isCad_all _

lemma tracks_fee (w : Trail l k i) (t) : ‖tracksAt grade w t‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    ((w j).norm_apply_le t).trans (norm_le_pi_norm w j)

/-! ## Parameters and fees -/

variable [Roster] [PacketTravel.Direct] [Reservation]

abbrev topOrder : ℕ := 1000011

abbrev crumb (i : ℕ) := (Root.system i).e 9999
abbrev budget (i : ℕ) (q) := (Root.system i).high q

/-- Amenities of working at a good index in addition to the usual `Funded`. -/
class Fuel (i : ℕ) : Prop where
  pod (l : Leg) (j) : ((Atlas.late l).pod i j).Sound (Root.system i) l
  count (k : Crew) : Fintype.card (Idx k i) ≤ (Root.system i).V ^ 3
  kernel : chamberBSC ≤ crumb i
  box : CavityDisplay.boxC ≤ crumb i
  slot : JetBoundOn 2 1 1 slot pool (crumb i)
  wall : JetBoundOn 2 1 1 wall pool (crumb i)
  fee {m} : m ≤ topOrder → Screen.fee m ≤ crumb i
  high : ‖AmbientField.High.rawEmbed i‖ ≤ budget i 810

variable [Separated p]

theorem fueled [DirectOk] [Secure] [Roster.Sound] [PodLaw] [MemoryGeometry.Count] :
    Ev i, Fuel i := by
  have hp : Ev i, ∀ l j, ((Atlas.late l).pod i j).Sound (Root.system i) l :=
    holds_all_fin.mpr (fun l => Atlas.sound (Atlas.late_ok l))
  have h (C : ℝ) : Ev i, C ≤ crumb i := holds_le_scalePower (p.S_pos 9999) C
  have hf : Ev i, ∀ m : Fin (topOrder + 1), Screen.fee m ≤ crumb i :=
    holds_all_fin.mpr fun _ => h _
  obtain ⟨C, hs, hw⟩ := frame_fees
  filter_upwards [hp, Count.cell, h chamberBSC, h CavityDisplay.boxC, h C, hf,
    AmbientField.High.grows 1 one_pos, eventually_funded] with i hp hn hk hb hc hf hhigh hi
  refine ⟨hp, hn, hk, hb, hs.weaken hc, hw.weaken hc,
    (fun {m} hm => hf ⟨m, Nat.lt_succ_iff.mpr hm⟩), ?_⟩
  exact hhigh.trans (by bank)

variable [Funded i] [Fuel i]

def hatch (i : ℕ) [Funded i] : Screen where
  r := core i
  R := tripWidth i ^ (0.45 : ℝ)
  nonneg := by bank
  gap := le_sub_iff_add_le.mpr (by bank)

def hull (i : ℕ) [Funded i] : Screen where
  r := (Root.system i).e 218.8
  R := (Root.system i).e 218.7
  nonneg := by bank
  gap := le_sub_iff_add_le.mpr (by bank)

-- Funded used by `bank`, even if no slack ends up spent.
omit [Funded i] in
/-- Cutoff and optic costs combined. -/
lemma see_fee {m : ℕ} (hm : m ≤ topOrder) (χ : Screen)
    {q : Optic} (hq : ‖q‖ ≤ budget i 820) (f : Sm m) :
    ‖see χ q f‖ ≤ budget i 830 * ‖f‖ := by
  have h : 1 ≤ budget i 820 := by bank
  refine (norm_see χ hq h f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ crumb i * budget i 820 * budget i 820 ^ topOrder := by
      have : 0 ≤ crumb i := by bank
      gcongr; exact Fuel.fee hm
    _ ≤ _ := by bank

abbrev Holds (k : Crew) (i m : ℕ) := Idx k i → Sm m

omit [Separated p] [Funded i] in
lemma seat_cont (j) : Continuous (fun t : Clock l => unposed l i t j) :=
  continuousOn_iff_continuous_domRestrict.mp (Fuel.pod l j).continuousOn

lemma seat_bounds (t : Clock l) (j) :
    (unposed l i t j).Bounds (Root.system i).V := by
  exact pod_bounds (Fuel.pod l j) t.property

lemma cabin (t : Clock l) (j) {x} (hx : ‖x‖ ≤ tripWidth i) :
    ‖(unposed l i t j).place x‖ ≤ (Root.system i).e 219 := by
  simpa using pod_cabin (Fuel.pod l j) t.property
    (F := .refl) (by simpa using Seat.Bounds.refl.mono (by norm_num : (1 : ℝ) ≤ 10)) hx

lemma send_fee (t : Clock l) (j) :
    ‖send (Root.system i).flux (unposed l i t j)‖ ≤ budget i 820 :=
  (norm_send (seat_bounds t j) _).trans (by bank)

lemma hear_fee (t : Clock l) (j) :
    ‖hear (unposed l i t j)‖ ≤ budget i 820 :=
  (norm_hear (seat_bounds t j)).trans (by bank)

/-! ## Feeding emissions -/

variable {m : ℕ}

abbrev sendCell (r : rides l k) (t : Clock l) (j : Idx k i) :=
  see (m := m) (hull i) (send (Root.system i).flux (unposed l i t (port r j)))

open Classical in
def feed (t : Clock l) : Holds k i m →ₗ[ℝ] Sm m :=
  if r : rides l k then ∑ j, (sendCell r t j).comp (LinearMap.proj j) else 0

omit [Fuel i] in
lemma feed_eq (r : rides l k) (t : Clock l) (f : Holds k i m) :
    feed t f = ∑ j, sendCell r t j (f j) := by
  simp [feed, r, LinearMap.sum_apply]

omit [Fuel i] in
lemma feed_none (r : ¬rides l k) (t : Clock l) (f : Holds k i m) :
    feed t f = 0 := by simp [feed, r]

lemma feed_fee (hm : m ≤ topOrder) (t : Clock l) (f : Holds k i m) :
    ‖feed t f‖ ≤ budget i 840 * ‖f‖ := by
  by_cases r : rides l k
  · rw [feed_eq r]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _ : Idx k i, budget i 830 * ‖f‖ := Finset.sum_le_sum fun j _ =>
        (see_fee hm _ (send_fee t _) (f j)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm f j) (by bank))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        bank [Fuel.count (i := i) k]
  · rw [feed_none r, norm_zero]
    bank

lemma feed_soft (hm : 2 ≤ m) {X : Type} [UniformSpace X]
    {t : X → Clock l} (ht : UniformContinuous t)
    {f : X → Holds k i m} (hf : ∀ j, Soft (fun x => f x j)) :
    Soft (fun x => feed (t x) (f x)) := by
  by_cases r : rides l k
  · simp only [feed_eq r]
    refine Soft.sum (fun j => (hf j).remap hm _ ?_ (P := budget i 820) (by bank)
      (fun _ => send_fee _ _)) _
    exact (CompactSpace.uniformContinuous_of_continuous
      ((continuous_send _).comp (seat_cont _))).comp ht
  · simp only [feed_none r]
    exact Soft.zero

lemma unposed_support {r : rides l k} {w : (Track l k).raw i} {t : Clock l} {x}
    (hx : x ∈ Function.support (emit r (unposed l i t) w t)) :
    ‖x‖ ≤ (Root.system i).e 219 := by
  obtain ⟨j, u, hu, rfl⟩ := emit_support hx
  exact cabin t _ (hu.trans radius_width)

lemma posed_support {r : rides l k} {w : (Track l k).raw i} {t : Clock l} {F : Frame}
    (hF : F.seat.Bounds 10) {x} (hx : x ∈ Function.support (emit r (posed l i t F) w t)) :
    ‖x‖ ≤ (Root.system i).e 219 := by
  obtain ⟨j, u, hu, rfl⟩ := emit_support hx
  exact pod_cabin (Fuel.pod l _) t.property hF (hu.trans radius_width)

lemma feed_exact (m : ℕ) (r : rides l k) (w : (Track l k).raw i) (t : Clock l) :
    ⇑(feed t (tracksAt m w t)) = emit r (unposed l i t) w t := by
  funext x
  rw [feed_eq r, ← Sm.eval_apply, map_sum]
  conv_rhs => rw [← (hull i).smul_eq _ (fun _ hx =>
    (unposed_support (t := t) hx).trans (by change _ ≤ (Root.system i).e 218.8; bank))]
  rw [emit, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => see_send ..)

/-! ## Local velocities -/

variable [KernelTheory]

def wake (t : Clock l) : Holds k i m →ₗ[ℝ] Sm m :=
  (wash (Lpos (i := i))).toLinearMap.comp (feed t)

lemma wake_fee (hm : m ≤ topOrder) (t : Clock l) (f : Holds k i m) :
    ‖wake t f‖ ≤ budget i 850 * ‖f‖ :=
  (norm_wash (Lpos (i := i)) _).trans (by
    bank [feed_fee hm t f, chamberBSC_pos, Fuel.kernel (i := i)])

lemma thin_wake (hm : 2 ≤ m) {X : Type} [UniformSpace X]
    {t : X → Clock l} (ht : UniformContinuous t)
    {f : X → Holds k i m} (hf : ∀ j, Soft (fun x => f x j)) :
    Thin (fun x => wake (t x) (f x)) :=
  (feed_soft hm ht hf).washed Lpos

lemma gentle_wake (hm : 2 ≤ m) :
    Gentle (fun t : Clock l => ⇑(wake (k := k) (i := i) (m := m) t)) :=
  ⟨fun ht hf => (thin_wake hm ht hf).uc⟩

-- Cutoff of the wash kernel doesn't affect the velocity in this cabin.
lemma wake_exact (m : ℕ) (r : rides l k) (w : (Track l k).raw i) (t : Clock l)
    {x} (hx : ‖x‖ ≤ (Root.system i).e 218.5) :
    wake t (tracksAt m w t) x = biotSavart 0 (emit r (unposed l i t) w t) x := by
  change biotSavart (AmbientField.P i) (feed t _) x = _
  rw [feed_exact _ r]
  apply biotSavart_near
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_sub_le ..).trans (by bank [hx, unposed_support hy])

def localFlow (t : Clock l) : Holds k i m →ₗ[ℝ] (Cell (route l) i → Sm m) :=
  LinearMap.pi fun j => (see (hatch i) (hear (unposed l i t j))).comp (wake t)

omit [Fuel i] in
lemma localFlow_apply (t : Clock l) (f : Holds k i m) (j) :
    localFlow t f j = see (hatch i) (hear (unposed l i t j)) (wake t f) := rfl

lemma localFlow_fee (hm : m ≤ topOrder) (t : Clock l) (f : Holds k i m) :
    ‖localFlow t f‖ ≤ wetFee i * ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (by bank)).mpr
  intro j
  rw [localFlow_apply]
  exact (see_fee hm _ (hear_fee t j) _).trans (by bank [wake_fee hm t f])

omit [Fuel i] in
lemma localFlow_none (r : ¬rides l k) (t : Clock l) (f : Holds k i m) :
    localFlow t f = 0 := by
  funext j
  simp [localFlow_apply, wake, feed_none r]

lemma gentle_flow (hm : 2 ≤ m) :
    Gentle (fun t : Clock l => ⇑(localFlow (k := k) (i := i) (m := m) t)) := by
  constructor
  intro X _ t f ht hf
  apply uniformContinuous_pi.mpr
  intro j
  simp only [localFlow_apply]
  refine ((thin_wake hm ht hf).remap hm _ ?_ (P := budget i 820) (by bank)
    (fun x => hear_fee _ _)).uc
  exact (CompactSpace.uniformContinuous_of_continuous
    (continuous_hear.comp (seat_cont j))).comp ht

lemma flow_exact (m : ℕ) (r : rides l k) (w : (Track l k).raw i) (t : Clock l) (j u) :
    localFlow t (tracksAt m w t) j u =
      shade i u • (unposed l i t j).turn (biotSavart 0 (emit r (unposed l i t) w t)) u := by
  rw [localFlow_apply, see_hear]
  change (hatch i).value u • _ = (hatch i).value u • _
  rcases le_total (hatch i).R ‖u‖ with hu | hu
  · rw [(hatch i).off hu, zero_smul, zero_smul]
  · rw [Seat.turn, Seat.turn, wake_exact _ r]
    have hu' : ‖u‖ ≤ tripWidth i :=
      hu.trans (by change tripWidth i ^ (0.45 : ℝ) ≤ _; bank)
    exact (cabin t j hu').trans (by bank)

/-! ## The assembled local water operation -/

def current (w : Trail l k i) (m : ℕ) (t : ℝ) : Sm m :=
  if ht : t ∈ l.spin then wake (tick ht) (tracksAt m w t) else 0

lemma current_cad {m} (hm : 2 ≤ m) (w : Trail l k i) :
    IsCad (current w m) :=
  clip_cad (k := fun t : Clock l => ⇑(wake t))
    (Gentle.continuous (gentle_wake hm)) (tracks_cad w m)

def flows (w : Trail l k i) (m : ℕ) (t : ℝ) : Cell (route l) i → Sm m :=
  if ht : t ∈ l.spin then localFlow (tick ht) (tracksAt m w t) else 0

lemma flows_cad {m} (hm : 2 ≤ m) (w : Trail l k i) :
    IsCad (flows w m) :=
  clip_cad (k := fun t : Clock l => ⇑(localFlow t))
    (Gentle.continuous (gentle_flow hm)) (tracks_cad w m)

lemma flows_order (w : Trail l k i) (m : ℕ) (t j n) :
    (flows w m t j).atOrder n = flows w n t j := by
  unfold flows
  split
  · by_cases r : rides l k
    · rename_i ht
      exact Sm.ext fun u =>
        (flow_exact m r w (tick ht) j u).trans (flow_exact n r w (tick ht) j u).symm
    · rw [localFlow_none r, localFlow_none r]
      rfl
  · rfl

/-- The whole-history local delivery, with the operating norm;
we use `flows_order` to check its cadence at all orders. -/
def flood : Trail l k i →ₗ[ℝ] (Near (route l)).raw i where
  toFun w j := Breeze.mk (fun t => flows w grade t j) (fun n => by
    have h := ((flows_cad (le_max_right n 2) w).map (continuous_apply j)).map
      (Sm.lower (le_max_left n 2)).continuous
    simpa only [Sm.lower_apply, flows_order] using h)
  map_add' w z := by
    funext j
    refine Breeze.ext fun t => ?_
    change flows _ grade t j = flows w grade t j + flows z grade t j
    unfold flows
    split
    · rw [show tracksAt grade (w + z) t = tracksAt grade w t + tracksAt grade z t from rfl, map_add]
      rfl
    · simp
  map_smul' a w := by
    funext j
    refine Breeze.ext fun t => ?_
    change flows _ grade t j = a • flows w grade t j
    unfold flows
    split
    · rw [show tracksAt grade (a • w) t = a • tracksAt grade w t from rfl, map_smul]; rfl
    · simp

lemma flood_read (w : Trail l k i) (m t) :
    nearAt m (flood w) t = flows w m t :=
  funext fun _ => flows_order ..

lemma flood_off (w : Trail l k i) {t} (ht : t ∉ l.spin) (j) :
    flood w j t = 0 := by
  change flows w grade t j = _
  rw [flows, dite_eq_right ht]; rfl

lemma flood_fee (w : Trail l k i) (t m) (hm : m ≤ topOrder) :
    ‖nearAt m (flood w) t‖ ≤ wetFee i * ‖tracksAt m w t‖ := by
  rw [flood_read, flows]
  split
  · exact localFlow_fee hm _ _
  · rw [norm_zero]; bank

lemma flood_eval (w : Trail l k i) {t} (ht : t ∈ l.spin) (j) :
    flood w j t = localFlow (tick ht) (tracksAt grade w t) j := by
  change flows w grade t j = _
  rw [flows, dite_eq_left ht]

lemma flood_norm (w : Trail l k i) : ‖flood w‖ ≤ wetFee i * ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by bank)).mpr
  intro j
  apply (Breeze.norm_le_iff _).mpr
  intro t
  exact (norm_le_pi_norm (nearAt grade (flood w) t) j).trans
    ((flood_fee w t grade (by decide)).trans (mul_le_mul_of_nonneg_left (tracks_fee w t) (by bank)))

end StableCascade.CascadeTransport.Raw.Water

end

end OAI.MathematicalPhysics.NavierStokes

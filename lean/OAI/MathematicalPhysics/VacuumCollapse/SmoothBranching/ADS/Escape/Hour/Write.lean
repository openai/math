module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour.Glue

/-!
# Writing the escape certificate

End of the symbol construction: two ways to cut off the degree-zero
normalized signal away from the cone, meeting the different needs
at the wall and in the interior. Then we translate the transport
inequality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour

set_option autoImplicit false
noncomputable section

section
open scoped Extensions.Matrix PolyFamily Ultra.Auction
open Action WGeo.Ray Micro RM Ultra Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Script
open scoped Ultra.JPrice

/-! ## Cutting off angularly -/
section
variable {n : ℕ}

def clip (B t : ℝ) (x : V n) : V n :=
  step (B - (x ⬝ᵥ x)/t^2) • t⁻¹ • x

lemma clip_eq {B t : ℝ} {x : V n} (ht : t ≠ 0) (hx : rad x ^ 2 ≤ (B-1)*t^2) :
    clip B t x = t⁻¹ • x := by
  rw [clip, step_right,one_smul]
  rw [le_sub_comm, div_le_iff₀ (sq_pos_of_ne_zero ht), ← rad_sq]
  exact hx

lemma clip_zero {B t : ℝ} {x : V n} (hx : (B+1)*t^2 ≤ rad x ^ 2) :
    clip B t x = 0 := by
  by_cases ht : t = 0
  · simp [clip,ht]
  rw [clip,step_left,zero_smul]
  rw [sub_le_comm,sub_neg_eq_add,le_div_iff₀ (sq_pos_of_ne_zero ht),← rad_sq]
  exact hx

lemma clip_scale (B t : ℝ) (x : V n) {r : ℝ} (hr : r ≠ 0) :
    clip B (r*t) (r • x) = clip B t x := by
  rw [clip,clip,smul_dotProduct,dotProduct_smul,mul_pow,
    smul_eq_mul,smul_eq_mul,← mul_assoc, ← sq,
    mul_div_mul_left _ _ (pow_ne_zero _ hr), _root_.mul_inv_rev,
    mul_smul, inv_smul_smul₀ hr]

/-- Smooth degree-zero cutback on pairs not both zero. -/
lemma clip_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : ℝ)
    {t : Hy (E → ℝ)} {x : Hy (E → V n)} {u : Hy E} {S : Hy ℝ}
    (ht : AllJetAt .base S t u) (hx : AllJetAt .base S x u)
    (lo : S ≲ |t u| + ‖x u‖) (pos : Ev (0 < S)) :
    AllJetAt .base 1 (fun h => clip B (t h) (x h)) u := by
  by_cases near : S ≲ t u
  · unfold clip
    ajprice [ht, hx, near, pos, step_jet (B - ((x u) ⬝ᵥ (x u))/(t u)^2)]
  have far : Ev ((B+1)*(t u)^2 < rad (x u)^2) := by
    hprice [lo, pos, near]
  have z : AllJetAt .base 1 (fun _ => (0 : V n)) u := by ajprice []
  refine z.congr ?_
  filter_upwards [(ht 1).1,(hx 1).1,far] with i ht hx hf
  exact (((continuousAt_const.mul (ht.continuousAt.pow 2)).eventually_lt
    ((continuous_rad.continuousAt.comp hx.continuousAt).pow 2)) hf).mono fun _ h => clip_zero h.le

end

/-- On frame momenta, for `mic`. -/
def round (B : ℝ) (ζ : V 4) : V 4 :=
  vecT (-1) (space (clip B (-ζ 0) ζ))

lemma round_time (B : ℝ) (ζ : V 4) : round B ζ 0 = -1 :=
  vecT_zero ..

lemma round_eq {B : ℝ} {ζ : V 4} (ht : -ζ 0 ≠ 0)
    (hz : rad ζ ^ 2 ≤ (B-1)*(-ζ 0)^2) :
    round B ζ = (-ζ 0)⁻¹ • ζ := by
  have e : ((-ζ 0)⁻¹ • ζ) 0 = -1 := by
    rw [Pi.smul_apply,smul_eq_mul]
    aprice [ht]
  rw [round,clip_eq ht hz, ← e, vecT_space]

lemma round_scale (B : ℝ) (ζ : V 4) {r : ℝ} (hr : r ≠ 0) :
    round B (r • ζ) = round B ζ := by
  rw [round, Pi.smul_apply, smul_eq_mul, ← mul_neg, clip_scale _ _ _ hr]
  rfl

lemma round_jet (B : ℝ) {ζ : Hy (V 4)} (hz : Ev (0 < ‖ζ‖)) {R : Hy ℝ} (hr : R ≲ ‖ζ‖) :
    AllJetAt .base 1 (fun h => round B (ζ + R • h)) 0 := by
  have d : AllJetAt .base ‖ζ‖ (fun h => ζ + R • h) 0 := by ajprice [hr]
  have h := clip_jet B ((d.apply 0).neg) d (by simp; aprice []) hz
  unfold round
  refine AllJetAt.pi (Fin.cases ?_ (fun i => ?_))
  · simp only [vecT_zero]; ajprice []
  · simp only [vecT_succ]
    exact h.apply i.succ

lemma nice_unit {ζ : Hy (V 4)} (ht : Ev (ζ 0 = -1)) (hz : ‖ζ‖ ≲ 1) :
    Nice ζ :=
  ⟨by aprice [ht], by aprice [ht], hz⟩

lemma round_nice (B : ℝ) {ζ : Hy (V 4)} (hz : Ev (0 < ‖ζ‖)) : Nice (round B ζ) := by
  refine nice_unit (.of_forall (round_time ..)) ?_
  have h := (round_jet B hz (R := 0) (by aprice [])).val
  simp at h; aprice [h]

lemma tick_freq (s : Patch) (x p : V 4) :
    (s.freq x *ᵥ p) 0 = -tick p := by
  change vecT 8⁻¹ (0 : V 3) ⬝ᵥ p = -tick p
  rw [dot_vecT,zero_dotProduct]
  unfold tick; ring

lemma tick_smul (a : ℝ) (p : V 4) :
    tick (a • p) = a*tick p := by
  unfold tick
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-- In charts we need the normal-frequency independence.
Clip one component at a time. -/
def squareCut (B : ℝ) (p : V 4) : V 4 :=
  fun i => clip B (tick p) (fun _ : Fin 1 => p i) 0

lemma square_scale (B : ℝ) (p : V 4) {r : ℝ} (hr : r ≠ 0) :
    squareCut B (r • p) = squareCut B p := by
  funext i
  rw [squareCut,tick_smul]
  exact congrFun (clip_scale B _ (fun _ => p i) hr) 0

lemma square_i {B : ℝ} {p : V 4} (hp : tick p ≠ 0) (i)
    (hi : p i ^ 2 ≤ (B-1)*tick p ^ 2) :
    squareCut B p i = (tick p)⁻¹ * p i := by
  rw [squareCut, clip_eq hp]; rfl
  simpa only [rad_sq,dotProduct,Fintype.sum_unique, ← sq]

lemma square_eq {B : ℝ} {p : V 4} (hp : tick p ≠ 0)
    (hz : ‖p‖ ^ 2 ≤ (B-1)*tick p ^ 2) :
    squareCut B p = (tick p)⁻¹ • p :=
  funext fun i => square_i hp i (by aprice [hz,norm_le_pi_norm p i])

lemma tick_value (p : V 4) : p 0 = -8*tick p := by unfold tick; ring

lemma square_time {B : ℝ} (hb : 65 ≤ B) {p : V 4} (hp : tick p ≠ 0) :
    tick (squareCut B p) = 1 := by
  have h := tick_value p
  have u : p 0 ^ 2 ≤ (B-1)*tick p ^ 2 := by aprice [hb,h]
  rw [tick, square_i hp 0 u, h]
  field_simp

lemma square_normal (B : ℝ) (p : V 4) (r : ℝ) :
    ∃ a : ℝ, squareCut B (p + Pi.single 3 r) = squareCut B p + Pi.single 3 a := by
  refine ⟨squareCut B (p + Pi.single 3 r) 3 - squareCut B p 3, ?_⟩
  funext i
  rw [Pi.add_apply]
  by_cases hi : i = 3
  · rw [hi, Pi.single_eq_same, add_sub_cancel]
  simp [squareCut,tick,Pi.single_eq_of_ne hi]

/-- Map used to test chart symbol estimates. -/
def nib (B : ℝ) (s : Patch) (p : V 4) (z : PS 4) : PS 4 :=
  (z.1, s.freq z.1 *ᵥ squareCut B (p + tick p • z.2))

lemma square_jet (B : ℝ) {p : Hy (V 4)} (hp : Ev (tick p ≠ 0)) :
    AllJetAt .base 1 (fun h => squareCut B (p + tick p • h)) 0 := by
  refine .pi fun i => ?_
  let S : Hy ℝ := |tick p| + |p i|
  have d : AllJetAt .base S (fun h => tick (p + tick p • h)) 0 := by
    simp only [tick,S,Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ajprice []
  have e : AllJetAt .base S (fun h => fun _ : Fin 1 => (p + tick p • h) i) 0 := by
    refine .pi fun _ => ?_
    simp only [S,Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ajprice []
  exact (clip_jet B d e (by simp [S]; aprice []) (by unfold S; aprice [hp])).apply 0

section
variable [LocalGeoAPI] (s : Hy Patch) {x p : Hy (V 4)}
variable (hx : Roomy x) (hp : Ev (tick p ≠ 0))
include hx hp

lemma nib_jet (B : ℝ) :
    AllJetAt .base 1 (nib B s p) (x,0) := by
  have d : ‖(x,(0 : V 4))‖ ≲ 1 := by simpa [Prod.norm_def] using hx.size
  have a : AllJetAt .base 1 (fun z : PS 4 => z.2) (x,0) := by ajprice [d]
  unfold nib
  ajprice [a.comp_left (square_jet B hp), Patch.jet_freq s .base hx, d]

lemma nib_pull {B : ℝ} (hb : 65 ≤ B) {b : Budget} {G : Hy (PS 4 → ℝ)}
    (hg : ∀ ζ : Hy (V 4), Nice ζ → AllJetAt b 1 G (x,ζ)) :
    AllJetAt b 1 (fun z => G (nib B s p z)) (x,0) := by
  have d := nib_jet s hx hp B
  have k := hg (nib B s p (x,0)).2 <| nice_unit
    (hp.mono fun hp => by rw [nib]; dsimp; rw [smul_zero, add_zero, tick_freq, square_time hb hp])
    (by aprice [d.snd.val])
  change AllJetAt b 1 G (nib B s p (x,0)) at k
  ajprice [d,k]

end

/-! ## Pen policy -/

def pen (B : ℝ) (L : Lamp) : Pen where
  w := L.power
  rate j := L.rate j.pt.1
  mic y ζ := L.signal y (round B ζ)
  q s z := L.signal (s.pt z.1) (s.freq z.1 *ᵥ squareCut B z.2)

lemma rules [LocalGeoAPI] [Request] [Design] [Moment] [Horizon]
    {B : ℝ} (hb : 65 ≤ B) {L : Lamp} (h : L.Sound) :
    (pen B L).Rules where
  nonneg := h.positive
  w_zero := h.blank
  mic_zero y _ hy _ := congrFun (h.off y hy) _
  conic y p _ _ hr := congrArg (L.signal y) (round_scale _ p hr.ne')
  q_conic s x p r _ _ hr := by simp only [pen, square_scale _ _ hr.ne']
  normal j p r _ hw hp := by
    obtain ⟨a,e⟩ := square_normal B p r
    simp only [pen]
    rw [e,mulVec_add,chart_normal hw]
    exact h.shadow _ hw _ (by rw [tick_freq, square_time hb hp]; norm_num) _

lemma roomy {x : Hy (V 4)} (hx : Ev (‖x‖ ≤ 1/4)) : Roomy x :=
  hx.mono fun h => h.trans (by norm_num)

section
variable [Request] [Design] [Scene] [Span] {a : Hy Legs} {L : Hy Lamp}

lemma mic (h : Bright a L) (B : ℝ) : Symbol coarse 1 0 (pen B L).mic where
  per := h.sound.mono fun g _ _ y => congrFun (g.per y) _
  jet s x p hx hp := by
    unfold SymbolAt
    simp only [Real.rpow_zero,mul_one]
    have hp' : Ev (0 < ‖p‖) := by aprice [hp]
    have r : brk p ≲ ‖p‖ := by
      simp only [brk, sq]
      change √(1+p ⬝ᵥ p) ≲ ‖p‖
      hprice [hp]
    let map : Hy (PS 4 → PS 4) := fun z => (x+z.1, round B (p+brk p • z.2))
    have d : AllJetAt .base 1 (fun z : PS 4 => z.2) 0 := by ajprice []
    have e : AllJetAt coarse 1 map 0 := by
      unfold map
      ajprice [d.comp_left (round_jet B hp' r), hx]
    exact e.comp_left (g := over s L.signal) (by
      simpa [map] using h.jet s x _ (roomy hx) (round_nice B hp'))

end

/-- Moving back from coordinates in a frequency box. -/
lemma box_tan {q : PS 4 → ℝ} {p : V 4} {t : ℝ} (ht : t ≠ 0)
    {z v : PS 4} {a : ℝ}
    (h : HasTan z v (fun y => q (y.1,p+t • y.2)) a) :
    HasTan (z.1,p+t • z.2) (v.1,t • v.2) q a := by
  let m : PS 4 → PS 4 := fun y => (y.1,t⁻¹ • (y.2 - p))
  have e : m (z.1,p+t • z.2) = z := by simp [m,inv_smul_smul₀ ht]
  have d : HasTan (z.1,p+t • z.2) (v.1,t • v.2) m v := by
    have i := HasTan.id (z.1,p+t • z.2) (v.1,t • v.2)
    simpa [m,inv_smul_smul₀ ht] using i.fst.prod
      ((HasTan.const _ _ t⁻¹).smul (i.snd.sub (.const _ _ p)))
  rw [← e] at h
  simpa [m,smul_inv_smul₀ ht] using d.comp h

lemma reset {f g : PS 4 → ℝ} {z v : PS 4} {a : ℝ}
    (h : HasTan z v f a) (e : g =ᶠ[𝓝 z] f) : HasTan z v g a :=
  ⟨h.1.congr_of_eventuallyEq e, by rw [e.fderiv_eq,h.eq]⟩

lemma slice {q G : PS 4 → ℝ} {x p : V 4} {t : ℝ} {k : V 4 → ℝ} (i : Fin 4)
    (ht : t ≠ 0)
    (e : ∀ᶠ y in 𝓝 x, ∀ w, q (y,p+t • w) = k y * G (y,w))
    (hk : ContDiffAt ℝ 1 k x)
    (hg : ContDiffAt ℝ 1 G (x,0)) :
    ∀ᶠ w in 𝓝 0, px i q (x,p+t • w) = pd i k x * G (x,w) + k x * px i G (x,w) := by
  have c : ContinuousAt (fun w : V 4 => (x,w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually (hg.eventually (by simp))] with w hg
  have d := ((HasTan.id (x,w) (Pi.single i 1,0)).fst.comp
    (.of_diff (hk.differentiableAt one_ne_zero))).mul
      (.of_diff (hg.differentiableAt one_ne_zero))
  have a := (box_tan (p := p) (q := q) ht (reset d
    ((continuousAt_fst.eventually e).mono fun y h => h y.2))).eq
  simp only [smul_zero] at a
  exact a

lemma slices {q G : Hy (PS 4 → ℝ)} {x p : Hy (V 4)} {t : Hy ℝ}
    {b : Budget} {k : Hy (V 4 → ℝ)} {A M : Hy ℝ}
    (ht : Ev (t ≠ 0)) (hx : ‖x‖ ≲ 1)
    (e : Ev (∀ᶠ y in 𝓝 x, ∀ w, q (y,p+t • w) = k y * G (y,w)))
    (c : k x ≲[b] A)
    (hk : JetAt b 1 M k x)
    (hg : AllJetAt b 1 G (x,0)) :
    AllJetAt b A (fun w => q (x,p+t • w)) 0 ∧
    ∀ i : Fin 4, AllJetAt b M (fun w => px i q (x,p+t • w)) 0 := by
  refine ⟨?_, fun i => ?_⟩
  · have d : AllJetAt b A (fun w => k x * G (x,w)) 0 := by ajprice [hg,hx,c]
    exact d.congr (e.mono fun h => Eventually.of_forall h.self_of_nhds)
  have d : AllJetAt b M (fun w => pd i k x * G (x,w) + k x * px i G (x,w)) 0 := by
    have u : pd i k x ≲[b] M := by
      have s : JetAt b 0 M (pd i k) x := hk.pd i
      aprice [s.val]
    unfold px
    ajprice [u,hg,hg.fderiv,hx,hk.val]
  refine d.congr ?_
  filter_upwards [ht,e,hk.1,(hg 1).1] with _ a b c d
  exact slice i a b c d

section
variable [Request] [Design] [Scene] [LocalGeoAPI] {B : ℝ} (hb : 65 ≤ B)
include hb

lemma margin {L : Hy Lamp} {j : Hy Site} (h : Halo L j) (hx : Roomy j.x) :
    Margin (pen B L) j := by
  obtain ⟨k,G,e,c,hk,hg⟩ := h.detail
  have s := fun (p : Hy (V 4)) (hp : Ev (tick p ≠ 0)) =>
    slices (G := fun z => G (nib B j.s p z)) (k := k)
      (q := (pen B L).q j.s) (p := p) hp hx.size
      (e.mono fun he => he.mono fun y he w =>
        he (j.s.freq y *ᵥ squareCut B (p + tick p • w))) c hk
      (nib_pull j.s hx hp hb hg)
  refine ⟨h.one, h.size, ?_, fun p hp => (s p hp).1, fun p hp => (s p hp).2⟩
  intro p hp
  have hz : Ev (0 < ‖j.freq p‖) := hp.mono fun hp =>
    norm_pos_iff.mpr fun hz => hp (by
      have a : j.freq p 0 = -tick p := tick_freq ..; rw [hz, Pi.zero_apply] at a
      exact neg_eq_zero.mp a.symm)
  have d := (hg _ (round_nice B hz)).val
  have u : Ev ((pen B L).mic j.pt (j.freq p) = k j.x * G (j.x, round B (j.freq p))) :=
    e.mono fun he => he.self_of_nhds _
  change _ ≲[toll j] L.power j.pt.1
  aprice [d,u,c]

lemma policy [Span] {a : Hy Legs} {L : Hy Lamp} (h : Bright a L) :
    Policy (pen B L) where
  rules := h.sound.mono (rules hb)
  w := h.power
  target := h.target
  mic := mic h B
  margin _ hj := margin hb (h.halo _ hj) (roomy (hj.mono fun h => h.1))
  jet j hx p hp := by
    have r := roomy hx
    have d := nib_pull j.s r hp hb (fun ζ => h.jet j.s j.x ζ r)
    have e : AllJetAt coarse 1 (fun z : PS 4 => (j.x + z.1, z.2)) 0 := by ajprice [hx]
    exact e.comp_left (g := fun z => over j.s L.signal (nib B j.s p z)) (by simpa using d)

end

/-! ## Region of agreement -/

structure Wide (B : ℝ) (j : Site) (p : V 4) : Prop where
  tick_ne : tick p ≠ 0
  square : ‖p‖ ^ 2 < (B-1)*tick p ^ 2
  round : rad (j.freq p) ^ 2 < (B-1)*tick p ^ 2

lemma agree {B : ℝ} (L : Lamp) {j : Site} {p : V 4} (h : Wide B j p) :
    (pen B L).diff j p = 0 := by
  have e : -j.freq p 0 = tick p := by rw [Site.freq,tick_freq,neg_neg]
  simp only [Pen.diff,pen,square_eq h.tick_ne h.square.le]
  rw [round_eq (e.trans_ne h.tick_ne) (by rw [e]; exact h.round.le),e,mulVec_smul]
  exact sub_self _

lemma waterfront_tick {j : Site} {p : V 4} (h : waterfront j p) : tick p ≠ 0 := by
  unfold waterfront at h; aprice [h]

lemma width [LocalGeoAPI] {j : Hy Site} {p : Hy (V 4)} (hx : Roomy j.x)
    (h : Ev (waterfront j p)) :
    ‖p‖ ^ 2 + rad (j.freq p) ^ 2 ≲ tick p ^ 2 := by
  unfold waterfront height at h
  have t : Ev (j.freq p 0 = -tick p) := .of_forall (tick_freq ..)
  have a : ‖j.freq p‖ ≲ tick p := by
    have e : Ev (j.freq p = vecT _ _) := .of_forall (vecT_space _).symm
    hprice [sz e,t,h]
  have e : Ev (p = j.s.cot j.x *ᵥ j.freq p) := .of_forall (by intro _; rw [Site.freq,
    mulVec_mulVec,Patch.cot_freq,one_mulVec])
  hprice [sz e,a,(Patch.jet_cot j.s .base hx).val]

lemma exists_wide [LocalGeoAPI] :
    ∃ B : ℝ, 65 ≤ B ∧ Ev (∀ (j : Site), ‖j.x‖ ≤ 1/4 →
      ∀ p, waterfront j p → Wide B j p) := by
  obtain ⟨C,hc,h⟩ := uniformizeBound
    (fun z : Site × V 4 => ‖z.1.x‖ ≤ 1/4 ∧ waterfront z.1 z.2)
    (fun z => ‖z.2‖ ^ 2 + rad (z.1.freq z.2) ^ 2)
    (fun z => tick z.2 ^ 2)
    (fun _ hz => width (roomy (hz.mono fun h => h.1)) (hz.mono fun h => h.2))
  refine ⟨65 + C, by aprice [hc], h.mono fun h j hx p hp => ?_⟩
  have t := waterfront_tick hp
  have k := h (j,p) ⟨hx,hp⟩
  dsimp only at k
  exact ⟨t,by aprice [k,t],by aprice [k,t]⟩

/-! ## Changing scale in the wind formula -/

def zoom (a : ℝ) (z : PS 4) : PS 4 := (z.1,a • z.2)

lemma zoom_tan {a : ℝ} (ha : a ≠ 0) {q : PS 4 → ℝ} {z v : PS 4} {r : ℝ}
    (h : HasTan z v (fun y => q (zoom a y)) r) :
    HasTan (zoom a z) (zoom a v) q r := by
  simpa [zoom] using box_tan (p := 0) (z := z) (q := q) (a := r) (v := v) ha
    (by simpa [zoom] using h)

section
variable [Request] [Design]
variable {a : ℝ} (ha : a ≠ 0) {z : PS 4} (hz : tick z.2 = 1)
variable {F q : PS 4 → ℝ}
variable (hf : DifferentiableAt ℝ F z)
variable (e : ∀ᶠ y in 𝓝 z, q (zoom a y) = F y / tick y.2 ^ order)
include ha hz hf e

lemma zoom_diff (v : PS 4) :
    fderiv ℝ q (zoom a z) (zoom a v) =
      fderiv ℝ F z v - F z * (order * tick v.2) := by
  have d : HasTan z v (fun y => tick y.2) (tick v.2) := by
    simpa [tick,div_eq_mul_inv] using (((HasTan.id z v).snd.eval 0).neg.div
      (.const _ _ 8) (by norm_num))
  have h := (HasTan.of_diff hf).div (d.pow order) (by simp [hz])
  simp only [hz,one_pow] at h
  have k := (zoom_tan ha (reset h e)).eq
  rw [k]
  ring

lemma wind_zoom : wind q (zoom a z) = zoom a (-hvec F z) := by
  have ht : tick (zoom a z).2 = a := by rw [zoom]; dsimp; rw [tick_smul,hz,mul_one]
  rw [wind,ht,e.self_of_nhds,hz,one_pow,div_one]
  apply Prod.ext <;> funext i
  · have k := zoom_diff ha hz hf e (0,Pi.single i 1)
    rw [show zoom a (0,Pi.single i 1) = a • ((0,Pi.single i 1) : PS 4) from
      Prod.ext (smul_zero _).symm rfl,map_smul,smul_eq_mul] at k
    change -a * pξ i q _ + _ = - pξ i F z
    rw [neg_mul,pξ,pξ,k]
    simp only [tick,Pi.single_apply,eq_comm (a := i),order,
      Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    split <;> ring
  · have k : px i q (zoom a z) = px i F z := by
      simpa [px,tick,zoom] using zoom_diff ha hz hf e (Pi.single i 1,0)
    change a * px i q (zoom a z) = a * - -px i F z
    rw [k,neg_neg]

lemma blow_zoom {G g : PS 4 → ℝ}
    (hg : DifferentiableAt ℝ G z)
    (d : ∀ y, g (zoom a y) = -|a| * G y) :
    blow q g (zoom a z) = |a| * -fderiv ℝ F z (hvec G z) := by
  have k := (zoom_tan ha (reset ((HasTan.const z (-hvec F z) (-|a|)).mul
    (.of_diff hg)) (.of_forall d))).eq
  rw [blow, wind_zoom ha hz hf e, k, zero_mul,zero_add, neg_mul, neg_mul_eq_mul_neg]
  congr 2
  rw [expand_PS,expand_PS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [hvec]; ring

end

/-! ## Applying to the root -/

lemma root_scale {r : ℝ} {s : Sense} (hr : 0 ≤ s.val * r)
    (G : Mat 4 4) (ξ : V 3) :
    hroot G s (r • ξ) = |r| * hroot G .pos ξ := by
  cases s
  · have h : 0 ≤ r := by simpa [Sense.val] using hr
    rw [abs_of_nonneg h, hroot_smul _ _ h]
  · have h : 0 ≤ -r := by simpa [Sense.val] using hr
    rw [show r • ξ = -((-r) • ξ) by rw [neg_smul,neg_neg],
      show Sense.neg = -Sense.pos from rfl,
      hroot_neg,hroot_smul _ _ h,abs_of_nonpos (neg_nonneg.mp h)]

lemma ripple_zoom {r : ℝ} {s : Sense} (hr : 0 ≤ s.val * r)
    (a : Legs) (b : Bool) (c : Patch) (z : PS 4) :
    ripple s (a b) c (zoom r z) = -|r| * c.inChart (H (cloth a b)) z := by
  have e : s.val * r = |r| := by cases s <;> dsimp [Sense.val] at * <;> aprice [hr]
  simp only [ripple, zoom, tick_smul, mulVec_smul]
  rw [show ∀ ζ, space (r • ζ) = r • space ζ from fun _ => rfl,
    root_scale hr, ← mul_assoc,e]
  rw [Patch.inChart,H,cloth,tick_freq]
  ring

def center (j : Site) (p : V 4) : PS 4 := (j.x,(tick p)⁻¹ • p)
def ray (j : Site) (p : V 4) := j.freq (center j p).2

namespace Wide

variable {B : ℝ} {j : Site} {p : V 4} (h : Wide B j p)
include h

lemma return_center : zoom (tick p) (center j p) = (j.x,p) :=
  Prod.ext rfl (smul_inv_smul₀ h.tick_ne _)

lemma level : tick (center j p).2 = 1 :=
  (tick_smul _ _).trans (inv_mul_cancel₀ h.tick_ne)

lemma time : ray j p 0 = -1 := by rw [ray,Site.freq,tick_freq,h.level]

variable {a : Legs} {b : Bool} {s : Sense}
variable (hr : ripple s (a b) j.s (j.x,p) = 0)
variable (hg : RootReg (cloth a b j.pt))

omit h in
lemma branch (hr : ripple s (a b) j.s (j.x,p) = 0) (hg : RootReg (cloth a b j.pt)) :
    0 ≤ s.val * tick p :=
  (hg.base.hroot_nonneg s (space (j.freq p))).trans_eq (sub_eq_zero.mp hr).symm

include hr hg

lemma key : Key (cloth a b j.pt) (ray j p) := by
  have d := branch hr hg
  rw [← h.return_center,ripple_zoom d,mul_eq_zero] at hr
  exact ⟨h.time, hr.resolve_left (neg_ne_zero.mpr (abs_ne_zero.mpr h.tick_ne))⟩

variable [Request] [Design] [Moment] [Horizon] {L : Lamp}

omit hr hg in
lemma agrees (hl : L.Sound) :
    ∀ᶠ y in 𝓝 (center j p),
      (pen B L).q j.s (zoom (tick p) y) =
        j.s.inChart L.signal y / tick y.2 ^ order := by
  have ct : Continuous (fun z : PS 4 => tick z.2) :=
    ((continuous_apply _).comp continuous_snd).neg.div_const _
  have cp : ∀ᶠ y in 𝓝 (center j p), 0 < tick y.2 :=
    ct.continuousAt.eventually (lt_mem_nhds (by dsimp; rw [h.level]; norm_num))
  have cy : ∀ᶠ y in 𝓝 (center j p), ‖y.2‖^2 < (B-1)*tick y.2 ^ 2 := by
    apply (continuousAt_snd.norm.pow 2).eventually_lt
      (continuousAt_const.mul (ct.continuousAt.pow _))
    simp only [Pi.pow_apply,Pi.mul_apply]
    rw [h.level]
    change ‖(tick p)⁻¹ • p‖ ^ 2 < _
    rw [norm_smul]
    aprice [h.square,h.tick_ne]
  filter_upwards [cp, cy] with y hp hy
  simp only [pen,zoom]
  rw [square_scale _ _ h.tick_ne,square_eq hp.ne' hy.le,mulVec_smul,
    hl.scale _ _ (by rw [tick_freq]; exact neg_lt_zero.mpr hp) (inv_pos.mpr hp),
    inv_pow,div_eq_inv_mul]
  rfl

omit hg in
lemma blows [LocalGeoAPI] [SymbolAlg] (hl : L.Sound)
    (cf : ContDiffAt ℝ 1 (over j.s L.signal) (j.x,ray j p))
    (cg : Clean (cloth a b) j.pt (ray j p)) :
    blow ((pen B L).q j.s) (ripple s (a b) j.s) (j.x,p) =
      |tick p| * -ride (cloth a b) L.signal j.pt (ray j p) := by
  have c := cg.cd (s := j.s) (x := j.x)
  rw [← h.return_center,blow_zoom h.tick_ne h.level
    ((cd_chart (z := center j p) cf).differentiableAt one_ne_zero) (h.agrees hl)
    ((cd_chart (z := center j p) c).differentiableAt one_ne_zero)
    (ripple_zoom (branch hr cg.here) a b j.s),
    poisson_chart _ _ c cf]
  rfl

end Wide

variable [Request] [Design] [Scene] [Span]
variable [DispersionAPI] [SymbolAlg] [LocalGeoAPI]

lemma root {a : Hy Legs} {L : Hy Lamp} (h : Bright a L) (B : ℝ) :
    Ev (∀ b (j : Site), j.active → onSide b j.pt →
      ∀ s p, Wide B j p → ripple s (a b) j.s (j.x,p) = 0 →
      (pen B L).margin j * N ^ (-kap/1000) * |tick p| ≤
        blow ((pen B L).q j.s) (ripple s (a b) j.s) (j.x,p)) := by
  refine eventually_all.mpr fun b => ev_forall.mpr fun j =>
    ev_imp.mpr fun hj => ev_imp.mpr fun hb => ev_forall.mpr fun s => ev_forall.mpr fun p =>
    ev_imp.mpr fun hw => ev_imp.mpr fun hr => ?_
  have hs := hb.mono on_side
  have key : Ev (Key (cloth a b j.pt) (ray j p)) := by
    filter_upwards [hw,hr,(h.close b _ hs).ev eta_reg.base.eventually] with i hw hr g
    exact hw.key hr (g.reg (Deck.symm ..))
  have z := h.shore b hs key
  have hx : Roomy j.x := roomy (hj.mono fun h => h.1)
  filter_upwards [hw,hr,key,h.sound,cd1 (h.jet j.s _ _ hx z.nice),h.clean b z,h.root,hj,hb]
    with i hw hr key hl cf cg hroot hj hb
  rw [hw.blows hr hl cf cg, mul_comm |tick p|]
  exact mul_le_mul_of_nonneg_right (hroot _ _ _ hb hj.2 key) (abs_nonneg _)

public theorem beacon {f : Hy (ESU → Phase)} {L : Hy Lamp} (h : Bright (mast f) L) :
    ∃ P : Hy Pen, Beacon f P := by
  obtain ⟨B,hb,hw⟩ := exists_wide
  refine ⟨pen B L,policy hb h,fun _ hj => h.stitch _ _ hj (.of_forall rfl),
    hw.mono fun hw j hj p hp => agree _ (hw j hj.1 p hp), ?_⟩
  filter_upwards [hw,root h B] with i hw h j hj s p hp
  have d : onSide j.side j.pt := by
    simp only [onSide, Site.side, face, decide_eq_true_eq]
    split
    · assumption
    · exact not_le.mp ‹_›
  exact h _ j hj d s p (hw j hj.1 p hp)

end Script

/-! ## Putting the weight result together -/

public theorem solders_smooth [ReflectionAPI] [CovarianceAPI] [PairingAPI]
    {f : ESU → Phase} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (fun y => (f y).solder) ∧ Cm ESU ∞ (otherSolder f) := by
  have h : Cm ESU ∞ (fun y => (f y).solder) :=
    hf.postcomp PairingAPI.solder_smooth
  refine ⟨h,?_⟩
  rw [funext (CovarianceAPI.otherSolder_eq f)]
  exact fun _ => ReflectionAPI.pull_smooth le_rfl ReflectionAPI.turnSolder_turns
    .wall (f := fun y => (f y).solder) h.cmAt

public lemma valve (z : Action.State) : ‖z.vals.a‖ ≤ ‖z‖ :=
  (show ‖z.vals.a‖ ≤ ‖z.vals‖ from le_max_left ..).trans (le_max_left ..)

open CEFE in
public lemma graph_zero (p : ESU) : graph 0 p = 0 := by
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  have b : (ESU.A₀ i).br 0 = 0 :=
    (IsLinearMap.mk' (ESU.A₀ i).br (R := ℝ) (by poly_fam)).map_zero
  have e : Ederiv i (fun _ => (0 : Frm TAlg)) p = 0 := by
    simp [Ederiv,frD,mderiv,Function.comp_def]
  change ED₁ (fun _ => 0) p i j + (ESU.A₀ i).br 0 = 0
  simp [ED₁,b,e,sum4]

variable [Request] [Design] [Scene] [Pace]
variable [Dial] [Fleet] [Vessel] [Stage] [Primitive] [Strip.Seed] [Spine]

section
variable [Voyage] [Shot] [Span] [GoodShot] [Afloat]

public lemma actual_smooth : Ev (Cm ESU ∞ actual) :=
  spine_actual.mono fun h => h.2.smooth

lemma actual_solders [ReflectionAPI] [CovarianceAPI] [PairingAPI] :
    Ev (∀ b, Cm ESU 1 (trueLeg b)) := by
  filter_upwards [actual_smooth] with i h b
  cases b
  · exact (solders_smooth h).2.of_le (by simp)
  · exact (solders_smooth h).1.of_le (by simp)

variable [StageOK]

public lemma phV_smooth : Ev (Cm ESU ∞ phV) := by
  filter_upwards [StageOK.background, spine_actual] with i p h
  rw [h.1]; exact graph_cm (h.2.smooth.sub p.smooth)

public lemma phV_before : Ev (∀ p ∈ iSlab (Set.Iic 0), phV p = 0) := by
  filter_upwards [StageOK.background, spine_actual] with i g h p hp
  rw [h.1,paper]
  exact (graph_congr (h.2.smooth.sub g.smooth) cm_const
    (SlabLaw.thick_iSlab (by simp))
    (fun _ hq => sub_eq_zero.mpr (h.2.before hq)) hp).trans (graph_zero p)

end

variable [StageOK] [Bounds]

public lemma phV_paid [Voyage] [Shot] [Span] [GoodShot] [Primed] [GoodSpan] :
    Ev (Paid phV) :=
  paid (phV_smooth.mono fun h _ _ => h.cmAt) Primed.classical

variable [Sparse] [Timing] [LocalGeoAPI] [Null.Mosaic] [Null.MosaicOK] [Bench] [PacketAPI]

open scoped Years.TimePrice

/-- Use packet improvement through the lit interval. -/
lemma smaller [Voyage] [Shot] [Span] [GoodShot] [Sharp] [GoodSpan] [Sealed] [AtZero] :
    Ev (Smaller phV) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  let t : Hy ℝ := p.1
  by_cases left : Ev (t ≤ 0)
  · filter_upwards [left,phV_before,hp] with i ht h hp
    have e := h p ⟨ht,hp.2⟩
    rw [e]; change ‖(0 : CEFE.Frm CEFE.TAlg)‖ + _ ≤ _
    rw [norm_zero,norm_zero,zero_div,add_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg N_pos.le _)
  by_cases right : Ev (tT-10*L ≤ t)
  · have u : Ev (‖phV p‖ ≤ m^(0.03:ℝ)) := by
      filter_upwards [phV_paid,hp,right] with i h hp ht
      exact h.late _ hp ht [] (Nat.zero_le _)
    change Ev (_ + _ / P t ≤ _)
    have v : Ev (‖(phV p).vals.a‖ ≤ ‖phV p‖) := .of_forall (valve _)
    price [v,u,Timing.P_lower t]
  have ht : Ev (t ∈ lit) := by
    filter_upwards [ev_not.mpr left, ev_not.mpr right] with i l r
    exact ⟨by aprice [l,L_pos],by aprice [r,L_pos]⟩
  obtain ⟨C,hc,spot⟩ := find_cabin p ht
  filter_upwards [(PacketAPI.ready hc).gain,spot,hp] with i g s hp using g p s hp.2

variable [ReflectionAPI] [CovarianceAPI] [PairingAPI] [StageCost] [CabinAPI] [PhaseAPI]
variable [DispersionAPI] [SymbolAlg] [Leak.Rays.RayShape] [Leak.Rays.Stripe] [Leak.Rays.Global]

public theorem writeWeight : WeightAPI where
  build hf := by
    refine ⟨smaller,?_⟩
    obtain ⟨_,base⟩ := base_exists
    have deck := Transfer.deck hf
    obtain ⟨T,h⟩ := tickets base deck
    obtain ⟨_,g⟩ := glue base deck (fun C => T C C.metric) fun _ v =>
      h _ _ (Transfer.load hf actual_solders v (PacketAPI.ready v))
    obtain ⟨_,lamp⟩ := g.light
    exact Script.beacon lamp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.Hour.writeWeight

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour

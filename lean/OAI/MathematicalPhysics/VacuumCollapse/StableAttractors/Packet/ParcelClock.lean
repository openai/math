module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelMotion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling

-- internal

/-!
# Composition by plane shifts; the Leibniz rule

* First prove the fixed-carrier channel formula `Wire.stencil`:
  action of the composed symbol at tuned k expands over shifted
  frequencies l in the band via `transfer`. Uses recovery on
  stencil from sidebands `Wire.recover`, then plane testing.
* Then the two-step action expands as the same channel sum,
  via tapering on the tile `seal_channel` and DFT on the inner
  output. Thus `Packed.cp_assoc`, composition rule.
* Finally the Leibniz rule `Roll.cp_leibniz`, applying that composition for
  the position commutator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology

open Ep (K H)

open PS (Join Z3 Z4)
open Ep (p α) -- internal

open Gauge Parcel Net PO -- internal

-- Internal machinery has uniform standing instances (flight scales, good
-- background, complex normed spaces, join assumptions as applicable);
-- avoid threading variations throughout.

variable [Epoch] [Ladder] [Fact (Source.Good Ep.cfg Ep.rates)]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : ℋ Birth} {t : ℋ ℝ} {x : ℋ (X 3)} {s : ℋ ℝ}

/-! ## Composition -/

section

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [Join A B C] [Join.OK A B C]
  [Join B E D] [Join.OK B E D]
  [Join A D F] [Join.OK A D F]
  [Join C E F] [Join.OK C E F]

-- begin internal

namespace PO
open scoped Price
set_option linter.unusedSectionVars false

def freq [Cur] (b : Birth) (t : ℝ) (k : Key) := b.freq t (eta k)

/-- Position-frequency sample in aligned coordinates. -/
def point [Cur] (b : Birth) (t : ℝ) (x : X 3) (k : Key) : Z3 := (b.pos t x, freq b t k)

def radius : ℋ ℝ := K.val ^ (-pslope)

/-- Spatial taper for symbol samples: fixed relative to the aligned chart,
at the near-position radius. -/
def taper [Cur] (b : Birth) (t : ℝ) (y : X 3) :=
  cubeBell radius (b.pos t y - Cyl.focus)

/-- Inverse to `pos`. -/
def back (b : Birth) (t : ℝ) (y : X 3) := b.freq t (y - Cyl.focus)

theorem pos_back (b : Birth) (t : ℝ) (y : X 3) : b.pos t (back b t y) = y := by
  funext i
  rw [b.pos_apply, back, b.freq_apply, mul_inv_cancel_left₀ (b.scale_pos t i).ne', Pi.sub_apply]
  abel

theorem back_pos (b : Birth) (t : ℝ) (y : X 3) : back b t (b.pos t y) = y := by
  funext i
  rw [back, b.freq_apply, Pi.sub_apply, b.pos_apply, add_sub_cancel_left,
    inv_mul_cancel_left₀ (b.scale_pos t i).ne']

variable {k : ℋ Key} {z : ℋ Z3}

theorem pi_bound {n : ℕ} (x : ℋ (X n)) (i : Fin n) : K.g.Dom (x i) ‖x‖ := by
  have h : Ev (‖x i‖ ≤ ‖x‖) := Ev.all (norm_le_pi_norm x i)
  dust [h]

/-- Stronger position condition, stable under moving in the stencil. -/
def Core (y : ℋ (X 3)) := K.Bd (-0.95 * α * p) (y - Cyl.focus)

theorem box_core (hp : Shape b.parcel) (ht : Air b t) (hx : Ev (x ∈ b.parcel.box)) :
    Core (b.pos t x) := ht.pos_bd (hp.box_size hx)

theorem in_core (hc : Core (b.pos t x)) (hz : cpPlan.inBox 0 (point b t x k) z) :
    Core z.1 := by
  have h : K.Bd (-(0.7*p)) (z.1-b.pos t x) := hz.fst
  unfold Core at *
  have e : Ev (z.1-Cyl.focus = z.1-b.pos t x + (b.pos t x-Cyl.focus)) := by evt []; abel
  dust [h, hc, e]

theorem in_freq (hp : Shape b.parcel) (ht : Air b t) (hk : Ev (k ∈ b.parcel.band))
    (hz : cpPlan.inBox 0 (point b t x k) z) : NearFreq b t z.2 := by
  let w : ℋ (X 3) := b.freq t (eta k)
  have h : K.Bd (0.7*p+0) (z.2-w) := hz.snd
  obtain ⟨e, d⟩ := ht.band_freq hk
  constructor
  · have j : Ev (|(z.2-w) 0 / b.L t| < 0.01) := by
      dust [h, pi_bound (z.2-w) 0, ht.L_lo hp, show (0 : ℝ) < 0.01 by norm_num]
    evt [e, j]
    change |-(w 0) / _ - _| ≤ _ at e
    rw [Pi.sub_apply, sub_div] at j
    rw [neg_div] at e ⊢
    generalize (z.2 0 / b.L t) = a at *
    generalize (w 0 / b.L t) = u at *
    obtain ⟨l, r⟩ := abs_lt.mp j
    obtain ⟨L, R⟩ := abs_le.mp e
    constructor
    · linarith only [L, r]
    · linarith only [R, l]
  · have q : Ev (X.tail z.2 = X.tail (z.2-w) + X.tail w) := by
      evt []; rw [X.tail_sub, sub_add_cancel]
    change K.Bd _ (X.tail w) at d
    dust [h, d, q, Ev.all (X.norm_tail_le (z.2-w))]

theorem Core.near (hc : Core x) : NearPos x := by
  unfold NearPos pslope
  unfold Core at hc
  dust [hc]

theorem near_back (ht : Air b t) (hx : NearPos x) : K.Bd (1.1*p) (back b t x) := by
  unfold NearPos pslope at hx
  refine Scale.Bd.of_dom (Dom.pi fun i => ?_)
  simp only [back, Birth.freq_apply]
  dust [pi_bound (x-Cyl.focus) i, hx, ht.scale_low i, ht.2]

theorem back_tile (ht : Air b t) (hx : NearPos x) : Ev (back b t x ∈ tile) := by
  change Ev (‖back b t x‖ ≤ _)
  unfold rad; dust [near_back ht hx, Real.pi_pos]

theorem radius_pos : Ev (0 < radius) := Ev.all (Real.rpow_pos_of_pos K.pos _)

theorem taper_one (hc : Core (b.pos t x)) : Ev (taper b t x = 1) := by
  unfold Core at hc
  have h : Ev (‖b.pos t x - Cyl.focus‖ ≤ 0.99 * radius) := by
    unfold radius pslope; dust [hc, show (0 : ℝ) < 0.99 by norm_num]
  evt [radius_pos, h]
  exact cube_one radius_pos h

theorem taper_zero (hn : ¬ NearPos (b.pos t x)) :
    Ev (taper b t =ᶠ[𝓝 x] fun _ => 0) := by
  unfold NearPos at hn
  have h : Ev (radius < ‖b.pos t x - Cyl.focus‖) := by unfold radius; dust [hn]
  evt [radius_pos, h] with hr h
  have hc : Continuous (b.pos t) := by
    refine continuous_pi fun i => ?_
    simp only [Birth.pos_apply]; fun_prop
  filter_upwards [(hc.sub continuous_const).norm.continuousAt.eventually (lt_mem_nhds h)]
    with y hy
  exact cube_zero hr hy

/-- Comoving caps corresponding to `pslope` in aligned coordinates. -/
def stride [Cur] (b : Birth) (t : ℝ) (i : Fin 3) := K.val ^ pslope * b.scale t i

theorem stride_ne (b : ℋ Birth) (t : ℋ ℝ) (i : Fin 3) : Ev (stride b t i ≠ 0) :=
  Ev.all (mul_ne_zero (Real.rpow_pos_of_pos K.pos _).ne' (b.scale_pos t i).ne')

theorem taper_sym (b : ℋ Birth) (t : ℋ ℝ) (x : ℋ (X 3)) :
    K.g.Sym ⊤ (taper b t) x (stride b t) 1 := by
  apply sym_cube; intro i
  simp only [Pi.sub_apply, Birth.pos_apply, add_sub_cancel_left]
  apply drift_diag i (stride_ne b t i)
  unfold radius stride
  dust []

variable {c : ℋ (Z3 → B)} {n : ℝ}

theorem point_sym (hp : Shape b.parcel) (ht : Air b t) (hc : SliceSym b t c n)
    (hk : Ev (k ∈ b.parcel.band)) (hx : Ev (x ∈ b.parcel.box)) :
    cpPlan.S 0 c (point b t x k) pslope (-0.90*p) n := by
  intro z hz
  exact hc z.1 z.2 (in_core (box_core hp ht hx) hz).near (in_freq hp ht hk hz)

/-- The inner symbol at one frequency sample, spatially tapered. -/
def spool [Cur] (b : Birth) (t : ℝ) (c : Z3 → B) (k : Key) (y : X 3) :=
  taper b t y • c (point b t y k)

/-- Single key in band and symbol with the desired bounds. -/
structure Wire {b : ℋ Birth} {t : ℋ ℝ} (c : ℋ (Z3 → B)) (n : ℝ) (k : ℋ Key) :
    Prop where
  shape : Shape b.parcel
  air : Air b t
  slice : SliceSym b t c n
  band : Ev (k ∈ b.parcel.band)

namespace Wire
variable (w : Wire (b := b) (t := t) c n k)
include w

theorem sym (x : ℋ (X 3)) :
    K.g.Sym ⊤ (spool b t c k) x (stride b t) (K.val^n) := by
  by_cases hx : NearPos (b.pos t x)
  · have h := w.slice _ _ hx (w.air.near_freq w.shape w.band)
    refine ((taper_sym b t x).smul (h.comp (f := fun y => point b t y k) ?_)).mono
      (by dust [])
    exact Fits.prodMk
      (fits_pos (stride_ne b t)
        (fun _ => Ev.all (Real.rpow_pos_of_pos K.pos _).ne') (fun _ => Dom.refl) x)
      (Fits.const _)
  refine Sym.zero.congr ?_
  evt [taper_zero hx] with h
  filter_upwards [h] with y hy
  rw [spool, hy, zero_smul]

theorem focus (i : Fin 3) : Focus (spool b t c k) i := by
  intro y hy
  have h : ¬ NearPos (b.pos t y) := by
    intro hx
    have h := near_back w.air hx
    simp only [back_pos] at h
    dust [h, pi_bound y i, hy]
  evt [taper_zero h] with h
  rw [spool, h.self_of_nhds, zero_smul]

theorem sample : Sample (spool b t c k) (K.val^n) := by
  refine ⟨fun y => (w.sym y).cost (fun i => ?_), w.focus⟩
  unfold high stride pslope
  dust [w.air.scale_small i]

theorem coeff (r : ℋ Key) : K.Modt (ft (spool b t c k) r) := by
  have h := dom_ft (fun _ _ => (w.sym _).val) r
  dust [h]

variable {r : ℋ Key}

/-- Its sidebands with significant response: aligned frequency
bounded by `pslope`, comoving frequency power-small. -/
theorem significant (hr : Ev (r ∈ keys)) (hn : ¬ K.Negl (ft (spool b t c k) r)) :
    K.Bd pslope (freq b t r) ∧ K.Bd (-0.9*α*p) (eta r) := by
  have h (i : Fin 3) : K.g.Dom (eta r i) (stride b t i) := by
    by_contra hu
    dust [ft_decay w.sym (w.focus i) hr hu, hn]
  unfold stride at h
  constructor <;> refine Scale.Bd.of_dom (Dom.pi fun i => ?_)
  · simp only [freq, Birth.freq_apply]
    dust [h i]
  · specialize h i
    unfold pslope at h
    dust [h, w.air.scale_small i]

end Wire

/-- Interior condition in the band; holds on significant modes of packed profiles. -/
structure Tone (b : ℋ Birth) (k : ℋ Key) : Prop where
  tuned : Tuned b.parcel (eta k 0)
  small : K.g.Dom (eta k) b.parcel.tone

theorem Tone.add (ht : Tone b k) (hp : Shape b.parcel) {r : ℋ Key}
    (hr : K.Bd (-0.9*α*p) (eta r)) : Ev (k+r ∈ b.parcel.band) := by
  apply hp.band_mem
  · apply ht.tuned.move
    simp only [eta_add, Pi.add_apply, add_sub_cancel_left]
    dust [hr, hp.tone_lo, pi_bound (eta r) 0]
  · simp only [eta_add]
    dust [hr, hp.tone_lo, ht.small]

theorem band_sub {l : ℋ Key} (hk : Ev (k ∈ b.parcel.band))
    (hl : Ev (l ∈ b.parcel.band)) : Ev (l-k ∈ keys) := by
  apply key_of_eta
  simp only [eta_sub]
  dust [(band_bounds hk).2.2, (band_bounds hl).2.2]

/-- Mode on the stencil. -/
def ringback [Cur] (b : Birth) (t : ℝ) (r : Key) (v : B) (z : Z3) :=
  plane r (back b t z.1) • v

/-- At `Core` positions the stencil probes, synthesize the symbol
at `k` using just the shifts `l-k` for `l` in band. Indeed
all significant shifts stay inside the band. -/
theorem Wire.recover (w : Wire (b := b) (t := t) c n k) (ht : Tone b k) (hz : Core z.1) :
    K.Negl (c (z.1, freq b t k) - ∑ l ∈ b.parcel.band,
      ringback b t (l-k) (ft (spool b t c k) (l-k)) z) := by
  let g : ℋ (Key → B) := fun r => ringback b t r (ft (spool b t c k) r) z
  let S : ℋ (Finset Key) := b.parcel.band.image (fun l => l-k)
  have j : Dust ((∑ r ∈ keys, g r) - ∑ r ∈ S, g r) 1 := by
    apply dust_subset keys_modt
    · have h : Ev (∀ l ∈ b.parcel.band, l-k ∈ keys) := Ev.forall_iff.mpr
        (fun l => Ev.imp_iff.mpr (band_sub w.band))
      evt [h]
      exact Finset.image_subset_iff.mpr h
    intro r hr hn
    have h : K.Negl (ft (spool b t c k) r) := by
      by_contra he
      apply hn
      evt [ht.add w.shape (w.significant hr he).2] with h
      exact Finset.mem_image.mpr ⟨_, h, add_sub_cancel_left ..⟩
    dsimp only [g, ringback]
    dust [h, dom_plane r (back b t z.1)]
  have hc : Core (b.pos t (back b t z.1)) := by simpa only [pos_back]
  have h := w.sample.rec_val (back_tile w.air hz.near)
  change Dust ((∑ r ∈ keys, g r) - _) _ at h
  have h : Dust (spool b t c k (back b t z.1) - ∑ r ∈ keys, g r) 1 := by dust [h.symm]
  have h' : K.Negl (spool b t c k (back b t z.1) - ∑ r ∈ S, g r) := by dust [h.trans j]
  refine h'.congr ?_
  evt [taper_one hc] with hc
  unfold S
  rw [spool, hc, one_smul, point, pos_back, Finset.sum_image]
  exact fun i _ j _ => sub_left_inj.mp

theorem ring_eq [Cur] (b : Birth) (t : ℝ) (r : Key) (v : B) (z : Z3) :
    ringback b t r v z =
      PS.plane (freq b t r) z • (plane r (back b t 0) • v) := by
  unfold ringback plane
  change _ = cis (∑ i, z.1 i * freq b t r i) • _
  rw [smul_smul, ← cis_add]
  have e : dotProduct (eta r) (back b t z.1) = (∑ i, z.1 i * freq b t r i) +
      dotProduct (eta r) (back b t 0) := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [freq, back, Birth.freq_apply, Pi.sub_apply, Pi.zero_apply]
    ring
  rw [e]

theorem plan_one : cpPlan.K.Bd 0 (1 : ℋ ℝ) := by
  change K.Bd _ _
  dust []

theorem plan_gap : -0.90*p < -(cpPlan.d+0) := by
  change _ < -(0.7*p+0)
  price

variable {a : ℋ (Z3 → A)} {m : ℝ}

theorem prod_negl (ha : cpPlan.S 0 a z pslope (-0.90*p) m)
    (hc : ∀ u : ℋ Z3, cpPlan.inBox 0 z u → K.Negl (c u)) :
    K.Negl (cpPlan.prod 1 a c z) := by
  intro d
  have h : K.Bd (m + (d-m)) (cpPlan.prod 1 a c z) := cpPlan.prod_bd plan_one
    (fun _ hu => (ha.move hu).bd) (fun _ hu => hc _ hu _)
  dust [h]

theorem point_modt (hp : Shape b.parcel) (ht : Air b t) (ha : SliceSym b t a m)
    (hk : Ev (k ∈ b.parcel.band)) (hx : Ev (x ∈ b.parcel.box)) :
    K.Modt (a (point b t x k)) := ⟨_, (point_sym hp ht ha hk hx).bd⟩

theorem plane_channel (hp : Shape b.parcel) (ht : Air b t)
    (ha : SliceSym b t a m) (hk : Ev (k ∈ b.parcel.band)) (hx : Ev (x ∈ b.parcel.box))
    {l : ℋ Key} (hl : Ev (l ∈ b.parcel.band))
    {v : ℋ B} (hv : K.Modt v)
    (hs : ¬ K.Negl v → K.Bd pslope (freq b t (l-k))) :
    K.Negl (cpPlan.prod 1 a (ringback b t (l-k) v) (point b t x k) -
      plane (l-k) x • Join.m (a (point b t x l)) v) := by
  have j := point_sym hp ht ha hk hx
  by_cases hn : K.Negl v
  · apply Scale.Negl.sub
    · apply prod_negl j
      intro u _
      unfold ringback
      dust [hn, dom_plane (l-k) (back b t u.1)]
    · dust [hn, point_modt hp ht ha hl hx, dom_plane (l-k) x, m_bound (a (point b t x l)) v]
  have hd : pslope < cpPlan.d := by change 0.02*α*p < 0.7*p; price
  have hv' : K.Modt (plane (l-k) (back b t 0) • v) := by
    dust [hv, dom_plane (l-k) (back b t 0)]
  refine (j.plane plan_one plan_gap (hs hn) hd hv').congr ?_
  evt []
  simp only [← ring_eq, one_smul]
  have e : ((point b t x k).1, (point b t x k).2 + freq b t (l-k)) = point b t x l := by
    refine Prod.ext rfl ?_
    funext i
    simp only [point, freq, eta_sub, Pi.add_apply, Birth.freq_apply, Pi.sub_apply]
    ring
  rw [e, ← Join.m_smul_right, ← ring_eq, ringback, Join.m_smul_right]
  simp only [point, back_pos]

/-- Transfer amplitude from key `k` to key `l`, including the phase shift. -/
def transfer [Cur] (b : Birth) (t : ℝ) (a : Z3 → A) (c : Z3 → B) (x : X 3) (k l : Key) :=
  plane (l-k) x • Join.m (a (point b t x l)) (ft (spool b t c k) (l-k))

/-- Stencil product at `k`, via recovery and plane testing. -/
theorem Wire.stencil (w : Wire (b := b) (t := t) c n k) (ha : SliceSym b t a m)
    (hx : Ev (x ∈ b.parcel.box)) (ht : Tone b k) :
    K.Negl (cpPlan.prod 1 a c (point b t x k) -
      ∑ l ∈ b.parcel.band, transfer b t a c x k l) := by
  let g : ℋ (Key → Z3 → B) :=
    fun l => ringback b t (l-k) (ft (spool b t c k) (l-k))
  have h₁ := prod_negl (c := fun z => c (z.1, freq b t k) - ∑ l ∈ b.parcel.band, g l z)
    (point_sym w.shape w.air ha w.band hx)
    (fun _ hz => w.recover ht (in_core (box_core w.shape w.air hx) hz))
  have h₂ : K.Negl (∑ l ∈ b.parcel.band,
      (cpPlan.prod 1 a (g l) (point b t x k) - transfer b t a c x k l)) := by
    refine Scale.Negl.hsum (band_modt b.parcel) fun l hl =>
      plane_channel w.shape w.air ha w.band hx hl (w.coeff _)
        (fun hn => (w.significant (band_sub w.band hl) hn).1)
  refine (h₁.add h₂).congr ?_
  evt []
  rw [PS.Plan.prod_sub_right, PS.Plan.prod_sum_right, Finset.sum_sub_distrib,
    sub_add_sub_cancel]
  rfl

theorem Wire.stencil_modt (w : Wire (b := b) (t := t) c n k) (ha : SliceSym b t a m)
    (hx : Ev (x ∈ b.parcel.box)) :
    K.Modt (cpPlan.prod 1 a c (point b t x k) -
      ∑ l ∈ b.parcel.band, transfer b t a c x k l) := by
  have h (l : ℋ Key) (hl : Ev (l ∈ b.parcel.band)) :
      K.g.Dom (transfer b t a c x k l) (K.val^(m+n)) := by
    unfold transfer
    have j : K.Bd m (a (point b t x l)) := (point_sym w.shape w.air ha hl hx).bd
    dust [j, dom_ft (fun _ _ => (w.sym _).val) (l-k), dom_plane (l-k) x,
      m_bound (a (point b t x l)) (ft (spool b t c k) (l-k))]
  have j : K.Bd (m+n) (cpPlan.prod 1 a c (point b t x k)) :=
    ((point_sym w.shape w.air ha w.band hx).prod
      (point_sym w.shape w.air w.slice w.band hx) plan_one).bd
  dust +defeq [j, Dom.hsum_card h, band_modt b.parcel]

variable {f : ℋ (X 3 → E)}

/-! ### Two-step action -/

/-- Sealed inner action (for the DFT) can be replaced by tapered inner action. -/
theorem seal_channel (hf : Packed b.parcel f s) (hp : Shape b.parcel) (ht : Air b t)
    (hc : SliceOK b t c n) (hx : Ev (x ∈ tile)) :
    Dust (b.parcel.sealAt (cpOp b t c f) x - taper b t x • cpOp b t c f x) s := by
  by_cases he : Ev (x ∈ b.parcel.box)
  · have h : Dust (b.parcel.sealAt (cpOp b t c f) x - cpOp b t c f x) s := by
      dust [(hf.cp hp ht hc).dust_seal hp he]
    apply h.congr
    evt [taper_one (box_core hp ht he)] with j
    rw [j, one_smul]
  apply Dust.sub
  · apply Dust.zero.congr
    evt [hp.seal_off (f := cpOp b t c f) he] with e
    exact e.self_of_nhds.symm
  by_cases hn : NearPos (b.pos t x)
  · have j := hf.cp_off hp ht (fun _ h => hc.sym _ _ hn h)
      (hc.radial _ hn) hx (Ev.not_iff.mpr he)
    dust [j, (taper_sym b t x).val]
  apply Dust.zero.congr
  evt [taper_zero hn] with h
  rw [h.self_of_nhds, zero_smul]

theorem taper_ft [Cur] (b : Birth) (t : ℝ) (c : Z3 → B) (f : X 3 → E) (l : Key) :
    ft (fun y => taper b t y • cpOp b t c f y) l =
      ∑ k ∈ b.parcel.band, Join.m (ft (spool b t c k) (l-k)) (b.parcel.hear f k) := by
  simp only [← ft_plane]
  simp only [ft, cpOp, spool, m_sum_left, m_real_left, Join.m_smul_left,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_comm (taper b t _) (plane _ _), point, freq]

/-- Double channel read as an action. -/
def relay [Cur] (b : Birth) (t : ℝ) (a : Z3 → A) (c : Z3 → B) (f : X 3 → E) (x : X 3) :=
  ∑ l ∈ b.parcel.band, plane l x • Join.m (a (point b t x l))
    (ft (fun y => taper b t y • cpOp b t c f y) l)

theorem relay_eq [Cur] (b : Birth) (t : ℝ) (a : Z3 → A) (c : Z3 → B)
    (f : X 3 → E) (x : X 3)
    (hm : ∀ (u : A) (v : B) (w : E), Join.m (Join.m u v) w = Join.m u (Join.m v w)) :
    relay b t a c f x = ∑ k ∈ b.parcel.band, plane k x •
      Join.m (∑ l ∈ b.parcel.band, transfer b t a c x k l) (b.parcel.hear f k) := by
  simp only [relay, taper_ft, transfer, m_sum_right, m_sum_left, Finset.smul_sum,
    Join.m_smul_left, hm, smul_smul, ← plane_add, add_sub_cancel]
  rw [Finset.sum_comm]

theorem channel_right (x : ℋ (X 3)) (k : ℋ Key) {u : ℋ A} {v v' : ℋ B}
    (hu : K.Modt u) (hv : Dust (v-v') s) :
    Dust (plane k x • Join.m u v - plane k x • Join.m u v') s := by
  simp only [← smul_sub, ← Join.m_sub_right]
  dust [hu, hv, dom_plane k x, m_bound u (v-v')]

theorem channel_left (hf : Packed b.parcel f s) (hp : Shape b.parcel)
    (x : ℋ (X 3)) (hk : Ev (k ∈ b.parcel.band)) {u u' : ℋ C}
    (hu : K.Modt (u-u')) (hn : Tone b k → K.Negl (u-u')) :
    Dust (plane k x • Join.m u (b.parcel.hear f k) -
      plane k x • Join.m u' (b.parcel.hear f k)) s := by
  simp only [← smul_sub, ← Join.m_sub_left]
  have j := m_bound (u-u') (b.parcel.hear f k)
  by_cases h : Dust (b.parcel.hear f k) s
  · dust [hu, h, j, dom_plane k x]
  obtain ⟨ht, hs, -⟩ := hf.hear_tuned hp (band_bounds hk).1 h
  dust [hn ⟨ht, hs⟩, j, dom_plane k x, hf.hear_bound hp k, rad_mag]

end PO

-- end internal

/-- Composition agrees with the local stencil product. -/
public theorem Packed.cp_assoc
    {f : ℋ (X 3 → E)} {a : ℋ (Z3 → A)} {c : ℋ (Z3 → B)} {m n : ℝ}
    (hf : Packed b.parcel f s) (hp : Shape b.parcel) (ht : Air b t)
    (ha : SliceSym b t a m) (hc : SliceOK b t c n)
    (hx : Ev (x ∈ b.parcel.box))
    (hm : ∀ (u : A) (v : B) (w : E),
      Join.m (Join.m u v) w = Join.m u (Join.m v w)) :
    Dust (cpOp b t a (cpOp b t c f) x - cpOp b t (cpPlan.prod 1 a c) f x) s := /-impl-/ by
  refine Dust.trans (y := relay b t a c f x) ?_ (Dust.symm ?_)
  · refine Dust.sum_sub (band_modt b.parcel) fun k hk =>
      channel_right x k (point_modt hp ht ha hk hx) (dust_ft_sub ?_ _)
    intro i hi
    exact seal_channel hf hp ht hc (by evt [hi]; exact loc_tile hi)
  · simp (disch := exact hm) only [relay_eq]
    refine Dust.sum_sub (band_modt b.parcel) fun k hk => ?_
    have w : Wire (b := b) (t := t) c n k := ⟨hp, ht, hc.sym, hk⟩
    exact channel_left hf hp x hk (w.stencil_modt ha hx) (w.stencil ha hx)

end

/-! ## Clock: differentiation in a fixed physical chart

A physical derivative acts on the profile by adding to `clock` times
comoving time derivative a sum of affine velocities `speed` times physical
spatial derivatives.
To commute it across cpOp, the nontrivial part on the profile side is cpOp
on speed times gradient. Use composition with the position multiplier (speed),
then the spatial derivative rule. The position commutator contributes
a frequency-derivative term (`boost`), matching the frequency drift on the
other side when differentiating the action formula.
-/

variable [Join A E F] [Join.OK A E F]

-- begin internal

namespace PO
set_option linter.unusedSectionVars false

def page (f : X 4 → E) (t : ℝ) (x : X 3) := f (X.cons t x)
def lineSym (a : Z4 → A) (t : ℝ) (z : Z3) := a (X.cons t z.1, z.2)

def resonate (i : Fin 3) (a : Z3 → A) (z : Z3) :=
  (Complex.I * (z.2 i : ℂ)) • a z

variable {k : ℋ Key} {a : ℋ (Z3 → A)} {g : ℋ (X 3 → E)}

def Active (b : ℋ Birth) (t : ℋ ℝ) (x : ℋ (X 3)) (a : ℋ (Z3 → A)) : Prop :=
  ∀ k : ℋ Key, Ev (k ∈ b.parcel.band) → K.Modt (a (point b t x k))

theorem Active.right (ha : Active b t x a) (hp : Shape b.parcel)
    {f : ℋ (X 3 → E)}
    (h : ∀ y : ℋ (X 3), Ev (y ∈ b.parcel.box) → Dust (f y - g y) s) :
    Dust (cpOp b t a f x - cpOp b t a g x) s := by
  simp only [← cpOp_sub_right]
  exact cp_right_dust hp ha h

variable {f : ℋ (X 4 → E)}

/-- Spatial derivative on the right corresponds to the resonating
frequency factor. -/
theorem Active.spatial (ha : Active b t x a)
    (hf : Roll b.parcel f t fastT s) (hp : Shape b.parcel) (ht : Air b t) (i : Fin 3) :
    Dust (cpOp b t a (page (b.pt i.succ f) t) x -
      cpOp b t (resonate i a) (page f t) x) s := by
  let g : ℋ (X 3 → E) := page f t
  let u : ℋ ℝ := (b.scale t i)⁻¹
  refine Dust.trans (ha.right hp (g := fun y => u • pd i g y) ?_) (Dust.symm ?_)
  · intro y hy
    apply Dust.of_eq
    evt [(hf.loc y hy).ev_one le_top] with h
    rw [page, b.pt_succ h]
    exact congrArg (u • ·) (pd_slice i h).symm
  · refine emit_exchange (u := scan b t (resonate i a)) (v := scan b t a)
      (a := fun k => Complex.I * (b.freq t (eta k) i : ℂ))
      (fun _ _ => .all rfl) ha (fun k hk => ?_)
    have hg : Packed b.parcel g s := hf.slice
    have hd := hg.hear_pd hp i (band_bounds hk).1
    have h : Dust (u • (b.parcel.hear (pd i g) k -
        (Complex.I * (eta k i : ℂ)) • b.parcel.hear g k)) s := by
      unfold u
      dust +defeq [hd, ht.scale_low i, ht.2]
    refine h.congr ?_
    evt []
    rw [smul_sub, Birth.freq_apply, Complex.ofReal_mul, mul_left_comm Complex.I,
      mul_smul (Complex.ofReal _)]
    exact congrArg (· - _) (hear_map (mulR E u) b.parcel (pd i g) k).symm

theorem shrink_L (hp : Shape b.parcel) (ht : Air b t) {v : ℋ E}
    (h : Dust v (s*b.L t)) : Dust v s := by
  dust [h, ht.L_hi hp]

def clock (d : Fin 4) := axis (X 4) d 0

def drift (d : Fin 4) (i : Fin 3) := -Birth.slope i * clock d

def offset (d : Fin 4) (i : Fin 3) :=
  axis (X 4) d i.succ - drift d i * Cyl.focus i

def speed (d : Fin 4) (i : Fin 3) (x : X 3) :=
  offset d i + drift d i * x i

/-- Position multiplier for speed. -/
def gas (d : Fin 4) (i : Fin 3) (z : Z3) : ℂ := speed d i z.1

theorem near_size (hx : NearPos x) : K.Bd 0 x := by
  unfold NearPos pslope at hx
  dust [hx]

theorem speed_modt (hx : NearPos x) (d : Fin 4) (i : Fin 3) :
    K.Modt (speed d i x) := by
  unfold speed
  dust [near_size hx, pi_bound x i]

theorem gas_slice (b : ℋ Birth) (t : ℋ ℝ) (d : Fin 4) (i : Fin 3) :
    SliceOK b t (gas d i) 0 := by
  constructor
  · intro x ξ hx _
    have h : K.g.Sym ⊤ (fun z : Z3 => z.1 i) (x, ξ) cpCaps 1 := by
      refine (Drift.coord_self (E := Z3) (Sum.inl i) ?_).sym ?_
      · change K.g.Dom _ (1 * K.val ^ pslope)
        unfold pslope; dust []
      · change K.g.Dom (x i) _
        dust [pi_bound x i, near_size hx]
    simp only [Real.rpow_zero]
    exact ((Sym.fixed (offset d i)).add
      (((Sym.fixed (drift d i)).mul h).mono (by dust []))).clm Complex.ofRealCLM
  · intro x hx θ _
    have h : K.Modt (Complex.ofReal (speed d i x)) := by dust [speed_modt hx d i]
    exact ⟨1, Ev.all (by intro; constructor <;> norm_num), Scale.Plot.const h⟩

def accelerate (b : Birth) (t : ℝ) (d : Fin 4) (i : Fin 3) (g : X 3 → E) (x : X 3) :=
  speed d i (b.pos t x) • g x

theorem cp_gas (hg : Packed b.parcel g s) (hp : Shape b.parcel) (ht : Air b t)
    (d : Fin 4) (i : Fin 3) (hx : Ev (x ∈ b.parcel.box)) :
    Dust (accelerate b t d i g x - cpOp b t (gas d i) g x) s := by
  have h := (hg.play hp hx).symm
  have j := speed_modt (ht.near_pos hp hx) d i
  unfold accelerate cpOp gas
  simp only [Join.m_scalar, Complex.coe_smul, smul_comm (_ : ℂ) (speed _ _ _),
    ← Finset.smul_sum, ← smul_sub]
  dust [h, j]

/-- Result of composing with `gas`. -/
def boost (d : Fin 4) (i : Fin 3) (a : Z3 → A) (z : Z3) :=
  gas d i z • a z - (Complex.I * (drift d i : ℂ)) • pd (.inr i) a z

section
local instance (priority := low) : Join A ℂ A := ⟨fun x z => z • x⟩
local instance (priority := low) : Join.OK A ℂ A :=
  ⟨(ContinuousLinearMap.lsmul ℂ ℂ).flip, fun _ _ => rfl⟩

variable {m : ℝ}

theorem modt_point (hp : Shape b.parcel) (ht : Air b t) (hx : Ev (x ∈ b.parcel.box))
    (hk : Ev (k ∈ b.parcel.band)) : K.Modt (point b t x k) := by
  refine ⟨1.04*p, Scale.Bd.of_dom (Dom.prodMk ?_ ?_)⟩
  · dust [near_size (ht.near_pos hp hx)]
  · unfold freq
    dust [Dom.pi (freq_dom hp ht hk), ht.L_hi hp]

theorem gas_eq (d : Fin 4) (i : Fin 3) :
    gas d i = (fun z => (offset d i : ℂ) + (drift d i : ℂ) • PS.pos i z) := by
  funext z
  rw [gas, speed, Complex.ofReal_add, Complex.ofReal_mul]
  rfl

theorem boost_shift (d : Fin 4) (i : Fin 3) {z : ℋ Z3}
    (ha : cpPlan.S 0 a z pslope (-0.90*p) m) (hz : K.Modt z) :
    K.Negl (cpPlan.prod 1 a (gas d i) z - boost d i a z) := by
  have hv : K.Modt (Complex.ofReal (offset d i)) := by dust []
  have h := ha.pos_right plan_one plan_gap hz i
  have j : K.Negl (Complex.ofReal (drift d i) •
      (cpPlan.prod 1 a (PS.pos i) z -
      (PS.pos i z • a z - Complex.I • pd (.inr i) a z))) := by
    change K.Negl _ at h
    simp only [Complex.ofReal_one, mul_one] at h
    dust +defeq [h]
  refine ((ha.const_right plan_one plan_gap hv).add j).congr ?_
  evt []
  rw [boost, gas_eq, PS.Plan.prod_add_right, PS.Plan.prod_smul_right]
  have e : Join.m (a z) (Complex.ofReal (offset d i)) =
      Complex.ofReal (offset d i) • a z := rfl
  simp only [e, smul_eq_mul]
  module

/-- Speed times spatial derivative on the right corresponds to
boosting the symbol and then applying the resonating factor. -/
theorem boost_gradient (d : Fin 4) (i : Fin 3) (hf : Roll b.parcel f t fastT s)
    (hp : Shape b.parcel) (ht : Air b t) (ha : SliceSym b t a m)
    (hx : Ev (x ∈ b.parcel.box)) :
    Dust (cpOp b t a (accelerate b t d i (page (b.pt i.succ f) t)) x -
      cpOp b t (resonate i (boost d i a)) (page f t) x) s := by
  have ac : Active b t x a := fun _ hk => point_modt hp ht ha hk hx
  have hv := gas_slice b t d i
  have shift (k : ℋ Key) (hk : Ev (k ∈ b.parcel.band)) :=
    boost_shift d i (point_sym hp ht ha hk hx) (modt_point hp ht hx hk)
  have bc : Active b t x (boost d i a) := by
    intro k hk
    have h : K.Modt (cpPlan.prod 1 a (gas d i) (point b t x k)) :=
      ⟨_, ((point_sym hp ht ha hk hx).prod (point_sym hp ht hv.sym hk hx) plan_one).bd⟩
    dust [shift k hk, h]
  have hm (u : A) (v : ℂ) (w : E) : Join.m (Join.m u v) w = Join.m u (Join.m v w) :=
    (Join.m_smul_left v u w).trans (Join.m_smul_right v u w).symm
  have j : Packed b.parcel (page (b.pt i.succ f) t) (s * b.L t) := (hf.pt ht hp i.succ).slice
  refine Dust.trans (shrink_L hp ht ?_) (bc.spatial hf hp ht i)
  refine (ac.right hp (fun _ hy => cp_gas j hp ht d i hy)).trans ?_
  refine (j.cp_assoc hp ht ha hv hx hm).trans ?_
  simp only [← cpOp_sub_left]
  exact j.cp_left_dust hp shift

end

def advect (b : Birth) (t : ℝ) (d : Fin 4) (f : X 4 → E) (x : X 3) :=
  clock d • page (pd 0 f) t x +
    ∑ i, accelerate b t d i (page (b.pt i.succ f) t) x

theorem pt_advect (b : Birth) (t : ℝ) (d : Fin 4) (f : X 4 → E) (x : X 3)
    (hf : CAt 1 f (X.cons t x)) :
    b.pt d f (X.cons t x) = advect b t d f x := by
  cases d using Fin.cases with
  | succ i =>
    simp [advect, accelerate, speed, offset, drift, clock, axis_apply, page,
      (Fin.succ_ne_zero i).symm]
  | zero =>
    rw [b.pt_zero hf]
    have hc : clock 0 = 1 := by simp [clock, axis_apply]
    unfold advect
    rw [hc, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => ?_))
    have e : speed 0 i (b.pos t x) = -(Birth.slope i * x i) * b.scale t i := by
      simp [speed, offset, drift, hc, axis_apply, Birth.pos_apply]
      ring
    rw [accelerate, e, page, b.pt_succ hf, smul_smul]
    rw [X.cons_zero, mul_inv_cancel_right₀ (b.scale_pos t i).ne', neg_smul]
    rfl

theorem cp_sum [Cur] (b : Birth) (t : ℝ) (a : Z3 → A) (x : X 3)
    {I : Type} (u : I → X 3 → E) (r : Finset I) :
    cpOp b t a (fun y => ∑ i ∈ r, u i y) x = ∑ i ∈ r, cpOp b t a (u i) x := by
  classical
  induction r using Finset.induction_on with
  | empty =>
    simpa using cpOp_smul_right b t a (fun _ => (0 : E)) x 0
  | @insert i r hi ih => simp only [Finset.sum_insert hi, cpOp_add_right, ih]

/-- Differentiation of input: non-time part acting on the right
contributes all the boosts. -/
theorem clock_right (hf : Roll b.parcel f t fastT s) (hp : Shape b.parcel)
    (ht : Air b t) {m : ℝ} (ha : SliceSym b t a m)
    (d : Fin 4) (hx : Ev (x ∈ b.parcel.box)) :
    Dust (cpOp b t a (page (b.pt d f) t) x -
      (cpOp b t a (fun y => clock d • page (pd 0 f) t y) x +
        ∑ i, cpOp b t (resonate i (boost d i a)) (page f t) x)) s := by
  have ac : Active b t x a := fun _ hk => point_modt hp ht ha hk hx
  refine (ac.right hp (g := advect b t d f) (fun y hy => ?_)).trans ?_
  · apply Dust.of_eq
    evt [(hf.loc y hy).ev_one le_top] with h
    exact pt_advect b t d f y h
  unfold advect
  simp only [cpOp_add_right, cp_sum, add_sub_add_left_eq_sub]
  simp only [← Finset.sum_sub_distrib]
  exact fun q => Dom.sum _ (fun i _ => boost_gradient d i hf hp ht ha hx q)

/-! ### Direct differentiation of action in a fixed direction -/

section path
variable [Cur] {w : ℝ → X 4} {d : Fin 4} {t : ℝ} {y : X 3}

structure Path (w : ℝ → X 4) (d : Fin 4) (t : ℝ) (y : X 3) : Prop where
  init : w 0 = X.cons t y
  tangent : HasDerivAt w (axis (X 4) d) 0

namespace Path
open Extensions

theorem freq_deriv (h : Path w d t y) (b : Birth) (k : Key) (i : Fin 3) :
    HasDerivAt (fun r => freq b (w r 0) k i) (drift d i * freq b t k i) 0 := by
  let a := -Wedge.wt Ep.rates i * Ep.rates.κ
  have e (u : ℝ) : freq b u k i = Real.exp (a * (u-b.center)) * eta k i := by
    rw [freq, Birth.freq_apply, Birth.scale, ← Real.rpow_neg (b.d_positive u).le, Birth.d,
      Wedge.depth_rpow]
  simp only [e]
  have ht := hasDerivAt_pi.mp h.tangent 0
  convert! ((ht.sub_const b.center).const_mul a).exp.mul_const (eta k i) using 1
  rw [h.init, X.cons_zero]
  unfold drift clock Birth.slope a
  ring

def wave (b : Birth) (k : Key) (z : X 4) :=
  plane k (back b (z 0) (X.tail z))

def pitch (d : Fin 4) (i : Fin 3) (y : X 3) (ξ : X 3) :=
  Complex.I * (ξ i : ℂ) * (speed d i y : ℂ)

theorem wave_deriv (h : Path w d t y) (b : Birth) (k : Key) :
    HasDerivAt (fun r => wave b k (w r))
      (wave b k (w 0) * ∑ i, pitch d i y (freq b t k)) 0 := by
  have e (z : X 4) : wave b k z = cis (∑ i,
      freq b (z 0) k i * (z i.succ - Cyl.focus i)) := by
    refine congrArg cis (Finset.sum_congr rfl ?_)
    intro i _
    rw [back, freq, Birth.freq_apply, Birth.freq_apply, Pi.sub_apply]
    change _ * (_ * (z i.succ - _)) = _
    ring
  have j (i : Fin 3) : HasDerivAt (fun r =>
      freq b (w r 0) k i * (w r i.succ - Cyl.focus i)) (freq b t k i * speed d i y) 0 := by
    convert! (h.freq_deriv b k i).mul
      ((hasDerivAt_pi.mp h.tangent i.succ).sub_const (Cyl.focus i)) using 1
    rw [h.init, X.cons_zero, X.cons_succ]
    unfold speed offset
    ring
  have ho := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => j i)
  simp only [e, cis]
  convert! (ho.ofReal_comp.const_mul Complex.I).cexp using 1
  simp only [pitch, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

omit [Cur] in
theorem pd_line {a : Z4 → A} {ξ : X 3} (ha : DifferentiableAt ℝ a (X.cons t y, ξ))
    (i : Fin 3) :
    pd (.inr i) (lineSym a t) (y, ξ) = pd (.inr i) a (X.cons t y, ξ) := by
  have hl : DifferentiableAt ℝ (lineSym a t) (y, ξ) :=
    ha.comp (f := fun z : Z3 => (X.cons t z.1, z.2)) _ (by fun_prop)
  rw [pd_inr i hl, pd_inr i ha]
  rfl

theorem symbol_deriv (h : Path w d t y) (b : Birth) (k : Key) {a : Z4 → A}
    (ha : DifferentiableAt ℝ a (X.cons t y, freq b t k)) :
    HasDerivAt (fun r => a (w r, freq b (w r 0) k)) (
      pd (.inl d) a (X.cons t y, freq b t k) +
      ∑ i, (drift d i * freq b t k i) • pd (.inr i) (lineSym a t) (y, freq b t k)) 0 := by
  have hf := hasDerivAt_pi.mpr (h.freq_deriv b k)
  have j := ha.along_path (h.tangent.prodMk hf) (by rw [h.init, X.cons_zero])
  simp only [pd_line ha]
  rw [fderiv_eq_sum] at j
  simpa [Fintype.sum_sum_type, axis_apply] using j

omit [Cur] in
theorem resonate_boost (d : Fin 4) (i : Fin 3) (a : Z3 → A) (y ξ : X 3) :
    resonate i (boost d i a) (y, ξ) =
      (drift d i * ξ i) • pd (.inr i) a (y, ξ) + pitch d i y ξ • a (y, ξ) := by
  simp only [resonate, boost, gas, pitch, smul_sub, smul_smul]
  rw [mul_mul_mul_comm Complex.I _ Complex.I, Complex.I_mul_I,
    neg_one_mul, neg_smul, sub_neg_eq_add, add_comm, ← Complex.coe_smul,
    Complex.ofReal_mul, mul_comm _ (drift d i : ℂ)]

/-- Reappearance of the boosts, from the plane wave changing
and the frequency drifting. -/
theorem both_deriv (h : Path w d t y) (b : Birth) (k : Key) {a : Z4 → A}
    (ha : DifferentiableAt ℝ a (X.cons t y, freq b t k)) :
    HasDerivAt (fun r => wave b k (w r) • a (w r, freq b (w r 0) k)) (
      wave b k (w 0) • (pd (.inl d) a (X.cons t y, freq b t k) +
        ∑ i, resonate i (boost d i (lineSym a t)) (y, freq b t k))) 0 := by
  convert! (h.wave_deriv b k).smul (h.symbol_deriv b k ha) using 1
  rw [h.init, X.cons_zero]
  simp only [resonate_boost, Finset.sum_add_distrib, ← Finset.sum_smul, ← add_assoc, lineSym]
  rw [smul_add, smul_smul]

omit [Cur] in
theorem join_deriv {u : ℝ → A} {v : ℝ → E} {u' : A} {v' : E}
    (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun r => Join.m (u r) (v r)) (Join.m u' (v 0) + Join.m (u 0) v') 0 := by
  simp only [← Join.map_apply]
  let L : A →L[ℝ] E →L[ℝ] F := Join.map.bilinearRestrictScalars ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hu).clm_apply hv

def rate (d : Fin 4) (f : X 4 → E) (t : ℝ) (x : X 3) :=
  clock d • page (pd 0 f) t x

theorem listen_deriv (h : Path w d t y) (p : Parcel) (k : Key) {f : X 4 → E}
    (hf : DJ 1 t (listen p f k) (p.hear (timeJet f t 1) k)) :
    HasDerivAt (fun r => listen p f k (w r 0)) (p.hear (rate d f t) k) 0 := by
  have ht : w 0 0 = t := by rw [h.init, X.cons_zero]
  convert! (hf.cat.diff (by simp)).along_path (hasDerivAt_pi.mp h.tangent 0) ht using 1
  have e : fderiv ℝ (listen p f k) t 1 = p.hear (timeJet f t 1) k := hf.eq
  rw [show axis (X 4) d 0 = clock d • (1 : ℝ) from (mul_one _).symm, map_smul, e]
  exact hear_map (mulR E (clock d)) p (timeJet f t 1) _

theorem chart (b : Birth) (a : Z4 → A) (f : X 4 → E) (z : X 4) :
    cpOpT b a f (b.uncom z) = ∑ k ∈ b.parcel.band,
      Join.m (wave b k z • a (z, freq b (z 0) k)) (listen b.parcel f k (z 0)) := by
  have e : b.uncom z = X.cons (z 0) (back b (z 0) (X.tail z)) := by
    rw [← b.uncom_com (X.cons _ _), b.com_cons, pos_back, X.cons_tail]
  rw [e, cpOpT, cpOp]
  simp only [X.cons_zero, X.tail_cons, pos_back, X.cons_tail, Join.m_smul_left]
  rfl

theorem cp_deriv (b : Birth) (a : Z4 → A) (f : X 4 → E) (x : X 3)
    (h : Path w d t (b.pos t x))
    (ha : ∀ k ∈ b.parcel.band, DifferentiableAt ℝ a (X.cons t (b.pos t x), freq b t k))
    (hf : ∀ k, DJ 1 t (listen b.parcel f k) (b.parcel.hear (timeJet f t 1) k)) :
    HasDerivAt (fun r => cpOpT b a f (b.uncom (w r)))
      (cpOp b t (lineSym (pd (.inl d) a) t) (page f t) x +
        (cpOp b t (lineSym a t) (rate d f t) x +
          ∑ i, cpOp b t (resonate i (boost d i (lineSym a t))) (page f t) x)) 0 := by
  simp only [chart]
  have j := HasDerivAt.fun_sum (u := b.parcel.band) (fun k hk =>
    join_deriv (h.both_deriv b k (ha k hk)) (h.listen_deriv _ k (hf k)))
  convert! j using 1
  rw [add_comm (cpOp b t (lineSym a t) _ _), ← add_assoc]
  unfold cpOp
  rw [Finset.sum_comm (s := Finset.univ)]
  simp only [← Finset.sum_add_distrib, h.init, X.cons_zero, wave, X.tail_cons, back_pos,
    Join.m_smul_left, Join.m_add_left, m_sum_left, smul_add, Finset.smul_sum]
  rfl

omit [Cur] in
theorem pt_deriv (b : Birth) (g : X 4 → F) (x : X 3) (h : Path w d t (b.pos t x))
    (hg : DifferentiableAt ℝ g (X.cons t x)) :
    HasDerivAt (fun r => g (b.uncom (w r))) (b.pt d g (X.cons t x)) 0 := by
  have hd : DifferentiableAt ℝ (g ∘ b.uncom) (b.com (X.cons t x)) := by
    have hu : CAt ⊤ b.uncom (b.com (X.cons t x)) := Wedge.uncom_reg _ _ _ _
    exact (DifferentiableAt.comp _ (by rw [b.uncom_com]; exact hg) (hu.diff le_top))
  exact hd.along_path h.tangent h.init

end Path

omit [Cur] in
theorem path_exists (t : ℝ) (y : X 3) (d : Fin 4) : ∃ w, Path w d t y := by
  exact ⟨_, by simp, hasDerivAt_affine (X.cons t y) _ _⟩

end path

end PO

-- end internal

variable {f : ℋ (X 4 → E)} {a : ℋ (Z4 → A)}

/-- Differentiation rule in the fixed aligned chart. -/
public theorem Roll.cp_leibniz {m : ℝ}
    (hf : Roll b.parcel f t fastT s) (hp : Shape b.parcel) (ht : Air b t)
    (ha : FlightOK b t a m) (i : Fin 4) (hx : Ev (x ∈ b.parcel.box)) :
    Dust (b.pt i (cpOpT b a f) (X.cons t x) -
      (cpOpT b (pd (.inl i) a) f (X.cons t x) + cpOpT b a (b.pt i f) (X.cons t x))) s := /-impl-/ by
  refine (clock_right (a := lineSym a t) hf hp ht (ha.slice ht hp).sym i hx).symm.congr ?_
  have h : Ev (∀ k ∈ b.parcel.band,
      DifferentiableAt ℝ a (X.cons t (b.pos t x), freq b t k)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hk =>
      (ha.sym _ _ (ht.near_pos hp hx) (ht.near_freq hp hk)).uc.diff le_top
  evt [h, DJ.hear hf hp 1, (cpT_sym ha hp ht hf hx).uc.diff le_top] with ha hf hd
  obtain ⟨w, hw⟩ := path_exists t (b.pos t x) i
  rw [(hw.pt_deriv b _ x hd).unique (hw.cp_deriv b a f x ha hf)]
  simp only [cpOpT, X.cons_zero, X.tail_cons]
  exact (add_sub_add_left_eq_sub _ _ _).symm

/-- Replace right-hand spatial derivatives by frequency multipliers. -/
public theorem Roll.cp_spatial
    (hf : Roll b.parcel f t fastT s) (hp : Shape b.parcel) (ht : Air b t)
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.Modt (a (X.cons t (b.pos t x), b.freq t (Net.eta k))))
    (i : Fin 3) :
    Dust (cpOpT b a (b.pt i.succ f) (X.cons t x) -
      cpOpT b (fun z => (Complex.I * (z.2 i : ℂ)) • a z) f (X.cons t x)) s := /-impl-/ by
  have h : PO.Active b t x (PO.lineSym a t) := ha
  exact h.spatial hf hp ht i

/-- Action by frequency as spatial derivative. -/
public theorem Roll.cp_freq
    (hf : Roll b.parcel f t fastT s) (hp : Shape b.parcel) (ht : Air b t)
    (i : Fin 3) (hx : Ev (x ∈ b.parcel.box)) :
    Dust (cpOpT b (fun z => Complex.I * (z.2 i : ℂ)) f (X.cons t x) -
      b.pt i.succ f (X.cons t x)) s := /-impl-/ by
  have ha : Active b t x (fun _ => (1 : ℂ)) := fun _ _ => by dust []
  have h := (ha.spatial hf hp ht i).symm
  have j := (hf.pt ht hp i.succ).slice.cp_id hp t hx
  unfold resonate at h
  simp only [smul_eq_mul, mul_one] at h
  refine h.trans ?_
  exact shrink_L hp ht j

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

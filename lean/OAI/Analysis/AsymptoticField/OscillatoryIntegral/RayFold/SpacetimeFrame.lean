module

public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.Spot
public import OAI.Analysis.AsymptoticField.JetSymbol
public import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.NearlyInternalMeasure OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace OscillatoryIntegral.RayFold

variable [Scale]

abbrev Plane := 𝓡 × 𝓡
abbrev Triple := 𝓡 × 𝓡 × 𝓡

/-- (unprimed spacetime x, primed spacetime x', radial y, entry phase φ). -/
abbrev Point := Plane × Plane × 𝓡 × 𝓡

-- Cache instances for nested products used throughout this directory.
namespace Fast
fast_space 𝓡 Plane
fast_space 𝓡 Triple
fast_space 𝓡 Point
cached_instances high Plane [] [FiniteDimensional 𝓡]
cached_instances high Triple [] [FiniteDimensional 𝓡]
cached_instances high Point [] [FiniteDimensional 𝓡]
end Fast
open scoped Fast

/-- Frame for normalized coordinates on either spacetime. Use with nonzero widths. -/
structure Frame where
  /-- Width in t−vz, nonzero. -/
  w : 𝓡
  /-- Length in z, nonzero. -/
  d : 𝓡
  /-- Central inverse speed. -/
  v : 𝓡

namespace Frame

def scale (F : Frame) (p : Plane) : Plane :=
  (F.w * p.1 + F.v * (F.d * p.2), F.d * p.2)

def coords (F : Frame) (x : Plane) : Plane :=
  ((x.1 - F.v * x.2) / F.w, x.2 / F.d)

/-- Normalize both spacetime variables. -/
def pack (F : Frame) (q : Point) : Point :=
  (F.coords q.1, F.coords q.2.1, q.2.2)

/-- Directions for symbol estimates. -/
def cap (F : Frame) (P : ℝ) : Set Point :=
  {q | ‖F.pack q‖ ≤ P⁻¹}

/-- Directions for the rows of the mixed Hessian.
Hold unprimed z fixed, include radial derivative and φ derivative. -/
def row (F : Frame) (u : Triple) : Point :=
  (F.scale (u.1, 0), 0, u.2)

/-- Directions for the columns of the mixed Hessian.
Use both primed spacetime axes, and φ again. -/
def col (F : Frame) (u : Triple) : Point :=
  (0, F.scale (u.1, u.2.1), 0, u.2.2)

end Frame

def swap (q : Point) : Point := (q.2.1, q.1, q.2.2)

def radial : Point := (0, 0, 1, 0)
def angle : Point := (0, 0, 0, 1)

/-- Uniform two-sided folding condition in directions given by r, c; at the point q.
Finds a transverse minor; shell tests for near-null directions imply both cubics large. -/
def Mixed (r c : Triple → Point) (P : ℝ) (Φ : Point → 𝓡) (q : Point) : Prop :=
  let M := fun u v => cds univ [r u, c v] Φ q
  let y : Triple := (0, 1, 0)
  let φ : Triple := (0, 0, 1)
  (∃ h : 𝓡, ‖h‖ ≤ P ∧
    let z : Triple := (h, 1, 0)
    P⁻¹ ≤ ‖M y z * M φ φ - M y φ * M φ z‖) ∧
  ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
    (∀ w, ‖w‖ ≤ 1 → ‖M u w‖ ≤ P⁻¹) →
    (∀ w, ‖w‖ ≤ 1 → ‖M w v‖ ≤ P⁻¹) →
    P⁻¹ ≤ ‖cds univ [r u, r u, c v] Φ q‖ ∧
    P⁻¹ ≤ ‖cds univ [r u, c v, c v] Φ q‖

/-- Near angular stationarity require radial nonstationarity and
folding (in both spacetime orientations). -/
def Cert (F : Frame) (P : ℝ) (Φ : Point → 𝓡) (q : Point) : Prop :=
  ‖dirDerivWithin univ angle Φ q‖ ≤ P⁻¹ →
    P⁻¹ ≤ ‖dirDerivWithin univ radial Φ q‖ ∧
    Mixed F.row F.col P Φ q ∧
    Mixed (swap ∘ F.row) (swap ∘ F.col) P Φ q

def box (R S : CRect) (I J : CIvl) : Set Point :=
  R.set ×ˢ S.set ×ˢ I.set ×ˢ J.set

/-- Hypotheses for the spacetime oscillatory estimate.
The extra room `U` around the box is for Taylor extension of the data. -/
structure Good (R S : CRect) (I J : CIvl) (F : Frame) (P : ℝ) (L : 𝓡)
    (a : Point → 𝓒) (Φ : Point → 𝓡) (A : ℝ) (U : Set Point) : Prop where
  radial : I.Unit
  angle : J.Unit
  width : F.w ≠ 0
  depth : F.d ≠ 0
  cond : 1 < P
  inside : box R S I J ⊆ U
  isOpen : IsOpen U
  reg_amp : RegularOn a U
  reg_phase : RegularOn Φ U
  jetNorm : ∀ q ∈ U, JetBound (F.cap P) a q A
  signal : ∀ q ∈ U, a q ≠ 0 →
    ‖F.coords (q.1 - q.2.1)‖ ≤ P ∧ JetBound (F.cap P) Φ q P ∧
    1 ≤ ‖q.2.2.2 - J.lo‖ ∧ 1 ≤ ‖q.2.2.2 - J.hi‖ ∧
    (P ^ 1000 < ‖L‖ → Cert F P Φ q)

/-- Modulated amplitude. -/
def oscill (L : 𝓡) (a : Point → 𝓒) (Φ : Point → 𝓡) (q : Point) : 𝓒 :=
  a q * wave (L * Φ q)

/-- Integrate in angle and primed spacetime; the radius is shared with f. -/
def op (S : CRect) (J : CIvl) (K : Point → 𝓒) (f : Plane × 𝓡 → 𝓒) (p : Plane × 𝓡) : 𝓒 :=
  S.vol.intC fun x' =>
    (J.vol.intC fun φ => K (p.1, x', p.2, φ)) * f (x', p.2)

/-- Predicted operator norm up to amplitude factor. -/
def cost (F : Frame) (P : ℝ) (L : 𝓡) : ℝ :=
  ‖F.w‖ * ‖F.d‖ * P ^ 10000 * (max 1 ‖L‖) ^ (-11 / 6 : ℝ)

/-! ## Frame as a linear isomorphism -/

namespace Frame
variable (F : Frame)

open ContinuousLinearMap

def coordL : Plane →L[𝓡] Plane :=
  -- x / y = x * y⁻¹, scalar right multiplication for the divisions.
  let divide (u : 𝓡) := (ContinuousLinearMap.id 𝓡 𝓡).smulRight u⁻¹
  ((divide F.w).comp (fst .. - F.v • snd ..)).prod ((divide F.d).comp (snd ..))

def scaleL : Plane →L[𝓡] Plane :=
  .prod (F.w • fst .. + F.v • (F.d • snd ..)) (F.d • snd ..)

theorem coords_sub (x y) : F.coords (x - y) = F.coords x - F.coords y :=
  F.coordL.map_sub x y

theorem scale_zero : F.scale 0 = 0 := F.scaleL.map_zero

@[fun_prop] theorem regular_coords : Regular F.coords := RegularOn.id.clm F.coordL

@[fun_prop] theorem ni_coords : NearlyInternal F.coords := F.regular_coords.ni

def packL : Point →L[𝓡] Point :=
  F.coordL.prodMap (F.coordL.prodMap (.id _ _))

def unpack : Point →L[𝓡] Point :=
  F.scaleL.prodMap (F.scaleL.prodMap (.id _ _))

/-- Relative normalized coordinates of a point. -/
def zoom (q p : Point) := F.pack (p - q)

def enter (q x : Point) := q + F.unpack x

theorem enter_zero (q) : F.enter q 0 = q := by simp [enter]

theorem unpack_eq (x) :
    F.unpack x = (F.scale x.1, F.scale x.2.1, x.2.2) := rfl

@[fun_prop] theorem regular_enter (q) : Regular (F.enter q) :=
  (RegularOn.const q).add (RegularOn.id.clm _)

variable {F} (w : F.w ≠ 0) (d : F.d ≠ 0)
include w d

theorem coords_scale (x) : F.coords (F.scale x) = x := by
  simp only [coords, scale, add_sub_cancel_right, mul_div_cancel_left₀ _ w,
    mul_div_cancel_left₀ _ d]

theorem scale_coords (x) : F.scale (F.coords x) = x := by
  simp only [coords, scale, mul_div_cancel₀ _ d, mul_div_cancel₀ _ w, sub_add_cancel]

theorem pack_unpack (x) : F.pack (F.unpack x) = x := by
  simp only [unpack_eq, pack, coords_scale w d]

theorem unpack_pack (x) : F.unpack (F.pack x) = x := by
  simp only [unpack_eq, pack, scale_coords w d]

theorem enter_zoom (q x) : F.enter q (F.zoom q x) = x := by
  rw [enter, zoom, unpack_pack w d, add_sub_cancel]

end Frame

variable {R S : CRect} {I J : CIvl} {F : Frame} {P A : ℝ} {L : 𝓡}
variable {a : Point → 𝓒} {Φ : Point → 𝓡} {U : Set Point}

private theorem Mixed.move {r c r' c' : Triple → Point} {φ ψ : Point → 𝓡} {x q}
    (h : Mixed r' c' P ψ q) (L : Point → Point)
    (hr : ∀ u, L (r u) = r' u) (hc : ∀ v, L (c v) = c' v)
    (eqn : ∀ vs, cds univ vs φ x = cds univ (vs.map L) ψ q) :
    Mixed r c P φ x := by
  simpa only [Mixed, eqn, List.map_cons, List.map_nil, hr, hc]

/-! ## Swapping the two spacetimes -/

theorem norm_swap (F : Frame) (p : Point) :
    ‖F.pack (swap p)‖ = ‖F.pack p‖ := by
  simp only [Frame.pack, swap, Prod.norm_def]
  exact max_left_comm ..

open ContinuousLinearMap in
private def twist : Point →L[𝓡] Point :=
  ((fst ..).comp (snd ..)).prod ((fst ..).prod ((snd ..).comp (snd ..)))

/-- Folding hypotheses are symmetric in unprimed and primed spacetime. -/
theorem transpose_good (h : Good R S I J F P L a Φ A U) :
    Good S R I J F P L (fun p => a (swap p)) (fun p => Φ (swap p)) A (swap ⁻¹' U) := by
  have m : MapsTo twist (swap ⁻¹' U) U := fun _ hp => hp
  have cap : MapsTo twist (F.cap P) (F.cap P) :=
    fun p hp => (norm_swap F p).trans_le hp
  refine ⟨h.radial, h.angle, h.width, h.depth, h.cond,
    fun _ hp => h.inside ⟨hp.2.1, hp.1, hp.2.2⟩,
    h.isOpen.preimage twist.continuous,
    h.reg_amp.comp (RegularOn.id.clm twist) m,
    h.reg_phase.comp (RegularOn.id.clm twist) m,
    fun p hp => (h.jetNorm _ (m hp)).comp_linear twist cap, fun p hp ne => ?_⟩
  obtain ⟨s, jp, l, r, c⟩ := h.signal _ (m hp) ne
  refine ⟨?_, jp.comp_linear twist cap, l, r, fun high => ?_⟩
  · rw [Frame.coords_sub] at s
    rw [Frame.coords_sub, norm_sub_rev]
    exact s
  have coeff vs : cds univ vs (fun z => Φ (swap z)) p =
      cds univ (vs.map twist) Φ (swap p) :=
    jp.reg.cdr.cds_comp_linear (φ := twist)
      (Eventually.of_forall fun _ => ⟨mem_univ _, twist.hasFDerivAt.hasFDerivWithinAt⟩)
      uniqueDiffOn_univ (mem_univ p) vs
  unfold Cert
  rw [← cds_singleton, coeff, ← cds_singleton (v := radial), coeff]
  intro ha
  obtain ⟨hr, m₁, m₂⟩ := c high ha
  exact ⟨hr, m₂.move _ (fun _ => rfl) (fun _ => rfl) coeff,
    m₁.move _ (fun _ => rfl) (fun _ => rfl) coeff⟩

/-! ## A normalized block -/

/-- Row and column directions in normalized coordinates. -/
def axisRow (u : Triple) : Point := ((u.1, 0), 0, u.2)

def axisCol (u : Triple) : Point := (0, (u.1, u.2.1), 0, u.2.2)

/-- Radius for normalized patch extension. -/
abbrev radius (P : ℝ) := (P ^ 2)⁻¹

/-- Radius of localization; much smaller than the extension radius. -/
abbrev crop (P : ℝ) := (P ^ 200)⁻¹

/-- Normalized coordinates centered at zero. The phase and amplitude are
global symbols; only the amplitude is localized. -/
structure Block (P : ℝ) (L : 𝓡) (A : ℝ) where
  cond : 1 < P
  a : Point → 𝓒
  φ : Point → 𝓡
  amp : CSymbol (crop P) a A
  phase : CSymbol (radius P) φ P
  supp p : a p ≠ 0 → ‖p‖ ≤ crop P
  cert : P ^ 1000 < ‖L‖ → ‖dirDerivWithin univ angle φ 0‖ ≤ P⁻¹ →
    P⁻¹ ≤ ‖dirDerivWithin univ radial φ 0‖ ∧ Mixed axisRow axisCol P φ 0

def Block.K (B : Block P L A) := oscill L B.a B.φ

/-! Two ways to cut off using Spot. -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    [Spot X] {r : ℝ}

theorem cutoff [FiniteDimensional 𝓡 X] (hr : 0 < r) (c : X) :
    CSymbol r (spotC r c) 1 :=
  ⟨(Spot.regC r).after ((RegularOn.const c).prod RegularOn.id), Spot.jetC hr c⟩

private theorem clip_exists (hr : 0 < r) :
    ∃ f : X → X, CSymbol r f r ∧ ∀ x, ‖x‖ < r → f x = x := by
  refine ⟨fun x => spot r x • x, ⟨(Spot.reg r).smul RegularOn.id, fun x => ?_⟩,
    fun x hx => by simp only [Spot.one hx, one_smul]⟩
  rcases le_or_gt ‖x‖ r with h | h
  · exact ((Spot.jetNorm hr x).smul (JetBound.id h (fun _ => id))).mono (one_mul _).le
  refine (JetBound.zero hr.le).congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  rw [Spot.zero hr hy, zero_smul]

end

/-! ## Extending and normalizing -/

-- The relevant part of the certificate survives our change of variables.
private theorem normalize_cert {q : Point} {f : Point → 𝓡} (reg : RegularAt Φ q)
    (cert : Cert F P Φ q)
    (near : f =ᶠ[𝓝 0] (fun x => Φ (F.enter q x))) :
    ‖dirDerivWithin univ angle f 0‖ ≤ P⁻¹ →
      P⁻¹ ≤ ‖dirDerivWithin univ radial f 0‖ ∧ Mixed axisRow axisCol P f 0 := by
  have coeff vs : cds univ vs f 0 = cds univ (vs.map F.unpack) Φ q := by
    rw [cds_congr_nhds near]
    have o : CDR Φ univ (q + F.unpack 0) := by simpa using reg.cdr
    simpa [Frame.enter] using CDR.cds_comp_affine q F.unpack o vs
  rw [← cds_singleton, coeff, ← cds_singleton (v := radial), coeff]
  have ang : F.unpack angle = angle := by simp only [angle, Frame.unpack_eq, Frame.scale_zero]
  have rad : F.unpack radial = radial := by simp only [radial, Frame.unpack_eq, Frame.scale_zero]
  simp only [List.map_cons, List.map_nil, ang, rad]
  intro small
  obtain ⟨lo, mixed, _⟩ := cert small
  refine ⟨lo, mixed.move _ ?_ ?_ coeff⟩
  · intro u
    simp only [axisRow, Frame.unpack_eq, Frame.scale_zero, Frame.row]
  · intro u
    simp only [axisCol, Frame.unpack_eq, Frame.scale_zero, Frame.col]

private theorem ray (h : Good R S I J F P L a Φ A U)
    {q p} (hq : q ∈ box R S I J) (hp : p ∈ box R S I J)
    (t : 𝓡) (ht : t ∈ Icc 0 1) :
    F.enter q (t • F.zoom q p) ∈ U := by
  have cv : Convex 𝓡 (box R S I J) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod
      (((convex_Icc _ _).prod (convex_Icc _ _)).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  rw [Frame.enter, Frame.zoom, map_smul, Frame.unpack_pack h.width h.depth]
  exact h.inside (cv.add_smul_sub_mem hq hp ht)

/-- On any crop centered within crop radius of a live point q,
the original kernel (times localization) agrees on the box
with a single block, in coordinates centered at q. -/
theorem block (h : Good R S I J F P L a Φ A U)
    {q} (hq : q ∈ box R S I J) (ne : a q ≠ 0) {z : Point} (hz : ‖z‖ ≤ crop P) :
    ∃ B : Block P L A, ∀ p ∈ box R S I J,
      spotC (crop P) z (F.zoom q p) * oscill L a Φ p = B.K (F.zoom q p) := by
  let D := F.enter q ⁻¹' U
  let fa x := a (F.enter q x)
  let fp x := Φ (F.enter q x)
  have openD : IsOpen D := h.isOpen.preimage (continuousOn_univ.mp (F.regular_enter q).continuousOn)
  have zero : 0 ∈ D := by simpa [D, Frame.enter_zero] using h.inside hq
  have m : MapsTo (F.enter q) D U := fun _ hx => hx
  have ra := h.reg_amp.comp ((F.regular_enter q).mono (subset_univ _)) m
  have rp := h.reg_phase.comp ((F.regular_enter q).mono (subset_univ _)) m
  have unpack : MapsTo F.unpack {v | ‖v‖ ≤ P⁻¹} (F.cap P) :=
    fun _ hv => show ‖_‖ ≤ _ by rw [Frame.pack_unpack h.width h.depth]; exact hv
  have aj x (hx : x ∈ D) : JetBound {v | ‖v‖ ≤ P⁻¹} fa x A :=
    (h.jetNorm _ (m hx)).comp_affine q _ unpack
  have pj x (hx : x ∈ D) (n : fa x ≠ 0) : JetBound {v | ‖v‖ ≤ P⁻¹} fp x P :=
    (h.signal _ (m hx) n).2.1.comp_affine q _ unpack
  have n : fa 0 ≠ 0 := by simpa [fa, Frame.enter_zero]
  -- Extend the two symbols from this patch to the whole space.
  have pos : 0 < radius P := by trop [h.cond]
  have lt : radius P < P⁻¹ := by trop [h.cond]
  obtain ⟨_, c, fix⟩ := clip_exists (X := Point) pos
  obtain ⟨g, jg, _, eg⟩ :=
    CSymbol.extend openD zero pos lt c fix ra aj n ra (fun _ hx _ => aj _ hx)
  obtain ⟨f, jf, near, ef⟩ := CSymbol.extend openD zero pos lt c fix ra aj n rp pj
  obtain ⟨_, φ, _, _, cert⟩ := h.signal _ (h.inside hq) ne
  -- Apply the crop in normalized coordinates.
  have le : crop P < radius P := by trop [h.cond]
  have cp : 0 < crop P := by trop [h.cond]
  have small x (nz : spotC (crop P) z x ≠ 0) : ‖x‖ ≤ crop P := by
    trop [Spot.locC cp nz, hz]
  refine ⟨⟨h.cond, _, f, (jg.shrink le.le).times (cutoff cp z), jf,
    fun _ e => small _ (right_ne_zero_of_mul e),
    fun high => normalize_cert φ.reg (cert high) near⟩, fun p hp => ?_⟩
  dsimp only [Block.K, oscill]
  by_cases e : spotC (crop P) z (F.zoom q p) = 0
  · simp [e]
  have less := (small _ e).trans_lt le
  rw [eg _ less (ray h hq hp), ef _ less (ray h hq hp)]
  simp only [Frame.enter_zoom h.width h.depth]
  ac_rfl

end OscillatoryIntegral.RayFold

end

end OAI.Analysis.AsymptoticField

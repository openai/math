module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceWash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API

/-!
# Working with effective energy graphs

In the joins at the exterior exposures, we use the energy graphs
of averaged Hamiltonians. This file has symmetry and comparison
tools. In particular it is safe to compare two readings from
*distinct* wave sweeps using local agreement of the averaged
Hamiltonians: at a single base point, high agreement of metrics
anchors the future branch, and one doesn't lose anything on
optical agreement by passing to graphs there.

The analytic width here is needed for employing the graph as a
plate contribution; its (exact) homogeneity and symmetries are
also significant for that use.

See ADS "Renewal of compact equations".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Lantern

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section
open ZoomCalc Plate
open scoped Matrix

variable [Zoom]

section Rot

/-- Root and momentum action of rotations. -/
theorem ktx_rot (z : Pt K) (θ τ : K) :
    ktx τ (rot θ z).2 = AxK.rot θ (ktx τ z.2) := by
  funext i
  fin_cases i <;> rfl

variable [AxK.Theory]

private theorem rot_dot (θ : K) (x y : KV 4) :
    AxK.rot θ x ⬝ᵥ AxK.rot θ y = x ⬝ᵥ y := by
  rw [dotProduct_comm, ← AxK.rotM_mulVec θ x, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, AxK.transpose_rotM, AxK.rotM_mulVec, AxK.rot_neg_rot,
    dotProduct_comm]

private theorem inv_rotM (θ : K) : (AxK.rotM θ)⁻¹ = AxK.rotM (-θ) :=
  Matrix.inv_eq_left_inv (by rw [← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero])

private theorem rot_vec (θ : K) (g : KMat 4 4) (x : KV 4) :
    (AxK.rotM θ * g * (AxK.rotM θ)ᵀ)⁻¹ *ᵥ AxK.rot θ x =
    AxK.rot θ (g⁻¹ *ᵥ x) := by
  rw [AxK.transpose_rotM, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_rotM, inv_rotM, neg_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    AxK.rotM_mulVec, AxK.rotM_mulVec, AxK.rot_neg_rot]

theorem root_rot (θ : K) (g : KMat 4 4) (z : Pt K) :
    OpticK.root (AxK.rotM θ * g * (AxK.rotM θ)ᵀ) (rot θ z).2 = OpticK.root g z.2 := by
  have rot0 (x : KV 4) : AxK.rot θ x 0 = x 0 := rfl
  have one : AxK.rot θ (Pi.single 0 1) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [AxK.rot]
  have e := congrFun (rot_vec θ g (Pi.single 0 1)) 0
  rw [one, rot0] at e
  simp [Matrix.mulVec_single] at e
  unfold OpticK.root
  dsimp only
  rw [ktx_rot, rot_vec, rot_dot, rot0, e]

theorem rot_band {z : Pt K} (hz : z ∈ band) (θ : K) :
    rot θ z ∈ band := by
  rw [mem_band] at hz ⊢
  constructor
  · have h := AxK.price_rot θ ((Price.zero (A:=K)).ktx hz.price)
    rw [← ktx_rot] at h
    exact (price_ktx.mp h).2
  · rintro ⟨q,hq,he⟩
    have h := AxK.price_rot (-θ) ((Price.zero (A:=K)).ktx he)
    rw [ktx_rot, AxK.rot_neg_rot] at h
    exact hz.low ⟨q,hq,(price_ktx.mp h).2⟩

theorem rot_zoom (θ r : K) (z : Pt K) :
    rot θ (zoom r z) = zoom r (rot θ z) := by
  refine Prod.ext rfl ?_
  have e : ktx 0 (rot θ (zoom r z)).2 = ktx 0 (r • (rot θ z).2) := by
    rw [← mul_zero r, ktx_smul, ktx_rot]
    change AxK.rot θ (ktx _ (r • z.2)) = _
    rw [ktx_smul, ktx_rot, ← AxK.rotM_mulVec, Matrix.mulVec_smul, AxK.rotM_mulVec]
  exact (ksp_ktx ..).symm.trans ((congrArg ksp e).trans (ksp_ktx ..))

end Rot

/-! ## The synthetic graphs -/

theorem central {H : FullFn K}
    (e : ∀ z ∈ fullBand, ∀ a, High 0 (a-1) → H (z.1,a • z.2) = a^2 * H z) :
    Central H := by
  intro z hz hn
  refine HasDifZ.difZ (hasDifZ_line_iff.mp ((HasDifZ.const 0).congr ?_))
  apply Filter.eventually_of_mem (disc_mem_nhdsZ 0)
  intro t ht
  have hz' := e z hz (1+t) (by simpa using mem_disc.mp ht)
  have eq : z + t • OpticK.euler z = (z.1,(1+t) • z.2) :=
    Prod.ext (by simp [OpticK.euler]) (by simp [OpticK.euler,add_smul])
  dsimp only
  rw [eq, hz', hn, mul_zero]

/-- Data for a shell reading at each spectator value. -/
structure Screen (R : Type) where
  bed : Prize.BedFn R
  field : FullFn R

def Screen.lamp (a : Screen K) := Prize.read a.bed a.field

def Screen.offer (a : Screen K) (g : Prize.BedFn K) : Fare.Offer K := ⟨g,a.lamp⟩

abbrev Roll := K → Screen K

def light (l : Roll) : Family K := fun v => (l v).lamp

structure Clear (w r : ℝ) (l : Roll) : Prop where
  film : Prize.Film w r (fun v => (l v).bed) (fun v => (l v).field)
  central (v) : Central (l v).field

/-- Horizontal comparison at a single place. -/
structure Near (q : ℝ) (a b : Screen K) (x : KV 4) : Prop where
  bed : High 0 (a.bed x - b.bed x)
  field (p) : ExactPrice 0 p → Price q (a.field (x,p) - b.field (x,p))

/-- Time symmetry on the input of the shell reading. -/
structure Hours (l : Roll) (u t : K) : Prop where
  bed (v x) : (l (v+u)).bed (AxK.shiftT t x) = (l v).bed x
  field (v x p) : ExactPrice 0 p → (l (v+u)).field (AxK.shiftT t x,p) = (l v).field (x,p)

structure Axial (a : Screen K) : Prop where
  bed (θ x) : a.bed (AxK.rot θ x) = AxK.rotM θ * a.bed x * (AxK.rotM θ)ᵀ
  field (θ x p) : ExactPrice 0 p → a.field (AxK.rot θ x, AxK.rot θ p) = a.field (x,p)

/-- Calibration at one value. -/
abbrev Good (a : Screen K) := ∃ w r, Prize.Frame w r a.bed a.field

theorem Clear.good {w r : ℝ} {l : Roll} (h : Clear w r l) (v : K) : Good (l v) :=
  ⟨w,r,h.film.frame v⟩

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]

variable {q w r : ℝ} {z : Pt K} {a b : Screen K} {l : Roll}

theorem Near.lamp (e : Near q a b z.1) (ha : Good a) (hb : Good b) (hz : z ∈ band) :
    Price q (a.lamp z - b.lamp z) := by
  obtain ⟨_,_,fa⟩ := ha
  obtain ⟨_,_,fb⟩ := hb
  refine fb.compare fa hz e.bed ?_
  have hp := e.field _ (fb.band_read hz)
  change Price _ (a.field (shell b.lamp z) - b.field (shell b.lamp z)) at hp
  have hn : b.field (shell b.lamp z) = 0 := fb.zero hz
  rwa [hn, sub_zero] at hp

theorem close {U : Set (KV 4)} {g g' : Prize.BedFn K}
    (ha : Good a) (hb : Good b)
    (bed : ∀ x ∈ U, Price q (g x - g' x)) (near : ∀ x ∈ U, Near q a b x) :
    Fare.Close q U (a.offer g) (b.offer g') :=
  ⟨bed,fun _ hz hx => (near _ hx).lamp ha hb hz⟩

/-- Exact clearing where there is no effective optical term. -/
theorem Good.blank (h : Good a) (hz : z ∈ band)
    (black : ∀ p, ExactPrice 0 p → a.field (z.1,p) = quadForm (a.bed z.1) p) :
    a.lamp z = Prize.N a.bed z := by
  obtain ⟨_,_,fa⟩ := h
  have hn : a.field (shell (Prize.N a.bed) z) = 0 :=
    (black _ (Prize.hang_band hz (fa.exact_N hz).price.neg)).trans
      ((fa.healthy _).root_quad z.2)
  by_contra ne
  obtain ⟨q,e⟩ := exists_exact (sub_ne_zero.mpr ne)
  apply e.low
  refine ⟨q+1, by linarith, ?_⟩

  rw [← neg_add_eq_sub]
  refine (fa.price_iff hz (by rw [neg_add_cancel]; exact High.zero)).mpr ?_
  exact hn.symm ▸ Price.zero

namespace Clear

theorem joint (h : Clear w r l) : Joint (10*w) (light l) :=
  h.film.joint h.central

theorem hours (h : Clear w r l) {u t : K} (e : Hours l u t) :
    Holds (light l) u t := by
  intro v z hz
  refine cone_induction (p := fun z => light l (v+u) (shift t z) = light l v z) ?_ ?_ hz
  · intro z hz
    refine top_congr (shift_mem_band hz t) hz ?_ ?_
    · unfold Prize.N shift
      rw [← Wash.shift_eq]
      exact congrArg (OpticK.root · z.2) (e.bed v z.1)
    · intro τ ht
      unfold hang shift
      rw [← Wash.shift_eq]
      exact e.field _ _ _ (Prize.hang_band hz ht)
  · intro z hz a ha ih
    change light l (v+u) (zoom a (shift t z)) = _
    rw [h.joint.conic _ (ne_zero_of_mem_band (shift_mem_band hz t)) ha,
        h.joint.conic _ (ne_zero_of_mem_band hz) ha, ih]

variable [AxK.Theory]

theorem axial (h : Clear w r l) {v : K} (e : Axial (l v)) (hz : z ∈ slit) :
    AxialAt (light l v) z := by
  intro θ
  refine cone_induction (p := fun z => light l v (rot θ z) = light l v z) ?_ ?_ hz
  · intro z hz
    refine top_congr (rot_band hz θ) hz ?_ ?_
    · unfold Prize.N
      rw [show (rot θ z).1 = AxK.rot θ z.1 from rfl, e.bed, root_rot]
    · intro τ ht
      change (l v).field ((rot θ z).1, ktx τ (rot θ z).2) = _
      rw [ktx_rot]
      exact e.field _ _ _ (Prize.hang_band hz ht)
  · intro z hz a ha ih
    rw [rot_zoom, h.joint.conic _ (ne_zero_of_mem_band (rot_band hz θ)) ha,
      h.joint.conic _ (ne_zero_of_mem_band hz) ha, ih]

theorem ready [Request] [Design] [Forecast] {y : Slip} {s : Hall K}
    (h : Clear w r l) (hw : 10*w ≤ q) (hm : s.mz = 1)
    (e : ∀ u t, Round y.time.inherited y.time.slow u t → Hours l u t) :
    Wash.Ready q s y (light l) :=
  ⟨h.joint.mono hw,
   ⟨fun u t hr => h.hours (e u t hr), fun _ => Wash.spin_trivial hm _⟩⟩

end Clear

end

section
open ZoomCalc Plate

/-! ## Accepting awards

The efficacy of a pair consists of a density error and
comparison between its effective energy graph and the chosen
optical target. It suffices to prove readiness in the stronger
form below: rather than just unit vectors in a test aperture, we
allow the full band.

Here `.eff` can also be the **real** component viewed as complex
when using an auxiliary program. A payment crossing into an actual
era must account for both components. -/

variable [Zoom]

structure Film extends Screen K where
  eff : KV 4 → Matrix (Fin 4) (Fin 4) KC

def Film.prize (d : Film) : Prize K KC := ⟨d.eff,d.lamp⟩

structure Match (q : ℝ) (a b : Film) (x : KV 4) : Prop where
  eff : Price q (a.eff x - b.eff x)
  lamp (ξ) : ExactPrice 0 ξ → Price q (a.lamp (x,ξ) - b.lamp (x,ξ))

structure Paid (q : ℝ) (a : Film) (H : Fn K) (x : KV 4) : Prop where
  eff : Price q (a.eff x)
  goal (ξ) : ExactPrice 0 ξ → Price q (H (x,ξ) - a.lamp (x,ξ))

variable {w q p : ℝ} {a b : Film} {H : Fn K} {x : KV 4}

theorem of_paid_match (e : Match q a b x) (pb : Paid q b H x) : Paid q a H x :=
  ⟨sub_add_cancel (a.eff x) (b.eff x) ▸ e.eff.add pb.eff,
    fun ξ hξ => (pb.goal ξ hξ).sub_trans (e.lamp ξ hξ).sub_symm⟩

theorem Match.mono (e : Match q a b x) (le : p ≤ q) : Match p a b x :=
  ⟨e.eff.mono le, fun ξ h => (e.lamp ξ h).mono le⟩

theorem Paid.mono (e : Paid q a H x) (le : p ≤ q) : Paid p a H x :=
  ⟨e.eff.mono le, fun ξ h => (e.goal ξ h).mono le⟩

theorem Paid.fits [Theory] {pl : Plate K} {μ : K} {h : Hall K}
    (e : Paid q a pl.H x) (rule : Valid w pl)
    (still : ∀ ξ, ξ ≠ 0 → ∀ᶠ z in nhdsZ (x,ξ), pl.S z = 0)
    (unit : ∀ ξ, ξ ⬝ᵥ ξ = 1 → (x,ξ) ∈ band) :
    a.prize.Fits h μ q pl x := by
  refine ⟨e.eff, fun ξ hξ _ => ?_⟩
  have hz := unit ξ hξ
  rw [(rule.read.still (band_subset_slit hz) (still ξ (ne_zero_of_mem_band hz))).2]
  exact e.goal ξ hz

/-! ### Start-up plates -/

abbrev Movie := K → Film
abbrev Movie.roll (m : Movie) : Roll := fun v => (m v).toScreen

open Shutter

/-- Starting energy, using a polar shutter to cover precisely the poles
where the new film is needed. -/
def dawn (h : Hall K) (ambient fresh : Movie) : Family K :=
  Wash.swap (polar h) (light ambient.roll) (light fresh.roll)

variable {d e : Movie} {h : Hall K} {v : K}

/-- Away from the shutter poles we keep our incumbent exactly. -/
theorem dawn_off (off : polar h (v,x) = 0) (ξ : KV 3) :
    dawn h d e v (x,ξ) = (d v).lamp (x,ξ) :=
  Wash.swap_off off _ _

/-- Paying energy and density by local agreement. -/
theorem dawn_match (m : Grey w (polar h)) (a : Match q (e v) (d v) x)
    (de : Price q ((d v).eff x)) :
    Paid q (e v) (dawn h d e v) x := by
  refine ⟨?_, fun ξ hξ => Wash.swap_price' m (fun _ => a.lamp ξ hξ)⟩
  simpa only [sub_add_cancel] using a.eff.add de

/-- On the reservation itself, pay by fresh solution there. -/
theorem dawn_on (on : polar h (v,x) = 1) (eff : Price q ((e v).eff x)) :
    Paid q (e v) (dawn h d e v) x := by
  refine ⟨eff, fun ξ _ => ?_⟩
  rw [dawn, Wash.swap_on on]
  change Price q ((e v).lamp (x,ξ) - _)
  rw [sub_self]
  exact .zero

def suite (f : Family K) : Suite K := fun v => ⟨0,f v⟩

variable [Request] [Design] [Forecast] [Block]

structure DawnStock (w : ℝ) (h : Hall K) (y : Slip) (d e : Movie) : Prop where
  ambient : Wash.Ready w h y (light d.roll)
  fresh : Wash.Ready w h y (light e.roll)
  axialD (v z) : z ∈ slit → AxialAt (light d.roll v) z
  shade : Wash.Tone w h y (polar h)
  line : Plate.line y.X ≤ 0.112
  s_pos : 0 < h.s
  tight : 0 ≤ Plate.tight h

variable {y : Slip}
namespace DawnStock

theorem ready (t : DawnStock w h y d e) : Wash.Ready w h y (dawn h d e) :=
  Wash.ready_swap t.shade t.ambient t.fresh

theorem low (t : DawnStock w h y d e) {z : Pt K} (lo : h.R z.1 ≤ Plate.line y.X) :
    dawn h d e v z = light d.roll v z :=
  Wash.swap_off (polar_low t.s_pos (lo.trans t.line)) _ _

variable [AxK.Theory]

theorem axial (t : DawnStock w h y d e) {z} (hz : z ∈ slit) (lo : h.R z.1 ≤ Plate.line y.X) :
    AxialAt (dawn h d e v) z := by
  intro θ
  have lo' : h.R (rot θ z).1 ≤ Plate.line y.X :=
    (Wash.R_rot ..).trans_le lo
  rw [t.low lo', t.low lo]
  exact t.axialD _ _ hz θ

theorem clad [Theory] (t : DawnStock w h y d e) :
    Clad w h y (suite (dawn h d e)) :=
  let hz := t.ready.joint.nonneg
  let oz := Works.zero hz
  { works := ⟨oz.mix,t.ready.joint,oz.safe⟩
    mix_periods := (Wash.Ready.zero hz).periods
    graph_periods := t.ready.periods
    compact := fun _ _ _ _ => rfl
    neat := fun v => (Theory.special_neat oz.mix Theory.neat_zero v).mono t.tight
    axial := fun _ _ zz le _ => t.axial zz le }

theorem debut (t : DawnStock w h y d e) (main : h.lane = .main) (r : Plate.Rule) (s : Date) :
    Debut r s h y (dawn h d e v) :=
  ⟨fun _ _ => t.axial, fun ne => (ne main).elim⟩

end DawnStock

end

/-! ## Overriding graphs

In the lower piece we use two graphs, one of which enforces
axial symmetry. Graphs from either source are payable on their
parts of the zone; both are globally defined using auxiliaries,
so that equations and transitions are discussed entirely through
coverage/payment arguments. This lets us interpolate *candidate
graphs* here, then hand just one to the general joining mechanism.

In the upper piece the same technique provides another source at
the top, able to use the strongest aperture estimates there. -/

open ZoomCalc Plate Shutter
variable [Zoom]

def mask (h : Hall K) (i : Bool) : Site → K := bif i then Shutter.top h else low h

def strip (h : Hall K) (i : Bool) (x : KV 4) : Prop :=
  bif i then 0.239 ≤ h.R x else h.R x ≤ 0.113

def shine (h : Hall K) (i : Bool) (l k : Roll) : Family K :=
  Wash.swap (mask h i) (light l) (light k)

variable {h : Hall K} {l k : Roll} {v : K} {w : ℝ} {z : Pt K}

theorem lower_exact (hs : 0 < h.s) (lo : h.R z.1 ≤ 0.112) :
    shine h false l k v z = light k v z :=
  Wash.swap_on (low_on hs lo) _ _

theorem lower_axial [AxK.Theory] (hs : 0 < h.s) (lo : h.R z.1 ≤ 0.112)
    (ax : AxialAt (light k v) z) : AxialAt (shine h false l k v) z := by
  intro θ
  have lo' : h.R (rot θ z).1 ≤ 0.112 :=
    (Wash.R_rot ..).trans_le lo
  rw [lower_exact hs lo', lower_exact hs lo]
  exact ax θ

theorem upper_exact (hs : 0 < h.s) (hi : 0.2395 ≤ h.R z.1) :
    shine h true l k v z = light k v z :=
  Wash.swap_on (top_on hs hi) _ _

/-- Bearing even with an override. -/
theorem shine_close {i : Bool} (hs : 0 < h.s) (m : Grey w (mask h i)) {q : ℝ} {U : Set (KV 4)}
    (g : Prize.BedFn K)
    (yes : ∀ z ∈ band, z.1 ∈ U → strip h i z.1 → Price q (light l v z - light k v z)) :
    Fare.Close q U ⟨g, shine h i l k v⟩ ((l v).offer g) := by
  constructor
  · intro x _
    change Price _ (g x - g x)
    rw [sub_self]
    exact .zero
  · intro z hz zx
    refine Wash.swap_price m (fun on => (yes z hz zx ?_).sub_symm)
    cases i
    · exact le_of_not_gt (fun lt => on (low_off hs lt.le))
    · exact le_of_not_gt (fun lt => on (top_off hs lt.le))

theorem mask_shift [AxK.Theory] (h : Hall K) (i : Bool) (u v t : K) (x : KV 4) :
    mask h i (u,AxK.shiftT t x) = mask h i (v,x) := by
  cases i
  · exact Wash.low_shift ..
  · exact congrArg (1 - ·) (congrArg (cap _ _) (Wash.radius_shift t x))

theorem shine_hours [AxK.Theory] {u t : K} (i : Bool) (a : Holds (light l) u t)
    (b : Holds (light k) u t) :
    Holds (shine h i l k) u t := by
  intro v z hz
  simp only [shine, Wash.swap, dim, Pi.add_apply, Pi.sub_apply, a v hz, b v hz]
  apply congrArg₂ (· + ·) rfl
  apply congrArg₂ (· * ·) _ rfl
  simpa only [shift, Wash.shift_eq] using mask_shift h i (v+u) v t z.1

theorem mask_grey [ElemTheory] (i : Bool) (hw : 0 ≤ w) (hs : 0 < h.s)
    (hs' : h.s ≤ 1) (hsw : Low w h.s) :
    Grey w (mask h i) := by
  cases i
  · exact grey_low hw hs hs' hsw
  · exact grey_top hw hs hs' hsw

variable [Request] [Design] [Forecast] [AxK.Theory] {y : Slip}

theorem shine_ready {i : Bool} (hm : h.mz = 1) (m : Grey w (mask h i))
    (a : Wash.Ready w h y (light l)) (b : Wash.Ready w h y (light k)) :
    Wash.Ready w h y (shine h i l k) :=
  Wash.ready_swap (.of_hours hm m (fun _ _ _ _ _ => mask_shift ..)) a b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Lantern

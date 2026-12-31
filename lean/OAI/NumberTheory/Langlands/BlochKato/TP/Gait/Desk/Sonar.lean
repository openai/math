module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Lookout
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Seat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Digit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Blend
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Levels
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Read

/-!
# Fixed stamps through digits

Seat a tune representative in the port. If the seat has the correct peeks
(digitizing the page values in the first row), then reading a fixed nice
stamp echoes exactly the temperature reading: it vanishes iff that vanishes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
open scoped _root_.OAI.Analysis.Langlands

open Studio Scale Amp _root_.Filter
open scoped TargetRingTC

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  {d : Desk K} {D : Cadre K} {dye : D.Pigment} {B : Braid D dye}
  {T : TanShift D.E} {r : Echo.Radar K J} {U : Zoom T.target}
  {W : D.Swivel dye} {R : Rates K}
  (h : d.Valid) (e : D.b = d.b) (he : B.Endorsed T)
  (I : Batch) {x : ℕ} {u : Pole K}

local notation "Opus" => d.concerto B T r
local notation "Aura'" => W.aura (T.zoom U)
local notation "Stage" => Dust.X (Aura.dust (Aura') I)

local notation "Line" => Concerto.tune (Opus) x
local notation "Board" => d.prefixBox B T J x u
local notation "padDigit" => B.digit T U W R I
local notation "fixSeq" => fun _ : ℕ ↦ u
local notation "fixPin" => HP.const I u

private abbrev sparsePage (k : ℕ → ℕ) (z : (Line).warm U) :=
  U.decant I J _ ((Opus).readSong x k (U.summon I z.val))

private theorem page_room {k} (hk : swift k) (z : (Line).warm U) :
    ∀ j, sparsePage I k z j ∈
      U.ice (B.troupe T I (fun n ↦ d.page x (k n))) room :=
  (U.decant_ice ..).mpr (Concerto.summon_low I hk z.property)

include h e he in
private theorem page_sliced (hu : d.Nice u) {k : ℕ} (le : u ≤ d.run k)
    (z : (Line).warm U) (j : J) :
    d.rowSlicer B T U I x (fixSeq) (fun _ ↦ d.run k)
        (sparsePage I (fun _ ↦ k) z j) =
      U.decant I J _ (U.summon I
        ((Line).wmap U (Board) (d.prefixRead B T r x u) z).val) j := by
  let read := (Opus).readSong x (fun _ ↦ k) (U.summon I z.val)
  let small := (Line).wmap U (Board) (d.prefixRead B T r x u) z
  let slice := d.slicer (B.cut T) x u (d.run k)
  change U.lin (fun n ↦ LinearMap.piMap (fun _ : I n ↦ slice)) (U.decant I J _ read j) =
    U.decant I J _ (U.summon I small.val) j
  apply U.ext
  filter_upwards [U.rep_lin (fun n ↦ LinearMap.piMap (fun _ : I n ↦ slice))
    (U.decant I J _ read j),
    U.rep_decant I J _ read, U.rep_decant I J _ (U.summon I small.val),
    (Opus).rep_readSong (U.summon I z.val) (fun _ ↦ k),
    U.rep_summon I z.val, U.rep_summon I small.val,
    (Line).rep_wmap U (Board) (d.prefixRead B T r x u) z] with
    ω lin wide mini page first first' ⟨tame, eq⟩
  erw [lin, wide, mini]
  funext i
  change slice (U.rep read ω i j) = _
  unfold read small
  rw [page, first, first', Pi.single_apply, Pi.single_apply]
  split
  · rw [eq]
    exact (prefixRead_reads r h e he x hu k le ⟨_, tame⟩ j).symm
  · exact map_zero slice

include he in
private theorem fixed_ice :
    U.ice (fun _ ↦ Board) pitch⁻¹ = (Board).cold U := by
  let q := Q.intReal / pitch
  have pos : 0 < Q.intReal := one_pos.trans_le den_Q.one_le
  have qp := div_pos pos pitch_pos
  have short : q.log ≺ₙ N := by
    unfold q
    growth [pos, pitch_log_lower, pitch_le, pitch_pos, huge_N]
  have inv : pitch⁻¹ = q * Q.intReal⁻¹ := by unfold q; field_simp
  rw [inv]
  exact (Board).ice_eq_of_mul U (prefix_rank_fin he J x u) qp short _

variable {I}

include h e he in
private theorem up_zero_iff (shine : (Aura').Shines R) (pf : B.Performing T U W R shine)
    {m n} {p q} (low : d.Cutout (I := I) m p) (high : d.Cutout n q)
    (smaller : m ≤ n) {y} (mem : y ∈ U.ice (B.troupe T I (d.padLine x q)) room) :
    ((Stage).up ∅ (d.leaf_anti x smaller)).H 1
        (d.codec Stage x n (padDigit (d.padLine x q) (d.Pad x n) y)) = 0 ↔
      d.rowSlicer B T U I x p q y ∈ U.ice (B.troupe T I (d.padLine x p)) pitch⁻¹ := by
  have mem' := h.slicer_ice e he W.P x low ((low.le high).mp smaller) mem
  have inj := ((h.framed_dust shine e I).codec_bij x low.neat).1
  have eq := h.slicer_digit (g := shine) e he pf x low high smaller mem
  have bd := h.tableau_Pad (A := Aura') e x low.neat.1 low.draw
  exact (eq.congr_left.trans (map_eq_zero_iff _ inj)).trans ((pf bd).ker mem')

include h e he in
/-- Through any Nice prefix of a port seat we can tell the corresponding
temperature box vanishing, and conversely. Only the peek at a single
(fixed) page high enough for the prefix is needed here. -/
public theorem atPrice_sonar (shine : (Aura').Shines R)
    (pf : B.Performing T U W R shine)
    (z : (Line).warm U) (w : d.Rollup Stage J x) (hu : d.Nice u)
    (peeked : ∀ k, swift k → ∀ j,
      d.peek x k w j =
        d.codec Stage x (d.stripe I k) (padDigit (fun n ↦ d.page x (k n)) (d.Page I x k)
          (U.decant I J (fun n ↦ B.Plot T (d.page x (k n)))
            ((Opus).readSong x k (U.summon I z.val)) j))) :
    d.atPrice x (d.leaf x fixPin) w = 0 ↔
      d.preview B T r U x u ((Line).pack U z) = 0 := by
  obtain ⟨k, le⟩ := hu.le_run.exists
  let p : ℕ → ℕ := fun _ ↦ k
  have swift' : swift p := by
    change POL (uf.std (2^k))
    growth [huge_N]
  have high := d.cutout_stripe I swift'
  have low := hu.cutout I
  have smaller : fixPin ≤ d.stripe I p :=
    (low.le high).mpr (Eventually.of_forall fun _ ↦ le)
  have edge : d.bill I x p ≤ d.leaf x fixPin := d.leaf_anti x smaller
  let small := (Line).wmap U (Board) (d.prefixRead B T r x u) z
  have price : voiceUp edge (d.peek x p w) = d.atPrice x _ w :=
    atPrice_up w (h.roof_bill I x swift') _
  rw [← price, preview, ACloud.tmap_pack, ACloud.pack_eq_zero, ← fixed_ice he]
  change _ ↔ small.val ∈ U.ice (fun _ ↦ Board) pitch⁻¹
  rw [← U.summon_ice I, ← U.decant_ice I J (fun _ ↦ B.cloud T (d.pad x u))]
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  -- Slice the page digit to the smaller prefix.
  have mem := page_room I swift' z j
  change ((Stage).up ∅ edge).H 1 (d.peek x p w j) = 0 ↔ _
  rw [peeked p swift' j]
  refine (up_zero_iff h e he shine pf low high smaller mem).trans ?_
  have raw := page_sliced h e he I hu le z j
  rw [raw]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

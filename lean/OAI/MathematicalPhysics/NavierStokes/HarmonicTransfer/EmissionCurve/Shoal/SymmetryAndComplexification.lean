module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Shoal.LayerEstimatesOnAndOffCollar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.JumpOperatorOnFields
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.EmissionCurve.Shoal
open Analysis.AsymptoticField Set Filter LayerPotential FiberEquations
open FiberEquations.Column (reach reach_pos reach_lt_one)
open Gap (label coord onSide)
open scoped Matrix Topology FastCol

variable [Scale]

/-! ## Taylor continuation to both banks -/

section

def low := {h : 𝓡 | ‖h‖ < reach}

def patch (T : Set 𝓡) := {q : 𝓡 × AsymptoticVector3 | q.1 ∈ T ∧ q.2 2 ∈ low}

def patchOn (b : Side) (T : Set 𝓡) := {q ∈ patch T | onSide b 0 (q.2 2)}

lemma low_open : IsOpen low := isOpen_lt continuous_norm continuous_const

lemma low_zero : 0 ∈ low := by simpa [low] using reach_pos

private lemma height_cont : Continuous (fun q : 𝓡 × AsymptoticVector3 => q.2 2) := by fun_prop

lemma patch_open {T} (h : IsOpen T) : IsOpen (patch T) :=
  (h.preimage continuous_fst).inter
    (low_open.preimage height_cont)

lemma onSide_open (b) : IsOpen {h : 𝓡 | onSide b 0 h} := by
  cases b
  · exact isOpen_Iio
  · exact isOpen_Ioi

lemma own_ne {b h} (hh : onSide b 0 h) : h ≠ 0 := by
  cases b
  · exact ne_of_lt hh
  · exact ne_of_gt hh

lemma start_low (b) : start b ∈ low := by
  change ‖_‖ < reach
  cases b <;> unfold start <;> trop

lemma start_side (b) : onSide b 0 (start b) := by
  cases b
  · exact neg_neg_of_pos (cpowN_pos _)
  · exact cpowN_pos _

lemma low_interval {x y : 𝓡} (hx : x ∈ low) (hy : y ∈ low) : uIcc x y ⊆ low := by
  intro z hz
  rcases uIcc_subset_uIcc_union_uIcc (b := 0) hz with h | h
  · rw [uIcc_comm] at h
    exact (dc_norm_step h).trans_lt hx
  · exact (dc_norm_step h).trans_lt hy

abbrev ratio := cpowN (-0.02)

private def keycap (U : Set 𝓡) (_ : 𝓡 × Coord) := rudder U base base base

variable {T V : Set 𝓡}
variable {U : Set 𝓡} {X A M : ℝ}

private lemma jump_far (hU : 0 ∈ U) (hX : 0 ≤ X) (hA : 0 ≤ A) (b : Side)
    {q : 𝓡 × AsymptoticVector3} (hq : q.2 2 ∈ low) :
    ratio⁻¹ • (q - level (start b) q) ∈ rudder U X A base := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [level]
  · change ‖ratio⁻¹ • (q.2 0 - q.2 0)‖ ≤ X
    simpa
  · change ‖ratio⁻¹ • (q.2 1 - q.2 1)‖ ≤ A
    simpa
  · change ‖ratio⁻¹ • (q.2 2 - start b)‖ ≤ base
    have h : ‖q.2 2‖ < reach := hq
    have hb : ‖start b‖ < reach := start_low b
    trop

variable [EmissionCurve] [Params] {s : Flot T} {t : 𝓡}

/-- Uniform invoice at base widths and some positive time width. -/
structure Tame (s : Flot T) (V : Set 𝓡) : Prop where
  wide : V ∈ 𝓝 0
  invoices : ∃ M, ∀ t ∈ T, Nonempty (Invoice s t V base base M)

variable [Props]

lemma basic_range (h : 0 ∈ V) : Range V base base :=
  ⟨h, le_rfl, base_lt.le.trans one_le_span, le_rfl, base_lt.le⟩

omit [Params] [Props] in
private lemma lee_spread (b) : s.lee b = fun q =>
    (spread (start b) (fun x => (s.dock x).1) q,
     spread (start b) (fun x => (s.dock x).2) q) := rfl

namespace Tame

private lemma fits_chart :
    LayerPotential.Fits (keycap V) (patch T) (fun q => chart q.2) := by
  refine ⟨Track.reg.after RegularOn.id.snd, span, fun q hq => ?_⟩
  refine (Track.jet _ (lt_trans hq.2 reach_lt_one)).comp_snd ?_
  rintro _ ⟨-, h0, h1, h2⟩
  rw [mem_closedBall_zero_iff]
  refine le_trans ?_ base_lt.le
  rw [pi_norm_le_iff_of_nonneg base_pos.le]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

variable (k : Tame s V)
include k

omit [Props] in
private lemma zone {b} :
    Zone (start b) ratio (patchOn b T) (patch T) (keycap V) where
  small := ⟨(cpowN_pos _).ne', by trop⟩
  target := patch_open s.isOpen
  source := (patch_open s.isOpen).inter ((onSide_open b).preimage height_cont)
  sub _ h := h.1
  base _ h := ⟨⟨h.1, start_low b⟩, start_side b⟩
  thick _ h _ hh := by
    refine ⟨⟨h.1.1, low_interval (start_low b) h.1.2 hh⟩, ?_⟩
    have ho : (Set.ofPred (onSide b 0)).OrdConnected := by
      cases b
      · exact ordConnected_Iio
      · exact ordConnected_Ioi
    exact ho.uIcc_subset (start_side b) h.2 hh
  wide _ h _ hh := ⟨h.1, low_interval (start_low b) h.2 hh⟩
  far _ h := jump_far (mem_of_mem_nhds k.wide) base_pos.le base_pos.le b h.2
  ball := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp k.wide
    refine ⟨min r base, lt_min hr base_pos, fun _ _ x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hx
    have a : ‖x.1‖ ≤ r := by trop [hx]
    have f (i) : ‖x.2 i‖ ≤ base := (norm_le_pi_norm x.2 i).trans (by trop [hx])
    exact ⟨h (by simpa), f 0, f 1, f 2⟩

private lemma fits_dock (b) :
    LayerPotential.Fits (keycap V) (patchOn b T) (fun q => (s.dock q).1) ∧
    LayerPotential.Fits (keycap V) (patchOn b T) (fun q => (s.dock q).2) := by
  have hr : RegularOn s.dock (patchOn b T) :=
    s.reg_wet.comp (RegularOn.id.fst.prod (Track.reg.after RegularOn.id.snd))
      (fun _ h => ⟨h.1.1, chart_domain h.1.2 (own_ne h.2)⟩)
  obtain ⟨M, h⟩ := k.invoices
  refine ⟨⟨hr.fst, M, fun q hq => ?_⟩, ⟨hr.snd, M / base, fun q hq => ?_⟩⟩
  · obtain ⟨i⟩ := h q.1 hq.1.1
    exact (i.dock hq.1.2 (own_ne hq.2)).φ
  · obtain ⟨i⟩ := h q.1 hq.1.1
    exact (i.dock hq.1.2 (own_ne hq.2)).v.mono (by trop [i.widths.base_scale (q.2 0), i.nonneg])

lemma reg (b) : RegularOn (s.lee b) (patch T) := by
  rw [lee_spread]
  have h := k.fits_dock b
  exact (k.zone.fits h.1).1.prod (k.zone.fits h.2).1

lemma agree {q b} (hq : q ∈ patchOn b T) : s.lee b q = s.dock q := by
  rw [lee_spread]
  have h := k.fits_dock b
  exact Prod.ext (k.zone.agree h.1 hq) (k.zone.agree h.2 hq)

lemma still (b) {q} (hq : q ∈ patch T) :
    Still (fun u => (s.lee b u).1) (fun u => (s.lee b u).2) q := by
  rw [lee_spread]
  have h := k.fits_dock b
  exact k.zone.harm_spread fits_chart h.1 h.2
    (fun _ h => s.still_dock h.1.1 (chart_domain h.1.2 (own_ne h.2))) q hq

lemma jump (ht : t ∈ T) (z : Coord) :
    (s.lee .outer (t, coord z 0)).1 - (s.lee .inner (t, coord z 0)).1 = snap s.j t z ∧
    (s.lee .outer (t, coord z 0)).2 ⬝ᵥ normal boundary z -
      (s.lee .inner (t, coord z 0)).2 ⬝ᵥ normal boundary z = snap s.d t z := by
  have hn : patch T ∈ 𝓝 (t, coord z 0) := (patch_open s.isOpen).mem_nhds ⟨ht, low_zero⟩
  refine Trace.crossing (b := fun b y => s.lee b (t, y)) (χ := chart)
    (s.good ht) (embedded z) (fun _ => rfl) (Track.reg.regAt univ_mem)
    (Track.bij (a := coord z 0) (by simp)).2 (orientation_pos z)
    (fun b => ((k.reg b).regAt hn).diff.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)) ?_
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hn] with y hy b hb
  exact ⟨chart_domain hy.2 (own_ne hb), k.agree ⟨hy, hb⟩⟩

/-- Continue any stronger invoice costs by Taylor. -/
private lemma carry {b q B} (hq : q ∈ patch T) (hw : Range U X A)
    (h : Swell (rudder U X A base) s.dock (level (start b) q) M B) :
    Swell (rudder U X A base) (s.lee b) q M B := by
  rw [lee_spread]
  have f := k.fits_dock b
  have hp := jump_far hw.zero hw.xpos.le hw.apos.le b (q := q) hq.2
  exact ⟨k.zone.cjet f.1 hq hp h.φ, k.zone.cjet f.2 hq hp h.v⟩

variable (i : Invoice s t U X A M)
include i

lemma cost (b) {y : AsymptoticVector3} (hy : y 2 ∈ low) :
    Swell (rudder U X A base) (s.lee b) (t, y) M (M / scale X A (y 0)) :=
  k.carry ⟨i.mem, hy⟩ i.widths (i.dock (start_low b) (own_ne (start_side b)))

lemma inactive (b) {y : AsymptoticVector3} (hy : y 2 ∈ low)
    {Y} (hY : base ≤ Y) (hs : Y ≤ span) (hg : i.ShoalGap (y 0) Y) :
    Swell (rudder U Y A base) (s.lee b) (t, y) M (M / Y) :=
  k.carry ⟨i.mem, hy⟩ ⟨i.widths.zero, hY, hs, i.widths.asmall, i.widths.alarge⟩
    (i.dock_inactive (start_low b) (own_ne (start_side b)) hY hs hg)

end Tame

end

/-! ## Rotation and linearity through continuation -/

section

def turn (a : 𝓡) (v : Water 𝓡) : Water 𝓡 := (v.1, rot a v.2)

lemma turn_zero (v) : turn 0 v = v := Prod.ext rfl (rot_zero _)

private lemma turn_combo (s u v : Water 𝓡) (a c d : 𝓡) :
    s = turn a (c • u + d • v) ↔
    s.1 = c • u.1 + d • v.1 ∧ s.2 = rot a (c • u.2 + d • v.2) :=
  Prod.ext_iff

variable [EmissionCurve]

lemma chart_rot (z : Coord) (a h : 𝓡) :
    chart (coord (z + (0, a)) h) = rot a (chart (coord z h)) := by
  have key (x : Coord) :
      chart (coord x h) = rot x.2 ![(meridian x.1 h).1, 0, (meridian x.1 h).2] := by
    simp [chart, coord, rot_apply, mul_comm]
  rw [key, key, Prod.fst_add, add_zero, Prod.snd_add, add_comm, rot_add]

variable {T : Set 𝓡}

/-- Snapshot pair. -/
def Flot.atTime (s : Flot T) (t : 𝓡) (z : Coord) : Pair 𝓡 :=
  (snap s.j t z, snap s.d t z)

variable [Params] [Props] {s u v : Flot T} {t : 𝓡} (ht : t ∈ T)
include ht

lemma wet_rot {a c d : 𝓡}
    (he : ∀ z, s.atTime t (z + (0, a)) = c • u.atTime t z + d • v.atTime t z)
    {p} (hp : p ∈ domain) :
    s.wet (t, rot a p) = turn a (c • u.wet (t, p) + d • v.wet (t, p)) := by
  have h (z : Coord) : boundary (z + (0, a)) = rot a (boundary z) := chart_rot ..
  have hj z := congrArg Prod.fst (he z)
  have hd z := congrArg Prod.snd (he z)
  exact (turn_combo ..).mpr ⟨(s.good ht).potential_combo (u.good ht) (v.good ht) h hj hd hp,
    (s.good ht).velocity_combo (u.good ht) (v.good ht) h hj hd hp⟩

variable {V : Set 𝓡}

/-- Continue the instantaneous rotation / linear combination. -/
lemma lee_rot (ku : Tame u V) (kv : Tame v V)
    {a c d : 𝓡} (he : ∀ z, s.atTime t (z + (0, a)) = c • u.atTime t z + d • v.atTime t z)
    (b) (z : Coord) {h} (hh : h ∈ low) :
    s.lee b (t, coord (z + (0, a)) h) =
      turn a (c • u.lee b (t, coord z h) + d • v.lee b (t, coord z h)) := by
  have germ : ∀ᶠ r in 𝓝 (start b),
      s.dock (t, coord (z + (0, a)) r) =
      turn a (c • u.dock (t, coord z r) + d • v.dock (t, coord z r)) := by
    filter_upwards [low_open.mem_nhds (start_low b), (onSide_open b).mem_nhds (start_side b)]
      with r hr ho
    simp only [Flot.dock, chart_rot]
    exact wet_rot ht he (chart_domain hr (own_ne ho))
  have wet : (t, coord z h) ∈ patch T := ⟨ht, hh⟩
  obtain ⟨fu, gu⟩ := ku.fits_dock b
  obtain ⟨fv, gv⟩ := kv.fits_dock b
  simp only [turn_combo, lee_spread] at germ ⊢
  constructor
  · refine ku.zone.extend_combo fu fv wet c d (.id _ _) (by rfl) ?_
    exact germ.mono fun _ e => e.1
  · refine ku.zone.extend_combo gu gv wet c d (rot a) (by rfl) ?_
    exact germ.mono fun _ e => e.2

omit ht in
lemma lee_period {z w : Coord} (he : Gap.Like per z w)
    (b) {h} : s.lee b (t, coord z h) = s.lee b (t, coord w h) := by
  apply Prod.ext <;> dsimp only [Flot.lee, bank] <;>
    refine extend_congr (by rfl) ?_ <;>
    filter_upwards [low_open.mem_nhds (start_low b)] with r hr <;>
    simp only [Gap.label_coord, chart_like he hr]

/-- Where to evaluate. -/
inductive Spot
  | sea (p : AsymptoticVector3) (hp : p ∈ domain)
  | bank (b : Side) (z : Coord) (h : 𝓡) (hh : h ∈ low)

def readout (s : Flot T) (t : 𝓡) : Spot → Water 𝓡
  | .sea p _ => s.wet (t, p)
  | .bank b z h _ => s.lee b (t, coord z h)

lemma combo (ku : Tame u V) (kv : Tame v V)
    {c d : 𝓡} (he : ∀ z, s.atTime t z = c • u.atTime t z + d • v.atTime t z)
    (o : Spot) :
    readout s t o = c • readout u t o + d • readout v t o := by
  have hz : ((0, 0) : Coord) = 0 := rfl
  have h (z) : s.atTime t (z + (0, 0)) = c • u.atTime t z + d • v.atTime t z := by
    simpa [hz] using he z
  cases o with
  | sea p hp => simpa [readout, turn_zero] using wet_rot ht h hp
  | bank b z _ hh => simpa [readout, turn_zero, hz] using lee_rot ht ku kv h b z hh

end

open scoped FastPack

/-! ## Periodizing one coordinate -/

section

variable {p : 𝓡} (hp : 0 < p)
include hp

lemma fold_per (f) : Function.Periodic (fold p f) p := by
  intro x
  rw [fold, add_sub_right_comm, periodic_csaw hp.le, periodic_csaw hp.le, periodic_cshade hp.le]
  rfl

lemma fold_eq {f : 𝓡 → 𝓒} (h : Regular f) (he : Function.Periodic f p) (x) :
    fold p f x = f x := by
  have a : cshade p x • f (csaw p x) = cshade p x • f x := by
    by_cases hz : cshade p x = 0
    · simp [hz]
    obtain ⟨k, hk, e⟩ := csaw_left hp hz
    rw [e, periodic_cInt h.ni he hk]
  rw [fold, a]
  by_cases ho : cshade p x = 1
  · simp [ho]
  obtain ⟨k, hk, e⟩ := csaw_right hp ho
  rw [e, periodic_cInt h.ni he hk, ← add_smul, add_sub_cancel, one_smul]

private lemma fold_reg {S : Set Node} (f : Node → 𝓡 → 𝓒) {x : Node → 𝓡} (hx : RegularOn x S)
    (h : ∀ y, RegularOn y S → RegularOn (fun n => f n (y n)) S) :
    RegularOn (fun n => fold p (f n) (x n)) S :=
  let hc := (regular_cshade hp).after hx
  (hc.smul (h _ ((regular_csaw hp).after hx))).add
    (((RegularOn.const _).sub hc).smul
      (h _ (((regular_csaw hp).after (hx.sub (.const _))).add (.const _))))

private lemma fold_jet {D : Set Node} {n} {M X} (hx : 0 < X) (hb : X ≤ ‖p‖)
    (f : Node → 𝓡 → 𝓒) {x : Node → 𝓡} (hj : PositiveOrderJetBound D x n (rad X))
    (h : ∀ y, PositiveOrderJetBound D y n (rad X) → JetBound D (fun u => f u (y u)) n M) :
    JetBound D (fun u => fold p (f u) (x u)) n M := by
  have j (a) : CJetOffset (rad X) (csaw p) a X :=
    (cjet_csaw hp a).toOffset.narrow hx hb (by trop)
  have hc := JetBound.comp (hf := hj.mono (rad_mono hb)) (cjet_cshade hp _)
  have hl := h _ ((j _).comp hj).toMap
  have hu := h _ (((j _).comp ((hj.toOffset hx.le).sub_const (p / 2)).toMap).add_const (p / 2)).toMap
  exact ((hc.smul hl).add (((JetBound.const 1).sub hc).smul hu)).mono (by simp)

end

variable {τ ξ α : Tile 𝓡} [Admits ξ] [Admits α]
local notation "deck" => sheet τ ξ α
local notation "Cargo" => Pair (TrigonometricField deck)

variable {u : 𝓒 →L[𝓡] 𝓡} {t : 𝓡}

/-! ## Generating real data from complex fields -/

section

lemma deck_mem (ht : t ∈ τ.dom) (x a) : ((t, x), a) ∈ (deck).dom :=
  ⟨⟨ht, Admits.mem ..⟩, Admits.mem ..⟩

lemma band_eq : (deck).dom = band τ.dom := by
  simp only [sheet, Tile.prod_dom, band, Admits.full (ξ := ξ), Admits.full (ξ := α)]

omit [Admits ξ] [Admits α] in
lemma jet_part {D : Set Node} {f : Node → 𝓒} {n M} (hu : u ∈ parts) (h : JetBound D f n M) :
    JetBound D (fun y => u (f y)) n M := by
  rcases hu with rfl | rfl
  · exact h.cre
  · exact h.cim

lemma unstamped {p} (hp : 0 < p) (f : TrigonometricField deck) (he : f.Periodic (0, p))
    (ht : t ∈ τ.dom) (x a) :
    fold p (fun b => f ((t, x), b)) a = f ((t, x), a) := by
  refine fold_eq hp (f.reg.comp ((RegularOn.const _).prod .id)
    (fun _ _ => deck_mem ht ..)) (fun b => ?_) a
  have e : ((t, x), b + p) = ((t, x), b) + (0, p) := by simp
  dsimp only
  rw [e, he (deck_mem ht ..) (e ▸ deck_mem ht ..)]

variable [EmissionCurve]

/-- Periodized field on the source coordinates at a time. -/
def printout (f : Node → 𝓒) (t : 𝓡) :=
  stamp (fun z => f ((t, z.1), z.2))

def copyTo (u : 𝓒 →L[𝓡] 𝓡) (f : Node → 𝓒) (n : Node) :=
  u (printout f n.1.1 (n.1.2, n.2))

variable [Params] [Props]

lemma view_eq (u) {f : TrigonometricField deck} (he : Rounds f) (ht : t ∈ τ.dom) (z) :
    view u f t z = u (f ((t, z.1), z.2)) := by
  simp only [view, stamp, unstamped two_mul_cpi_pos f he.2 ht]
  congr 1
  refine fold_eq per_pos (f.reg.comp (((RegularOn.const _).prod .id).prod (.const _))
    (fun _ _ => deck_mem ht ..)) (fun x => ?_) z.1
  have e : ((t, x + per), z.2) = ((t, x), z.2) + per • Frame.ez := by
    simp [Frame.ez_prod, Frame.ez_base]
  dsimp only
  rw [e, he.1 (deck_mem ht ..) (e ▸ deck_mem ht ..)]

lemma copy_eq {f : TrigonometricField deck} (he : Rounds f) (u) :
    EqOn (copyTo u f) (fun n => u (f n)) (band τ.dom) :=
  fun _ hn => view_eq u he hn.1.1 _

private lemma per_stamp (f) : Per periods (stamp f) := by
  intro d hd z
  rcases hd with rfl | rfl
  · simp only [stamp, Prod.snd_add, Prod.fst_add, add_zero]
    exact fold_per per_pos _ _
  · simp only [periods, stamp, Prod.snd_add, Prod.fst_add, add_zero, fold_per two_mul_cpi_pos _ z.2]

lemma copied (u) (f : TrigonometricField deck) : Ready τ.dom (copyTo u f) where
  per _ := fun d hd z => congrArg u (per_stamp _ d hd z)
  reg := by
    refine RegularOn.clm (fold_reg per_pos
      (fun n x => fold (2 * cpi) (fun a => f ((n.1.1, x), a)) n.2) RegularOn.id.fst.snd (fun x hx =>
        fold_reg two_mul_cpi_pos (fun n a => f ((n.1.1, x n), a)) RegularOn.id.snd (fun a ha =>
          f.reg.comp ((RegularOn.id.fst.fst.prod hx).prod ha)
            (fun _ hn => deck_mem hn.1.1 ..)))) u

/-- Real jump data, in particular from the real or imaginary part. -/
def seed (u : 𝓒 →L[𝓡] 𝓡) (f : Cargo) : Flot τ.dom :=
  ⟨τ.isOpen, copyTo u f.1, copyTo u f.2, copied .., copied ..⟩

variable {X A : ℝ}

private lemma copied_cost (hw : Range τ.cap X A) (hb : box τ.cap X A ⊆ (deck).cap)
    (ht : t ∈ τ.dom) (f : TrigonometricField deck) (hu : u ∈ parts) (z) :
    JetBound (box τ.cap X A) (copyTo u f) (here t z) ‖f‖ := by
  refine jet_part hu (fold_jet per_pos hw.xpos (norm_per.symm ▸ hw.xlarge)
    (fun n x => fold (2 * cpi) (fun a => f ((n.1.1, x), a)) n.2)
    (aff hw.zero_box (fun _ h => ⟨_, fun _ => HasRegularDerivAlongAt.id.fst.snd, h.1.2⟩))
    (fun x hx => fold_jet two_mul_cpi_pos hw.apos (by simpa using hw.alarge)
      (fun n a => f ((n.1.1, x n), a))
      (aff hw.zero_box (fun _ h => ⟨_, fun _ => HasRegularDerivAlongAt.id.snd, h.2⟩))
        (fun a ha => ?_)))
  exact JetBound.comp (hf := (((aff hw.zero_box (fun _ h =>
      ⟨_, fun _ => HasRegularDerivAlongAt.id.fst.fst, h.1.1⟩)).prod hx).prod ha).mono hb)
    (f.jet (deck_mem ht ..))

omit [Props] [Params] in
private lemma ready_zero : Ready τ.dom (fun _ => 0) := ⟨.const _, fun _ _ _ _ => rfl⟩

/-- An invoice without using any decomposition of the flux. -/
lemma ship (hw : Range τ.cap X A) (hb : box τ.cap X A ⊆ (deck).cap)
    (f : Cargo) (hu : u ∈ parts) (ht : t ∈ τ.dom) :
    Nonempty (Invoice (seed u f) t τ.cap X A ‖f‖) :=
  ⟨{
    mem := ht
    widths := hw
    l := copyTo u f.2
    F := fun _ => 0
    g := fun _ => 0
    ready_l := copied ..
    ready_F := ready_zero
    ready_g := ready_zero
    flux _ _ := by simp [seed, dirDerivWithin]
    jet_j z := (copied_cost hw hb ht f.1 hu z).mono (le_max_left ..)
    jet_l z := (copied_cost hw hb ht f.2 hu z).mono (le_max_right ..)
    jet_F _ := (JetBound.const _).mono (by trop)
    jet_g _ := (JetBound.const _).mono (by trop)
  }⟩

lemma cap_box (τ ξ α : Tile 𝓡) [Admits ξ] [Admits α] :
    ∃ X A, Range τ.cap X A ∧ box τ.cap X A = (sheet τ ξ α).cap := by
  obtain ⟨X, hx, hxb, ex⟩ := Admits.cap (ξ := ξ)
  obtain ⟨A, ha, hab, ea⟩ := Admits.cap (ξ := α)
  refine ⟨_, _, ⟨τ.zero_mem_cap, hx, hxb.trans one_le_span, ha, hab⟩, ?_⟩
  rw [sheet, Tile.prod_cap, Tile.prod_cap, ex, ea]; rfl

lemma ship_basic (f : Cargo) (hu : u ∈ parts) (ht : t ∈ τ.dom) :
    Nonempty (Invoice (seed u f) t τ.cap base base ‖f‖) := by
  obtain ⟨X, A, hw, e⟩ := cap_box τ ξ α
  refine ship (basic_range hw.zero) ?_ f hu ht
  rw [← e]
  exact fun _ h => ⟨⟨h.1.1, rad_mono hw.xsmall h.1.2⟩, rad_mono hw.asmall h.2⟩

lemma seeded (f : Cargo) (hu : u ∈ parts) : Tame (seed u f) τ.cap :=
  ⟨τ.cap_mem, _, fun _ => ship_basic f hu⟩

private lemma local_copy {f : TrigonometricField deck} (he : Rounds f) (u) {n} (hn : n ∈ band τ.dom) :
    copyTo u f =ᶠ[𝓝 n] fun y => u (f y) :=
  (copy_eq he u).eventuallyEq_of_mem ((band_open τ.isOpen).mem_nhds hn)

lemma jet_copy {f : TrigonometricField deck} (he : Rounds f) (hu : u ∈ parts) {D M z} (ht : t ∈ τ.dom)
    (h : JetBound D f (here t z) M) : JetBound D (copyTo u f) (here t z) M :=
  (jet_part hu h).congr (local_copy he _ (here_mem ht z))

private lemma dirDerivWithin_copy {f : TrigonometricField deck}
    (he : Rounds f) (u) {n} (hn : n ∈ band τ.dom) (v) :
    dirDerivWithin univ v (copyTo u f) n = u (TrigonometricField.pd v f n) := by
  have ho : n ∈ (deck).dom := by rwa [band_eq]
  rw [TrigonometricField.pd_apply _ _ ho]
  exact (cds_congr_nhds (local_copy he u hn) [v]).trans (((f.jet ho).reg.cdat v).clm u).eqn

namespace Budget

variable {f : Pair (TrigonometricField (sheet τ ξ α))}
  {l F g : TrigonometricField (sheet τ ξ α)} {U M}
variable (b : Budget f l F g t U X A M)
include b

omit [Props] [Admits ξ] [Admits α] in
private lemma rounds_flux : Rounds f.2 := by
  rw [b.eqn]
  exact ⟨(b.part0.1.add (b.partX.1.pd _)).add (b.partA.1.pd _),
    (b.part0.2.add (b.partX.2.pd _)).add (b.partA.2.pd _)⟩

/-- The proper invoice, using the budget's data and its periodicity. -/
def invoice (hu : u ∈ parts) (ht : t ∈ τ.dom) :
    Invoice (seed u f) t U X A M where
  mem := ht
  widths := b.widths
  l := copyTo u l
  F := copyTo u F
  g := copyTo u g
  ready_l := copied ..
  ready_F := copied ..
  ready_g := copied ..
  flux n hn := by
    dsimp only
    rw [dirDerivWithin_copy b.partX u hn, dirDerivWithin_copy b.partA u hn, copy_eq b.part0 u hn]
    exact (copy_eq b.rounds_flux u hn).trans (by rw [b.eqn]; simp)
  jet_j z := jet_copy b.jump hu ht (b.jet_jump ..)
  jet_l z := jet_copy b.part0 hu ht (b.jet0 ..)
  jet_F z := jet_copy b.partX hu ht (b.jetX ..)
  jet_g z := jet_copy b.partA hu ht (b.jetA ..)

lemma gap (hu : u ∈ parts) (ht : t ∈ τ.dom) {x Y}
    (hj : Absent t x Y f.1) (hl : Absent t x Y l)
    (hF : Absent t x Y F) (hg : Absent t x Y g) :
    (b.invoice hu ht).ShoalGap x Y := by
  intro y hy a
  have h {p : TrigonometricField deck} (he : Rounds p) (hp : Absent t x Y p) :
      ∀ᶠ n in 𝓝 (here t (y, a)), copyTo u p n = 0 := by
    filter_upwards [local_copy he u (here_mem ht (y, a)), hp y hy a] with n hn hv
    rw [hn, hv, map_zero]
  exact ⟨h b.jump hj, h b.part0 hl, h b.partX hF, h b.partA hg⟩

end Budget

omit [Props] [Params] [Admits ξ] [Admits α]

omit [EmissionCurve] in
private lemma fold_add (p) (f g : 𝓡 → 𝓒) (x) :
    fold p (fun y => f y + g y) x = fold p f x + fold p g x := by
  simp only [fold, smul_add]
  abel

omit [EmissionCurve] in
lemma fold_mul (p) (c : 𝓒) (f : 𝓡 → 𝓒) (x) :
    fold p (fun y => c * f y) x = c * fold p f x := by
  simp only [fold, mul_add, mul_smul_comm]

lemma page_add (f g : TrigonometricField deck) (t z) :
    printout (f + g : TrigonometricField deck) t z = printout f t z + printout g t z := by
  simp only [printout, stamp, TrigonometricField.add_apply, fold_add]

lemma page_smul (f : TrigonometricField deck) (c : 𝓒) (t z) :
    printout (c • f : TrigonometricField deck) t z = c * printout f t z := by
  simp only [printout, stamp, TrigonometricField.smul_apply, smul_eq_mul, fold_mul]

lemma page_star (f : TrigonometricField deck) (t z) :
    printout (star f : TrigonometricField deck) t z = star (printout f t z) := by
  have e (p) (g : 𝓡 → 𝓒) (x) :
      fold p (fun y => star (g y)) x = star (fold p g x) := by
    simp only [fold, star_add, star_smul, star_trivial]
  simp only [printout, stamp, TrigonometricField.star_apply, e]

end

/-! ## Complexifying jump outputs -/

private lemma splitM (M : 𝓒 →ₗ[𝓡] 𝓒) (u : 𝓒 →L[𝓡] 𝓡) (z : 𝓒) :
    u (M z) = u (M 1) * cre z + u (M cI) * cim z := by
  have e : cre z • (1 : 𝓒) + cim z • cI = z := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, cre_add_cim]
  simpa only [map_add, map_smul, smul_eq_mul, mul_comm (cre z), mul_comm (cim z)] using
    congrArg u (congrArg M e.symm)

variable [EmissionCurve] [Params] [Props]

/-- Extend an output reading to complex data. -/
def ink (f : Cargo) (g : Flot τ.dom → 𝓡) : 𝓒 :=
  (g (seed cre f) : 𝓒) + (g (seed cim f) : 𝓒) * cI

lemma part_ink (f : Cargo) (g) (hu : u ∈ parts) :
    u (ink f g) = g (seed u f) := by
  rcases hu with rfl | rfl
  · simp [ink, cre_mul]
  · simp [ink, cim_mul]

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {D : Set E} {e} {B}

lemma jet_ink (f : Cargo) (g : E → Flot τ.dom → 𝓡)
    (h : ∀ u ∈ parts, JetBound D (fun x => g x (seed u f)) e B) :
    JetBound D (fun x => ink f (g x)) e B :=
  ((h _ cre_mem).ofReal.add ((h _ cim_mem).ofReal.mul (.const cI))).mono (by simp)

lemma reg_ink (f : Cargo) (g : E → Flot τ.dom → 𝓡)
    (h : ∀ u ∈ parts, RegularOn (fun x => g x (seed u f)) D) :
    RegularOn (fun x => ink f (g x)) D :=
  (h _ cre_mem).ofReal.add ((h _ cim_mem).ofReal.mul (.const cI))

end

/-- A linear reading of our solution: to be complexified by `ink`. -/
def Reads (g : Flot τ.dom → 𝓡) : Prop :=
  ∃ t ∈ τ.dom, ∃ (o : Spot) (L : Water 𝓡 →ₗ[𝓡] 𝓡), g = fun s => L (readout s t o)

namespace Reads
variable {g : Flot τ.dom → 𝓡} (r : Reads g)
include r

lemma add (f h : Cargo) : ink (f + h) g = ink f g + ink h g := by
  obtain ⟨t, ht, o, L, rfl⟩ := r
  refine parts_ext (fun u hu => ?_)
  rw [map_add, part_ink _ _ hu, part_ink _ _ hu, part_ink _ _ hu]
  rw [combo ht (seeded f hu) (seeded h hu) (c := 1) (d := 1),
    one_smul, one_smul, map_add]
  intro z
  rw [one_smul, one_smul]
  exact Prod.ext (by simpa only [map_add] using! congrArg u (page_add f.1 h.1 t z))
    (by simpa only [map_add] using! congrArg u (page_add f.2 h.2 t z))

private lemma map (M : 𝓒 →ₗ[𝓡] 𝓒) {f h : Cargo}
    (hj : ∀ t z, printout h.1 t z = M (printout f.1 t z))
    (hd : ∀ t z, printout h.2 t z = M (printout f.2 t z)) :
    ink h g = M (ink f g) := by
  obtain ⟨t, ht, o, L, rfl⟩ := r
  refine parts_ext (fun u hu => ?_)
  rw [splitM, part_ink _ _ hu, part_ink _ _ cre_mem, part_ink _ _ cim_mem]
  rw [combo ht (seeded f cre_mem) (seeded f cim_mem)
    (c := u (M 1)) (d := u (M cI)), map_add, map_smul, map_smul]
  · rfl
  intro z
  exact Prod.ext ((congrArg u (hj t z)).trans (splitM ..))
    ((congrArg u (hd t z)).trans (splitM ..))

lemma smul (c : 𝓒) (f : Cargo) : ink (c • f) g = c • ink f g :=
  r.map (.mulLeft 𝓡 c) (page_smul f.1 c) (page_smul f.2 c)

lemma conj (f : Cargo) : ink (star f) g = star (ink f g) :=
  r.map (starLinearEquiv 𝓡).toLinearMap (page_star f.1) (page_star f.2)

end Reads

end HarmonicTransfer.EmissionCurve.Shoal

end

end OAI.MathematicalPhysics.NavierStokes

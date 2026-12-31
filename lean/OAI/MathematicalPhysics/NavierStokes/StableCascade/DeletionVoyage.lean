module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DeletionAnchor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Baffle
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Geometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.KSet


open OAI.Analysis AsymptoticField SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Flight dates

Flights are on [board, 1]: the sail leg then issue leg.
-/

namespace StableCascade.Deletion
open AsymptoticField HarmonicTransfer TwoRegionControl ChronologicalExpansion SensingAperture Set
open Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

def board : 𝓡 := 0.055

abbrev flight := Icc board (1 : 𝓡)

/-- False is first leg. -/
def leg (b : Bool) := if b then Icc seam (1 : 𝓡) else Icc board seam

lemma board_le : board ≤ seam := by norm_num [board, seam]
lemma seam_le : seam ≤ (1 : 𝓡) := by norm_num [seam]
lemma seam_mem (b) : seam ∈ leg b := by
  cases b
  · exact ⟨board_le, le_rfl⟩
  · exact ⟨le_rfl, seam_le⟩

lemma board_mem : board ∈ flight := ⟨le_rfl, board_le.trans seam_le⟩
lemma end_mem : (1 : 𝓡) ∈ flight := ⟨board_le.trans seam_le, le_rfl⟩

lemma leg_flight (b) : leg b ⊆ flight := by
  cases b
  · exact Icc_subset_Icc_right seam_le
  · exact Icc_subset_Icc_left board_le

variable {s t : 𝓡} {b : Bool}

lemma fst_leg (ht : t ∈ flight) : min t seam ∈ leg false :=
  ⟨le_min ht.1 board_le, min_le_right ..⟩

lemma snd_leg (ht : t ∈ flight) : max t seam ∈ leg true :=
  ⟨le_max_right .., max_le ht.2 seam_le⟩

variable [Params]

lemma approach_leg : tApproach ∈ leg false :=
  ⟨le_trans (by norm_num [board, tLoad]) load_lt_approach.le,
    approach_lt_dwell.le.trans (by norm_num [tDwell, seam])⟩

lemma pack_leg : tPack ∈ leg true :=
  ⟨le_trans (by norm_num [seam, tReset]) SensingAperture.reset_pack.le,
    (times_unit pack_mem_times).2⟩

lemma seam_times : seam ∈ times :=
  ⟨approach_leg.2, pack_leg.1⟩

lemma times_flight : times ⊆ flight :=
  Icc_subset_Icc approach_leg.1 pack_leg.2

lemma Step.exists_leg (h : Step s t) : ∃ b, s ∈ leg b ∧ t ∈ leg b := by
  rcases h with ⟨hs, ht, hst, h | h⟩
  · exact ⟨false, ⟨(times_flight hs).1, hst.trans h⟩, (times_flight ht).1, h⟩
  · exact ⟨true, ⟨h, (times_flight hs).2⟩, h.trans hst, (times_flight ht).2⟩

/-! ## Gluing

Glue passenger transports over the seam, evaluating each leg between
clamped times. This also preserves NI without a choice at the seam.
-/

/-- A leg/flight operator with prices: doesn't increase price;
differs from identity within relative toll `e`. -/
structure TollPass (T : Flame → Flame) (d e : ℝ) : Prop where
  torch : Torch T
  watt : Watt d T 1
  close : Watt d (T - id) e

lemma tollPass {d e : ℝ} {f : Flue} {I} (h : f.Steady d e I)
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    TollPass (f.run s t) d e :=
  have hd := Flue.length_unit (h.unit hs) (h.unit ht)
  ⟨h.torch hs ht hst, h.watt hs ht hst,
    (h.close hs ht hst).mono (mul_le_of_le_one_right h.nonneg hd)⟩

lemma tollCompare {d e e' δ : ℝ} {f g : Flue} {I}
    (h : f.Steady d e I) (hg : g.Steady d e' I) (hn : f.Near g d δ I)
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    Watt d (f.run s t - g.run s t) δ := by
  have hd := Flue.length_unit (h.unit hs) (h.unit ht)
  refine (h.compare hs ht hst (hg.on_segment hs ht) (δ := δ) ?_).mono
    (mul_le_of_le_one_right hn.nonneg hd)
  have sub := h.interval.out hs ht
  exact ⟨hn.nonneg, fun _ hi _ hj => hn.drift (sub hi) (sub hj),
    fun _ hi _ hj => hn.covar (sub hi) (sub hj)⟩

abbrev Fuel := Bool → Flue

namespace Fuel

def run (f : Fuel) (s t : 𝓡) :=
  (f true).run (max s seam) (max t seam) ∘
  (f false).run (min s seam) (min t seam)

def Steady (f : Fuel) (d e : ℝ) := ∀ b, (f b).Steady d e (leg b)

def Near (f g : Fuel) (d δ : ℝ) := ∀ b, (f b).Near (g b) d δ (leg b)

variable {d e e' δ : ℝ} {f g : Fuel} {X : Flame}

namespace Steady
variable (h : f.Steady d e)
include h

lemma self (hs : s ∈ flight) (hx : Lit X) : f.run s s X = X := by
  rw [run, comp_apply, (h _).run_eq_self (fst_leg hs) hx,
    (h _).run_eq_self (snd_leg hs) hx]

lemma local_eq (hs : s ∈ leg b) (ht : t ∈ leg b) (hst : s ≤ t) (hx : Lit X) :
    f.run s t X = (f b).run s t X := by
  rw [run, comp_apply]
  cases b
  · rw [min_eq_left hs.2, min_eq_left ht.2, max_eq_right hs.2, max_eq_right ht.2]
    exact (h _).run_eq_self (seam_mem _) (((h _).torch hs ht hst).lit hx)
  · rw [max_eq_left hs.1, max_eq_left ht.1, min_eq_right hs.1, min_eq_right ht.1,
      (h _).run_eq_self (seam_mem _) hx]

lemma total (hs : s ∈ flight) (ht : t ∈ flight) (hst : s ≤ t) :
    TollPass (f.run s t) d e :=
  have a := tollPass (h _) (fst_leg hs) (fst_leg ht) (min_le_min_right _ hst)
  have b := tollPass (h _) (snd_leg hs) (snd_leg ht) (max_le_max_right _ hst)
  ⟨b.torch.comp a.torch,
    b.watt.unit_comp a.watt a.torch,
    b.close.comp_close a.close b.torch a.torch b.watt⟩

lemma join {u : 𝓡} (hs : s ∈ flight) (ht : t ∈ flight)
    (hsu : s ≤ u) (hut : u ≤ t) (hx : Lit X) :
    f.run u t (f.run s u X) = f.run s t X := by
  have hu : u ∈ flight := ⟨hs.1.trans hsu, hut.trans ht.2⟩
  rcases le_total u seam with he | he
  · simp only [run, comp_apply, max_eq_right he, max_eq_right (hsu.trans he)]
    have h' := (h _).torch (fst_leg hs) (fst_leg hu) (min_le_min_right _ hsu)
    rw [(h _).run_eq_self (seam_mem _) (h'.lit hx),
      (h _).join (fst_leg hs) (fst_leg ht)
        (min_le_min_right _ hsu) (min_le_min_right _ hut) hx]
  · rw [h.local_eq (b := true) ⟨he, hu.2⟩ ⟨he.trans hut, ht.2⟩ hut
        ((h.total hs hu hsu).torch.lit hx)]
    simp only [run, comp_apply, min_eq_right he, min_eq_right (he.trans hut),
      max_eq_left he, max_eq_left (he.trans hut)]
    exact (h _).join (snd_leg hs) ⟨he.trans hut, ht.2⟩ (max_le hsu he) hut
      (((h _).torch (fst_leg hs) (seam_mem _) (min_le_right ..)).lit hx)

lemma compare (hg : g.Steady d e') (hn : f.Near g d δ)
    (hs : s ∈ flight) (ht : t ∈ flight) (hst : s ≤ t) :
    Watt d (f.run s t - g.run s t) δ := by
  have aux {s t} (b) := tollCompare (h b) (hg b) (hn b) (s := s) (t := t)
  have a := tollPass (hg _) (fst_leg hs) (fst_leg ht) (min_le_min_right _ hst)
  have b := tollPass (h _) (snd_leg hs) (snd_leg ht) (max_le_max_right _ hst)
  exact (aux _ (snd_leg hs) (snd_leg ht) (max_le_max_right _ hst)).comp_both
    (aux _ (fst_leg hs) (fst_leg ht) (min_le_min_right _ hst)) b.torch
    ((h _).torch (fst_leg hs) (fst_leg ht) (min_le_min_right _ hst)) a.torch b.watt a.watt

end Steady

variable {α β : Type} {α₀ β₀ : ℕ → Type} [Model α α₀] [Model β β₀]
variable {f : α → Fuel} {S : Set α}

def Bank (f : α → Fuel) (d e : ℝ) (S : Set α) :=
  ∀ b, Flue.Bank (fun i => f i b) d e (fun _ => leg b) S

lemma Bank.const {f : Fuel} (h : f.Steady d e) : Bank (fun _ => f) d e S :=
  fun b => Flue.Bank.const (h b)

lemma Bank.steady (h : Bank f d e S) {i} (hi : i ∈ S) : (f i).Steady d e :=
  fun b => (h b).steady hi

lemma Bank.comp (h : Bank f d e S) {g : β → α} {T}
    (hg : NearlyInternalOn g T) (hm : MapsTo g T S) : Bank (f ∘ g) d e T :=
  fun b => Flue.pull_bank (h b) hg hm

lemma Bank.run (h : Bank f d e S) {X} {s t : α → 𝓡}
    (hx : Lantern X S) (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S)
    (hst : ∀ i ∈ S, s i ∈ flight ∧ t i ∈ flight ∧ s i ≤ t i) :
    Lantern (fun i => (f i).run (s i) (t i) (X i)) S := by
  have y := hx.run (h false) (hs.min (.const seam)) (ht.min (.const seam)) fun i hi => by
    obtain ⟨a, b, c⟩ := hst i hi
    exact ⟨fst_leg a, fst_leg b, min_le_min_right _ c⟩
  exact y.run (h true) (hs.max (.const seam)) (ht.max (.const seam)) fun i hi => by
    obtain ⟨a, b, c⟩ := hst i hi
    exact ⟨snd_leg a, snd_leg b, max_le_max_right _ c⟩

end Fuel

/-! ## Nominal matching compatibility

The solution depends only on its integrated coefficients; the nominal
solution only on their nominal parts. For the latter, view nominal
terms as duals using multiplication by the nilpotent scalar (`flick`).
-/

section Match

variable {f g : Flue} {I : Set 𝓡} {d e d' e' : ℝ}

/-- Coefficient increments agree in nominal part (on the tight ball). -/
structure Same (f g : Flue) (I : Set 𝓡) : Prop where
  drift : ∀ s ∈ I, ∀ t ∈ I, EqOn (stem (f.drift s t)) (stem (g.drift s t)) tight
  covar : ∀ s ∈ I, ∀ t ∈ I, (f.covar s t).1 = (g.covar s t).1

lemma Same.mono (h : Same f g I) {J} (hs : J ⊆ I) : Same f g J where
  drift _ hi _ hj := h.drift _ (hs hi) _ (hs hj)
  covar _ hi _ hj := h.covar _ (hs hi) _ (hs hj)

lemma Same.spark (h : Same f g I) (hs : s ∈ I) (ht : t ∈ I) {X} (hx : Lit X) :
    stem (f.spark s t X) = stem (g.spark s t X) := by
  change diffuse (f.covar s t).1 (stem X) - ChronologicalExpansion.lie (stem (f.drift s t)) (stem X) =
    diffuse (g.covar s t).1 (stem X) - ChronologicalExpansion.lie (stem (g.drift s t)) (stem X)
  rw [h.covar _ hs _ ht, lie_local hx.stem (h.drift _ hs _ ht)]

lemma Same.carries (h : Same f g I) (hg : g.Steady d e I) {X} (hx : f.Carries X I) :
    g.Carries (fun s => flick (X s)) I where
  toLantern := hx.toLantern.flick
  remainder := by
    obtain ⟨C, hC⟩ := hx.remainder
    refine ⟨C, fun s hs t ht hst => ?_⟩
    have he : flick (f.spark s t (X s)) = flick (g.spark s t (X s)) :=
      congrArg (light 0) (h.spark hs ht (hx.lit hs))
    rw [(hg.torch_spark hs ht).comm (hx.lit hs), ← he, ← flick_sub, ← flick_sub]
    exact ((hC s hs t ht hst).flick zero_le_one).mono (one_mul _).le

lemma Same.run (h : Same f g I)
    (hf : f.Steady d e I) (hg : g.Steady d' e' I)
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) {X Y} (hx : Lit X) (hy : Lit Y)
    (he : stem X = stem Y) :
    stem (f.run s t X) = stem (g.run s t Y) := by
  obtain ⟨Z, hz, rfl⟩ := hf.paths _ hs _ ht hst X hx
  rw [hf.agree hs ht hst hz]
  have hmove := hg.agree hs ht hst
    ((h.mono (hf.interval.out hs ht)).carries (hg.on_segment hs ht) hz)
  have hy' : flick (Z s) = flick Y := congrArg (light 0) he
  rw [hy', (hg.torch hs ht hst).comm hy] at hmove
  exact congrArg tip hmove.symm

def Fuel.same (f g : Fuel) := ∀ b, Same (f b) (g b) (leg b)

lemma Fuel.same_stem {f g : Fuel} (h : f.same g)
    (hf : f.Steady d e) (hg : g.Steady d' e')
    (hs : s ∈ flight) (ht : t ∈ flight) (hst : s ≤ t) {X Y} (hx : Lit X) (hy : Lit Y)
    (he : stem X = stem Y) :
    stem (f.run s t X) = stem (g.run s t Y) :=
  (h _).run (hf _) (hg _) (snd_leg hs) (snd_leg ht) (max_le_max_right _ hst)
    (((hf _).torch (fst_leg hs) (fst_leg ht) (min_le_min_right _ hst)).lit hx)
    (((hg _).torch (fst_leg hs) (fst_leg ht) (min_le_min_right _ hst)).lit hy)
    ((h _).run (hf _) (hg _) (fst_leg hs) (fst_leg ht) (min_le_min_right _ hst) hx hy he)

/-- Coefficient coincidence; yields exact agreement of transport. -/
structure Coincide (f g : Flue) (I : Set 𝓡) : Prop where
  drift : ∀ s ∈ I, ∀ t ∈ I, EqOn (f.drift s t) (g.drift s t) tight
  covar : ∀ s ∈ I, ∀ t ∈ I, f.covar s t = g.covar s t

lemma Coincide.near (h : Coincide f g I) (d) : f.Near g d 0 I where
  nonneg := le_rfl
  drift s hs t ht u hu := by
    rw [zero_mul, Pi.sub_apply, h.drift s hs t ht hu, sub_self, dm_zero]
  covar s hs t ht := by rw [zero_mul, h.covar s hs t ht, sub_self, dm_zero]

lemma Coincide.piece {f g : Fuel} (h : Coincide (f b) (g b) (Icc s t))
    (hf : f.Steady d e) (hg : g.Steady d e') (hs : s ∈ leg b) (ht : t ∈ leg b)
    (hst : s ≤ t) {X} (hx : Lit X) :
    f.run s t X = g.run s t X := by
  rw [hf.local_eq hs ht hst hx, hg.local_eq hs ht hst hx]
  have hw := (hf b).compare hs ht hst ((hg b).on_segment hs ht) (h.near d)
  rw [zero_mul] at hw
  exact hw.same (hf b).weight ((hf b).torch hs ht hst) ((hg b).torch hs ht hst) hx

end Match

/-! ## Shoulder segments -/

/-- When changing the aperture winds, require no change to the transport
on either side of the aperture. -/
structure Shoulders (f g : Fuel) : Prop where
  left : Coincide (f false) (g false) (Icc board tApproach)
  right : Coincide (f true) (g true) (Icc tPack 1)

namespace Shoulders

variable {f g : Fuel} {d e e' : ℝ}
    (h : Shoulders f g) (hf : f.Steady d e) (hg : g.Steady d e')
    {X : Flame} (hx : Lit X)
include h hf hg hx

lemma front : f.run board tApproach X = g.run board tApproach X :=
  h.left.piece hf hg ⟨le_rfl, board_le⟩ approach_leg approach_leg.1 hx

lemma back : f.run tPack 1 X = g.run tPack 1 X :=
  h.right.piece hf hg pack_leg ⟨seam_le, le_rfl⟩ pack_leg.2 hx

end Shoulders
end StableCascade.Deletion

/-! ## Passenger data and bounds -/

namespace StableCascade.Deletion
open AsymptoticField HarmonicTransfer TwoRegionControl ChronologicalExpansion SensingAperture Set
open Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

/-- A passenger sailing forward. Initial datum at boarding. -/
structure Ferry where
  fuel : Fuel
  start : Flame

/-- Passenger, also backward-reading from a dual-scalar
functional at the issuing endpoint. -/
structure Receiver extends Ferry where
  finish : Reader

variable {d e A δ : ℝ}

/-- Forward passenger. -/
def Ferry.wave (f : Ferry) (t : 𝓡) := f.fuel.run board t f.start

/-- Backward-propagated reading functional. -/
def Receiver.reader (r : Receiver) (t : 𝓡) := r.finish ∘ r.fuel.run t 1

/-- Terminal reading; equally, conserved pairing. -/
def Receiver.total (r : Receiver) := r.finish (r.wave 1)

/-- Play the velocity-and-variation against both backward reading
functional and forward passenger. -/
def Receiver.play (r : Receiver) (t : 𝓡) := Deletion.play (r.reader t) (r.wave t)

/-- Weight variation by `d`. Both legs steady (cost `e`); initial datum
cost ≤ `A`. -/
structure Ferry.OK (f : Ferry) (d e A : ℝ) : Prop where
  steady : f.fuel.Steady d e
  wick : Lit f.start
  charge : Price d f.start A

structure Receiver.OK (r : Receiver) (d e A : ℝ) : Prop extends r.toFerry.OK d e A where
  end_lens : Lens r.finish
  end_fee : Fee d r.finish A
  end_seen : Seen r.finish

variable {f g : Ferry} {r s : Receiver} {t t' : 𝓡}

namespace Ferry.OK
variable (h : f.OK d e A)
include h

lemma lit (ht : t ∈ flight) : Lit (f.wave t) :=
  (h.steady.total board_mem ht ht.1).torch.lit h.wick

lemma price (ht : t ∈ flight) : Price d (f.wave t) A :=
  (h.steady.total board_mem ht ht.1).watt.unit h.wick h.charge

lemma close (ht : t ∈ flight) : Price d (f.wave t - f.start) (e * A) :=
  (h.steady.total board_mem ht ht.1).close h.wick h.charge

lemma move (ht : t ∈ flight) (ht' : t' ∈ flight) (hle : t ≤ t') :
    f.wave t' = f.fuel.run t t' (f.wave t) :=
  (h.steady.join board_mem ht' ht.1 hle h.wick).symm

lemma move_on {b} (ht : t ∈ leg b) (ht' : t' ∈ leg b) (hle : t ≤ t') :
    f.wave t' = (f.fuel b).run t t' (f.wave t) :=
  (h.move (leg_flight _ ht) (leg_flight _ ht') hle).trans
    (h.steady.local_eq ht ht' hle (h.lit (leg_flight _ ht)))

end Ferry.OK

namespace Receiver.OK
variable (h : r.OK d e A)
include h

lemma lens (ht : t ∈ flight) : Lens (r.reader t) :=
  h.end_lens.comp (h.steady.total ht end_mem ht.2).torch

lemma fee (ht : t ∈ flight) : Fee d (r.reader t) A :=
  have a := h.steady.total ht end_mem ht.2
  h.end_fee.comp_one a.torch a.watt

lemma end_close (ht : t ∈ flight) : Fee d (r.reader t - r.finish) (A * e) :=
  have a := h.steady.total ht end_mem ht.2
  fee_comp_close h.end_lens h.end_fee a.torch Torch.id a.close

lemma pairing (ht : t ∈ flight) : r.reader t (r.wave t) = r.total :=
  congrArg r.finish (h.move ht end_mem ht.2).symm

lemma conserve (ht : t ∈ flight) (ht' : t' ∈ flight) (hle : t ≤ t')
    {X} (hx : Lit X) : r.reader t' (r.fuel.run t t' X) = r.reader t X :=
  congrArg r.finish (h.steady.join ht end_mem hle ht'.2 hx)

lemma conserve_on {b} (ht : t ∈ leg b) (ht' : t' ∈ leg b) (hle : t ≤ t')
    {X} (hx : Lit X) : r.reader t' ((r.fuel b).run t t' X) = r.reader t X := by
  rw [← h.steady.local_eq ht ht' hle hx]
  exact h.conserve (leg_flight _ ht) (leg_flight _ ht') hle hx

lemma lip_on {b} (ht : t ∈ leg b) (ht' : t' ∈ leg b) (hle : t ≤ t') :
    Fee d (r.reader t' - r.reader t) (A * ‖t' - t‖) := by
  intro X B hx hb
  have hf := leg_flight _ ht'
  have hf1 := (h.steady b).small.le
  rw [Pi.sub_apply, ← h.conserve_on ht ht' hle hx,
    ← (h.lens hf).sub hx (((h.steady b).torch ht ht' hle).lit hx)]
  apply (h.fee hf (hx.sub (((h.steady b).torch ht ht' hle).lit hx)) _).trans
    (mul_assoc _ _ _).ge
  rw [← neg_sub]
  exact (((h.steady b).close ht ht' hle).mono
    (mul_le_of_le_one_left (norm_nonneg _) hf1) hx hb).neg

end Receiver.OK

/-! ## Stability -/

structure Ferry.Near (f g : Ferry) (d A δ : ℝ) : Prop where
  near : f.fuel.Near g.fuel d δ
  gap : Price d (f.start - g.start) (δ * A)

structure Receiver.Near (r s : Receiver) (d A δ : ℝ) : Prop
    extends Ferry.Near r.toFerry s.toFerry d A δ where
  end_gap : Fee d (r.finish - s.finish) (A * δ)

lemma Ferry.Near.wave (hn : f.Near g d A δ)
    (hf : f.OK d e A) (hg : g.OK d e A) (ht : t ∈ flight) :
    Price d (f.wave t - g.wave t) (δ * A) :=
  have a := hf.steady.total board_mem ht ht.1
  (hf.steady.compare hg.steady hn.near board_mem ht ht.1).both
    a.torch a.watt hf.wick hg.wick hg.charge hn.gap

lemma Receiver.Near.read (hn : r.Near s d A δ)
    (hr : r.OK d e A) (hs : s.OK d e A) (ht : t ∈ flight) :
    Fee d (r.reader t - s.reader t) (A * δ) :=
  have a := hr.steady.total ht end_mem ht.2
  have b := hs.steady.total ht end_mem ht.2
  fee_comp_sub hr.end_lens hr.end_fee hn.end_gap a.torch b.torch b.watt
    (hr.steady.compare hs.steady hn.near ht end_mem ht.2)

/-! ## Matching -/

structure Ferry.Same (f g : Ferry) : Prop where
  same : f.fuel.same g.fuel
  stem : stem f.start = stem g.start

structure Receiver.Same (r s : Receiver) : Prop extends r.toFerry.Same s.toFerry where
  end_match : Match r.finish s.finish

lemma Ferry.Same.wave (h : f.Same g)
    (hf : f.OK d e A) (hg : g.OK d e A) (ht : t ∈ flight) :
    ChronologicalExpansion.stem (f.wave t) = ChronologicalExpansion.stem (g.wave t) :=
  Fuel.same_stem h.same hf.steady hg.steady board_mem ht ht.1 hf.wick hg.wick h.stem

lemma Receiver.Same.read (h : r.Same s)
    (hr : r.OK d e A) (hs : s.OK d e A) (ht : t ∈ flight) :
    Match (r.reader t) (s.reader t) :=
  fun _ _ hx hy he => h.end_match
    ((hr.steady.total ht end_mem ht.2).torch.lit hx)
    ((hs.steady.total ht end_mem ht.2).torch.lit hy)
    (Fuel.same_stem h.same hr.steady hs.steady ht end_mem ht.2 hx hy he)

lemma Receiver.Same.play (h : r.Same s)
    (hr : r.OK d e A) (hs : s.OK d e A) (ht : t ∈ flight)
    {V W} (hv : Gas V) (hw : Gas W)
      (he : ChronologicalExpansion.stem V = ChronologicalExpansion.stem W) :
    (r.play t V).1 = (s.play t W).1 :=
  (h.read hr hs ht).play (hr.lit ht) (hs.lit ht) hv hw
    (h.wave hr.toOK hs.toOK ht) he

/-! ## Families -/

variable {α β : Type} {α₀ β₀ : ℕ → Type} [Model α α₀] [Model β β₀]

structure Ferries (f : α → Ferry) (d e A : ℝ) (S : Set α) : Prop where
  bank : Fuel.Bank (fun i => (f i).fuel) d e S
  start : Lantern (fun i => (f i).start) S
  charge : ∀ ⦃i⦄, i ∈ S → Price d (f i).start A

structure Receivers (r : α → Receiver) (d e A : ℝ) (S : Set α) : Prop
    extends Ferries (fun i => (r i).toFerry) d e A S where
  finish : Vista (fun i => (r i).finish) S
  lens : ∀ ⦃i⦄, i ∈ S → Lens (r i).finish
  fee : ∀ ⦃i⦄, i ∈ S → Fee d (r i).finish A

variable {S : Set α} {T : Set β} {f : α → Ferry} {r : α → Receiver}
variable {i : α} {g : β → α}

lemma Ferries.ok (h : Ferries f d e A S) (hi : i ∈ S) : (f i).OK d e A :=
  ⟨h.bank.steady hi, h.start.lit hi, h.charge hi⟩

lemma Receivers.ok (h : Receivers r d e A S) (hi : i ∈ S) : (r i).OK d e A :=
  ⟨h.toFerries.ok hi, h.lens hi, h.fee hi, h.finish.seen hi⟩

lemma Ferries.comp (h : Ferries f d e A S) (hg : NearlyInternalOn g T) (hm : MapsTo g T S) :
    Ferries (f ∘ g) d e A T :=
  ⟨h.bank.comp hg hm, h.start.comp hg hm, fun _ hi => h.charge (hm hi)⟩

lemma Receivers.comp (h : Receivers r d e A S) (hg : NearlyInternalOn g T) (hm : MapsTo g T S) :
    Receivers (r ∘ g) d e A T :=
  ⟨h.toFerries.comp hg hm, h.finish.comp hg hm,
    fun _ hi => h.lens (hm hi), fun _ hi => h.fee (hm hi)⟩

lemma Ferry.OK.ferries {f : Ferry} (h : f.OK d e A) : Ferries (fun _ => f) d e A S :=
  ⟨Fuel.Bank.const h.steady, Lantern.const h.wick, fun _ _ => h.charge⟩

lemma Receiver.OK.receivers {r : Receiver} (h : r.OK d e A) :
    Receivers (fun _ => r) d e A S :=
  ⟨h.ferries, h.end_seen.vista, fun _ _ => h.end_lens, fun _ _ => h.end_fee⟩

section
variable {t : α → 𝓡}

lemma Ferries.wave (h : Ferries f d e A S)
    (ht : NearlyInternalOn t S) (hm : MapsTo t S flight) :
    Lantern (fun i => (f i).wave (t i)) S :=
  h.bank.run h.start (.const board) ht fun _ hi => ⟨board_mem, hm hi, (hm hi).1⟩

lemma Receivers.reader (h : Receivers r d e A S)
    (ht : NearlyInternalOn t S) (hm : MapsTo t S flight) :
    Vista (fun i => (r i).reader (t i)) S := by
  intro _ _ _ _ _ _ hg hs hx
  exact h.finish hg hs ((h.bank.comp hg hs).run hx (ht.comp hg hs) (.const 1)
    fun _ hi => ⟨hm (hs hi), end_mem, (hm (hs hi)).2⟩)

lemma Receivers.play (h : Receivers r d e A S)
    (ht : NearlyInternalOn t S) (hm : MapsTo t S flight) {V} (hv : Smoke V S) :
    NearlyInternalOn (fun i => (r i).play (t i) (V i)) S :=
  (h.reader ht hm).play (h.wave ht hm) hv

lemma Receiver.OK.reader {r : Receiver} (h : r.OK d e A) : Vista r.reader flight :=
  h.receivers.reader .id (mapsTo_id _)
end

end StableCascade.Deletion

/-! ## Integrating a local increment

Nearly-internality lets us discard arbitrarily small quadratic remainders.
Use a one-sided variant of the mean value inequality, by the extremum
argument, instead of explicitly choosing a hyperfine iteration grid.
-/

namespace StableCascade.Asymptotic
open Set Filter
open scoped FastCol Topology
variable [Scale] {a b : 𝓡} {B : ℝ}

private lemma right_lip_inc {f : 𝓡 → 𝓡} (hab : a < b) (hf : NearlyInternalOn f (Icc a b))
    (h : ∀ t ∈ Ico a b, ∀ᶠ u in 𝓝[>] t, ‖f u - f t‖ ≤ B * ‖u - t‖)
    (he : f a ≤ f b) : ‖f b - f a‖ ≤ B * ‖b - a‖ := by
  let m := (f b - f a) / (b - a)
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hab.le)
  have hmb : m * (b - a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  rw [← hmb, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  let g := fun t => f t - m * t
  have hg : NearlyInternalOn g (Icc a b) := hf.sub
    ((NearlyInternalOn.const m).mul NearlyInternalOn.id)
  have eq : g a = g b := by
    unfold g
    rw [mul_sub] at hmb
    symm; exact sub_eq_sub_iff_sub_eq_sub.mpr hmb.symm
  obtain ⟨t, ht, hmin⟩ : ∃ t ∈ Ico a b, IsMinOn g (Icc a b) t := by
    obtain ⟨t, ht, hmin⟩ := kSet_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hg
    rcases ht.2.lt_or_eq with ht' | ht'
    · exact ⟨t, ⟨ht.1, ht'⟩, hmin⟩
    · subst t
      exact ⟨a, ⟨le_rfl, hab⟩, fun _ hu => eq.le.trans (hmin hu)⟩
  -- To the right of this minimum: local slope bound dominates m
  obtain ⟨u, hfu, hu⟩ := ((h t ht).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT ht.2))).exists
  have hp := sub_pos.mpr hu.1
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hp.ne')
  refine le_trans ?_ hfu
  rw [← norm_mul]
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (mul_nonneg hm hp.le), mul_sub]
  apply le_trans _ (le_abs_self _)
  have hi : u ∈ Icc a b := ⟨ht.1.trans hu.1.le, hu.2⟩
  rw [← sub_nonneg, sub_sub_sub_comm, sub_nonneg]
  exact hmin hi

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma NIOn.right_lip {f : 𝓡 → Y} (hf : NearlyInternalOn f (Icc a b)) (hab : a ≤ b)
    (h : ∀ t ∈ Ico a b, ∀ᶠ u in 𝓝[>] t, ‖f u - f t‖ ≤ B * ‖u - t‖) :
    ‖f b - f a‖ ≤ B * ‖b - a‖ := by
  obtain hab | rfl := hab.lt_or_eq
  swap; · simp
  -- Scalar test, choosing orientation
  obtain ⟨L, hL, hn, he⟩ := ModelVectorSpace.dc_norming (f b - f a)
  rw [← he, map_sub]
  have hi t ht := (h t ht).mono (fun u hu => show ‖L (f u) - L (f t)‖ ≤ B * ‖u - t‖ by
    rw [← map_sub]
    exact (L.le_of_opNorm_le hn _).trans ((one_mul _).le.trans hu))
  rcases le_total (L (f a)) (L (f b)) with hl | hl
  · exact right_lip_inc hab (hL.after hf) hi hl
  rw [← norm_neg, neg_sub, ← neg_sub_neg]
  refine right_lip_inc hab (f := fun t => -L (f t)) (hL.after hf).neg
    (fun t ht => (hi t ht).mono fun u hu => ?_) (neg_le_neg hl)
  rwa [neg_sub_neg, norm_sub_rev]

lemma NIOn.right_intervalIntegral_lip {f g : 𝓡 → Y}
    (hf : NearlyInternalOn f (Icc a b)) (hg : NearlyInternalOn g (Icc a b))
    (hab : a ≤ b) (hB : 0 < B)
    (h : ∀ t ∈ Ico a b, ∀ᶠ u in 𝓝[>] t,
      ‖f u - f t - (u - t) • g t‖ ≤ B * ‖u - t‖) :
    ‖f b - f a - AsymptoticField.intervalIntegral a b g‖ ≤ B * ‖b - a‖ := by
  have h0 := left_mem_Icc.mpr hab
  have hni : NearlyInternalOn (fun t => AsymptoticField.intervalIntegral a t g) (Icc a b) :=
    hg.intervalIntegral_right ordConnected_Icc h0
  rw [← sub_zero (AsymptoticField.intervalIntegral a b g), ← intervalIntegral_same a g,
    sub_sub_sub_comm]
  refine NIOn.right_lip (hf.sub hni) hab fun t ht => ?_
  have hd := (hasDerivWithinAt_iff_isLittleO.mp
    (hasDerivWithinAt_intervalIntegral ordConnected_Icc hg h0 ⟨ht.1, ht.2.le⟩)).bound hB
  have hle : 𝓝[>] t ≤ 𝓝[Icc a b] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
      (Ioc_mem_nhdsGT ht.2) fun _ hu => ⟨ht.1.trans hu.1.le, hu.2⟩))
  filter_upwards [h t ht, hd.filter_mono hle] with u hu hv
  rw [sub_sub_sub_comm, ← sub_sub_sub_cancel_right _ _ ((u - t) • g t)]
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hu ((norm_neg _).le.trans hv))

end StableCascade.Asymptotic

/-! ## Deletion versus insertion

Comparing visible transport with a deleted velocity. Also a reference
(`r` below): the passenger in a signed game near both visible and deleted,
used for computing the first-order insertion. All differences have tangents.

Argument uses mixed reading during the crossing: visible wave and deleted
reader. Short forward increment is small *relative to* a small multiplier
(will be visibility) after paying for the insertion. No division by
small time increments before (exactly) cancelling covariance effects.
-/

namespace StableCascade.Deletion
open AsymptoticField HarmonicTransfer TwoRegionControl ChronologicalExpansion SensingAperture Set
open Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]
open Filter
open scoped Topology

/-- First-order insertion. -/
def Receiver.insert (r : Receiver) (v : 𝓡 → Flame) :=
  intervalIntegral tApproach tPack (fun t => r.play t (v t))

/-- Mixed reading. -/
def mixed (p q : Receiver) (t : 𝓡) := q.reader t (p.wave t)

/-- Same ends and unchanged shoulders. -/
structure Wings (p q : Receiver) : Prop extends Shoulders p.fuel q.fuel where
  start : p.start = q.start
  finish : p.finish = q.finish

/-- Difference to first order in the length of the increment:
`τ` times a velocity, within tolerance `δ` at price `B`. -/
def InsertionLaw (f g : Fuel) (v : 𝓡 → Flame) (τ : 𝓡) (d δ B : ℝ) :=
  ∀ (b : Bool), ∀ t ∈ times, t ∈ leg b →
    ∀ᶠ u in 𝓝[>] t, u ∈ times → u ∈ leg b →
      (f b).covar t u = (g b).covar t u ∧
      Price d ((f b).drift t u - (g b).drift t u - ((u - t) * τ) • v t) (‖(u - t) * τ‖ * δ * B)

variable {d e A δ B : ℝ} {τ : 𝓡}
variable {p q r : Receiver} {v : 𝓡 → Flame}

lemma mixed_ni (hp : p.OK d e A) (hq : q.OK d e A) :
    NearlyInternalOn (mixed p q) times :=
  (hq.reader.apply (hp.ferries.wave (.id) (mapsTo_id _))).mono times_flight

lemma Wings.ends (hw : Wings p q) (hp : p.OK d e A) (hq : q.OK d e A) :
    mixed p q tApproach = q.total ∧ mixed p q tPack = p.total := by
  constructor
  · rw [mixed, Ferry.wave, hw.front hp.steady hq.steady hp.wick, hw.start]
    exact hq.pairing (times_flight approach_mem_times)
  · have ht := times_flight pack_mem_times
    rw [mixed, Receiver.reader, comp_apply, ← hw.finish,
      ← hw.back hp.steady hq.steady (hp.lit ht)]
    exact hp.pairing ht

/-- Hypotheses on visible, deleted, and reference receivers, and
on velocity `v` to be inserted with visibility `τ`. -/
structure Passage (p q r : Receiver) (v : 𝓡 → Flame) (τ : 𝓡) (d e A δ B : ℝ) : Prop where
  τ_ne : τ ≠ 0
  d_le : d ≤ 1
  A_pos : 0 < A
  δ_pos : 0 < δ
  B_pos : 0 < B
  visible : p.OK d e A
  deleted : q.OK d e A
  ref_ok : r.OK d e A
  wings : Wings p q
  v_near : p.Near r d A δ
  d_near : q.Near r d A δ
  smoke : Smoke v times
  bound : ∀ t ∈ times, Price d (v t) B
  insertion : InsertionLaw p.fuel q.fuel v τ d δ B

private lemma same_leg {t} (ht : t ∈ Ico tApproach tPack) :
    ∃ b, t ∈ leg b ∧ ∀ᶠ u in 𝓝[>] t, t ≤ u ∧ u ∈ leg b ∧ u ∈ times := by
  have ha := leg_flight false approach_leg
  have hb := leg_flight true pack_leg
  rcases lt_or_ge t seam with hs | hs
  · have h := ha.1.trans ht.1
    refine ⟨false, ⟨h, hs.le⟩, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hs] with u hu
    exact ⟨hu.1.le, ⟨h.trans hu.1.le, hu.2⟩, ht.1.trans hu.1.le, hu.2.trans seam_times.2⟩
  · refine ⟨true, ⟨hs, ht.2.le.trans hb.2⟩, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT ht.2] with u hu
    exact ⟨hu.1.le, ⟨hs.trans hu.1.le, hu.2.trans hb.2⟩, ht.1.trans hu.1.le, hu.2⟩

namespace Passage
variable (h : Passage p q r v τ d e A δ B)
include h

lemma d_pos : 0 < d := (h.visible.steady false).weight

private lemma tiny (t : 𝓡) :
    ∀ᶠ u in 𝓝[>] t, ‖u - t‖ ≤ δ ∧
       (e * ‖u - t‖) ^ 2 ≤ ‖(u - t) * τ‖ * δ * B := by
  have hp := mul_pos (mul_pos (norm_pos_iff.mpr h.τ_ne) h.δ_pos) h.B_pos
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [Metric.ball_mem_nhds t h.δ_pos, Metric.ball_mem_nhds t hp] with u hu hu'
  rw [Metric.mem_ball, dist_eq_norm] at hu hu'
  refine ⟨hu.le, ?_⟩
  have hg := h.visible.steady false
  calc
    _ ≤ ‖u - t‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hg.nonneg (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) hg.small.le) _
    _ ≤ ‖u - t‖ * (‖τ‖ * δ * B) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left hu'.le (norm_nonneg _)
    _ = _ := by rw [norm_mul]; simp only [mul_assoc]

lemma short (t) (ht : t ∈ Ico tApproach tPack) :
    ∀ᶠ u in 𝓝[>] t,
      dm d (mixed p q u - mixed p q t - ((u - t) * τ) • r.play t (v t)) ≤
        ‖(u - t) * τ‖ * (δ * (A * (B * A))) := by
  have ht0 : t ∈ times := ⟨ht.1, ht.2.le⟩
  obtain ⟨b, ht1, hu⟩ := same_leg ht
  filter_upwards [hu, h.tiny t, h.insertion b t ht0 ht1] with u htu hsmall hg
  obtain ⟨hle, hu1, hu0⟩ := htu
  obtain ⟨hc, hd⟩ := hg hu0 hu1
  have ft := times_flight ht0
  have fu := times_flight hu0
  have vp := h.visible
  have vq := h.deleted
  have vr := h.ref_ok
  have fp := vp.steady b
  have fq := vq.steady b
  have fee : Fee d (q.reader u - r.reader t) (A * δ) :=
    fee_sub_trans ((vq.lip_on ht1 hu1 hle).mono
      (mul_le_mul_of_nonneg_left hsmall.1 h.A_pos.le)) (h.d_near.read vq vr ft)
  -- Both terms now use the visible wave as input to transport over the
  -- short segment, and read with the deleted reader. Can cancel covariance.
  -- `play_cross` pays for returning to the reference.
  rw [mixed, mixed, vp.move_on ht1 hu1 hle,
    ← vq.conserve_on ht1 hu1 hle (vp.lit ft), Receiver.play]
  refine play_cross h.d_pos (vq.lens fu) (vq.fee fu) fee (vp.lit ft) (vr.lit ft)
    (h.v_near.wave vp.toOK vr.toOK ft) (vr.price ft) (vp.price ft)
    (h.smoke.gas ht0) (h.bound t ht0) _ (fp.torch ht1 hu1 hle)
    (fq.torch ht1 hu1 hle) ?_
  have hp := (fp.ticket ht1 hu1 hle).mono hsmall.2
  rw [Flue.spark, hc] at hp
  exact watt_compare h.d_pos _ (fp.gas ht1 hu1) (fq.gas ht1 hu1)
    (h.smoke.gas ht0) hp ((fq.ticket ht1 hu1 hle).mono hsmall.2) hd

/-- The difference in readings is the reference insertion times the
small multiplier, within tolerance. -/
theorem change :
    ‖p.total - q.total - τ • r.insert v‖ ≤
      ‖τ‖ * (δ * (A * (B * A))) / d := by
  have hp := div_pos (mul_pos (norm_pos_iff.mpr h.τ_ne) (mul_pos h.δ_pos
    (mul_pos h.A_pos (mul_pos h.B_pos h.A_pos)))) h.d_pos
  have ni := h.ref_ok.receivers.play NearlyInternalOn.id times_flight h.smoke
  obtain ⟨h0, h1⟩ := h.wings.ends h.visible h.deleted
  rw [← h1, ← h0, Receiver.insert, ← intervalIntegral_smul
    (ni.mono (uIcc_of_le SensingAperture.approach_pack.le).subset)]
  refine (Asymptotic.NIOn.right_intervalIntegral_lip
    (mixed_ni h.visible h.deleted) ((NearlyInternalOn.const τ).smul ni)
    SensingAperture.approach_pack.le hp ?_).trans (by rw [times_length, mul_one])
  intro t ht
  filter_upwards [h.short t ht] with u hu
  have ha := (dm_le_iff h.d_pos).mp hu
  rw [← mul_smul, Prod.norm_def, div_mul_eq_mul_div, mul_comm _ ‖u - t‖, ← mul_assoc,
    ← norm_mul]
  exact max_le (ha.1.trans (le_div_self (le_trans (dm_nonneg ..) hu) h.d_pos h.d_le)) ha.2

end Passage

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes

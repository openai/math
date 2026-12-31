module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.DigitDip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Slip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PacketAPI
public import OAI.NumberTheory.Langlands.Digit.API

/-!
# The etching lemma

If clips obtained from raw digit tests present (approximate) positive
digit lattices then energy is the physical distance.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Real Measurements Digit Filter MeasureTheory
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem]
variable {D : Type} [AddCommGroup D] [Finite D]

local notation "ph" => physical p D

omit [VerticalSystem] in
lemma strip_digit :
    strip (-logP p) 0 =
    (Λ Plane).restrict {q : Plane | |q.re| ∈ Set.Ico (1 : ℝ) p} := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  rw [strip, radial, neg_zero, neg_neg, exp_zero, logP, exp_log (by positivity)]
  rfl

namespace Cuts

variable (c : LocalScene p N) (a : Apt N) {g g' : DigitPacket p D}

lemma vert_packet [TestAPI] (hg : g.Valid) (H : ℝ) :
    c.D.vertState H (c.packet a 0 g) = c.packet a H g := by
  rw [LocalScene.packet, OrderIso.map_sup, OrderIso.map_sup, Scene.vert_record, Scene.vert_record,
    LocalScene.packet]
  have : higher H (a.atTime 0 g.base) = a.atTime H g.base := by simp [higher,Apt.atTime]
  rw [this, show higher H ((0,0) : Book N) = (0,H) by simp [higher],
    OrderIso.map_iSup]
  congr 1
  refine iSup_congr fun r => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun h => ?_
  rw [c.vert_test r.valid_reading (hg.isDepth r h), zero_add]

variable [Digit.API] [PacketAPI] [PPower p D] {B : ℝ}


lemma packet_slip (hg : g.Valid) (hg' : g'.Valid)
    (hu : (ph).Window 0 B g.lattice) (hv : (ph).Window 0 B g'.lattice) :
    Slip c (c.packet a 0 g) (c.packet a 0 g')
      ((ph).cost g.lattice + (ph).cost g'.lattice)
      ((ph).dSq g.lattice g'.lattice) ((ph).rank g.lattice g'.lattice) B := by
  intro H hH
  rw [both, vert_packet _ _ hg']
  refine ⟨_, c.price_packet _ hg hg' _, ?_⟩
  change Dip _ _ _ _ _ _ (∫⁻ _, _ ∂(Measure.restrict _ _))
  rw [← strip_digit, ← mass_physical p D]
  apply DigCharge.dip hH hu hv
  · rw [strip_digit]; exact DigitPacket.ae_joint hg hg' H
  · intro u _ t
    simp only [DigitPacket.fromFreq, ite_eq_left (exp_pos _),
      ite_eq_right (not_lt.mpr (neg_nonpos.mpr (exp_pos _).le)), log_exp, neg_neg, and_self]

lemma packet_paid (hg : g.Valid) (hu : (ph).Window 0 B g.lattice) :
    Paid c (c.packet a 0 g) ((ph).cost g.lattice) := by
  have h := packet_slip c a hg hg hu hu
  rw [(ph).rank_self hu.valid] at h
  exact h.paid (le_sup_left.trans le_sup_left)

end Cuts


omit [VerticalSystem] in
lemma converge_dSq {X : Type} [Lattice X] (g : Geometry X) [g.Laws]
    {x y : X} {u v : ℕ → X} {a b : ℝ} (hab : a ≤ b)
    (hx : g.Window a b x) (hy : g.Window a b y)
    (hu : ∀ s, g.Window a b (u s)) (hv : ∀ s, g.Window a b (v s))
    (ht : Tendsto (fun s => g.rank (u s) x) atTop (𝓝 0))
    (ht' : Tendsto (fun s => g.rank (v s) y) atTop (𝓝 0)) :
    Tendsto (fun s => g.dSq (u s) (v s)) atTop (𝓝 (g.dSq x y)) := by
  have hz : Tendsto (fun s => 2*(b-a)*(g.rank (u s) x + g.rank (v s) y)) atTop (𝓝 0) := by
    simpa using (ht.add ht').const_mul (2*(b-a))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨(hu s).dSq_sub_le (hv s) hx hy hab, by
    rw [g.rank_comm _ x,g.rank_comm _ y]
    exact hx.dSq_sub_le hy (hu s) (hv s) hab⟩


structure Plate (g : ℕ → DigitPacket p D) (U : DShell p D) : Prop where
  valid : ∀ s, (g s).Valid
  window : ∃ B, (ph).Window 0 B U ∧ ∀ s, (ph).Window 0 B (g s).lattice
  approx : Tendsto (fun s => (ph).rank (g s).lattice U) atTop (𝓝 0)

namespace Epoch

open Cuts

variable (r : Epoch p N)

def sketch (g : ℕ → DigitPacket p D) : r.Clip (fun _ => D) :=
  fun s => (r.c s).packet r.ap 0 (g s)

/-- Exhibits U through etching plates. -/
structure Etch (x : r.Clip (fun _ => D)) (U : DShell p D) : Prop where
  sketch : ∃ g, Plate g U ∧ x = r.sketch g
  mosaic : ∀ᶠ s in atTop, Patchwork.Mosaic (r.guard s) (x s)

variable {r} {x y : r.Clip (fun _ => D)} {U V : DShell p D}

lemma Etch.valid (h : r.Etch x U) : (ph).valid U := by
  obtain ⟨_,hp,_⟩ := h.sketch
  exact hp.window.choose_spec.1.valid

variable [Digit.API] [PacketAPI] [PPower p D]

lemma Etch.curve (h : r.Etch x U) (k : r.Etch y V) :
    r.Curve (fun _ => 1) x y ((ph).dSq U V) := by
  obtain ⟨g,hg,rfl⟩ := h.sketch
  obtain ⟨f,hf,rfl⟩ := k.sketch
  obtain ⟨A,hU,hu⟩ := hg.window
  obtain ⟨B,hV,hv⟩ := hf.window
  let C := max (max A B) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hA : A ≤ C := le_max_of_le_left (le_max_left _ _)
  have hB : B ≤ C := le_max_of_le_left (le_max_right _ _)
  have hw s := (hu s).mono le_rfl hA
  have hz s := (hv s).mono le_rfl hB
  exact r.curve_of_slips
    (a := fun s => (ph).cost (g s).lattice) (b := fun s => (ph).cost (f s).lattice)
    (e := fun s => (ph).dSq (g s).lattice (f s).lattice)
    (g := fun s => (ph).rank (g s).lattice (f s).lattice)
    (fun s => packet_paid _ _ (hg.valid s) (hu s))
    (fun s => packet_paid _ _ (hf.valid s) (hv s))
    (fun s => packet_slip _ _ (hg.valid s) (hf.valid s) (hw s) (hz s))
    (converge_dSq _ hC (hU.mono le_rfl hA) (hV.mono le_rfl hB) hw hz hg.approx hf.approx)

lemma Etch.tame_of_blank (h : r.Etch x U) (h0 : r.Etch r.blank (ph).std) :
    r.Tame (fun _ => 1) x where
  mosaic := h.mosaic.filter_mono haze_free
  self := by rw [← (ph).dSq_self h.valid]; exact h.curve h
  origin := ⟨_, h0.curve h, by rw [(ph).dSq_comm]; exact h.curve h0⟩


end Epoch

/-- Lipschitz budget for the horizontal guard. -/
structure Braced (g : DigitPacket p D) (m : ℝ) : Prop where
  base : g.base ≤ m
  lip : ∀ r ∈ g.rows, ∀ q q', g.depth r q ≤ g.depth r q' + m * |q.re - q'.re|

namespace Epoch

variable (r : Epoch p N) [TestAPI]

lemma mosaic_test {X : Type} [Finite X] (s) {g : Measurements.Reading p X}
    (hg : g.Valid) {f : Plane → ℝ}
    (hf : IsDepth f) (hf0 : f 0 ≤ 0)
    (hl : ∀ q q', f q ≤ f q' + reach s * |q.re - q'.re|) :
    Patchwork.Mosaic (r.guard s) ((r.c s).test r.ap 0 g f) := by
  intro L _ e x y
  simp only [guard, State.pull_sup, Scene.pull_record, id_eq]
  apply (r.c s).test_mosaic hg hf hf0
  intro q q'
  simp [Complex.inner, abs_mul, abs_of_pos (reach_pos s)]

  rw [mul_comm]
  exact max_le ((hl q q').trans (add_le_add_left (le_max_left ..) _))
    (add_nonneg (le_max_right ..) (mul_nonneg (reach_pos _).le (abs_nonneg _)))

lemma mosaic_sketch (s : ℕ) {g : DigitPacket p D} (hg : g.Valid) (hb : Braced g (reach s)) :
    Patchwork.Mosaic (r.guard s) ((r.c s).packet r.ap 0 g) := by
  refine (r.mosaic_heat s hg.base_nonneg hb.base).sup (.iSup fun v => .iSup fun hv => ?_)
  exact r.mosaic_test s v.valid_reading (hg.isDepth _ hv) (by simp [DigitPacket.depth])
    (hb.lip v hv)

lemma etch {g : ℕ → DigitPacket p D} {U : DShell p D} (h : Plate g U)
    (hb : ∀ᶠ s in atTop, Braced (g s) (reach s)) :
    r.Etch (r.sketch g) U :=
  ⟨⟨_,h,rfl⟩, hb.mono fun s hs => r.mosaic_sketch s (h.valid s) hs⟩

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


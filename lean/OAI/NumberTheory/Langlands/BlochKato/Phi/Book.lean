module

public import OAI.NumberTheory.Langlands.BlochKato.Phi.Wheel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FitsTuple
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Debit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ReadFinite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.WoundRead
import OAI.NumberTheory.Langlands.RectReads

/-!
# Splitting legs before and after winding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}


variable {f : F.G → Profile F.G} {L : Split F} {C w : ℝ}

namespace Split.Good

variable (hl : L.Good f) (hf : Shape f w C) {u : F.G → ℝ} (hu : Bounds C u)
include hl hf hu

lemma parts_mass : (∑ i, (L.parts u i).mass) < w := by
  rw [← Profile.mass_sum, hl.sum_parts]
  exact hf.paint_fit hu

lemma part_mass (i : L.I) : (L.parts u i).mass < w :=
  lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (L.parts u j).mass)
    (fun _ _ => Profile.mass_nonneg _) (Finset.mem_univ i)) (hl.parts_mass hf hu)

lemma fits : FitsTuple w (L.parts u) := by
  refine .of_disjoint (fun i j hij => ?_) (hl.parts_mass hf hu).le
  apply disjoint_iff_inf_le.mpr
  intro z
  change min (L.parts u i z) (L.parts u j z) ≤ 0
  by_contra! hn
  exact hij (hl.unique (of_part_ne (lt_min_iff.mp hn).1.ne')
    (of_part_ne (lt_min_iff.mp hn).2.ne'))

end Split.Good

section
variable {R : Arith} [R.Coherent] {Y : R.Bundle}

def Tickets (C : ℝ) (T : F.G → Ticket Y) : Prop :=
  ∀ g, (T g).Good C

end

namespace Wheel

variable {B : Base} [B.R.Full] (W : Wheel B F)

def cap (L : Split F) (C : ℝ) : L.I → W.Z.Cut :=
  fun i => (Sb.pair W.X.gen W.Y.gen).left (W.S (C.toNNReal • L.a i))

namespace Good

variable {W} (hw : W.Good)
include hw

omit [B.R.Full] in
lemma slot_mono (a : Profile F.G) :
    Monotone (fun t : ℝ => W.S (t.toNNReal • a)) := by
  intro s t hle
  refine hw.hs.mono (fun z => ?_)
  rw [Profile.smul_apply, Profile.smul_apply]
  exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal hle) (a.nonneg _)

lemma leg_le (a : Profile F.G) {t : Ticket W.Y} (ht : t.Good C) :
    W.leg a t ≤ (Sb.pair W.X.gen W.Y.gen).left (W.S (C.toNNReal • a)) :=
  IndepPair.wound_le_left _ _ (fun s => hw.slot_mono a (ht.bounds s).2)

variable (hf : Shape f W.w C) (hl : L.Good f) {T : F.G → Ticket W.Y}

lemma cap_le_bound (L : Split F) (hT : Tickets C T) :
    W.legs L T ≤ W.cap L C :=
  fun _ => hw.leg_le _ (hT _)

include hf hl

lemma cap_indep : iSupIndep (W.cap L C) := by
  let P := (Sb.pair W.X.gen W.Y.gen).left
  let x i := W.S (C.toNNReal • L.a i)
  have hi : iSupIndep x :=
    (hl.fits hf (u := fun _ => C) (fun _ => ⟨hf.nonneg, le_rfl⟩)).indep hw.hs.toIsSlots
  intro i
  have hd : Disjoint (P (x i)) (P (⨆ j, ⨆ _ : j ≠ i, x j)) := by
    rw [disjoint_iff, ← map_inf, (hi i).eq_bot, map_bot]
  exact hd.mono_right (iSup₂_le fun j h => OrderHomClass.monotone P (le_iSup₂_of_le j h le_rfl))

lemma legs_indep (hT : Tickets C T) : iSupIndep (W.legs L T) :=
  (hw.cap_indep hf hl).mono (hw.cap_le_bound L hT)

lemma paint_slot {u} (hu : Bounds C u) :
    W.S (paint f u) = ⨆ i, W.S (L.parts u i) :=
  (hl.sum_parts u ▸ (hl.fits hf hu).slot_iSup hw.hs.toIsSlots)

lemma total_eq (hT : Tickets C T) :
    W.total f T = ⨆ i, W.legs L T i := by
  classical
  have eq (g : F.G) :
      W.leg (f g) (T g) = ⨆ i, if L.r i = g then W.legs L T i else ⊥ := by
    let u t j := if j = g then (T g).b t else (0 : ℝ)
    have hu t : Bounds C (u t) := by
      intro j
      dsimp only [u]
      split
      · exact (hT _).bounds t
      · exact ⟨le_rfl, hf.nonneg⟩
    have ep (t : ℝ) : paint f (u t) = ((T g).b t).toNNReal • f g := by
      rw [paint, Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
      · simp [u]
      · exact fun j _ hj => by simp [u, hj]
    unfold leg
    simp_rw [← ep, hw.paint_slot hf hl (hu _)]
    rw [IndepPair.wound_iSup_family]
    congr 1
    funext i
    split
    · rename_i h
      subst g
      simp [Split.parts, u, legs, leg]
    · rename_i h
      simp [Split.parts, u, h, hw.hs.slot_zero]
  simp_rw [total, eq]
  rw [iSup_comm]
  congr 1
  funext i
  exact le_antisymm (iSup_le fun g => by split <;> simp)
    (le_iSup_of_le (L.r i) (by simp))

end Good
end Wheel
end OAI.NumberTheory.Langlands.BlochKato.Phi

/-!
# Tickets sharing one clear grid
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}


variable {R : Arith} [R.Coherent] {Y : R.Bundle} {C : ℝ} {T : F.G → Ticket Y}

lemma Ticket.Good.ray {t : Ticket Y} (ht : t.Good C) :
    Y.ClearRay t.m :=
  ht.clear

/-- Joint clearing of tickets. -/
structure Joint (C : ℝ) (T : F.G → Ticket Y) where
  Ω : Type
  [pre : Preorder Ω]
  [meas : MeasurableSpace Ω]
  grid : Grid Ω Y.Cut
  raw : F.G → Ω → ℝ
  good : Tickets C T
  clear : Y.ClearGrid grid
  reads g : grid.Realizes (T g).m (raw g)

attribute [instance] Joint.pre Joint.meas

namespace Joint

/-- All tickets identical. -/
def single (hy : Y.Neutral) {t : Ticket Y} (ht : t.Good C) :
    Joint C (fun _ : F.G => t) where
  Ω := ℝ
  grid := t.m.grid
  raw _ := id
  good _ := ht
  clear := ht.ray.grid hy
  reads _ := t.m.realizes

variable (J : Joint C T)

/-- Commanded coefficients. -/
def u (ω : J.Ω) (g : F.G) : ℝ :=
  (T g).b (J.raw g ω)

lemma bounds (ω) : Bounds C (J.u ω) :=
  fun g => (J.good g).bounds _

lemma meas_u : Measurable J.u :=
  Measurable.of_eval (fun g => (J.good g).mono.measurable.comp (J.reads g).meas)

lemma finite : (Set.range J.u).Finite := by
  refine (Set.Finite.pi' (fun g => (J.good g).fin)).subset ?_
  rintro _ ⟨ω, rfl⟩ g
  exact ⟨_, rfl⟩

lemma finite_image {α : Type*} (x : (F.G → ℝ) → α) :
    (Set.range fun ω => x (J.u ω)).Finite := by
  refine (J.finite.image x).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨_, ⟨ω, rfl⟩, rfl⟩

variable (x y : (F.G → ℝ) → ℝ)

lemma integrable : Integrable (fun ω => x (J.u ω)) J.grid.law := by
  have : Finite (Set.range J.u) := J.finite
  have hm := (measurable_of_countable (fun v : Set.range J.u => x v)).comp
    (show Measurable (Set.rangeFactorization J.u) from J.meas_u.subtype_mk)
  obtain ⟨d, hd⟩ := (J.finite_image (fun v => ‖x v‖)).bddAbove
  exact Integrable.of_bound hm.aestronglyMeasurable d (.of_forall fun ω => hd ⟨ω, rfl⟩)

/-- Grid average of a function of command vector. -/
def avg : ℝ := ∫ ω, x (J.u ω) ∂J.grid.law

lemma avg_congr {x y : (F.G → ℝ) → ℝ} (h : ∀ u, Bounds C u → x u = y u) :
    J.avg x = J.avg y :=
  integral_congr_ae (.of_forall fun ω => h _ (J.bounds ω))

lemma avg_add : J.avg (fun u => x u + y u) = J.avg x + J.avg y :=
  integral_add (J.integrable x) (J.integrable y)

lemma avg_sub : J.avg (fun u => x u - y u) = J.avg x - J.avg y :=
  integral_sub (J.integrable x) (J.integrable y)

lemma avg_mul (a : ℝ) : J.avg (fun u => a * x u) = a * J.avg x :=
  integral_const_mul ..

lemma avg_div (a : ℝ) : J.avg (fun u => x u / a) = J.avg x / a :=
  integral_div ..

variable {ι : Type*} [Fintype ι] (z : ι → (F.G → ℝ) → ℝ)

lemma avg_sum : J.avg (fun u => ∑ i, z i u) = ∑ i, J.avg (z i) :=
  integral_finsetSum _ (fun i _ => J.integrable (z i))

lemma avg_expect : J.avg (fun u => 𝔼 i, z i u) = 𝔼 i, J.avg (z i) := by
  simp_rw [Finset.expect_eq_sum_div_card, avg_div, avg_sum]

lemma avg_coord (g) : J.avg (fun u => u g) = (T g).mean := by
  rw [Ticket.mean, (J.reads g).law]
  exact (integral_map (J.reads g).meas.aemeasurable
    (J.good g).mono.measurable.aestronglyMeasurable).symm

lemma avg_sq (g) : J.avg (fun u => u g ^ 2) = (T g).m2 := by
  rw [Ticket.m2, (J.reads g).law]
  exact (integral_map (J.reads g).meas.aemeasurable
    ((J.good g).mono.measurable.pow_const 2).aestronglyMeasurable).symm

lemma avg_pair (g h) : J.avg (fun u => u g * u h) = (T g).pair (T h) := by
  rw [Ticket.pair, (J.reads g).pairLaw (J.reads h)]
  exact (integral_map ((J.reads g).meas.prodMk (J.reads h).meas).aemeasurable
    (((J.good g).mono.measurable.comp measurable_fst).mul
      ((J.good h).mono.measurable.comp measurable_snd)).aestronglyMeasurable).symm

lemma avg_palette (f : F.G → Profile F.G) (w : ℝ) (c : F.G) :
    J.avg (paletteValue f w c) = predict f w c T := by
  unfold paletteValue predict
  simp only [avg_add, avg_div, avg_sum, avg_expect, avg_sub, avg_pair, avg_mul, avg_sq, avg_coord]

end Joint
end OAI.NumberTheory.Langlands.BlochKato.Phi

/-!
# Reading height and loss on joint grids
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

class Kit : Prop extends PriceKit, SlotLossAPI, Arith.ReadKit

namespace Wheel.Good

variable {B : Base} [B.R.Full] {W : Wheel B F} (hw : W.Good)

include hw

lemma neutral : W.Z.Neutral :=
  hw.hs.neutral.tensor hw.hy

variable {f : F.G → Profile F.G} {L : Split F} {C : ℝ} (hf : Shape f W.w C)
  (hl : L.Good f) {T : F.G → Ticket W.Y} (J : Joint C T)

lemma read_leg (L : Split F) (i : L.I) :
    (W.X.reader W.Y J.grid).Reads
      (fun ω => W.S (L.parts (J.u ω) i)) (W.legs L T i) :=
  IndepPair.reads_wound _ (J.reads _) ((hw.slot_mono _).comp (J.good _).mono)

include hf

lemma read_total :
    (W.X.reader W.Y J.grid).Reads
      (fun ω => W.S (paint f (J.u ω))) (W.total f T) :=
  (RectReader.reads_iSup (hw.read_leg J (whole f))).congr
    (.of_forall fun ω => (hw.paint_slot hf hf.whole_good (J.bounds ω)).symm)

variable [Kit] [B.Regular]

section
variable [B.R.Ambient]
include hl

lemma leg_joint (J : Joint C T) (i : L.I) : W.Z.Rational (W.legs L T i) :=
  (J.clear.readsBill (hw.read_leg J L i)
    (J.finite_image (fun v => W.S (L.parts v i)))
    (.of_forall fun ω => hw.cash (trackGood_smul _ (hl.trackGood i))
      (hl.part_mass hf (J.bounds ω) i))).rational

/-- Always rational: apply the common-grid lemma one ticket at a time. -/
lemma leg_rational (hT : Tickets C T) (i : L.I) : W.Z.Rational (W.legs L T i) :=
  hw.leg_joint hf hl (.single hw.hy (hT (L.r i))) i

omit hl

lemma rational (hT : Tickets C T) : W.Z.Rational (W.total f T) :=
  Arith.Bundle.rational_iSup_finite (hw.leg_rational hf hf.whole_good hT)

lemma finite (hT : Tickets C T) : W.Z.height (W.total f T) < ⊤ :=
  lt_top_iff_ne_top.mpr ((W.Z.height_ne_top_iff _).mpr
    (Arith.Bundle.d_ne_bot.mpr (hw.rational hf hT)))

lemma height_joint :
    (W.Z.height (W.total f T)).toReal =
      J.avg (fun u => (W.X.height (W.S (paint f u))).toReal) := by
  simp_rw [← hw.neutral.debit_eq, ← hw.hs.neutral.debit_eq]
  exact (J.clear.readsBill (hw.read_total hf J)
    (J.finite_image (fun v => W.S (paint f v)))
    (.of_forall fun ω => hw.cash (hf.paint_good (J.bounds ω))
      (hf.paint_fit (J.bounds ω)))).debit

end

include hl

lemma scalar_loss (p : Nat.Primes) {u} (hu : Bounds C u) :
    (B.prime p).canSpec.loss W.X (fun i => W.S (L.parts u i)) = ink p (L.parts u) := by
  rw [(hw.hs.lossSlots p).loss (hl.fits hf hu)]
  simp_rw [one_mul]
  exact integral_crossSum p _ B

lemma capture (p : Nat.Primes) :
    ∃ d, ∀ u, Bounds C u →
      (B.prime p).canSpec.Captured (B.prime p).len d W.X (fun i => W.S (L.parts u i)) := by
  let a := paint f (fun _ => C)
  have hs := hw.hs.lossSlots p
  obtain ⟨D, hD, hd⟩ := hs.depth a a
  obtain ⟨d, hd'⟩ := exists_gt (Fintype.card L.I * D)
  refine ⟨⟨d, lt_of_le_of_lt (by positivity) hd'⟩, fun u hu =>
    hs.captured (hl.fits hf hu) hD (fun e => ?_) hd' .total⟩
  have hle : paint f u ≤ a := by
    intro z
    have hc : Bounds C (fun _ : F.G => C) := fun _ => ⟨hf.nonneg, le_rfl⟩
    rw [hf.paint_eval hu, hf.paint_eval hc]
    exact mul_le_mul_of_nonneg_right (hu _).2 (Profile.nonneg ..)
  rw [hl.sum_parts]
  exact (hs.rules e).mono hle hle (hd e)

variable [B.R.Excess]

lemma loss_joint (p : Nat.Primes) :
    W.loss p L T = J.avg (fun u => ink p (L.parts u)) := by
  obtain ⟨d, hd⟩ := hw.capture hf hl p
  have hr := (B.prime p).canSpec.can_read .total hw.hs.neutral hw.hy
    (by rw [hw.hs.rank, one_mul]; exact hf.pos)
    (by rw [hw.hr]; exact one_pos) J.clear
  rw [loss, ← Arith.Specialization.lossAt_len, hr.loss
    (f := fun ω i => W.S (L.parts (J.u ω) i))
    (hw.read_leg J L) (.of_forall fun ω => hd _ (J.bounds ω))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [Arith.Specialization.lossAt_len]
  exact hw.scalar_loss hf hl p (J.bounds ω)

lemma loss_one (p : Nat.Primes) {t : Ticket W.Y} (ht : t.Good C) :
    W.loss p L (fun _ => t) = ink p L.a * t.m2 := by
  rw [hw.loss_joint hf hl (.single hw.hy ht), Ticket.m2, ← integral_const_mul]
  change (∫ ω, ink p (L.parts (fun _ => t.b ω)) ∂t.m.law) = _
  exact integral_congr_ae (.of_forall fun ω => L.ink_const p (ht.bounds ω).1)

omit hl

lemma phi_joint [B.R.Ambient] (J : Joint C T)
    {bad : Finset Nat.Primes} {L : bad → Split F}
    (hp : Plan f bad L) {c : F.G} (hc : Mirror c) :
    W.phi f bad L T = predict f W.w c T := by
  rw [phi, hw.height_joint hf J, ← J.avg_palette]
  simp_rw [hw.loss_joint hf (hp.good _) J]
  rw [← J.avg_sum, ← J.avg_add]
  exact J.avg_congr (fun _ hu => hw.scalar hf hp hu hc)

end Wheel.Good
end OAI.NumberTheory.Langlands.BlochKato.Phi

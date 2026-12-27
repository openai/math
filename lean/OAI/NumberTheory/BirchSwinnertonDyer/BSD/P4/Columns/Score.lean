module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flight

/-!
# Scores: input to column construction

A score is for interpolation on one piece (at one rational-place
focus v); it will usually involve a potentially very large finite
sum. Its output lies in archimedean slots. This file is the interface
between

* words (ordered products of the jet masks), with geometric controls;
* assembly by prescription, lifting, trimming, partitioning.

We keep both archimedean and finite cases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 SharedCat
open _root_.CategoryTheory CategoryTheory

abbrev actMod (C : Coeff) (p : Nat.Primes) (n : ℕ) (g : GalAbs ℚ) :=
  (C.act p g).map (PadicInt.toZModPow n)

lemma congruent_pi_local {ι : Type*} {v : Place ℚ} {f g : ι → Local v ℤ} {l : ℕ}
    (h : ∀ i x, (f i x : ZMod l) = (g i x : ZMod l)) : Congruent l f g := by
  refine ⟨fun i => (f i - g i).map (· / l), funext fun i =>
    LocallyConstant.ext fun x => ?_⟩
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (h i x).symm
  change f i x - g i x = l • ((f i x - g i x) / (l : ℤ))
  rw [nsmul_eq_mul, Int.mul_ediv_cancel' hd]


variable {D : Type*} [Category* D] [Preadditive D]

/-- Score data. The input slot is at v, [s,t]. On the arch slot side
we output from r. Before trimming we have output from a possibly
earlier date (`pre`). The fee while interpolating the score comes at
a pole `cost`; this is not required to have controlled global width.

On the focus are death sets (at their complement the word is “live”).
With price `cost`, each word acts through the duration required for
prefix (`Seat.duration`). On its death set the action is zero.
-/
structure Score (C : Coeff) (W : Pole ⥤ D) (v : Place ℚ) (s t r : ℝ) where
  seat : Seat v s t
  pre : ℝ
  pre_le : pre ≤ r
  cost : Pole
  nonneg : 0 ≤ cost
  funds : seat.Funds arch pre cost
  funds_focus : seat.Funds v seat.early cost
  Word : Type
  [finite : Fintype Word]
  op : Word → Op W
  sum : ∑ i, op i = 1
  admits (i) : (op i).Admits cost
  dead : Word → Zone v
  silent (i) : Silent seat.duration cost
    (scalar W (flag (dead i)) * fixed v (op i))
  color : Word → Local arch (C.ι → ℤ)

attribute [instance] Score.finite

variable {C : Coeff} {W : Pole ⥤ D} {v : Place ℚ} {s t r : ℝ}

namespace Score
variable (S : Score C W v s t r) {w : Place ℚ}

def mix : (S.Word → Local w ℤ) →+ Tone W w where
  toFun f := ∑ i, scalar W (f i) * fixed w (S.op i)
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_zero' := by simp


lemma mix_def (f : S.Word → Local w ℤ) :
    S.mix f = ∑ i, scalar W (f i) * fixed w (S.op i) := rfl

lemma paid (f : S.Word → Local w ℤ) : Paid S.cost (S.mix f) :=
  Paid.sum fun i _ => (Paid.fixed w (S.admits i)).weight _

lemma mix_scalar (f : S.Word → Local w ℤ) (a : Local w ℤ) :
    S.mix (fun i => a * f i) = scalar W a * S.mix f := by
  simp_rw [mix_def, map_mul, mul_assoc]
  exact (Finset.mul_sum ..).symm

lemma mix_const (f : Local w ℤ) : S.mix (fun _ => f) = scalar W f := by
  rw [mix_def, ← Finset.mul_sum, ← map_sum, S.sum, map_one, mul_one]

lemma mix_fixed (w : Place ℚ) (f : S.Word → ℤ) :
    S.mix (fun i => LocallyConstant.const _ (f i)) =
      fixed w (∑ i, f i • S.op i) := by
  rw [mix_def, map_sum]
  exact Finset.sum_congr rfl (fun i _ => LocallyConstant.ext fun x => scalar_mul _ _ x)

variable (hW : Rect.Binary 0 W)

/-- Integer action through the prefix duration, when weights
on live words are prescribed at the focus. -/
lemma play_focus (f : S.Word → Local v ℤ) (z : Local v ℤ)
    (hf : ∀ i x, x ∈ S.seat.U → x ∉ S.dead i → f i x = z x) :
    S.seat.play hW S.seat.early t (S.mix f) =
      emit hW (Pane.band v s t) (flag S.seat.U * z) ≫ (Pane.band v s t).move S.seat.wide W := by
  refine S.seat.play_focus hW S.funds_focus S.nonneg (S.paid f) z ?_

  rw [← S.mix_const z, ← map_sub, ← mix_scalar, mix_def]
  refine Silent.sum fun i _ => (S.silent i).on_flag _ ?_
  intro x hx
  change flag S.seat.U x * (f i x - z x) = 0
  by_cases hy : x ∈ S.seat.U
  · rw [hf i x hy hx, sub_self, mul_zero]
  · rw [flag_out hy, zero_mul]

/-- Map notation for arch plays. -/
def solo (z : ℝ) : (S.Word → Local arch ℤ) →+
    ((Pane.band v s t).obj W ⟶ (archBand S.pre z).obj W) :=
  .ofMapSub (fun f => S.seat.play hW S.pre z (S.mix f))
    (fun f g => by rw [map_sub, S.seat.play_sub hW S.funds z (S.paid f) (S.paid g)])

lemma solo_apply (z : ℝ) (f) :
    S.solo hW z f = S.seat.play hW S.pre z (S.mix f) := rfl

lemma solo_mask (z : ℝ) (f) (U : Zone arch) :
    S.solo hW z f ≫ (archBand S.pre z).mask W U =
      S.solo hW z (fun i => flag U * f i) := by
  rw [solo_apply, solo_apply, S.seat.play_mask hW S.funds z (S.paid f), mix_scalar]

def melody (a : C.ι) (i : S.Word) : Local arch ℤ :=
  (S.color i).map fun c => c a

def wide : Stream C W ((Pane.band v s t).obj W) S.pre where
  entry a z := S.solo hW z (S.melody a)
  shorten a _ _ h := S.seat.play_shorten hW S.funds (S.paid (S.melody a)) h


/-- The arch column entries. -/
def signal : Stream C W ((Pane.band v s t).obj W) r :=
  (S.wide hW).trim hW r

lemma no_delay (h : S.pre = r) : (S.wide hW).Delayed r := by
  intro i
  exact (Pane.isZero_band arch hW h.ge).eq_of_tgt _ _

end Score
namespace Score

variable (S : Score C W arch s t s) (hW : Rect.Binary 0 W)

/-- Reproduction of the input in a given coordinate vector. -/
structure Reproduces (e : C.ι → ℤ) : Prop where
  pre : S.pre = S.seat.early
  live (i x) : x ∈ S.seat.U → x ∉ S.dead i → S.color i x = e

variable {S} {e : C.ι → ℤ}

lemma Reproduces.wide (h : S.Reproduces e) (a : C.ι) :
    (S.wide hW).entry a t =
      (e a • (archBand s t).mask W S.seat.U) ≫
        (archBand s t).move (archBand S.pre t) W := by
  change S.seat.play hW S.pre t (S.mix (S.melody a)) = _
  rw [h.pre, S.play_focus hW _ (LocallyConstant.const _ (e a))
    (fun i x hu hx => congrFun (h.live i x hu hx) a)]
  have he : flag S.seat.U * LocallyConstant.const _ (e a) = e a • flag S.seat.U := by
    ext x
    exact (mul_comm _ _).trans (smul_eq_mul ..).symm
  rw [he, map_zsmul, emit_flag]

lemma Reproduces.delayed (h : S.Reproduces e) : (S.wide hW).Delayed s :=
  (S.wide hW).delayed_of hW S.pre_le S.seat.le (h.wide hW)


lemma Reproduces.signal (h : S.Reproduces e) (a : C.ι) :
    (S.signal hW).entry a t = e a • (archBand s t).mask W S.seat.U :=
  (S.wide hW).trim_entry hW S.pre_le (h.wide hW a)

end Score
namespace Score

variable (S : Score C W v s t r)

/-- Widened target pole. -/
def large (Z : Pole) : Pole :=
  Z + S.seat.F • Pole.atBase v

lemma le_large (Z : Pole) : Z ≤ S.large Z :=
  le_add_of_nonneg_right (smul_nonneg S.seat.nonneg (Pole.atBase_nonneg _))

lemma large_eq (Z : Pole) : S.large Z = Z + (s - S.seat.early) • Pole.atBase v := by
  rw [Seat.early, sub_sub_cancel, large]

lemma high_large {Z : Pole} (h : High v s Z) :
    High v S.seat.early (S.large Z) := by
  intro x
  rw [S.large_eq, Pole.add_apply, h x, Pole.smul_apply, x.atBase_lab, mul_one]
  abel

/-- Certificate at one level. We have integral vectors on words;
used as weights, we can pay to act up to the wide target pole starting
at P. Only the **total** weighted op in each coordinate must be so
affordable; at a finite level coarser than the full word labels this
is important. -/
structure Certificate (Z : Pole) (p : Nat.Primes) (n : ℕ) (κ : Local v (C.ι → ℤ)) where
  focus : High v s Z
  finish : High arch r Z
  high : High arch S.pre (S.large Z)
  width : 0 ≤ Z.width
  weight : S.Word → C.ι → ℤ
  pays (a : C.ι) : (∑ i, weight i a • S.op i).Admits (S.large Z - S.seat.P)

  live (i x) : x ∈ S.seat.U → x ∉ S.dead i → weight i = κ x
  compat (i x a) :
    (S.color i x a : ZMod (p.val ^ n)) =
      ((actMod C p n (sector x).gal).mulVec (fun b => weight i b)) a

variable {S} (hW : Rect.Binary 0 W) {Z : Pole} {p : Nat.Primes} {n : ℕ}
  {κ : Local v (C.ι → ℤ)}

namespace Certificate

variable (L : S.Certificate Z p n κ)

def ink (w : Place ℚ) (a : C.ι) (i : S.Word) : Local w ℤ :=
  LocallyConstant.const _ (L.weight i a)

omit hW in
lemma ink_congruent (U : Zone arch) (M : Matrix C.ι C.ι ℤ)
    (h : ∀ x ∈ U, ∀ γ, Here x γ → M.castInt (ZMod (p.val ^ n)) = actMod C p n γ.gal)
    (a : C.ι) :
    Congruent (p.val ^ n) (fun i => flag U * S.melody a i)
      (∑ b, M a b • (fun i => flag U * L.ink arch b i)) := by
  refine congruent_pi_local fun i x => ?_
  rw [Finset.sum_apply]
  have ev (f : C.ι → Local arch ℤ) : (∑ b, f b) x = ∑ b, f b x :=
    map_sum (LocallyConstant.evalAddMonoidHom x) f _
  rw [ev]
  change ((flag U x * S.color i x a : ℤ) : ZMod (p.val ^ n)) =
    ((∑ b, M a b * (flag U x * L.weight i b) : ℤ) : ZMod (p.val ^ n))
  by_cases hx : x ∈ U

  · simp only [flag_in hx, one_mul, Int.cast_sum, Int.cast_mul]
    rw [L.compat i x a, ← h _ hx _ (here_sector x)]
    rfl
  · simp [flag_out hx]


def sat (a : C.ι) : Sat W W (S.large Z - S.seat.P) :=
  (L.pays a).choose

def wideWire (a : C.ι) : (Pane.band v s t).obj W ⟶ W.obj (S.large Z) :=
  S.seat.prescribe hW ≫ (L.sat a).app _ _ (by exact le_of_eq (by abel))

lemma wide_read (a : C.ι) {w : Place ℚ} {u} (high : High w u (S.large Z)) (z : ℝ) :
    S.seat.play hW u z (S.mix (L.ink w a)) =
      L.wideWire hW a ≫ (Pane.band w u z).read W (S.large Z) := by
  have hoff : S.seat.P + (S.large Z - S.seat.P) = S.large Z := by abel
  have hf : S.seat.Funds w u (S.large Z - S.seat.P) := fun x => by rw [hoff, high]
  have eq : S.mix (L.ink w a) = fixed w (L.sat a).motion := by
    have : (L.sat a).motion = _ := (L.pays a).choose_spec
    rw [this]
    exact S.mix_fixed w _
  rw [eq, S.seat.play_sat hW hf z _ hoff.le (high.below _).fits, wideWire, Category.assoc]


lemma wide_lift :
    (S.wide hW).Lift (S.large Z) p n (L.wideWire hW) := by
  intro z U M h a
  change Congruent _ (S.solo hW z (S.melody a) ≫ _) _
  have hc := (L.ink_congruent U M h a).map (S.solo hW z)
  have hw (b : C.ι) :
      S.solo hW z (fun i => flag U * L.ink arch b i) =
        L.wideWire hW b ≫ (archBand S.pre z).read W (S.large Z) ≫
          (archBand S.pre z).mask W U := by
    rw [← S.solo_mask, solo_apply, L.wide_read hW b L.high z, Category.assoc]
  rw [S.solo_mask]
  simpa only [map_sum, map_zsmul, hw] using hc

include L in
/-- Produce trimmed wire lifts, with exact formula at focus. -/
lemma lift (hd : (S.wide hW).Delayed r) :
    ∃ wire, (S.signal hW).Lift Z p n wire ∧
      ∀ a, wire a ≫ (Pane.band v s t).read W Z =
        emit hW (Pane.band v s t) (flag S.seat.U * κ.map (fun c => c a)) := by
  let out (a : C.ι) := emit hW (Pane.band v s t) (flag S.seat.U * κ.map (fun c => c a))
  have hl := S.high_large L.focus
  have hw (a : C.ι) :
      L.wideWire hW a ≫ (Pane.band v S.seat.early t).read W (S.large Z) =
        out a ≫ (Pane.band v s t).move (Pane.band v S.seat.early t) W := by
    rw [← L.wide_read hW a hl t]
    exact S.play_focus hW (L.ink v a) _ (fun i x hu hx => congrFun (L.live i x hu hx) a)

  choose wire he read using fun a =>
    lower_wire hW (S.le_large Z) hl L.focus S.seat.early_le S.seat.le L.width (S.large_eq Z)
      (L.wideWire hW a) (out a) (hw a)
  exact ⟨wire, (S.wide hW).lift_trim hW S.pre_le hd (S.le_large Z) L.high L.finish he
    (L.wide_lift hW), read⟩

end Certificate
end Score


namespace Score

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] {L : Plot R} {ι : Type} {B : Budget ι}
  {v : ι → Place ℚ} {s t r : ι → ℝ} {C : Coeff}
  {rings : ι → Subring R} {W : ∀ i, Pole ⥤ RawOver (rings i)}

/-- The tameness requirement for a column reduces to slot actions
by the archimedean fields (`mix` with the integral sector weights). -/
lemma good (hW : Tidy L B W)
    (S : ∀ i, Score C (W i) (v i) (s i) (t i) (r i))
    (a : ι → C.ι) (z : ι → ℝ)
    (hd : ScaledModerate B.v B.T (fun i => (S i).seat.duration))
    (hz : ScaledModerate B.v B.T (fun i => (z i - (S i).pre)⁺))
    (h : L.GoodOver B (fun i =>
      ((S i).seat.source arch (S i).pre (z i)).transport
        (archBand (S i).pre (z i)) ((S i).mix ((S i).melody (a i))))) :
    L.GoodOver B (fun i => ((S i).signal (hW.binary i)).entry (a i) (z i)) := by
  have hwidth : WidthOK B (fun i => (archBand (S i).pre (z i)).τ) :=
    WidthOK.band_iff.mpr hz
  exact (Seat.good_play hW _ hd hwidth h).comp
    (hW.crop hwidth (hwidth.band_shorter (fun i =>
      Set.Ico_subset_Ico (S i).pre_le le_rfl)))

end Score
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

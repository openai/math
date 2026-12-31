module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Harmonious
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.StringPlay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.OldLens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Breath

/-!
# Old string prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

open _root_.MeasureTheory
variable [LMS.RevalueAPI.{0}]
variable {c d : Chord p A} {r t : Strings p A}

omit [LMS.RevalueAPI] in
lemma tight_silent (A : Row B.R.Bs) : h.Tight 0 (silent p A) :=
  .of_forall fun _ => ⟨A.obj.2, by simp; exact le_rfl, by simp; exact le_rfl⟩

abbrev tune (c d : Chord p A) (s : ℕ) :=
  breath (h.sample s) (A := A.asB) (c s).x (d s).x

variable {h}

lemma Tight.boxed {M N : ℝ} (hc : h.Tight M c) (hd : h.Tight N d) :
    ∀ᶠ s in haze.f, Boxed (h.tune c d s) (M+N) := by
  filter_upwards [hc,hd] with s hc hd
  apply breath_boxed
  · apply le_trans (shift_mono_left _ hd.2.2)
    dsimp only
    rw [shift_shift, show N + -(M+N) = -M by ring]
    exact hc.2.1
  · apply le_trans _ (shift_mono_left _ hd.2.1)
    dsimp only
    rw [shift_shift, show -N + (M+N) = M by ring]
    exact hc.2.2

lemma Sound.boxed (hc : h.Sound c) (hd : h.Sound d) :
    ∃ M, ∀ᶠ s in haze.f, Boxed (h.tune c d s) M :=
  let ⟨_,hc⟩ := hc
  let ⟨_,hd⟩ := hd
  ⟨_,hc.boxed hd⟩

abbrev song (c : Chord p A) : Strings p A := fun s => (c s).reed

variable (h)

structure Ballad (c : Chord p A) (r : Strings p A) : Prop where
  sound : h.Sound c
  echoes : ∀ᶠ s in haze.f, (c s).Resonates (r s)

omit [LMS.RevalueAPI] in
lemma ballad_silent (A : Row B.R.Bs) :
    h.Ballad (silent p A) (song (silent p A)) :=
  ⟨⟨0,h.tight_silent _⟩, .of_forall fun _ =>
    ⟨⟨A.obj.2, fun _ _ _ => rfl⟩,⟨A.obj.2, fun _ _ _ => rfl⟩⟩⟩

variable {h}

omit [LMS.RevalueAPI] in
lemma Sound.song (hc : h.Sound c) : h.Ballad c (song c) :=
  ⟨hc, let ⟨_,hc⟩ := hc
       hc.mono fun _ hs => ⟨⟨hs.1, fun _ _ _ => rfl⟩, ⟨hs.1, fun _ _ _ => rfl⟩⟩⟩

namespace Ballad

open Analysis.Langlands Probability.Langlands

omit [LMS.RevalueAPI] in
lemma whole (hr : h.Ballad c r) : h.Whole r :=
  hr.echoes.mono fun _ hs => ⟨hs.rings.ok, hs.hears.ok⟩

variable [Nontrivial N] [BFSingAPI (B.prime p).Tors] (cal : h.Harmonious)
include cal

lemma val_eq (hr : h.Ballad c r) (ht : h.Ballad d t) {J z} (hJ : 0 < J) (hz : 0 < z)
    (tend : Tendsto (fun s => thermalZ (h.tune c d s) J) haze.f (𝓝 z)) :
    (h.string L r).val (aid _) (h.string L t) J = ↑(J * Real.log (A.dim * z)) := by
  rw [hr.whole.val L ht.whole hJ]
  have tlog := ((tend.const_mul A.dim).log (mul_pos A.dim_pos hz).ne').const_mul J
  apply tendsto_nhds_unique (nlim.tendsto ..)
  apply (EReal.tendsto_coe.mpr tlog).congr'
  obtain ⟨M,b⟩ := hr.sound.boxed ht.sound
  filter_upwards [b,hr.echoes,ht.echoes] with s b hr ht
  erw [normalized, cal.through s hr.rings.ok ht.hears.ok _ hJ.le,
    breath_crate (A := A.asB) _ _ _ hr.rings ht.hears, b.thermal_smul A.dim_pos hJ,
    ← WithBot.coe_mul, wExtend_coe, ← EReal.coe_mul, inv_mul_cancel_left₀ (scale_pos s).ne']
  simp


lemma law (hr : h.Ballad c r) (ht : h.Ballad d t) {J} (hJ : 0 < J) :
    ∃ z > 0, Tendsto (fun s => thermalZ (h.tune c d s) J) haze.f (𝓝 z) ∧
      (h.string L r).val (aid _) (h.string L t) J = ↑(J * Real.log (A.dim * z)) := by
  obtain ⟨M,b⟩ := hr.sound.boxed ht.sound
  obtain ⟨z,hz,tz⟩ := span_limit haze _ (b.mono fun _ hb => hb.heat hJ)
  have p := (Real.exp_pos _).trans_le hz.1
  exact ⟨_,p,tz,hr.val_eq L cal ht hJ p tz⟩

lemma finite (hr : h.Ballad c r) (ht : h.Ballad d t) {J} (hJ : 0 < J) :
    (h.string L r).val (aid _) (h.string L t) J < ⊤ := by
  obtain ⟨_,_,_,e⟩ := hr.law L cal ht hJ
  rw [e]
  exact EReal.coe_lt_top _

lemma admissible (hr : h.Ballad c r) : (h.string L r).Admissible where
  good := hr.whole.good L
  lower hJ := by rw [← h.string_zero]; exact hr.finite L cal (h.ballad_silent _) hJ
  upper hJ := by rw [← h.string_zero]; exact (h.ballad_silent _).finite L cal hr hJ
  partner J hJ := by
    rw [hr.val_eq L cal hr hJ zero_lt_one
      (by simp [tune, thermalZ]), mul_one, expAt.coe, mul_div_cancel_left₀ _ hJ.ne',
      Real.exp_log A.dim_pos]
    rfl

end Ballad
end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

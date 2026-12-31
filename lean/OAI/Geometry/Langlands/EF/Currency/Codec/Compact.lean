module

import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.NatCard
public import OAI.Geometry.Langlands.EF.Currency.Parallel
public import OAI.Geometry.Langlands.EF.Compactor
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.Rewire.Repack
public import OAI.Geometry.Langlands.EF.CurrencyVolume

/-!
Packing slot payloads using unordered compaction.
Carry ganged metadata, use it to mark slot prefixes, and compact all marked
bits to the front. Thus for tickets that fit, we can resize and recover.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

namespace Codec

variable {r k m : ℕ}
    (e : Fin (r*k) ≃ Fin r × Fin k)
    (len : BitVec m → ℕ)

private def mask (μ : MetaRows r m) : Slot (r*k) :=
  fun i => decide ((e i).2.val < len (μ (e i).1))

private lemma tc_mask : TC (r*k * lookBit m) (mask e len) := by
  rw [← congrArg (· * lookBit m) (Nat.card_fin (r*k))]
  refine tc_family (fun i => ?_)
  simpa only [mask, width_bool, width_bitVec, one_mul] using tc_pre
    (tc_lookup (fun x => decide ((e i).2.val < len x))) (.eval (A := fun _ => BitVec m) (e i).1)

private lemma marked (μ : MetaRows r m) :
    Nat.card {i // mask e len μ i = true} ≤ ∑ᶠ i, len (μ i) := by
  have h i (hi : mask e len μ i = true) : (e i).2.val < len (μ (e i).1) :=
    of_decide_eq_true hi
  let f : {i // mask e len μ i = true} → (Σ i, Fin (len (μ i))) :=
    fun i => ⟨(e i).1, (e i).2.val, h i i.2⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (e.injective (Prod.ext (congrArg Sigma.fst eq)
      (Fin.ext (congrArg (fun x => x.2.val) eq))))
  simpa only [Nat.card_sigma, Nat.card_fin, finsum_eq_sum_of_fintype] using
    Nat.card_le_card_of_injective _ inj

private def flat : (Fin r → Slot k) ≃ Slot (r*k) where
  toFun y i := y (e i).1 (e i).2
  invFun z a b := z (e.symm (a,b))
  left_inv _ := funext fun a => funext fun b => by simp
  right_inv _ := funext fun i => by simp

private lemma rewire_flat : Rewire (flat e) :=
  .pi fun i => (.comp (.eval (e i).2) (.eval (e i).1))

private lemma rewire_unflat : Rewire (flat e).symm :=
  .pi fun a => .pi fun b => .eval (e.symm (a,b))

def pace (p : Compactor) (k m : ℕ) : ℕ := (3*p.c + lookBit m) * k

private lemma bound (p : Compactor) {d : ℕ} (hd : 0 < d) (h : r*k ≤ 2^d) :
    0 + (p.c * (r*k) * (width Bool + Nat.clog 2 (r*k) + 1)
      + (r*k * lookBit m + 0)) ≤ pace p k m * (r*d) := by
  rw [zero_add, add_zero, width_bool]
  have : 1 + Nat.clog 2 (r*k) + 1 ≤ 3*d := by
    have := Nat.clog_le_of_le_pow h
    omega
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ this)
    (Nat.le_mul_of_pos_right _ hd)).trans ?_
  unfold pace
  exact le_of_eq (by ring)

lemma exists_codec (p : Compactor) {w d : ℕ} (hw : r*m ≤ w) (hd : 0 < d)
    (h : r*k ≤ 2^d) :
    ∃ cod : Codec len r k w,
      TC (pace p k m * (r*d)) cod.pack ∧ TC (pace p k m * (r*d)) cod.unpack := by
  obtain ⟨e⟩ : Nonempty (Fin (r*k) ≃ Fin r × Fin k) :=
    Finite.card_eq.mp (by simp)
  let t := w-r*m
  obtain ⟨f, hf, hf'⟩ := Rewire.exists_equiv
    (α := MetaRows r m × Slot t) (β := Slot w) (by simp [t, Nat.add_sub_cancel' hw])
  let π (μ) := p.perm (mask e len μ)
  let compact μ y := flat e y ∘ π μ
  let pack (x : Contents r m k) := f (x.1, resize t (compact x.1 x.2))
  let unpack (z : MetaRows r m × Slot t) : Contents r m k :=
    (z.1, (flat e).symm (resize (r*k) z.2 ∘ (π z.1).symm))
  refine ⟨⟨pack, fun z => unpack (f.symm z), ?_⟩, ?_, ?_⟩
  · intro μ y fit pad
    have ok : Padded t (compact μ y) := by
      intro i hi
      apply pad (e (π μ i)).1 (e (π μ i)).2
      by_contra! hn
      have few := (p.spec _ _).mp
        (show mask e len μ (π μ i) = true from decide_eq_true hn)
      have := marked e len μ
      omega
    simp [pack, unpack, resize_resize ok]
    simp [compact, Function.comp_def]
  · refine (tc_post hf (.pair .fst ?_)).mono (bound p hd h)
    exact tc_post rewire_resize ((p.tc_pull _ Bool).comp
      (.pair (tc_pre (tc_mask e len) .fst) (.rewire ((rewire_flat e).comp .snd))))
  · refine tc_pre (f := unpack) ?_ hf'
    refine (TC.pair .fst ?_).mono (bound p hd h)
    exact tc_post (rewire_unflat e) ((p.tc_push _ Bool).comp
      (.pair (tc_pre (tc_mask e len) .fst) (.rewire (rewire_resize.comp .snd))))

end Codec

end OAI.Geometry.Langlands.EF.Currency

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Ballad

/-! Using a subslot as prelude. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

variable {t} {I K : Box L}

abbrev pad (t : Cable B L) (I K) := (t.resG I K 0).range

namespace Chords

variable (h : t.Chords) (m : K ≤ I)
include h m

lemma res0 : (t.resG I K 0).Monic := by
  have a := (t.access K (t.mass_pos K).le).monic.seq (t.inject K le_rfl)
  change (t.signal K _).Monic at a
  rw [← t.signal_res h m (t.mass_pos K).le] at a
  exact Mor.Monic.of_seq a

lemma pad_size : rk (t.pad I K) = t.c * t.mass K :=
  (by rw [pad,←Mor.push_top,kept (h.res0 m),Sb.rk_top]
      exact t.law.rank _ le_rfl)

lemma more {J} (b : J ≤ K) : t.pad I J ≤ t.pad I K := by
  have j := (t.access I (t.mass_pos I).le).monic.seq (t.inject I le_rfl)
  have a : t.resG I J 0 = t.resG K J 0 ≫ₐ t.resG I K 0 := by
    change (t.signal I _).Monic at j
    rw [←j.cancel,t.signal_res h (b.trans m) (t.mass_pos I).le,Mor.seq_assoc,
      t.signal_res h m (t.mass_pos I).le,t.signal_res h b (t.mass_pos I).le]
  rw [pad,a,Mor.range_seq,pad,←Mor.push_top (t.resG I K 0)]
  exact Mor.push_mono _ le_top

omit m in
lemma full : t.pad I I = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [h.pad_size le_rfl,Sb.rk_top]; exact (t.law.rank I le_rfl).le)

variable [Venue B]

lemma chord_note {F : t.Tune} {z} (s : Melodic F z) (a) :
    rk (slotNote F I a ⊓ t.pad I K) = t.mass K * rate (play F) a := by
  have b : (t.resG I K 0).pull (slotNote F I a) = slotNote F K a := by
    refine le_antisymm (le_iInf₂ fun w p => ?_)
      (Mor.push_le_iff.mp (resonance_sub h _ m _))
    rw [←t.signal_res h m p,Mor.seq_pull]
    exact Mor.pull_mono _ (resonates _ _ _ p)
  rw [pad, ← Mor.push_pull, b, kept (h.res0 m), s.slot_size]

omit m in
lemma amp {E} (e : Toric.Alive E) : (t.amp e).Chords := by
  intro I K m w p
  rw [amp_resG,amp_resG,amp_lft,amp_lft,tMap_seq_tMap,tMap_seq_tMap,h m p]

end Chords

variable [Venue B] {E U : B.R.Bundle}

lemma amp_pad (e : Toric.Alive E) :
    ambL (t.S I 0) E (t.pad I K) = (t.amp e).pad I K := by
  rw [pad,pad,amp_resG,ambL_eq,Mor.range_tensor, Mor.range_aid]

namespace Trio

variable {ι : Type} [Fintype ι] {k : Keys t ι}
    (r : Trio k E U)

omit [Fintype ι] in
lemma zero_pre : r.Prelude I ⊥ 0 where
  holds _ := Shutter.keeps_bot _
  price i := by simp [beat]
  loud a := by simp [up]
  lift a := by simp [up]

lemma pad_pre (h : t.Chords) (m : K ≤ I) : r.Prelude I (t.pad I K) (t.mass K) := by
  let S i := (t.resG I K 0).push (k.cell K 0 i)
  have p i : S i ≤ k.cell I 0 i := k.rules.sub _ m le_rfl
  have eq : t.pad I K = ⨆ i, S i := by
    rw [pad, ← Mor.push_top]
    refine le_antisymm (Mor.push_le_iff.mpr ?_)
      (iSup_le fun _ => Mor.push_mono _ le_top)
    exact (k.shade K 0).full.ge.trans
      (iSup_le fun i => Mor.push_le_iff.mp (le_iSup S i))
  constructor
  · rw [eq]
    exact (k.shade I 0).holds_iSup p
  · intro i
    rw [beat,inf_comm,eq,(k.shade I 0).piece p,kept (h.res0 m),k.rules.share,t.law.rank K le_rfl]
    ring
  · intro a
    rw [up,amp_pad r.range.alive]
    exact (h.amp _).chord_note m r.range.song _
  · intro a
    rw [up,amp_pad r.range.alive]
    exact (h.amp _).chord_note m (r.high.cyl r.live).song _

lemma cycle {N : ℕ} (n : 0 < N)
    (j : r.Fitting)
    (V : (r.t'.S I 0).Cut)
    (y : ℕ → (t.S I 0).Cut)
    (first : y 0 = ⊥) (last : y N = ⊤)
    (step : ∀ i < N, y i ≤ y (i+1))
    (val : ∀ i ≤ N, r.Prelude I (y i) (t.mass I * i / N))
    (pct : ℕ → ℝ)
    (ok : ∀ i < N, ∃ K, r.Verse I V (y (i+1)) K (pct i)) :
    r.Done I V ((∑ i ∈ Finset.range N, pct i)/N) := by
  have h := chain y (fun _ => t.mass I/N) (fun i => t.mass I/N*pct i)
    (r:=r) (V:=V) (N:=N) (fun i l => by
      obtain ⟨_,v⟩ := ok i l
      have h := stanza j v (val i l.le) (val (i+1) l) (step i l)
      rwa [Nat.cast_add,Nat.cast_one, mul_add, mul_one,add_div,add_sub_cancel_left] at h)
  have hn : (N : ℝ) ≠ 0 := by positivity
  rwa [first,last,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ hn, ← Finset.mul_sum, div_mul_eq_mul_div,mul_div_assoc] at h

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio

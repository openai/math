module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stamps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TrustShort
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTrim

/-!
# Erasure theorem

Rectangular detection for any compatible system of operators
on coin-pair slots. Short tests via signed degree erasure: each short seam
is a difference of two positive short seams; apply one-step transfer twice.
Conclude by stasis.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-!
# Dominating a short seam by an effective short seam

We only need this in packet geometry. Use the trimmed veil.
-/

section

open Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] {I : ℕ → Type}

theorem HS.Short.dominant (P : Packets K) {x : HS I K} (h : x.Short) :
    ∃ y, 0 ≤ y ∧ x ≤ y ∧ y.Short := by
  obtain ⟨t,ht,b⟩ := h.box
  have good : SeamFit (fun n i => P.veil.trim (reps t n i)) :=
    ⟨fun j => (RowQP.const (Seam.tariff j * P.veil.weight j)).of_abs_le (by
      filter_upwards with n i
      rw [abs_of_nonneg (Seam.weight_nonneg ..)]
      exact Seam.weight_trim ..),
      _, Eventually.of_forall fun n i => P.veil_level.trim _⟩
  have sb : (mk _ good).Short := by
    apply InBox.short (t := t + HT.const I 1)
    ultra [ht] with n ht i
    exact Seam.trim_box _ (ht i)
  refine ⟨x.weight 0 • mk _ good, ?_, ?_, sb.smul _⟩
  · ultra [ht] with n ht i
    exact smul_nonneg (Seam.weight_nonneg ..) (Seam.trim_nonneg P.veil_nonneg (ht i))
  · ultra [ht,b] with n ht b i z
    by_cases hz : reps x n i z = 0
    · rw [hz]
      exact mul_nonneg (Seam.weight_nonneg ..) (Seam.trim_nonneg P.veil_nonneg (ht i) z)
    · rw [Seam.smul_apply, Seam.trim_eq _ (b i z hz)]
      exact P.le_veil _ z

end

namespace Fabric

variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
local notation "D" => HD I K
variable {F : Fabric R (HD I K)} {t : Bed (HP I K) (HS I K) (HB I)}
  {C : Type} {p : C → HP I K} {x y : ℕ}

theorem erase (P : Packets K)
    (h : F.Loom t (hRoad I K)) (b : F.Bounds t (hRoad I K))
    (l : F.Loupe) (stasis : F.TrustShort)
    (post : Stamps t p)
    (relay : ∀ (r : Pair) (u : HS I K), u.Short → 0 ≤ u →
      ∀ c, ∃ g, F.Relay (mark r.j (p c)) (stitch r u) (mark r.i (p g)))
    (ne : x ≠ y)
    (σ : F.StampOp p x y) (m : σ.Melts)
    (z : ∀ q, σ.Quiet (rect q)) : ∀ a b, σ a b = 0 := by
  suffices van : ∀ s : Pair →₀ HS I K, (∀ r, (s r).Short) →
      ∀ d : D, d.2 = s → σ.Quiet d by
    intro a c
    let f (i : ℕ) := p (if i = y then c else a)
    have forest := Forest.marks (hRoad I K) (T:={x,y}) (p:=f) (fun _ _ => post.nonneg _)
    simp [f,ne] at forest
    exact stasis (mark_nonneg.mpr (post.nonneg a)) (mark_nonneg.mpr (post.nonneg c))
      (h.reg forest) _ (fun d hd => van _ hd d rfl a c)
  intro s
  induction s using Finsupp.induction with
  | zero =>
    rintro _ ⟨q,s⟩ hs
    obtain rfl : s = 0 := hs
    exact z q
  | @single_add r u s hr _ ih =>
    intro hs d hd
    have sr := Finsupp.notMem_support_iff.mp hr
    have ux : u.Short := by simpa [sr] using hs r
    have sx (i) : (s i).Short := by
      by_cases hi : r = i
      · subst i; simp [sr]
      simpa [hi] using hs i
    obtain ⟨v,v0,uv,vx⟩ := ux.dominant P
    refine StampOp.mend h post m r.ne
      (relay r _ (vx.sub ux) (sub_nonneg.mpr uv)) (fun _ => Or.inl ?_) b l ne
    refine StampOp.mend h post m r.ne (relay r _ vx v0) (fun g => Or.inr ?_) b l ne
    refine ih sx _ ?_
    simp only [Prod.snd_add, Prod.snd_sub, stitch_snd, mark_snd,
      hd, Finsupp.single_sub]
    abel

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

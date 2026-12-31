module

public import OAI.NumberTheory.Langlands.Bose.ReadLaw.WindowReads
public import OAI.NumberTheory.Langlands.Bose.Energy
public import OAI.NumberTheory.Langlands.Bose.Same
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Sensor displays

A label at a polygon, with window upgrades for a finite family of
readings. Rules for reading the upgrades, and for installing
this entire display if one can already read that much.

In particular, readings close at the upgrade precision are
interchangeable when protected by taps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Bose
open Tensor

variable {K L A ι : Type} [Field K] [Finite A] [Fintype ι]

def display (b : ℝ) (e : L → A) (B : Body) (f : ι → ℂ → ℝ)
    (y : ι → L → K) : Sheet Space (L → K) :=
  labels B.base e * ∏ i, window b B (fun z => B z + f i z) (y i)

namespace ReadLaw

variable {p : Price Space K} {τ b} {s : Back Space K (L → K)}
  (H : ReadLaw p τ b s) {x : Sheet Space (L → K)}

include H

lemma display_labels (e : L → A) (B : Body) (f : ι → ℂ → ℝ) (y : ι → L → K) :
    Free p s (display b e B f y) (labels B.base e) :=
  (H.labels_self _ _).right _

variable [ChordAPI] {f : ι → ℂ → ℝ}
  (hf : ∀ i, ∃ a c, Band a c (f i))

include hf

lemma display_del (e : L → A) (B : Body) (y : ι → L → K) :
    Under p s 1 (display b e B f y) := by
  refine (H.labels_del _ _).del_mul (.del_finset_prod fun i _ => ?_)
  obtain ⟨_,_,h⟩ := hf i
  exact H.window_del (h.inBand _) _

variable {B : Body} {e : L → A} {y : ι → L → K}

lemma display_free (hl : Free p s x (labels B.base e))
    (hy : ∀ i, Reads p b s x (y i) (fun z => B z.snd + f i z.snd)) :
    Free p s x (display b e B f y) := by
  refine hl.mul (.finset_prod fun i _ => ?_)
  obtain ⟨_,_,h⟩ := hf i
  exact H.window_free (h.inBand _) (hy i)

lemma display_read (B : Body) (i : ι)
    (hy : ∀ l l', e l = e l' → y i l = y i l') (h : ∀ l, τ.abs (y i l) ≤ 1) :
    Reads p b s (display b e B f y) (y i) (fun z => B z.snd + f i z.snd) := by
  classical
  obtain ⟨_,_,g⟩ := hf i
  rw [display, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  exact (H.window_read (g.inBand _) (H.labels_base_read (H.labels_self _ _) _ hy h)).right _

variable [Finite L]

lemma display_read_id (B : Body) (i : ι) (h : ∀ l, τ.abs (y i l) ≤ 1) :
    Reads p b s (display b id B f y) (y i) (fun z => B z.snd + f i z.snd) :=
  H.display_read hf B i (fun _ _ => congrArg (y i)) h

lemma display_close (B : Body) {d : ℝ} (hd : ∀ i z, f i z ≤ d)
    (hy : ∀ i l, τ.abs (y i l) ≤ 1) {u : ι → L → K}
    (h : ∀ i l, τ.charge (u i l - y i l) ≤ ↑(-d/b)) :
    Free p s (display b id B f y) (display b id B f u) := by
  have lab := H.display_labels id B f y
  refine H.display_free hf lab ?_
  intro i
  have v := H.display_read_id hf B i (hy i)
  have r := H.labels_base_read_d lab (u i - y i) (fun _ _ => congrArg _) d (h i)
  rw [← sub_add_cancel (u i) (y i)]
  exact H.add' (H.mono r v.pl (fun z => add_le_add le_rfl (hd i _))) v

end ReadLaw

lemma display_same [ReadAPI] [ChordAPI] [Finite L] {p : Price Space K} {τ b}
    (hp : p.MetricLaw τ) (hs : τ.side = 0) (hb : 0 < b)
    (B : Body) {f : ι → ℂ → ℝ} (hf : ∀ i, ∃ a c, Band a c (f i))
    {d : ℝ} (hd : ∀ i z, f i z ≤ d) {y u : ι → L → K}
    (hy : ∀ i l, τ.abs (y i l) ≤ 1) (hu : ∀ i l, τ.abs (u i l) ≤ 1)
    (h : ∀ i l, τ.charge (y i l - u i l) ≤ ↑(-d/b)) :
    Same p (display b id B f y) (display b id B f u) := by
  refine Same.of_free fun s => ?_
  have H := ReadAPI.law hp hs hb s
  refine ⟨H.display_close hf B hd hy ?_, H.display_close hf B hd hu h,
    H.display_del hf _ _ _, H.display_del hf _ _ _⟩
  intro i l
  rw [← neg_sub, Tariff.charge_neg]
  exact h i l

end OAI.NumberTheory.Langlands.Bose

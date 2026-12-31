module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Ink

import OAI.Probability.Langlands.Cov.LDL
import OAI.Probability.Langlands.Cov.Topology

/-!
# Glaze: matching formal word entries to complex entries

This narrow specification suffices for all compact and long motions
we actually want to transfer (as opposed to the auxiliary far groups).
A glaze will be given by admissible gates of the noise palette; the
soft matching property we require here is much less than palette
error bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Grant Probability.Langlands.Cov
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

namespace Cloth

open Probability.Langlands

/-- Admissible entries on marker stacks. -/
abbrev Glaze (R J : Type) (W : ℕ → Type) :=
  (k : ℕ) → Marker R J → Marker R J → W k → ℂ → Prop

variable {R J : Type} {n : R → ℕ} [∀ r, NeZero (n r)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}
    {c : Cloth g (Tag.shape (J := J) n) W}
    {m u z : Type} [Fintype m] [Fintype u] [Fintype z]
    {Ω : Type} {p : Run Ω}
    {d w : Fogs g p} {b : Grant p}

/-- A word matrix and a complex matrix match entrywise, eventually. -/
def Dots (f : Glaze R J W) (p : Run Ω)
    (S : Stack (Marker.shape (J := J) n) m) (T : Stack (Marker.shape (J := J) n) u)
    (B : ∀ i, Matrix u m (W (p.k i))) (D : Ω → Matrix u m ℂ) : Prop :=
  ∀ᶠ i in p.f, ∀ s t, f (p.k i) (S.tag s) (T.tag t) (B i t s) (D i t s)

/-- Ideal state of the fringed layout. -/
abbrev prime (c : Cloth g (Tag.shape (J := J) n) W)
    (S : Stack (Marker.shape (J := J) n) m) := c.ideal S.fringe

structure Glazed (c : Cloth g (Tag.shape (J := J) n) W) (f : Glaze R J W) : Prop where
  zero : ∀ᶠ k in home.f, ∀ a b, f k a b 0 0
  neg : ∀ᶠ k in home.f, ∀ a b x y, f k a b x y → f k a b (-x) (-y)
  soft {Ω : Type} {p : Run Ω}
      {m u : Type} [Fintype m] [Fintype u] [DecidableEq m] [DecidableEq u]
      (S T B) {D : Ω → Matrix u m ℂ} (h : Dots f p (n := n) S T B D)
      {D₀} (hd : Tendsto D p.f (𝓝 D₀))
      {Q P} (q : Hue Q) (r : Hue P)
      (e : Tendsto (fun i => dist (lower (D i) • Q (p.k i)) (P (p.k i))) p.f (𝓝 0)) :
    Tendsto (fun i =>
      dist (push (Strip.shear (B i)) (c.prime (S.sum T) (p.k i) (Q (p.k i))))
        (c.prime (S.sum T) (p.k i) (P (p.k i)))) p.f (𝓝 0)

/-- Posted shear between marker stacks. An accompanying formal gate
witnesses both its declared complex effect and payment. -/
def Touched (c : Cloth g (Tag.shape (J := J) n) W) (f : Glaze R J W)
    (d : Fogs g p) (b : Grant p)
    (S : Stack (Marker.shape (J := J) n) m) (T : Stack (Marker.shape (J := J) n) u)
    (A : ∀ i, Matrix u m (W (p.k i))) (D : Ω → Matrix u m ℂ) :=
  ∃ B, c.Inks d b S T A B ∧ Dots f p S T B D

variable {S : Stack (Marker.shape (J := J) n) m} {T : Stack (Marker.shape (J := J) n) u}
    {f : Glaze R J W} {A : ∀ i, Matrix u m (W (p.k i))} {D : Ω → Matrix u m ℂ}

lemma Touched.zero (F : c.Glazed f) :
    c.Touched f d b S T (fun _ => 0) (fun _ => 0) :=
  ⟨_,.zero,(p.tendsto.eventually F.zero).mono fun _ h _ _ => h ..⟩

lemma Touched.neg (F : c.Glazed f) (h : c.Touched f d b S T A D) :
    c.Touched f d b S T (fun i => -A i) (fun i => -D i) := by
  obtain ⟨_,k,a⟩ := h
  refine ⟨_,k.neg,?_⟩
  filter_upwards [a,p.tendsto.eventually F.neg] with i a g
  exact fun s t => g _ _ _ _ (a s t)

lemma Touched.flank {U : Stack (Marker.shape (J := J) n) z} {C E}
    (h : c.Touched f d b S T A D) (h' : c.Touched f d b U T C E) :
    c.Touched f d b (S.sum U) T (fun i => flank (A i) (C i)) (fun i => flank (D i) (E i)) := by
  obtain ⟨_,k,a⟩ := h
  obtain ⟨_,k',a'⟩ := h'
  refine ⟨_,k.flank k',?_⟩
  filter_upwards [a,a'] with i h h'
  rw [Stack.tag_sum]
  rintro (s|s) t
  · exact h s t
  · exact h' s t

lemma Touched.less {q : Grant p} (h : c.Touched f d b S T A D) (l : b ≤ q) :
    c.Touched f d q S T A D := let ⟨_,k,a⟩ := h; ⟨_,k.less l,a⟩

lemma Touched.clear (h : c.Touched f (clear g p) b S T A D) :
    c.Touched f d b S T A D := let ⟨_,k,a⟩ := h; ⟨_,k.clear,a⟩

variable [DecidableEq m] [DecidableEq u]
    (H : c.Law) (F : c.Glazed f) {M : Matrix u m ℂ}
include F

lemma Law.motion (s : Scene d w) (hb : vanishing p ≤ b)
    (h : c.Touched f d b S T A D) (hd : Tendsto D p.f (𝓝 M))
    {Q P} (q : Hue Q) (r : Hue P)
    (e : Tendsto (fun i => dist (lower (D i) • Q (p.k i)) (P (p.k i))) p.f (𝓝 0)) :
    b.Pays fun i =>
      (w i).gap (push (Strip.shear (A i)) (H.shuttle (p.k i) (S.sum T) (Q (p.k i))))
        (H.shuttle (p.k i) (S.sum T) (P (p.k i))) := by
  obtain ⟨B,k,a⟩ := h
  have z : Spun c _ w _ _ _ := H.spun_fringe s (fun _ z => hb (small_vanishing z)) k
  exact z (Q := Q) (R := P) q r (hb (pays_vanishing (F.soft S T B a hd q r e)))


lemma Law.binds (h : c.Touched f (clear g p) (vanishing p) S T A D)
    (hd : Tendsto D p.f (𝓝 M)) :
    Binds p.f (fun i => H.shuttle (p.k i)) S T A M := by
  intro Q
  have r : Tendsto (fun i => lower (D i) • Q) p.f (𝓝 (lower M • Q)) :=
    ((continuous_lower.tendsto _).comp hd).smul tendsto_const_nhds
  have z := H.motion F clear_scene (fun _ t => t) h hd
    (Tame.const Q) (Tame.const (lower M • Q)) (Cov.tendsto_iff_dist.mp r)
  exact z.limit (.of_forall fun _ => Fog.nonneg ..)
end Cloth

end OAI.NumberTheory.Langlands.BlochKato.Cal

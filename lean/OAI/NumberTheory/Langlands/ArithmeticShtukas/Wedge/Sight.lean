module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Recorder

/-!
# Sight comparisons

On a master "salon", an additive category A of visible things,
we have various realizations (called sights here). This file packages
the three mesh weight comparisons around sights. They amount to
transactions certified by geometry of these additive functors.

* Thin = raw finite tests
* Weave = observation filtered by clones of a smaller observation
* Cross = observations at crossing widths

All use normalized sights (per unit width), not an absolute unit. The
witnesses of exact sequences use relative units. For Weave we give
a variant of the Award induction where we need not price intermediate
observations, using cuts in both directions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open scoped Ac
open LatticeModifications

/-- One observation. Usually many `Sight`s of a common salon A. -/
structure Sight (A : Ac) where
  H : Heart
  read : AF A H.C

namespace Sight

variable {A : Ac}

/-- Change coefficients and length scale. -/
def Cast (v : Sight A) (K : Heart) (F : AF A K.C) (r : ℝ) : Prop :=
  0 < r ∧ ∃ G : AF v.H.C K.C, G.Scales r ∧ Nonempty (AI (v.read.seq G) F)

/-- Finite tests for convex comparison. -/
def Thin (v : Sight A) {I : Type*} (p : I → Sight A) : Prop :=
  ∀ (L : Type) [Finite L] (l : (L → ℝ) →ₗ[ℝ] ℝ)
    (S T : L → A) (f : ∀ j, Mor (S j) (T j)) (b : ℝ),
    l (fun j => (len v.H.C).rk (v.read.map (f j))) < b →
    ∃ i, l (fun j => (len (p i).H.C).rk ((p i).read.map (f j))) < b

def Cut {B : Ac} [Abel B] (F G H : AF A B) : Prop :=
  ∃ (f : AT F G) (g : AT G H), ∀ X, ShortExactA (f.app X) (g.app X)

/-- The observation `v` is a number of repeats of observation `e`. -/
def Weave (v e : Sight A) : Prop :=
  ∃ (K : Heart) (F : ℕ → AF A K.C) (n : ℕ) (r : ℝ),
    e.Cast K (F 0) r ∧
    v.Cast K (F n) ((n + 1 : ℝ) * r) ∧
    ∀ i < n, Cut (F i) (F (i+1)) (F 0) ∧ Cut (F 0) (F (i+1)) (F i)

/-- Four observations (in compatible specified width units) linked
by a chain of two crossings. -/
def Cross (v w b e : Sight A) (r s t u : ℝ) : Prop :=
  ∃ (K : Heart) (F G H R : AF A K.C),
    v.Cast K F r ∧ w.Cast K G s ∧ b.Cast K H t ∧ e.Cast K R u ∧
    ∃ (f : AT F G) (g : AT G H) (h : AT H R),
      ∀ X, ShortExactA (f.app X ≫ₐ g.app X) (h.app X)

end Sight

/-- The Award comparison without requiring rewards on intermediate pieces. -/
lemma Awards.repeatEnds {A : Ac} [Abel A] {k c : ℝ} {p : A → Weight → Prop}
    (h : Awards k c p) (b : ℕ → A) (n : ℕ) {x y : Weight}
    (p0 : p (b 0) x) (pn : p (b n) y)
    (step : ∀ i < n, ∃ f : Mor (b i) (b (i+1)), ∃ g : Mor (b (i+1)) (b 0),
      ShortExactA f g)
    (reverse : ∀ i < n, ∃ f : Mor (b 0) (b (i+1)), ∃ g : Mor (b (i+1)) (b i),
      ShortExactA f g) :
    Coarser k y ((n + 1 : ℝ) • x) := by
  classical
  have aux : ∀ i, ∃ z, i ≤ n → p (b i) z := by
    intro i
    by_cases g : i ≤ n; swap
    · exact ⟨x, fun hi => (g hi).elim⟩
    induction g using Nat.decreasingInduction with
    | self => exact ⟨y, fun _ => pn⟩
    | @of_succ i hi ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨_, _, s⟩ := reverse i hi
      obtain ⟨z, hz, _⟩ := h.step s p0 (hw hi)
      exact ⟨z, fun _ => hz⟩
  choose z hz using aux
  rw [h.unique pn (hz _ le_rfl), h.unique p0 (hz _ (Nat.zero_le _))]
  exact h.repeat_coarser n b z hz step

namespace Recorder

variable {Q : Ac.Quiver.{0}} {r : Recorder Q} {A : Ac} {X : Q.cat A}

/-- Reward on observing the master diagram `X`. -/
def Pays (r : Recorder Q) (X : Q.cat A) (v : Sight A) : Weight → Prop :=
  r.has v.H (Q.map v.read X)

variable {k c : ℝ} (ok : r.OK k c) {v w b e : Sight A} {x y z q : Weight}
include ok

lemma OK.cast (h : r.Pays X v x) {K : Heart} {F : AF A K.C} {s : ℝ}
    (f : v.Cast K F s) :
    r.has K (Q.map F X) (s • x) := by
  obtain ⟨pos, G, g, ⟨a⟩⟩ := f
  exact ok.iso (ok.move h g pos) (Q.iso (fun _ => a.app _) fun _ => (a.natural _).symm)

lemma OK.thin {I : Type*} {p : I → Sight A} {m : I → Weight}
    (h : r.Pays X v x) (hp : ∀ i, r.Pays X (p i) (m i)) (thin : v.Thin p) :
    Blended m x :=
  ok.contrast X h hp thin

lemma OK.cross {s t u d : ℝ}
    (hv : r.Pays X v x) (hw : r.Pays X w y) (hb : r.Pays X b z) (he : r.Pays X e q)
    (cross : v.Cross w b e s t u d) :
    Threads c (s • x) (t • y) (u • z) (d • q) := by
  obtain ⟨K, F, G, H, R, i, j, k, l, f, g, h, step⟩ := cross
  exact ok.threads X (ok.cast hv i) (ok.cast hw j) (ok.cast hb k) (ok.cast he l) f g h
    (fun _ => step _)

lemma OK.weave (hv : r.Pays X v x) (he : r.Pays X e y) (weave : v.Weave e) :
    Coarser k x y := by
  obtain ⟨K, F, n, d, a, b, step⟩ := weave
  have seq {S T U : AF A K.C} (g : Sight.Cut S T U) :
      ∃ (f : Mor (Q.map S X) (Q.map T X)) (q : Mor (Q.map T X) (Q.map U X)),
        ShortExactA f q := by
    obtain ⟨p, q, w⟩ := g
    exact ⟨component X p, component X q, Q.short_iff.mpr fun _ => w _⟩
  have h := (ok.awards K).repeatEnds (fun i => Q.map (F i) X) n
    (ok.cast he a) (ok.cast hv b)
    (fun _ hi => seq (step _ hi).1) (fun _ hi => seq (step _ hi).2)
  rw [smul_smul] at h
  simpa only [smul_smul, inv_mul_cancel₀ b.1.ne', one_smul] using
    h.scale (inv_nonneg.mpr b.1.le)

end Recorder
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

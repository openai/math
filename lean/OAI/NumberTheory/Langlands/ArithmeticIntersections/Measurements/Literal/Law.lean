module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law

/-!
# Literal price laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Erasure)
open Tensor (Format)

variable {s : Scale} {N : Type}

def Bundle.On (A : Bundle s) (w : Finset (Book N)) : Prop :=
  ∀ i, (0, A.time i) ∈ w

/-- Changing times and scores, on a fixed bundle. -/
structure Pose (A : Bundle s) where
  time : A.Slot → ℝ
  scores : ∀ i, Scores (A.wire i)

namespace Pose

variable {A : Bundle s}

abbrev bundle (x : Pose A) := A.place x.time x.scores

abbrev current (A : Bundle s) : Pose A := ⟨A.time, A.scores⟩

/-- Center equals the average. -/
structure Centered {J : Type} (w : J → ℝ) (x : J → Pose A) : Prop where
  time : ∀ i, A.time i = ∑ᶠ j, w j * (x j).time i
  score : ∀ i, ∀ᶠ k in s.U, ∀ a,
    (A.scores i).val k a = ∑ᶠ j, w j * ((x j).scores i).val k a

end Pose

/-- Changing format and scores of tags, on a fixed index type. -/
structure TagPose (T : Tag N) where
  fmt : Format (Book N) T.Val
  score : T.Val → ℝ
  ok : fmt.LocalSum score

namespace TagPose

variable {T : Tag N}

abbrev toTag (x : TagPose T) : Tag N where
  Val := T.Val
  fmt := x.fmt
  score := x.score
  ok := x.ok

abbrev current (T : Tag N) : TagPose T := ⟨T.fmt, T.score, T.ok⟩

abbrev pair {U : Tag N} (x : TagPose T) (y : TagPose U) : TagPose (T ⊗ₜₛ U) where
  fmt := x.fmt.prod y.fmt
  score i := x.score i.1 + y.score i.2
  ok := x.ok.prod y.ok

/-- Joint affine movement of small legs. Supports simultaneous splitting
and merging of sites. Scores in the moving layouts must decompose *already*
on the common format. -/
structure Centered {J : Type} (w : J → ℝ) (x : J → TagPose T) : Prop where
  score : ∀ t, T.score t = ∑ᶠ j, w j * (x j).score t
  sites : ∃ (S : Type) (Q : Format S T.Val) (a : S → Apt N) (z : J → S → Plane),
    (∀ j, Q.LocalSum (x j).score) ∧
    (∀ j, (x j).fmt = Q.map (fun i => (a i).site (z j i))) ∧
    T.fmt = Q.map (fun i => (a i).site (∑ᶠ j, w j • z j i))

end TagPose

variable {F L : Type} [CommRing F] {D : ProbeData.{1}}

namespace Reader

open Classical in
structure Law (r : Reader s F N D) (p : Budget s F) : Prop where
  -- insensitive to representative
  congr : ∀ {A B T L} [Finite L] {f g : Entries F L A B T},
    Valid p A B T f → (∀ l t, ∀ᶠ k in s.U, ∀ b a, f l t k b a = g l t k b a) →
    r.read A B T f = r.read A B T g

  unit : ∀ {L} [Finite L],
    r.read .one .one .one (fun (_ : L) _ _ _ _ => 1) = 1
  zero : ∀ {A B} (T) {L} [Finite L], A.grade = B.grade →
    r.read A B T (fun (_ : L) _ _ _ _ => 0) = ⊥
  tensor : ∀ {A B T C E U L} [Finite L] {f : Entries F L A B T} {g},
    Valid p A B T f → Valid p C E U g →
    r.read (A ⊗ᵦ C) (B ⊗ᵦ E) (T ⊗ₜₛ U)
      (fun l t k b a => f l t.1 k b.1 a.1 * g l t.2 k b.2 a.2) =
    r.read A B T f * r.read C E U g

  pull : ∀ {A B T L M} [Finite L] [Finite M] {f} (g : L → M),
    Valid p A B T f →
    r.read A B T (fun l => f (g l)) = Probe.pull g (r.read A B T f)
  push : ∀ {A B T L M} [Finite L] [Finite M] {f} (g : L → M),
    Valid p A B T f →
    r.read A B T (fun m t k b a => ∑ᶠ l, if g l = m then f l t k b a else 0) =
      Probe.push g (r.read A B T f)

  /-- Contracting the last bundle is free given return witnesses, provided the
  resulting array is itself valid. -/
  feedback : ∀ {A B Z T L} [Finite L] {f} {g : Entries F L A B T},
    Valid p (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T f → Valid p A B T g →
    (∀ l t, Returns p A B Z (f l t)) →
    (∀ l t, ∀ᶠ k in s.U, ∀ b a, g l t k b a = ∑ᶠ z, f l t k (b,z) (a,z)) →
    r.read A B T g ≤ r.read (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T f

  /-- Row restrictions, tag erasures and support score comparison, together.
  `live` must contain any tag supporting pulled entries. The score bound is
  checked only on entries actually passed, can be label by label, and can ignore
  component rows whose literal value is zero. -/
  thin : ∀ {A B T A' B' U L} [Finite L] {f : Entries F L A B T},
    Valid p A B T f → ∀ (i : Route A' A) (j : Route B' B)
    (e : T.Val → Option U.Val) (live : T.Val → Prop),
    Erasure T.fmt U.fmt live e →
    (∀ l t, ∀ᶠ k in s.U, ∀ b a, f l t k (j.row k b) (i.row k a) ≠ 0 → live t) →
    ∀ (c : ℝ),
    (∀ r > c, ∀ l t u, e t = some u → ∀ᶠ k in s.U, ∀ b a,
      f l t k (j.row k b) (i.row k a) ≠ 0 →
      A'.score k a + B'.score k b + U.score u ≤
        A.score k (i.row k a) + B.score k (j.row k b) + T.score t + r) →
    r.read A' B' U
      (fun l u k b a => ∑ᶠ t, if e t = some u then f l t k (j.row k b) (i.row k a) else 0) ≤
      (r.read A B T f).shift c

  instant : ∀ {A B : Bundle s} {I : Type} [Finite I] (x : Book N) (v : I → ℝ)
    (f : I → Block F A B),
    (∀ i, (0, A.time i) = x) → (∀ i, (0, B.time i) = x) →
    A.grade = B.grade → (∀ i, Allowed p A B (f i)) → ∀ (c : ℝ),
    (∀ c' > c, ∀ i, ∀ᶠ k in s.U, ∀ b a,
      p.le k (f i k b a) (c' - (A.score k a + B.score k b + v i))) →
    r.price A B (.single x v) f ≤ c

  wire : ∀ (X : Space s) (t u : ℝ), t < u → ∀ (c d),
    r.wire X t u c d =
      let h := u - t
      let m := s.lim fun k =>
        (∑ᶠ i, Real.exp ((c.val k i + d.val k i) / h)) / (s.K k : ℝ) ^ X.grade
      if m = 0 then ⊥ else ↑(h * Real.log m)

  finite : ∀ {A B T L} [Finite L] {f : Entries F L A B T},
    Valid p A B T f → ∀ bg, (r.read A B T f).eval bg < ⊤

  /-- Joint convexity. One may use this in particular at fixed background.
  For background *probes* this extends by supremum if the terms are
  bounded above or one handles infinite terms first. -/
  convex : ∀ {A B T L J} [Finite L] [Finite J] {f : Entries F L A B T}
    (w : J → ℝ) (x : J → Pose A) (y : J → Pose B) (z : J → TagPose T),
    (∀ j, 0 ≤ w j) → (∑ᶠ j, w j) = 1 →
    Pose.Centered w x → Pose.Centered w y → TagPose.Centered w z →
    Valid p A B T f →
    (∀ j, Valid p (x j).bundle (y j).bundle (z j).toTag f) →
    ∀ bg,
      (r.read A B T f).eval bg ≤
        ∑ᶠ j, ↑(w j) * (r.read (x j).bundle (y j).bundle (z j).toTag f).eval bg

  /-- Sum bound with uniform width loss. -/
  sum : ∀ {L : Type} [Finite L] (w : Finset (Book N)) (bg : D.Fam L),
    ∃ c : ℝ, ∀ {A B T} {J : Type} [Finite J] (f : J → Entries F L A B T),
      A.grade = B.grade → A.On w → B.On w → T.fmt.On w →
      (∀ j, Valid p A B T (f j)) →
      (r.read A B T (fun l t k b a => ∑ᶠ j, f j l t k b a)).eval bg ≤
        (⨆ j, (r.read A B T (f j)).eval bg) + ↑(c * Real.log (Nat.card J))

  /-- Restriction to a minimal face, for a weight on tags only. -/
  face : ∀ {A B T L} [Finite L] {f : Entries F L A B T},
    Valid p A B T f → ∀ (v : T.Val → ℝ) (c : ℝ), T.fmt.LocalSum v →
    (∀ l t, ∀ᶠ k in s.U, ∀ b a, f l t k b a ≠ 0 → c ≤ v t) →
    r.read A B T (fun l t k b a => if c = v t then f l t k b a else 0) ≤ r.read A B T f

end Reader
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Vault

/-!
# Blockade at detector scale

Wrapping the impossible-scale assertion; if there are good letters on a
board with row gap, we can build Coding.Works (unless the generic Brauer
order is small).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme Jet Panel Board Coding Detection

variable {q m n K R A T b w wc : ℕ}
  {test : Test (Band k (Mark d) (q*A) w) q} {δ : ℝ}

/-- Sign pattern required by detection. -/
def sign (i : Pos q) : ℤ := if i = 0 then 1 else -1

/-- Coding solutions are impossible. -/
def Closed (test : Test (Band k (Mark d) m w) q) (δ : ℝ) (K n : ℕ) : Prop :=
  ∀ (R : ℕ) [NeZero R]
    (v : Coding.Vault k (Band k (Mark d) m w) (Band k (Mark d) (R*m) (R*w)) (Digit R × Unit))
    {M Λ : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype Λ]
    (G : ℤ → Matrix M M _) (L : ℤ → Λ → Matrix M M k),
    ¬ Works test δ K n sign v G L

lemma scale [Coding.Theorem] [Fact (ringChar k).Prime]
    (test : Test (Band k (Mark d) m w) q) (hδ : 0 < δ)
    (K n₀ : ℕ) : ∃ n ≥ n₀, Closed test δ K n := by
  obtain ⟨n,hn,h⟩ := Coding.Theorem.scale (k := k) test δ hδ K n₀
  exact ⟨n,hn,fun _ _ v ↦ h sign v⟩

def Relief {B : Board k d q} (L : B.Level) (n : ℕ) : Prop :=
  ∃ x : ℤ, x ≠ 0 ∧ x.natAbs ≤ 2^n ∧ ¬ L.Bad x

variable [ExpansionLaw] [PushLaw] [Fact (ringChar k).Prime]
variable {B : Board k d q} {L : B.Level} [NeZero R] {U : B.Tilt R}
variable {M Λ : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype Λ]

lemma blockade (h : B.RoundGap n A T b w test δ U wc)
    (fit : Fit d (q*A) n R K)
    (o : U.Over) (pos : 0 < q*A)
    (closed : Closed test δ K n)
    (E : ℤ → (B.D (R*(q*A))).TB M) (he : ∀ z, (E z).Neutral)
    (rowGap : B.RowGap n A T b w test δ U wc L E (Len n))
    (G : ℤ → Matrix M M (Band k (Mark d) (R*(q*A)) (R*w)))
    (hg : ∀ z j, (G z).col j ∈ horiz B.toPanel 0 (R*w) (B.more 6 (E z)))
    (hu : ∀ z,
      (lamp .W : Band k (Mark d) (R*(q*A)) (R*w)) • G z =
      (lamp .W : Band k (Mark d) (R*(q*A)) (R*w)) • 1)
    (letter : ℤ → Λ → Matrix M M k)
    (reads : Reads G letter) (light : Light K n letter) :
    Relief L n := by
  by_contra bad
  have vacNeutral : (B.more (n := R*(q*A)) (ι := Unit) (wc+n^3) 1).Neutral :=
    TB.neutral_one.twist _
  obtain ⟨V,hV⟩ := exists_transfer B.toPanel U o pos vacNeutral

  apply closed R (vault B.toPanel n T b w wc V) G letter
  refine ⟨?_, good hV (h.detect _ (digitMargin_margins R b) V hV.pushed) fit,
    ?_, reads,light,?_,?_⟩
  · rw [chart_size]
    exact fit.size
  · intro z
    simp only [vault,hu, ← add_smul, add_sub_cancel, one_smul]
    exact isUnit_one
  · intro f hf
    obtain ⟨S,us,vs,maps⟩ := word_correction B (Nat.mul_pos (NeZero.pos _) pos) hg f
      (rowGap.zero f hf)
    refine ⟨S,us, ?_, fun _ _ x hx ↦ hV.stitch.vacuum.mpr (maps _ _ _ _ _ hx),
      fun _ _ x hx ↦ (hV.vacuumPlus T).vacuum.mpr (maps _ _ _ _ _ hx)⟩
    intro i j x hx
    exact vault_vert.mpr ((vault_vert.mp hx).mul_left (vs i j))
  · intro x hx bx f hf
    have : L.Bad x :=
      not_not.mp fun he ↦ bad ⟨x,hx,by rw [← Int.ofNat_le]; simpa using bx.le, he⟩
    have a (i) : (B.more wc (row E (f i))).Neutral :=
      (TB.neutral_tprod (fun j ↦ he (f i j))).twist _
    choose C hC using fun i ↦ exists_transfer B.toPanel U o pos (a i)
    have gap := rowGap.gap x this f (by intro i; rw [hf,sign]; split <;> simp)
      _ _ (digitMargin_margins R b) (digitMargin_match R b)
      V hV.pushed C (fun i ↦ (hC i).pushed)
    refine ⟨_,inferInstance,splitBand R _ _,_,?_,splitBand_smul R,?_,?_,?_,gap⟩
    · simp
    · intro _ j y hy
      apply (splitBand_vertical R b _).mpr
      intro i
      rw [Pi.single_apply]
      split
      · exact vault_vert.mp hy
      · exact Bound.zero
    · intro i j y hy
      exact ((hC i).stitch b w _).mpr (word_horiz B.toPanel hg (f i) j wc hy)
    · intro i j y hy
      apply ((hC i).more T b w _).mpr
      rw [← more_add]
      exact word_horiz B.toPanel hg (f i) j _ hy

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

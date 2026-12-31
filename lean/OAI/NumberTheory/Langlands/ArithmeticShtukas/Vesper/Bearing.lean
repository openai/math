module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Band.Latch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Balmy

/-! Choose a rack certifying the latch estimate. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

open Cyc Display Filter _root_.Topology

variable {p : Nat.Primes}

@[expose] def Rack.Latches (R : Rack p) (ε : ℝ) :=
  ∀ (a b : Band (chart p)), b.c < a.c → a.C ≤ b.C →
    (R.set a b).Nonempty ∧
    ∀ f : Pt p → ℝ, Pt.wpsh f → Continuous f → (∃ M, ∀ z, f z ≤ M) →
      ∀ M : ℝ, 0 ≤ M →
        (∀ z z' : b.End, f z.val ≤ f z'.val + M) →
        ∀ z : a.End, ∃ w : a.End, w.val ∈ R.set a b ∧
          f z.val ≤ f w.val + ε/2*M

lemma latches (p : Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∃ R : Rack p, R.Latches ε := by
  classical
  choose T ne k i t using (fun (a b : Band (chart p)) =>
    fun h h' => Band.latch (a := a) (b := b) h h' (half_pos he))
  let s (a b : Band (chart p)) := if h : b.c < a.c ∧ a.C ≤ b.C then T a b h.1 h.2 else ∅
  refine ⟨⟨s,?_,?_⟩,?_⟩
  · intro a b
    unfold s
    split
    · apply k
    · exact isCompact_empty
  · intro a b
    unfold s
    split
    · apply i
    · simp
  · intro a b h h'
    dsimp only
    unfold s
    rw [dite_eq_left ⟨h,h'⟩]
    exact ⟨ne ..,t a b h h'⟩

open LatticeModifications
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

lemma hop (v : Vesper l y) {R : Rack p} {ε : ℝ} (h : R.Latches ε)
    {I : Type} (U : UFrame I) (f : I → Pt p → ℝ)
    (hf : ∀ i, Pt.wpsh (f i) ∧ Continuous (f i) ∧ (∃ M, ∀ z, f i z ≤ M))
    (g : v.b.Ends I → ℝ)
    (lim : ∀ z : v.b.Ends I, Tendsto (fun i => f i (z i).val) U.f (𝓝 (g z)))
    {M : ℝ} (hm : 0 ≤ M) (bound : ∀ z z', g z ≤ g z' + M)
    (z : v.a.Ends I) :
    ∃ z' : v.a.Ends I, (∀ᶠ i in U.f, (z' i).val ∈ R.set v.a v.b) ∧
      g (v.inc ∘ z) ≤ g (v.inc ∘ z') + ε*M := by
  obtain ⟨⟨w,hw⟩,latch⟩ := h _ _ v.nest_lo v.nest_hi
  let q : v.a.End := ⟨w,R.lies _ _ _ hw⟩
  rcases hm.eq_or_lt with e|hp
  · subst M
    exact ⟨fun _ => q,Eventually.of_forall fun _ => hw, by rw [mul_zero]; apply bound⟩
  have : Nonempty v.a.End := ⟨q⟩
  have : Nonempty v.b.End := ⟨v.inc q⟩
  have ae : ∀ᶠ i in U.f, ∀ x y : v.b.End, f i x.val ≤ f i y.val + 2*M := by
    rw [U.eventually_forall]
    intro x
    rw [U.eventually_forall]
    intro y
    exact ((lim x).eventually_lt ((lim y).add_const (2*M))
      (by linarith only [hp,bound x y])).mono fun _ h => h.le
  have pick := ae.mono fun i hi =>
    latch _ (hf i).1 (hf i).2.1 (hf i).2.2 _ (by positivity) hi (z i)
  rw [U.eventually_exists] at pick
  obtain ⟨z',hz'⟩ := pick
  refine ⟨z',hz'.mono fun _ h => h.1,?_⟩
  rw [show ε*M = ε/2*(2*M) by ring]
  exact le_of_tendsto_of_tendsto (lim _) ((lim _).add_const _)
    (hz'.mono fun _ h => h.2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

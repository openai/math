module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Song
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chorus

/-!
The Recital criterion for Wind.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter CX Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

variable {S : Finset (Place ℚ)} {q : Bells I} {J U : Type} {c : J → HT I}

def Beat (q : Bells I) (c : J → HT I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, Pixel.Aligned (q n i) (fun j => reps (c j) n i)

lemma beat_pair {c d : HT I} {j} (gap : NotchGap d c q j) :
    Beat q (fun b : Bool => if b then d else c) := by
  filter_upwards [gap] with n g
  intro i a b
  cases a <;> cases b
  · exact ⟨0, by simp⟩
  · exact ⟨j n i, by simpa [logPrime] using g i⟩
  · refine ⟨-(j n i : ℤ), ?_⟩
    simp [logPrime, g]
  · exact ⟨0, by simp⟩

lemma beat_grid [Finite J] {d : HT I} {g : J → RowSeq I ℕ}
    (gap : ∀ j, NotchGap (c j) d q (g j)) : Beat q c := by
  unfold NotchGap at gap
  filter_upwards [eventually_all.mpr gap] with n h
  intro i a b
  refine ⟨(g b n i : ℤ) - g a n i, ?_⟩
  dsimp only
  rw [h b i, h a i]
  unfold logPrime
  push_cast
  ring

variable {x y : ℕ} {p : ℕ} [Fact p.Prime] {l : LieQuotient K}

/-- A tune performs correctly at a wall if it pays both forward and
reverse movements; and its pulse is 1 on that wall. -/
structure Performs (M : Roll F U) {A : Set (HD I K)}
    (t : Tune I J (Note U) (F.Op F A 0))
    (j : J) {E r}
    (e : Envoy S x y E r) (h : F.Covers {seam x y E} A) : Prop where
  pulse : t.pulse j = 1
  play (a b) : (t.play j a b).pay e.fee_nonneg = M.moveAt x y E r h a b
  echo (a b) : (t.echo j a b).pay e.fee_nonneg = M.moveAt y x (turn E) r (Roll.cover_flip h) a b

def Recital (S : Finset (Place ℚ)) (l : LieQuotient K)
    (coef : Aqp I → F.Op F ∅ 0) (R : Rotor K p U) (M : Roll F U) : Prop :=
  ∀ ⦃q⦄, Tick S q → ∀ ⦃J : Type⦄ [Finite J] [Nonempty J] ⦃c : J → HT I⦄, Beat q c →
    ∀ ⦃x y⦄, x ≠ y → ∀ a b ⦃A⦄, F.Covers (pinPair K q x y a b) A →
      ∃ t : Tune I J (Note U) (F.Op F A 0),
        t.RingsTrue l q c (notes R) ∧
        (∀ z, t.cash z = (coef z).cut (Set.empty_subset _)) ∧
        ∀ j ⦃E r⦄ (e : Envoy S x y E r), Cue E (c j) → ∀ h, Performs M t j e h

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL

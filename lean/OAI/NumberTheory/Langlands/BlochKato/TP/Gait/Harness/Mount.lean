module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Graph
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Couple
public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Associate

/-!
# Transporting Gear witnesses

Move from "for each round test the gear can find witnesses"
to one pair of witnesses **in the composite transfer**.
This lets us use low predicates on ground rows at these witnesses,
whereas rounding comparisons still take place on the Banach transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness

open Filter
open scoped ENNReal

variable {E : Point} (T : TanShift E)
  {ul : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (U : Point.Transfer (fun _ => T.target) ul s κ)
  {J : Type} {I X Y : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
  (A : ∀ n, ProLattice E (X n)) (B : ∀ n, ProLattice E (Y n))
  (a : ℕ → ℕ) (b : ℕ → ℝ)
  (Q : ∀ n, (J → X n) → (J → Y n) → Prop)

local notation "Box" A:arg => U.Obj (fun n => I n → J → ProLattice.Fiber (A n) T)
local notation "Tin" X:arg => J → U.Obj (fun n => I n → T.copy (X n))

def Rolls (x : Box A) (y : Box B) : Prop :=
  ∀ᶠ ω in U.env, ∀ i, (U.rep x ω i, U.rep y ω i) ∈
    Harness T (A (U.idx ω)) (B (U.idx ω)) (a (U.idx ω)) (b (U.idx ω)) (Q (U.idx ω))

def Covers (x : Box A) (u : Tin X) : Prop :=
  ∀ j, ∀ᶠ ω in U.env, ∀ i, Round T (A (U.idx ω)) (a (U.idx ω)) (b (U.idx ω))
    (U.rep x ω i j) (U.rep (u j) ω i)

def Sealed (u : Tin X) (v : Tin Y) : Prop :=
  ∀ᶠ ω in U.env, ∀ i, ∀ᶠ σ in T.env, Q (U.idx ω)
    (fun j => T.rep (U.rep (u j) ω i) σ)
    (fun j => T.rep (U.rep (v j) ω i) σ)

variable [Finite J]

private lemma shoe (h : ∀ᶠ n in ul, Runs T (A n) (B n) (b n) (Q n)) (x : Box A) (y : Box B) :
    Rolls T U A B a b Q x y ↔
      ∃ u v, Covers T U A a b x u ∧ Covers T U B a b y v ∧ Sealed T U Q u v := by
  constructor
  · intro r
    obtain ⟨w,hw⟩ := Couple.fetch U (fun n => Axle T (A n) (B n) (a n) (b n) (Q n))
      (h.mono fun n hn => (hn.axle (a n)).stable) x y
      (r.mono fun _ hr i => let ⟨u,v,h⟩ := hr i; ⟨(u,v),h⟩)
    obtain ⟨u,hu⟩ := Couple.slice U w (fun _ j p => p.1 j) (fun _ _ _ _ => rfl)
    obtain ⟨v,hv⟩ := Couple.slice U w (fun _ j p => p.2 j) (fun _ _ _ _ => rfl)
    refine ⟨u,v, fun j => ?_, fun j => ?_, ?_⟩
    · filter_upwards [hw,hu] with ω wh eq i
      rw [eq]; exact (wh i).1 _
    · filter_upwards [hw,hv] with ω wh eq i
      rw [eq]; exact (wh i).2.1 _
    · filter_upwards [hw,hu,hv] with ω wh e f i
      simp_rw [e,f]
      exact (wh i).2.2
  · rintro ⟨u,v,hu,hv,g⟩
    filter_upwards [eventually_all.mpr hu,eventually_all.mpr hv,g] with ω hx hy hn i
    exact ⟨fun j => U.rep (u j) ω i, fun j => U.rep (v j) ω i,
      fun j => hx j i, fun j => hy j i, hn i⟩

variable [∀ n, Finite (I n)]
  (k : ℕ → Cardinal.{0}) (big : ∀ᶠ n in ul, Cardinal.mk T.target.M ≤ κ n)
  (small : ∀ᶠ n in ul, k n ≤ TanShift.size E)

local notation "Z" => T.composed U k big small
local notation "Pit" X:arg => J → Point.Transfer.Obj Z (fun n => I n → X n)
local notation "jump" => T.composedPi U k big small

private lemma presses (u : Pit X) (v : Pit Y) :
    Sealed T U Q (fun j => jump X I (u j)) (fun j => jump Y I (v j)) ↔
      ∀ᶠ ω in (Z).env, ∀ i, Q ((Z).idx ω)
        (fun j => (Z).rep (u j) ω i) (fun j => (Z).rep (v j) ω i) := by
  apply eventually_congr
  filter_upwards [eventually_all.mpr fun j => T.rep_composedPi U k big small X I (u j),
    eventually_all.mpr fun j => T.rep_composedPi U k big small Y I (v j)] with ω hx hy
  rw [← eventually_all]
  apply eventually_congr
  filter_upwards [eventually_all.mpr hx,eventually_all.mpr hy] with σ h g
  simp_rw [← h,← g]
  rfl

lemma rolls_iff (h : ∀ᶠ n in ul, Runs T (A n) (B n) (b n) (Q n)) (x : Box A) (y : Box B) :
    Rolls T U A B a b Q x y ↔
      ∃ (u : Pit X) (v : Pit Y),
        Covers T U A a b x (fun j => jump X I (u j)) ∧
        Covers T U B a b y (fun j => jump Y I (v j)) ∧
        ∀ᶠ ω in (Z).env, ∀ i, Q ((Z).idx ω)
          (fun j => (Z).rep (u j) ω i) (fun j => (Z).rep (v j) ω i) := by
  rw [shoe _ _ _ _ _ _ _ h]
  constructor
  · rintro ⟨u,v,hu,hv,e⟩
    refine ⟨fun j => (jump X I).symm (u j), fun j => (jump Y I).symm (v j), ?_⟩
    rw [← presses]
    simp only [LinearEquiv.apply_symm_apply]
    exact ⟨hu,hv,e⟩
  · rintro ⟨u,v,hu,hv,e⟩
    exact ⟨_,_,hu,hv,(presses T U Q k big small u v).mpr e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness

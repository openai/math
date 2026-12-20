module

public import OAI.NumberTheory.BSD.C04.G.A.Layer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From finite moving comparisons to reverse propagation

Generic finite-stage path and ultralimit connectors.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open HeckeWeil.AR Real Filter Topology

/-- Uniformity domain of finite-step estimates. -/
def Scope (k : ℝ) (n : ℕ) (z h e : ℝ) : Prop :=
  n ≤ k ∧ exp |z| ≤ k ∧ 1 ≤ k*h ∧ h ≤ k ∧ 1 ≤ k*e ∧ e ≤ 1

lemma Scope.eventually {I : Type*} {U : Filter I} {k : I → ℝ}
    (hk : Tendsto k U atTop) (n : ℕ) (z : ℝ) {h e : ℝ}
    (hh : 0 < h) (he : e ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ i in U, Scope (k i) n z h e := by
  have ge (x) := hk.eventually (eventually_ge_atTop x)
  filter_upwards [ge n, ge (exp |z|), ge h⁻¹, ge h, ge e⁻¹] with i a b c d e'
  exact ⟨a,b,by cash,d,by cash only [he.1,e'],he.2.le⟩

def tolerance (k : ℝ) := k ^ (-1e-5 : ℝ)

variable {D : ℕ} {L : Type*} [RankLat L]

structure MoveOK (k w : ℝ) (X Y : Layer L) : Prop where
  good : X.Good
  works {n z h e} : Scope k n z h e →
    ∃ B K d, X.Step Y w n z h e B K d

structure Terminal (k : ℝ) (X : Layer L) : Prop where
  good : X.Good
  rank {z} : exp |z| ≤ k → X.mass z ≤ exp (-z) + tolerance k
  fill {z u} : exp |z| ≤ k → u ≤ 1 - tolerance k →
    gap (X.J z) (X.test u) ≤ X.a * tolerance k

def Path (k : ℝ) (w : Fin D → ℝ) (X : Layer L) : Prop :=
  ∃ xs : Fin (D+1) → Layer L, xs 0 = X ∧
    (∀ i : Fin D, MoveOK k (w i) (xs i.castSucc) (xs i.succ)) ∧
    Terminal k (xs (Fin.last D))

lemma Path.of_steps {k : ℝ} {w : Fin (D+1) → ℝ} {X : Layer L}
    (valid : Fin (D+1) → Layer L → Prop)
    (init : ∃ Y, valid 0 Y ∧ MoveOK k (w 0) X Y)
    (step : ∀ (i : Fin D) (Y), valid i.castSucc Y →
      ∃ Z, valid i.succ Z ∧ MoveOK k (w i.succ) Y Z)
    (last : ∀ Y, valid (Fin.last D) Y → Terminal k Y) :
    Path k w X := by
  obtain ⟨Y,hY,m⟩ := init
  let S i := {Z // valid i Z}
  let next (i : Fin D) (z : S i.castSucc) : S i.succ :=
    ⟨(step i _ z.2).choose, (step i _ z.2).choose_spec.1⟩
  let s (i : Fin (D+1)) : S i := Fin.induction (motive := S) ⟨Y,hY⟩ next i
  refine ⟨Fin.cases (motive := fun _ => Layer L) X (fun i => (s i).1), rfl, ?_, last _ (s (Fin.last D)).2⟩
  intro i
  cases i using Fin.cases with
  | zero => exact m
  | succ i =>
    change MoveOK k (w i.succ) (s i.castSucc).1 (s i.succ).1
    have h : s i.succ = next i (s i.castSucc) := by simp [s]
    rw [h]
    exact (step i _ (s i.castSucc).2).choose_spec.2

lemma path_limit {I : Type*} {J : I → Type*} [∀ i, RankLat (J i)]
    {U : Ultrafilter I} {k : I → ℝ} {w : Fin D → ℝ} {X : ∀ i, Layer (J i)}
    (hk : Tendsto k U atTop)
    (hw : ∀ i, 0 ≤ w i)
    (low : ∀ z, ∀ e : ℝ, 0 < e → ∀ᶠ i in U, exp (-z) ≤ (X i).mass z + e)
    (path : ∀ᶠ i in U, Path (k i) w (X i)) :
    (∀ z, Tendsto (fun i => (X i).mass z) U (𝓝 (exp (-z)))) ∧
    Nonempty (Reverse D w (fun z u => limUnder U fun i => (X i).score z u)) := by
  classical
  let xs i : Fin (D+1) → Layer (J i) :=
    if h : Path (k i) w (X i) then Exists.choose h else fun _ => X i
  have xs0 i : xs i 0 = X i := by
    unfold xs
    split
    · rename_i h
      exact (Exists.choose_spec h).1
    · rfl
  have ok : ∀ᶠ i in U,
      (∀ j : Fin D, MoveOK (k i) (w j) (xs i j.castSucc) (xs i j.succ)) ∧
      Terminal (k i) (xs i (Fin.last D)) := by
    filter_upwards [path] with i hi
    rw [show xs i = Exists.choose hi by simp [xs,hi]]
    exact (Exists.choose_spec hi).2
  have ge z := hk.eventually (eventually_ge_atTop (exp |z|))
  have toler {e : ℝ} (he : 0 < e) : ∀ᶠ i in U, tolerance (k i) ≤ e :=
    ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1e-5 by norm_num)).comp hk).eventually
      (ge_mem_nhds he)
  have flow : Flow U w (fun i => Layer.row (xs i)) := {
    width := hw
    good := by
      filter_upwards [ok] with i hi
      exact Layer.row_good (fun j => Fin.lastCases (motive := fun j => (xs i j).Good)
        hi.2.good (fun l => (hi.1 l).good) j)
    flows := by
      intro j n _ z h e hh he
      filter_upwards [ok, Scope.eventually hk n z hh he] with i hi hs
      obtain ⟨_,_,_,step⟩ := (hi.1 j).works hs
      exact step.flows hh.le he.2.le
    initial z e he := by simpa [Layer.row, xs0] using low z e he
    final_bound z e he := by
      filter_upwards [ok, ge z, toler he] with i hi hz ht
      exact (hi.2.rank hz).trans (add_le_add le_rfl ht)
    final_fill z u e hu he := by
      filter_upwards [ok, ge z, toler he, toler (sub_pos.mpr hu)] with i hi hz ht ht'
      simp only [Layer.row, Layer.mass_sub_score]
      exact ((div_le_iff₀' hi.2.good.pos).mpr (hi.2.fill hz (by linarith))).trans ht
  }
  constructor
  · intro z
    rw [← flow.rank_eq 0 z]
    simpa only [Layer.row, xs0] using flow.tendsto_m 0 z
  · simpa only [limitRow, Layer.row, xs0] using flow.reverse

end OAI.NumberTheory.BSD.C04.G.Move

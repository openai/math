module

public import OAI.CategoryTheory.Langlands.Skew.Action
public import OAI.CategoryTheory.Langlands.Skew.Batch

/-!
# Bundles of constant size in a Skew batch limit
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}

lemma moderate (B : Batch M) (U : UFrame I) (X : ∀ i, Batch.Stage M i)
    (d : ℝ≥0) (b : ℝ)
    (hd : ∀ i j e, ((M i j).w.ev e).profile (X i j) d = 0)
    (hb : ∀ i j e, ((M i j).w.ev e).profile (X i j) 0 ≤ b) :
    B.Moderate U X :=
  ⟨⟨d,d.2,.of_forall fun _ => ⟨.of_forall fun _ => hd .., fun _ _ _ => hd ..⟩⟩,
   ⟨b,.of_forall fun _ => .of_forall fun _ => hb ..⟩⟩

structure Tube (M : ∀ i, J i → Model) where
  raw : ∀ i j, Bundle (M i j)
  rank : ℝ
  size_eq (i j e) : size e (raw i j) = rank

namespace Tube

variable [Serre.Available.{0}]
variable (X : Tube M) (L : B.Limit U)
  {d b : ℝ≥0}

@[implicit_reducible]
def W (d : ℝ≥0) : L.P.cat :=
  L.P.obj (fun i => Ac.piObj fun j => win d (X.raw i j))
    ((L.ok _).mpr (moderate _ _ _ d (max 0 X.rank)
      (by
        intro i j e
        change ((M i j).w.ev e).profile (win d (X.raw i j)) d = _
        rw [profile_win, ite_eq_right (not_lt.mpr (le_max_left ..))])
      (by
        intro i j e
        change ((M i j).w.ev e).profile (win d (X.raw i j)) 0 ≤ _
        rw [profile_win, X.size_eq]
        split
        · exact le_max_right ..
        · exact le_max_left ..)))

lemma eval (d : ℝ≥0) (e : L.data.Ω) :
    L.data.ev e (X.W L d) = d * X.rank := by
  apply tendsto_nhds_unique (L.tendsto_ev e (X.W L d))
  refine tendsto_const_nhds.congr' (.of_forall ?_)
  rintro ⟨i,j,e⟩
  change (d : ℝ) * X.rank = (M i j).w.ev e (win d (X.raw i j))
  rw [eval_win, X.size_eq]

lemma length (d : ℝ≥0) : len _ (X.W L d) = d * X.rank := by
  rw [← L.data.mean]
  simp only [X.eval, integral_const, probReal_univ, one_smul]

def fall (h : d ≤ b) : Mor (X.W L b) (X.W L d) :=
  L.P.mapPi _ _ (fun i j => down (X.raw i j) h)

lemma fall_seq {c} (h : d ≤ b) (k : b ≤ c) :
    X.fall L k ≫ₐ X.fall L h = X.fall L (h.trans k) := by
  unfold fall
  rw [← L.P.mapPi_seq]
  exact L.P.mapPi_congr _ _ (fun i j => down_seq (X.raw i j) h k)

lemma fall_epic (h : d ≤ b) : (X.fall L h).Epic :=
  L.P.mapPi_epic _ _ (fun i j => down_epic (X.raw i j) h)

lemma fall_ker (h : d ≤ b) : (X.fall L h).ker = D d (X.W L b) := by
  rw [fall, ← L.P.subPi_ker, ← L.subPi_D]
  exact congrArg _ (funext fun i => funext fun j => down_ker (X.raw i j) h)

@[implicit_reducible]
def limit : Bundle L.N :=
  bundle (levels (X.W L) (X.fall L)) (Flows.form_ker
    ⟨X.fall_seq L, X.fall_epic L⟩ X.rank (X.fall_ker L) (X.length L))

lemma size_limit (e : L.N.w.Ω) : size e (X.limit L) = X.rank :=
  (X.eval L 1 e).trans (by simp)

end Tube

end OAI.CategoryTheory.Langlands.Slicing

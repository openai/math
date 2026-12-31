module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.DeskBrittle
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Sections modulo step gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Via Global CategoryTheory

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k} {d : Deco R} {e : Deco S}
  {ι : Type} [Fintype ι] [DecidableEq ι]

def Twisted (x y : Col ι d.O) : Prop :=
  ∃ u : Via.Gauge ι (Step R), x = mv₂ (stepAct d) u.val y

namespace Twisted

variable {x y z : Col ι d.O}

@[refl] lemma refl (x : Col ι d.O) : Twisted x x := ⟨1,(mv₂_one ..).symm⟩

lemma symm (h : Twisted x y) : Twisted y x := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨u⁻¹, ?_⟩
  rw [← mv₂_mul, show (u⁻¹).val * u.val = 1 from u.property.1, mv₂_one]

lemma trans (h : Twisted x y) (g : Twisted y z) : Twisted x z := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨u*v,(mv₂_mul ..).symm⟩

lemma map (h : Twisted x y) {f : R ⟶ S} (hf : d.Hom e f) :
    Twisted (cols hf.omap x) (cols hf.omap y) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨gmap (Steps.map (loc f)) u,
    cols_mv₂ _ _ _ (Steps.map (loc f)) (fun _ _ => hf.omap_act ..) _ _⟩

omit [Points k] in
lemma bound (u : Via.Gauge ι (Step R)) (i j) : ‖(u.val i j).val‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun p => ?_
  let v := gmap ((ContinuousMap.evalStarAlgHom ℂ ℂ p).comp
    (Steps (Spectrum R)).subtype) u
  exact entry_norm_bound_of_unitary v.prop i j

lemma zero_of_small [HaveOmega k] {g : ℕ → Col ι d.O} (h : ∀ n, Twisted (g n) x)
    (hs : ∀ i, d.Small (fun n => g n i)) : x = 0 := by
  choose u hu using fun n => (h n).symm
  refine PiLp.ext fun i => (Deco.small_const _).mp ?_
  suffices he : ∀ s : Finset ι, d.Small
      (fun n => ∑ j ∈ s, stepAct d ((u n).val i j) (g n j)) by
    convert he Finset.univ using 1
    funext n
    rw [hu n, mv₂_apply]
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using d.small_zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((hs j).act (fun n => bound (u n) i j)).add ih

end Twisted

omit [Fintype ι] [DecidableEq ι] in
lemma Deco.Hom.cols_triangle {T : CommAlgCat.{0} k} {a : Deco T}
    {f : R ⟶ S} {g : S ⟶ T} {j : R ⟶ T} (hf : d.Hom e f) (hg : e.Hom a g)
    (hj : d.Hom a j) (he : f ≫ g = j) (x : Col ι d.O) :
    cols hg.omap (cols hf.omap x) = cols hj.omap x := by
  subst j
  exact PiLp.ext fun _ => (hf.omap_comp hg _).symm

namespace Desk

variable [HaveOmega k] [Points.HeightAPI k] [RatPSD.StepAction]
  {X : Desk k} [X.Working] {γ : Col ι X.d.O}

lemma compare (h : Room.Orbit X.move γ) {f g : X.R ⟶ S}
    (hf : X.d.Hom e f) (hg : X.d.Hom e g) {p q}
    (he : X.row p ≫ f = X.row q ≫ g) :
    Twisted (cols hf.omap γ) (cols hg.omap γ) := by
  have t r : Twisted (cols (X.row_ok r).omap γ) γ := h r
  refine ((t p).map hf).symm.trans ?_
  have t' := (t q).map hg
  rwa [(X.row_ok p).cols_triangle hf ((X.row_ok q).comp hg) he,
    ← (X.row_ok q).cols_triangle hg _ rfl]

lemma orbit_fold (h : Room.Orbit X.move γ) {f : X.R ⟶ X.R}
    (hf : X.d.Hom X.d f) {p q} (he : X.row p ≫ f = X.row q) :
    Twisted (cols hf.omap γ) γ := by
  have t : Twisted (cols (X.row_ok p).omap γ) γ := h p
  refine ((t.map hf).symm).trans ?_
  rw [(X.row_ok p).cols_triangle hf (X.row_ok q) he]
  exact h q

lemma dry [X.Geared] [Points.AccessAPI k] [HaveComponent k] [ClockRead k]
    (h : Room.Orbit X.move γ) (n)
    (h' : ∀ ε : ℝ, 0 < ε → ∃ p : X.room.Scene γ n, p.price < ε) : γ = 0 := by
  obtain ⟨f,hf,u,hs⟩ := X.brittle h'
  obtain ⟨p,q,he⟩ := f.compare
  have t := orbit_fold h (X.fold_maps hf).ok (p := p) (q := q)
    (CommAlgCat.hom_ext (AlgHom.ext he))
  have v j : Twisted (mv₂ (stepAct X.d) (u j).val γ) γ := ⟨u j,rfl⟩
  exact Twisted.zero_of_small (fun j => ((v j).map (X.fold_maps hf).ok).trans t) hs

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Strip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Approach
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Overlapping samples identify predicates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Link

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}
    (a : k.Link l)
    {d : Anchor} {r : Page} {w : ℝ} (D : l.Chart d r w)

private theorem identify {X : K} {U V}
    (s t : ∀ {v} (x : Guard v), Sb (l.obj x ⊗ₒ X))
    (hs : (D.shot X).Veil U (fun n => s (r.slot w n)))
    (ht : (D.shot X).Veil V (fun n => t (r.slot w n)))
    {g : Wide → ℝ} (hg : Tendsto g wide (𝓝 0))
    (h : ∀ v : Wide, ∃ z, z ≤ s (.yes v.2) ∧ z ≤ t (.yes v.2) ∧
      (len K).sb (s (.yes v.2)) - (len K).sb z = g v) :
    U ≤ V := by
  refine hs.gap_zero ht (hg.comp (r.wide w)) ?_
  filter_upwards [r.pos w] with n hn
  change (len K).sb (s (r.slot w n)) - (len K).sb
    (s (r.slot w n) ⊓ t (r.slot w n)) ≤ g (fill _)
  obtain ⟨z,h1,h2,h3⟩ := h ⟨_,hn⟩
  rw [fill,dite_eq_left hn,← h3,Subsingleton.elim (r.slot w n) (.yes hn)]
  exact sub_le_sub le_rfl ((len K).sb_mono (le_inf h1 h2))

theorem touch [k.Ready] [l.Ready] {X : H} {P : Sb (i X)} (hp : a.Paired P)
    {U} (hu : (D.shot (a.F X)).Veil U (fun n =>
      (a.strip (r.slot w n) X).hom.push (a.F.sub (k.mask (r.slot w n) P)))) :
    U = D.F.sub (a.base P) := by
  obtain ⟨s,hs,ht⟩ := hp
  let o {v} (x : Guard v) := (a.strip x X).hom.push (a.F.sub (k.mask x P))
  let p {v} (x : Guard v) := l.mask x (a.base P)
  have hm (v : Wide) : a.transform v.2 (s v) ≤ o (.yes v.2) :=
    (a.strip (.yes v.2) X).hom.push_mono (a.F.sub_mono (hs.le v))
  refine le_antisymm
    (identify D (@o) (@p) hu (D.veil _) ((k.hit P).slack hs)
      (fun v => ⟨_,hm v,ht.le v,?_⟩))
    (identify D (@p) (@o) (D.veil _) hu ((l.hit _).slack ht)
      (fun v => ⟨_,ht.le v,hm v,rfl⟩))
  have h (V : Sb (k.obj (.yes v.2) ⊗ₒ X)) :
      (len K).sb ((a.strip (.yes v.2) X).hom.push (a.F.sub V)) = (len H).sb V := by
    rw [Length.sb_push_monic _ (a.strip _ _).hom_monic,a.h.sb_eq]
  exact congrArg₂ (· - ·) (h _) (h (s v))
end Link
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

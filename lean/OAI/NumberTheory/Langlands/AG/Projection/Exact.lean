module

public import OAI.NumberTheory.Langlands.AG.Projection.Sheet
public import OAI.NumberTheory.Langlands.AG.ExactAPI
public import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.ChartHom
import OAI.NumberTheory.Langlands.AG.Cocycle

/-!
# Tor exactness

Split-exact and low-to-high propagation arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


namespace Projection
open Space Function

variable {k : Type} [Field k] {X Y : Space k}
variable {A B : CommAlgCat.{0} k} {x : X A}

open QC hiding Surjective
variable [IsScheme X] {M N L : QC X} {a : M ⟶ N} {b : N ⟶ L}

lemma ses_here (s : SEPair a b) (hx : IsChart x) :
    Injective (a.app x) ∧ Exact (a.app x) (b.app x) ∧ Surjective (b.app x) :=
  ⟨(mono_iff_chart _).mp s.mono_f x hx,
    (exact_iff_chart _).mp s.exact x hx, (epi_iff_chart _).mp s.epi_g x hx⟩

namespace Sheet

variable {P : WPerf X} {i : ℤ} (S : Sheet P M i) (T : Sheet P N i) (U : Sheet P L i)

lemma here (s : SEPair a b) (hx : IsChart x) :
    Exact ((S.go T a).app x) ((T.go U b).app x) := by
  obtain ⟨h, k, l⟩ := ses_here s hx
  have e := (run_exact (a := a.appL x) (b := b.appL x) (P.perf x) h k l i).1
  intro v
  rw [← (U.bij hx.flat).1.eq_iff, map_zero, ev_go _ _ _ hx.flat, e]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := (S.bij hx.flat).2 w
    exact ⟨z, (T.bij hx.flat).1 ((ev_go _ _ _ hx.flat _).trans hw)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, (ev_go _ _ _ hx.flat _).symm⟩

lemma inject (s : SEPair a b) (hx : IsChart x)
    (R : Sheet P N (i-1)) (V : Sheet P L (i-1))
    (surj : Surjective ((R.go V b).app x)) : Injective ((S.go T a).app x) := by
  obtain ⟨h, k, l⟩ := ses_here s hx
  have e := (run_exact (a := a.appL x) (b := b.appL x) (P.perf x) h k l i).2
  have surv : Surjective (run (i-1) (P.obj x) (b.appL x)) := by
    intro v
    obtain ⟨w, rfl⟩ := (V.bij hx.flat).2 v
    obtain ⟨z, rfl⟩ := surj w
    exact ⟨_, (ev_go _ _ _ hx.flat _).symm⟩
  intro w z hw
  apply (S.bij hx.flat).1
  apply e surv
  rw [← S.ev_go T a hx.flat, ← S.ev_go T a hx.flat, hw]

private lemma retract {c : N ⟶ M} (rfl' : a ≫ c = 𝟙 _) :
    S.go T a ≫ T.go S c = 𝟙 _ := by
  apply chart_hom_ext
  intro A x hx v
  apply (S.bij hx.flat).1
  change S.ev x ((T.go S c).app x ((S.go T a).app x v)) = S.ev x v
  rw [ev_go _ _ _ hx.flat, ev_go _ _ _ hx.flat, run_run]
  have : (c.appL x).comp (a.appL x) = LinearMap.id :=
    congrArg (fun d => Hom.appL d x) rfl'
  rw [this, run_id]

variable [IsScheme Y] {p : Y ⟶ X}

private lemma lifted (flat : Flat p) (a : M ⟶ N) :
    (QC.pull p).map (S.go T a) = (S.pull flat).go (T.pull flat) ((QC.pull p).map a) := by
  apply chart_hom_ext
  intro A y hy v
  apply ((T.pull flat).bij hy.flat).1
  erw [ev_go _ _ _ hy.flat]
  exact ev_go S T a (flat.ofPoint hy.flat) v

lemma exact_of_split (s : SEPair a b) (flat : Flat p) (hp : FpqcSurj p)
    {r : (QC.pull p).obj N ⟶ (QC.pull p).obj M} (e : (QC.pull p).map a ≫ r = 𝟙 _) :
    SEPair (S.go T a) (T.go U b) := by
  have := hp.pull_faithful
  refine ⟨⟨?_, (exact_iff_chart _).mpr (fun _ _ hx => here S T U s hx)⟩,
    (QC.pull p).mono_of_mono_map ?_, (QC.pull p).epi_of_epi_map ?_⟩
  · apply chart_hom_ext
    exact fun _ _ hx v => (here S T U s hx).apply_apply_eq_zero v
  · rw [lifted S T flat]
    have := mono_of_mono_fac (retract (S.pull flat) (T.pull flat) e)
    exact this
  · rw [lifted T U flat]
    have := Locally.leftExact flat
    have z := s.map (QC.pull p)
    let split := ShortComplex.Splitting.ofExactOfRetraction z.toExactPair.sc z.exact r e z.epi_g
    have := epi_of_epi_fac (retract (U.pull flat) (T.pull flat) split.s_g)
    exact this

end Sheet
end Projection
end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.TwoCycles
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price

/-!
# Assembly of the dyadic results
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

open P3 Vol Paired
open BSDSpec.Ports Appendix
open P3.Volumes

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
variable (q : B.Privacy) {𝕜 : Type} [RCLike 𝕜]

private lemma supported {X Y : Ban 𝕜 P} (f : X ⟶ Y) :
    Supported (B := gBoard q 𝕜) f ↔ Dyad.Trim f :=
  tamed_iff q _

variable {q} in
private lemma small {R} (F : Grid (gBoard q 𝕜) R) :
    SmallPert F ↔ Dyad.TrimPair (back q F) :=
  tame_iff q (fun _ : Unit => back q F)

variable {q} in
private lemma inter {R R'} (F : Grid (gBoard q 𝕜) R) (G : Grid (gBoard q 𝕜) R')
    (u : ∀ j, R j ⟶ R' j) (h : Intertwines F G u) :
    Inter (back q F).blocks (back q G).blocks u :=
  ⟨h.a, h.b, h.c, h.p⟩

variable {q} in
private lemma ac {R} (F : Grid (gBoard q 𝕜) R) :
    F.Acyclic ↔ Dyad.Acyclic (back q F) :=
  acyclic q (back q F)

variable {q} in
private lemma tame {W : Type} {R : W → _} (F : ∀ i, Grid (gBoard q 𝕜) (R i)) :
    Appendix.Tame F ↔ Dyad.TamedPair (fun i => back q (F i)) :=
  tame_iff q (fun i => back q (F i))

variable (𝕜) in
theorem dyadic : Dyadic (layout q 𝕜) (haar B) (torsion q 𝕜) where
  tight f := (tight_spec ..).mpr (.const f)
  zero _ _ := (tamed_iff ..).mpr .zero
  finite f h := (supported q f).mpr (.finite_source (Ban.finite_iff.mpr h))
  sub _ _ := by
    simp only [tamed_iff]; exact fun f g => f.sub g
  comp _ _ := by
    simp only [tamed_iff, tight_spec]
    exact fun h => h.elim (fun p => p.1.comp_right p.2) (fun p => p.2.comp_left p.1)
  rapid _ := by
    rw [wideApprox, tight_spec, tamed_iff]
    exact Dyad.WideApprox.with_tight
  exact_row F := by
    rw [ac, Fills, fill_iff]
    exact ⟨fun h => h.tightFill, fun h => h.acyclic ()⟩
  net F h := net_exists q (fun i => back q (F i)) ((tame F).mp h)
  torsion F := by
    rw [tame, Fills, fill_iff]
    intro h f
    exact ⟨Dyad.τ_bounded h f, fun A => uniform_proxy q (fun i => back q (F i)) A h f⟩
  sequential F G := by
    simp only [tame, Fills, fill_iff]
    intro h k f g c
    refine Dyad.τ_sub_tendsto_tamed _ _
      (fun i => (back q (F i)).isDiff) (fun i => (back q (G i)).isDiff)
      h k f g ?_
    intro t j
    obtain ⟨a,b,c',p⟩ := c j
    cases t
    · exact a
    · exact b
    · exact c'
    · exact p
  pivot F := by
    rw [ac, small]
    exact fun h p => ⟨Dyad.acyclic_pivot p, Dyad.τ_pivot_trim (back q F) h p⟩
  L_comp f g h k _ _ := Dyad.L_comp_trim ((supported ..).mp h) ((supported ..).mp k)
  add F G J s inl snd := by
    rw [small, ac, ac, ac]
    let s' (i) : SumFrame ((back q F).R i) ((back q J).R i) ((back q G).R i) := { s i with }
    intro h x z
    have l := inter _ _ _ inl
    have p := inter _ _ _ snd
    exact ⟨Dyad.acyclic_triangular s' l p x z,
           Dyad.τ_triangular_trim (Y := back q G) s' l p h x z⟩
  finite_iff X := Ban.finite_iff.symm.trans (Ban.finite_iff_lc.trans lc.symm)
  finite_L f h _ := (Dyad.L_eq_logDet f (Ban.finite_iff.mpr h)).trans
    (haar_logDet (S := B) _).symm
  finite_τ {R} F h hx := by
    let X := back q F
    have lanes : ∀ i, (X.R i).Finite := fun i => Ban.finite_iff.mpr (h i)
    have hx' := (ac F).mp hx
    have e := CycleCalc.contraction_iff q X lanes hx'
    have e' := CycleCalc.contraction_iff q (Dyad.reference X.R) lanes (Dyad.acyclic_reference _)
    refine ⟨⟨_,(e _).mpr rfl⟩, ⟨_,(e' _).mpr rfl⟩, ?_⟩
    intro v w hv hw
    rw [(e v).mp hv, (e' w).mp hw]
    exact CycleCalc.τ_eq X lanes hx'
  analytic _ := by
    rw [supported, nuclear_iff, logDet_eq]
    exact fun t n _ => Dyad.L_eq_D_trim t n
  agrees F _ := by
    rw [small]
    rintro (h | h)
    · have g := (swift q _).mp h.1
      exact ⟨(g.fastPair 0).tame, eq_τ_poly q F h⟩
    · have g := (wide_iff q _).mp h.1
      exact ⟨g.trimPair, eq_τ_wide q F h⟩

private lemma grid_eq {R} (F G : Grid (gBoard q 𝕜) R)
    (a : ∀ j, F.a j = G.a j) (b : ∀ j, F.b j = G.b j)
    (c : ∀ j, F.c j = G.c j) (p : ∀ j, F.p j = G.p j) : F = G := by
  cases F; cases G
  simp only [Grid.mk.injEq]
  exact ⟨funext a, funext b, funext c, funext p⟩

theorem realCompatible :
    RealCompatible (gChamber q) (torsion q ℂ) (torsion q ℝ) := by
  let u := Ban.forgetReal ℂ P
  refine ⟨u, Iso.refl _, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro X r
    rfl
  · intro X r; rfl
  · intro W X Y f
    erw [tamed_iff q (𝕜 := ℂ) f, tamed_iff q (𝕜 := ℝ)]
    exact Dyad.tamed_real_iff.symm
  · intros; rfl
  · intro R F G a b c p _ _
    rw [grid_eq q G (gGrid q ((back q F).map u)) a b c p]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid

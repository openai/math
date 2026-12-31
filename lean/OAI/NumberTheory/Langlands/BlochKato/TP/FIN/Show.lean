module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BearingSplit
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Play

/-!
## FIN BladeAPI via split reflection

There are two target towers on the bench: cold and day. We test with
unshaven (cold) K but track a piece of K seen to die upon shaving:
reflected exam classes. By SplitReflection, these go to K classes
whose underlying sections also split in the day sense; hence their
images in day homology vanish by Mayer–Vietoris naturality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

open Tower

open Quad

lemma Quad.bd_thaw {R : Type} [Ring R] (N : Node K R)
    (ρ : Route) (w : VPlace) (t : ℝ≥0)
    (h : ((ρ.frozen w t).slot N).Cart) (k : ((ρ.thawed w t).slot N).Cart) :
    ((N.up ρ.day_le_cold).slot.H 1).comp h.bd = k.bd := by
  have nat := (fits_thaw (t := t) ρ w (Beam.id N)
    (fun _ _ _ _ => by rw [Beam.id_comp, Beam.comp_id])).slot
  apply Hom.ext'
  intro n z
  exact (h.step_nat k nat z).symm

section
open scoped ENNReal
variable {E : Point} (D : Blades E.R)
  (H : ∀ n, Submodule E.R (D.T.X n)) (eq : ∀ n, H n = (D.stage n).K)
  {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
  (P : Point.Transfer (fun _ => E) u s κ) (k : ι → ℕ)
include eq

private theorem liftSteam (X : Tower E.R)
    (h : ∃ (A : Submodule P.target.R (P.Obj fun i => X.X (k i)))
      (f : A →ₗ[P.target.R] (P.grindstone D k).K), Function.Surjective f) :
    ∃ (A : Submodule P.target.R (P.Obj fun i => X.X (k i)))
      (f : A →ₗ[P.target.R] ↥(P.submodule fun i => H (k i))), Function.Surjective f := by
  unfold Point.Transfer.grindstone at h
  rw [P.hilt_K] at h
  rw [funext eq]
  exact h

private theorem liftTrim {T : Tower E.R} (g : D.T ⟶t T) (a b : ℝ≥0∞)
    (h : modLen P.target (P.grindstone D k).K ≤ a ∧
      b ≤ modLen P.target ↥((P.grindstone D k).K ⊓ LinearMap.ker (P.lin fun i => g.f (k i)))) :
    let S := P.submodule fun i => H (k i)
    modLen P.target S ≤ a ∧ b ≤ modLen P.target ↥(S ⊓ LinearMap.ker (P.lin fun i => g.f (k i))) := by
  unfold Point.Transfer.grindstone at h
  rw [P.hilt_K] at h
  rw [funext eq]
  exact h

end

namespace Bench

variable (Q : Bench A p I)

abbrev ice (i) := ((Q.vx i).slot Q.cold).H 1
abbrev melt (i) := ((Q.vx i).slot Q.day).H 1

abbrev runny (i) : Q.ice i ⟶t Q.melt i :=
  ((Q.vx i).up Q.day_le_cold).slot.H 1

def raze : pi Q.ice ⟶t pi Q.melt :=
  Hom.pi fun i => (Q.runny i).comp (proj _ i)

lemma raze_f (n) : Q.raze.f n = Q.shave n := rfl

variable {Q} {ok : Holes → Holes → Prop} (tour : Q.Tour ok)
include tour

lemma thin_melt : (pi Q.melt).Thin p :=
  thin_pi fun i => (tour.handles.vx i).thin_H (tour.shiny.vx i) (tour.day.vx i)

variable {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'}
variable (hne : w ≠ arch) (ht : Q.Hot w t) (ready : (Q.mill w t t' le).Ready p)
include hne ht

local notation "M" => Q.mill w t t' le

lemma raze_zero (a : (pi (M).A).L p)
    (split : Q.DaySplits w t t' le (piL _ p a)) :
    Q.raze.L p (ready.hilT.o a) = 0 := by
  have eq : piL Q.ice p (ready.hilT.o a) =
      fun i => ((M).cut ready.t_cart i).L p (piL _ p a i) :=
    pi_L_map _ _
  apply (piL Q.melt p).injective
  erw [raze, pi_L_map, eq, map_zero]
  funext i
  have k := cart (tour.handles.vx i) (cross_thawed Q.toRoute hne t)
  have tmp : ((Q.thawed w t).slot (Q.vx i)).Tempered p :=
    tempered (tour.handles.vx i) (tour.shiny.vx i) (tour.day.vx i)
      (ht.hot.vx i) (ht.sunStake.vx i) (ht.wide.vx i)
  dsimp only
  rw [Mill.cut, Hom.comp_L, LinearMap.comp_apply]
  erw [← LinearMap.comp_apply, ← Hom.comp_L, bd_thaw _ _ _ _ _ k]
  obtain ⟨h,s,e⟩ := split i
  exact (k.bd_L_zero tmp.h.stone tmp.s.stone tmp.w.stone _ _).mpr ⟨h,s,e.symm⟩

lemma SplitReflection.result {X : Ob A.E.R} {G : Globe M p X}
    {r : X → Prop} (g : Q.SplitReflection G r) :
    ∃ f : X →ₗ[A.E.R] ready.hilT.T, ready.hilT.K ≤ LinearMap.range f ∧
      ∀ x, r x → Q.raze.L p (f x) = 0 ∧ f x ∈ ready.hilT.K ∧ (f x = 0 → x = 0) := by
  have rules := g.toRules.bridge ready
  refine ⟨rules.proj, rules.le_range (g.toRules.settled ready), fun x hx => ?_⟩
  obtain ⟨a, agree, split, faithful, fray⟩ := g.beam x hx
  obtain ⟨a, rfl⟩ := (piL _ p).surjective a
  rw [rules.proj_eq (a := a) agree]
  refine ⟨raze_zero tour hne ht ready a split, ⟨a,?_,rfl⟩,
    fun e => faithful ((ready.kernel a).mp e)⟩
  exact (ready.range_f _).mpr (ready.spanned (fray _ (ready.diff a)))

include ready in
theorem pod_of_ready [BearingTheory] [BearingSplit]
    {W : Nominal A.E.R} {B : Album W}
    {ι κ : Type} [Fintype ι] [Fintype κ] {ink : Ink p ι κ} {h : ℝ}
    (c : B.Checked A.b) (hs : Scene Q.S h) (v : ↥Q.S) (hi : ink.Good Q.S v)
    (hj : 4 ≤ Q.J.card) :
    Q.Pod c hs v hi w t t' le where
  bound z r lit card seed G globe := by
    obtain ⟨f,range,refl⟩ := globe.result tour hne ht ready
    have bond : Q.Bond w t t' le := ready.t_cart
    have eq (n) : Q.band w t t' le n = (((M).blade bond).stage n).K :=
      dite_eq_left bond
    refine ⟨?_, ?_⟩
    · refine ⟨bond, fun n => (eq n).symm ▸ ready.goal_le n, ?_⟩
      intro _ _ _ _ P k hk norm
      refine liftTrim ((M).blade bond) (Q.band w t t' le) eq P k Q.raze _ _ ?_
      exact BearingSplit.split c hs v hi hj P hk norm _ ready.valid
        _ Q.raze (thin_melt tour) f z r lit card seed range refl
    · intro _ _ _ _ P k hk norm
      refine liftSteam ((M).blade bond) (Q.band w t t' le) eq P k
        (c.toOperates.examTower hs v hi Q.J) ?_
      exact BearingSplit.steam c hs v hi hj P hk norm _ ready.valid f range
  detect := ready.detect c hs v hi hj

end Bench

theorem bladeAPI [Fabric.ForestTheorem] [BearingTheory] [BearingSplit] : BladeAPI where
  pod Q _ _ _ _ _ _ _ _ c hs v hi hj _ tour _ hw hne := by
    filter_upwards [Bench.ready_eventually tour hw hne] with t ht
    filter_upwards [ht] with t' good
    obtain ⟨h,h',trip,le,ready⟩ := good
    exact ⟨h,h',trip,le,Bench.pod_of_ready tour hne h ready c hs v hi hj⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN

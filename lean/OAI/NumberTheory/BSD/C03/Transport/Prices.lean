module
public import OAI.NumberTheory.BSD.C03.Transport.Weak
public import OAI.NumberTheory.BSD.Cat.Env.Over
import OAI.NumberTheory.BSD.C03.Transport.Recover
import OAI.NumberTheory.BSD.C09.Relax.Law
import OAI.NumberTheory.BSD.C03.Slope.Crop

/-!
# Convergence of penalized laws suffices to pass prices

This file applies the relaxation theory to bundles.

* An abstract weak limit of degrees of bundles sees recovery exactly
  on rational cut families with UI pieces.
* Thus `LawLim` gives `Prices` (assuming ordinary rank compatibility).
* With a surjective cut map and countably incomplete filter, recovery
  lifts exist automatically.
* As a result, when testing `IsLimit` on a transport already satisfying
  generic lift, one only needs to lift bundles on a set of generators.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable {X : ∀ i, (A i).Bundle} {x y : B.Bundle}
variable {U : ∀ i, (X i).Cut}

theorem LawLim.iso {q : _ → x.Cut} (h : LawLim u X x q) (e : x ≅ᵦ y)
    {q' : _ → y.Cut} (he : ∀ U, e.fiber.hom.map (q U) = q' U) :
    LawLim u X y q' := by
  intro p
  suffices (x.D.penalize (p.push q)).law = (y.D.penalize (p.push q')).law by
    rw [← this]
    exact h p
  have c := e.crops_map.penalize (p.push q)
  rw [Penalty.push_push, funext he] at c
  exact Degree.law_congr _ (funext (fun t => by simpa using! c.call t))

private theorem usc : ∀ᶠ i in (u : Filter ι), (X i).D.RegularUSC :=
  .of_forall fun i => (X i).closed_D.regularUSC

section

variable {M : Type*} [RankLat M] {q : (∀ i, (X i).Cut) → M} {d : Degree M}

/-- The UI criterion. -/
theorem recovers_iff_ui
    (h : Degree.WeakLim u 1 (fun i => (X i).D) d q) (g : ∀ i, (X i).Good (U i)) :
    Degree.Recovers u 1 (fun i => (X i).D) d U (q U) ↔
      UI u (fun i => (X i).sub _ (g i)) ∧ UI u (fun i => (X i).quot _ (g i)) := by
  rw [h.rec_iff_ui usc (.of_forall g)]
  simp only [UI, Bundle.law_sub, Bundle.law_quot, Pi.one_apply, Law.amp,
    Real.toNNReal_one, one_smul]

theorem UI.relax [UFree u] (h : UI u X) (r : RLim u 1 (fun i => (X i).Cut) M) :
    r.Relax (fun i => (X i).D) (r.relax fun i => (X i).D) := by
  apply r.relax_spec
  apply Degree.tails_of_ui usc (.of_forall fun _ => zero_le_one)
  simpa only [Pi.one_apply, Law.amp, Real.toNNReal_one, one_smul] using! h

end

variable {q : (∀ i, (X i).Cut) → x.Cut}

theorem lawLim_of_weakLim (h : Degree.WeakLim u 1 (fun i => (X i).D) x.D q) :
    LawLim u X x q :=
  lawLim_iff.mpr (h.lawLim usc)

/-- Thus prices follow formally from penalized laws. -/
theorem LawLim.prices (h : LawLim u X x q) (hr : RankCompat u 1 q) :
    Prices u X x q where
  law := h
  upper U t ht := by
    apply (x.D.coe_le_extd ..).mp
    apply (h.weakLim hr).upperLim.upper
    intro s hs
    simpa only [Pi.one_apply, one_mul] using! ht s hs
  criterion U g := by
    rw [← recovers_iff_ui (h.weakLim hr) g]
    exact ⟨fun ⟨a,b⟩ => ⟨.of_forall g, a, by simpa only [Pi.one_apply, one_mul] using! b⟩,
      fun c => ⟨c.reg, by simpa only [Pi.one_apply, one_mul] using! c.tendsto⟩⟩

namespace Transport

variable [∀ i, (A i).Tensor] [B.Tensor] [UFree u]
variable {P : Transport u A B} (hultra : P.G.Ultra u)
include hultra

/-- Lift a rational cut recovering, assuming full generic ultraproduct.
Doesn't require surjectivity on bundles. -/
theorem Link.lift_recover_of_ultra (l : P.Link X x) {c : x.Cut} (h : x.Good c) :
    ∃ U, l.Recover U c := by
  have hr := (l.fiber.rLim hultra).relax_iff_weakLim.mpr l.weakLim
  obtain ⟨U, rfl, r, g⟩ := hr.recover_all h
  exact ⟨U, (l.recover_iff_recovers g rfl).mpr r⟩

theorem Link.lift_interval (l : P.Link X x) (h : y.IsIntervalOf x) :
    ∃ Y, Nonempty (P.Link Y y) := by
  obtain ⟨U,hu,s⟩ := h
  obtain ⟨V,r⟩ := l.lift_recover_of_ultra hultra (x.good_generic U)
  let z := x.sub _ r.good
  have : ∃ f : z ⟶ᵦ y, Surjective f.obj := by
    have : ∃ f : z.obj ⟶ₒ y.obj, Surjective f := by
      rw [show z.obj = U.sub from congrArg Cut.sub (x.sat_generic hu)]
      exact s
    obtain ⟨f,hf⟩ := this
    exact ⟨z.ofObj y f, hf⟩
  obtain ⟨f,hf⟩ := this
  obtain ⟨W,t⟩ := (l.sub r).lift_recover_of_ultra hultra f.good_ker
  let e := (z.quot _ t.good).ofIso y (f.obj.quotIso hf f.sat_ker.symm)
  exact ⟨_, ⟨((l.sub r).quot t).relink e⟩⟩

variable (P)

theorem isLimit_of_surj (hs : ∀ x, ∃ X, Nonempty (P.Link X x)) : P.IsLimit where
  ultra := hultra
  lift := hs
  lift_recover l _ h := l.lift_recover_of_ultra hultra h
  ufree := inferInstance

theorem isLimit_of_generates {κ : Sort*} {z : κ → B.Bundle} (hg : Generates z)
    (hs : ∀ j, ∃ X, Nonempty (P.Link X (z j))) : P.IsLimit := by
  refine P.isLimit_of_surj hultra fun x => ?_
  obtain ⟨j,h⟩ := hg x
  obtain ⟨_,⟨l⟩⟩ := hs j
  exact l.lift_interval hultra h

end Transport
end OAI.NumberTheory.BSD.AC

module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.InternalRank
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.AreaReturn
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.OrbitInterior
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Infinitesimal
import OAI.NumberTheory.Transcendence.Shared.TensorAnalysis

/-!
# RankGoal
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open Module MumfordTate

lemma poly_accompaniment : ∀ᵂ M, ∀ {u}, Huge u →
    ∀ {i : Ix} [Finite i.E] {v w : iVec ℤ i.E} {C : iMat ℤ i.E i.E},
      ☆(w = C *ᵥ v) → Poly u (mnorm C) → Poly u (vnorm v) → Poly u (vnorm w) := by
  eventually M =>
  intro u hu i _ v w C eq cp vp
  have := ‡indexWorld
  refine (((i.standard.limited.poly hu).mul' cp ?_ hu).mul' vp ?_ hu).of_le ?_
  · transfer; exact norm_nonneg _
  · transfer; exact norm_nonneg _
  · transfer [eq]; rw [eq]; exact norm_mulVec_le_card ..

abbrev target (X : SystemData) {i : FI} (π : X.i → i) (j : X.X.patch) (r : Root i)
    (x : i → ℂ) (e : TensorExpr) (v : e.idx X.X.n → ℤ) :=
  finrank ℂ ((tangent (sym X.X π j r x)).map (launch e (column v)))

lemma forte (l : Bridges) : ∀ᵂ M, ∀ (X : InternalSystem), ReadyArea X → HodgeEstimates X → Jet.Rank X →
    ∀ {i}, StdArity i → ∀ {u}, Huge u →
    ∀ {π : ★(X.i → i.α)} {j : ★X.X.patch} {r : Chart i} {x : Space i},
      ☆(InArea X.X π j r x) → Pays (.poly u) x → Captures (.low u) r x →
    ∀ {θ}, Captures (.tiny u) θ x →
    ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
    ∀ {v : Jet.Z X e} {C : Jet.ZEnd X e} {f : Selector (X.track e) i},
      Poly u (vnorm v) → Poly u (mnorm C) →
      ☆((e.eval (X.X.P j (x ∘ π))).val *ᵥ (x ∘ f) = column v) →
      ☆(Intertwines X.X.n e C) →
      ☆(FixesTensor (sym X.X π j r x) e (C *ᵥ v)) →
      ☆(target X π j r x e v ≤ finrank ℂ (played (X.tensorSystem e) π f θ C x)) := by
  eventually M =>
  intro X a rich rank i hi u hu π j r x area pay low θ tiny e he v C f vp cp eq link keeps
  obtain ⟨D,re,cx⟩ := ‡(berth l) X a u hu hi area low.pay
  have g := a.good
  have := ‡finite_track a.size g he
  have := ‡indexWorld
  have star : Standard ☆(target X π j r x e v) := by
    apply (X.track e).standard.of_le
    transfer
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi _)
  obtain ⟨h,eqh⟩ := star
  obtain ⟨G,y,s,t,w,gg,ey,es,et,ew⟩ :
      ∃ (G : Jet.GSpace X) (y : X.Place) (s t : Jet.V X e) (w : Jet.Z X e),
        ☆(G = sym X.X π j r x) ∧ ☆(y = x ∘ π) ∧
          ☆(s = x ∘ f) ∧ ☆(t = act C s) ∧ ☆(w = C *ᵥ v) := by
    transfer; exact ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩
  suffices test : Jet.Test X u e G h i x π j r D y s t v w by
    have ans := ‡(strong_of_test l) g a.size rank hi test cp
      (by transfer [link,et]; exact ⟨link,et⟩)
      (f := f) (by transfer [es]; exact es) tiny
    rw [eqh] at ans
    transfer [ans]; exact ans
  have wp := ‡poly_accompaniment hu (w := w) (by transfer [ew]; exact ew) cp vp
  refine ⟨hu,he,pay,?_,?_,?_,⟨C,cp.of_le ?_,?_⟩,vp.of_le ?_,wp.of_le ?_,?_,?_,?_,
    ?_,?_,re.fine pay low,?_,?_⟩
  · transfer [ey]; exact ey
  · transfer [ey,area]; rw [ey]; exact area.sector
  · transfer [es]; exact ⟨_,es⟩
  · transfer; exact le_rfl
  · transfer [et]; exact et
  · transfer; exact le_rfl
  · transfer; exact le_rfl
  · transfer [eq,ey,es]; rw [es,ey]; exact eq
  · transfer [eq,link,ey,es,et,ew]
    erw [et,es,ey,ew, ← act_eval link, eq, act_cast]; rfl
  · transfer [gg,ew,keeps]; rw [gg,ew]; exact keeps
  · have k := re.aligned; transfer [k]; exact k
  · transfer [cx]; exact cx
  · intro p hp
    obtain ⟨H,hh,b⟩ := ‡trophy X g rich u hu area re cx hp
    exact ⟨H,hh.poly,by transfer [gg,b]; rw [gg]; exact b⟩
  · transfer [g,area,gg,eqh]
    rw [gg, eqh]
    exact openOrbit (closed_sym g area) _ _

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

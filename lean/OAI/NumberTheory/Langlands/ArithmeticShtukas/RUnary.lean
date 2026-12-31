module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Unary
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Sail
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.FaceValue.Terminal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw

/-!
# Regular unary nominality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {R : RGov g K L} {G : GGov g L}
variable [Theme.GrowLaw] [CableKit] [Lab.BookLaw]
variable {D : Depot L} {q : Fuel} {I : Type} {U : UFrame I}

lemma regular_unary (l : D.Law)
    (days : ∀ d : Donor K, d.p ∉ g.S₀ →
      ∃ (Q : Service g.setup L d.p) (h : Q.RHitch R),
      Q.Standing d q ∧ Q.ROvation d h ∧ Q.FaceValue g D)
    {c : County g K I} (hc : c.OK U) :
    R.Unary D U c.district := by
  intro i x m col hx hm hp
  have hx' : c.Eligible U x.toRamp := ⟨hx.eligible, hc⟩
  obtain ⟨p,k,hk⟩ := hc.high
  obtain ⟨Q,h,sQ,o,y⟩ := days _ (hc.stable.good p)
  obtain ⟨δ,hd⟩ := p.limit hc
  have a := hk.arrives hx' (Draw.after U) sQ.theta
  have w : (Draw.after U).Far (Draw.width (fun _ => ⟨1,one_pos⟩)) :=
    Eventually.of_forall (Draw.tendsto _ _)
  have f := o.finale a hd w
  have fit := a.fitting sQ.theta
  refine y.returns l hp hx.stars hx.slots hx'.nonempty hm f fit w.lim ?_
  filter_upwards [(Draw.after U).tendsto.eventually hk.nonneg] with j hj
  exact ⟨_,_,hj,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas

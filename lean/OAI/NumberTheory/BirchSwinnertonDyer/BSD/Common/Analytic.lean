module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SpecTopology
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic families of scheme points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology

namespace BSD.Common

variable {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [NontriviallyNormedField K]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]
  {f : R →+* K} {a : E}

namespace Sch

/-- Functions analytic at a point. -/
def analyticRing (K : Type) [NontriviallyNormedField K]
    {E : Type} [NormedAddCommGroup E] [NormedSpace K E] (a : E) :
    Subalgebra K (E → K) where
  carrier := {u | AnalyticAt K u a}
  algebraMap_mem' _ := analyticAt_const
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add

abbrev analyticBase (f : R →+* K) (a : E) : R →+* analyticRing K a :=
  (algebraMap K (analyticRing K a)).comp f

def analyticEval (a t : E) : analyticRing K a →+* K :=
  (Pi.evalRingHom _ t).comp (analyticRing K a).val.toRingHom

@[instance_reducible]
def analyticFamily (X : Sch R) (f : R →+* K) (a : E)
    (x : X.pt (analyticBase f a)) (t : E) : X.pt f :=
  X.map (analyticEval a t) (by rfl) x

/-- Analyticity at a point, tested through affine probes. -/
@[instance_reducible]
def AnalyticPtAt (X : Sch R) (x : E → X.pt f) (a : E) : Prop :=
  ∃ p : X.pt (analyticBase f a), X.analyticFamily f a p =ᶠ[𝓝 a] x

variable {X Y : Sch R} {x y : E → X.pt f}

lemma AnalyticPtAt.congr (h : X.AnalyticPtAt x a) (e : x =ᶠ[𝓝 a] y) :
    X.AnalyticPtAt y a :=
  h.imp fun _ p => p.trans e

open scoped BSD.Common.Analytic in
lemma AnalyticPtAt.continuousAt (h : X.AnalyticPtAt x a) : ContinuousAt x a := by
  obtain ⟨p,hp⟩ := h
  have h : ContinuousAt (X.analyticFamily f a p) a :=
    continuousAt_family p _ _ fun s => AnalyticAt.continuousAt s.property
  exact h.congr hp

lemma AnalyticPtAt.app (h : X.AnalyticPtAt x a) (u : X ⟶ Y) :
    Y.AnalyticPtAt (fun t => u.app f (x t)) a := by
  obtain ⟨p,hp⟩ := h
  refine ⟨u.app _ p, ?_⟩
  filter_upwards [hp] with t ht
  rw [← ht]
  exact (u.naturality _ _ p).symm

lemma analyticPtAt_family {g : R →+* S} (p : X.pt g)
    (i : E → S →+* K) (hi : ∀ t, (i t).comp g = f)
    (h : ∀ s, AnalyticAt K (fun t => i t s) a) :
    X.AnalyticPtAt (fun t => X.map (i t) (hi t) p) a := by
  let j := (RingHom.pi i).codRestrict (analyticRing K a) h
  have e : j.comp g = analyticBase f a := by
    ext r t
    exact DFunLike.congr_fun (hi t) r
  exact ⟨X.map j e p, .of_forall fun t => X.map_map _ e (analyticEval a t) rfl p⟩

lemma analyticPtAt_const {p : X.pt f} : X.AnalyticPtAt (fun _ => p) a :=
  (analyticPtAt_family p (fun _ => .id K) (fun _ => rfl)
    (fun _ => analyticAt_const)).congr (.of_forall fun _ => X.map_id p)

lemma analyticPtAt_analyticFamily (p : X.pt (analyticBase f a)) :
    X.AnalyticPtAt (X.analyticFamily f a p) a :=
  ⟨p,.rfl⟩

lemma AnalyticPtAt.comp {g : F → E} {a : F}
    (h : X.AnalyticPtAt x (g a)) (hg : AnalyticAt K g a) :
    X.AnalyticPtAt (x ∘ g) a := by
  obtain ⟨p,hp⟩ := h
  exact (analyticPtAt_family p (fun t => analyticEval (g a) (g t)) (fun _ => rfl)
    (fun s => AnalyticAt.comp s.property hg)).congr
    (hp.comp_tendsto hg.continuousAt)

lemma analyticPtAt_spec {g : R →+* S} {x : E → (spec g).pt f} :
    (spec g).AnalyticPtAt x a ↔ ∀ s, AnalyticAt K (fun t => (x t).val s) a := by
  constructor
  · rintro ⟨p,hp⟩ s
    have h : AnalyticAt K (fun t => ((spec g).analyticFamily f a p t).val s) a :=
      (p.val s).property
    exact h.congr (hp.mono (fun _ e => congrArg (fun z => z.val s) e))
  · exact analyticPtAt_family (specId g) (fun t => (x t).val) (fun t => (x t).property)

end Sch

namespace GS

abbrev AnalyticPtAt (G : GS R) (x : E → G.pt f) (a : E) : Prop :=
  G.space.AnalyticPtAt x a

variable {G H : GS R} {x y : E → G.pt f}

lemma analyticPtAt_const {p : G.pt f} : G.AnalyticPtAt (fun _ => p) a :=
  Sch.analyticPtAt_const

lemma AnalyticPtAt.congr (h : G.AnalyticPtAt x a) (e : x =ᶠ[𝓝 a] y) :
    G.AnalyticPtAt y a :=
  Sch.AnalyticPtAt.congr h e

open scoped BSD.Common.Analytic in
lemma AnalyticPtAt.continuousAt (h : G.AnalyticPtAt x a) : ContinuousAt x a :=
  Sch.AnalyticPtAt.continuousAt h

lemma AnalyticPtAt.app (h : G.AnalyticPtAt x a) (u : G ⟶ H) :
    H.AnalyticPtAt (fun t => u.app f (x t)) a :=
  Sch.AnalyticPtAt.app h u.space

lemma AnalyticPtAt.comp {g : F → E} {a : F}
    (h : G.AnalyticPtAt x (g a)) (hg : AnalyticAt K g a) :
    G.AnalyticPtAt (x ∘ g) a :=
  Sch.AnalyticPtAt.comp h hg

lemma AnalyticPtAt.add (hx : G.AnalyticPtAt x a) (hy : G.AnalyticPtAt y a) :
    G.AnalyticPtAt (fun t => x t + y t) a := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  change G.pt _ at p q
  refine ⟨p + q, ?_⟩
  filter_upwards [hp,hq] with t h k
  rw [← h, ← k]
  exact map_add (G.map _ _) p q

lemma AnalyticPtAt.neg (hx : G.AnalyticPtAt x a) :
    G.AnalyticPtAt (fun t => -x t) a :=
  hx.app (-𝟙 G)

lemma AnalyticPtAt.sub (hx : G.AnalyticPtAt x a) (hy : G.AnalyticPtAt y a) :
    G.AnalyticPtAt (fun t => x t - y t) a := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

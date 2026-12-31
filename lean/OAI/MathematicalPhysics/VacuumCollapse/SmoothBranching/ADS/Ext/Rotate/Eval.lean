module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageRaw

/-!
# Symmetry for evaluated fields

Transfer the matching through formal degrees to the fields that are
actually used, after truncation and evaluation. This includes the
generators and mean corrections, hence we can also transfer through
an optical homotopy.

* `PassageMatch`: relation for passage data on a single clock axis
* `EvalMatch`: relation for the fields of a score at truncation `d`
* `ScoreSync.eval`: formal synchronization implies `EvalMatch`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open Avg Score ZoomCalc

variable [Zoom] {σ : Type} [Finite σ]

/-! ## A passage -/

section

variable {i : Type}

/-- Matching passage data. -/
structure PassageMatch (φ : Map) (Y : Port) (c : K) (flip : Bool)
    (P P' : Passage i) : Prop where
  cap : P'.cap = P.cap
  G (ℓ) : WaveMatch φ Y c (Mirror flip) 1 (P.G ℓ) (P'.G ℓ)
  V (ℓ) : PhaseMatch φ Y c 2 (P.V ℓ) (P'.V ℓ)

variable {φ : Map} {Y : Port} {c : K} {flip : Bool}

namespace PassageMatch

variable {P P' : Passage i} (h : PassageMatch φ Y c flip P P')

include h

theorem gen (t) : WaveMatch φ Y c (Mirror flip) 1 (P.gen t) (P'.gen t) := by
  rw [Passage.gen, Passage.gen, h.cap]
  exact AdditiveMatch.sum fun ℓ _ => (h.G ℓ).smul _

theorem addend (t) : PhaseMatch φ Y c 2 (P.addend t) (P'.addend t) := by
  rw [Passage.addend, Passage.addend, h.cap]
  exact AdditiveMatch.sum fun ℓ _ => (h.V ℓ).smul _

theorem ham [Finite i] [IntegrationTheory] {H H' : OP i}
    (hm : WaveMatch φ Y c (Mirror flip) 2 H H')
    (hl : ∀ z ∈ Y, Lifts (fun θ => H (θ, z))) (t) :
    WaveMatch φ Y c (Mirror flip) 2 (P.ham H t) (P'.ham H' t) :=
  AdditiveMatch.add
    (AdditiveMatch.add (hm.mean hl).inert ((hm.osc hl).smul _)) (h.addend t).inert

theorem tax [ArcTheory] (hc : c ≠ 0) (hy : ∀ ⦃y⦄, y ∈ Y → NearZ y Y)
    (hp : ∀ y ∈ Y, HolAt (P.addend 1) y) {d d' : Device i}
    (hd : ShapeMatch φ Y c d d') :
    PhaseMatch φ Y c 0 (P.tax d) (P'.tax d') :=
  (h.addend 1).trace_match hc hy hp hd.M

end PassageMatch

theorem AxisSync.eval [Finite i] {π : Equiv.Perm σ} {D} {d d' : Device i} {H H'}
    (h : AxisSync φ Y c flip π D d d' H H')
    {k} (hk : ∀ ⦃n⦄, MI.size n ≤ k → n ∈ D) :
    PassageMatch φ Y c flip (d.passage k H) (d'.passage k H') := by
  refine ⟨rfl, fun ℓ => ?_, fun ℓ => ?_⟩
  all_goals
    simp only [Device.passage]
    split
    case isFalse => exact AdditiveMatch.zero
  · exact (h.gen ℓ).eval hk
  · exact (h.flux ℓ).eval hk

end

/-! ## Score -/

variable {t : Tune}

/-- Matching at truncation `d`. -/
structure EvalMatch (φ : Map) (U : Set K4) (Y : Port) (c : K) (flip : t.Note → Bool)
    (d : ℕ) (s s' : Score t) (k k' : Ink t σ) : Prop where
  lambda : s'.Λ = φ.scalar s.Λ
  bed : FieldMatch φ U (k.bed.eval d) (k'.bed.eval d)
  seed (a) : ProfileMatch φ U (Mirrors flip) ((k.seed a).eval d) ((k'.seed a).eval d)
  wave (a) : ProfileMatch φ U (Mirrors flip) ((s.wave k a).eval d) ((s'.wave k' a).eval d)
  fabric : ProfileMatch φ U (Mirrors flip) ((s.fabric k).eval d) ((s'.fabric k').eval d)
  corr : ProfileMatch φ U (Mirrors flip) ((s.corr k).eval d) ((s'.corr k').eval d)
  dens : ProfileMatch φ U (Mirrors flip) ((s.dens k).eval d) ((s'.dens k').eval d)
  h (u) : ProfileMatch φ U (Mirrors flip) ((s.h k u).eval d) ((s'.h k' u).eval d)
  e (u) : ProfileMatch φ U (Mirrors flip) ((s.e k u).eval d) ((s'.e k' u).eval d)
  ham {u} : IsLowerSet u →
    WaveMatch φ Y c (Mirrors flip) 2 ((s.ham k u).eval d) ((s'.ham k' u).eval d)
  passage (a) ⦃θ θ'⦄ : Mirrors flip θ θ' →
    PassageMatch φ Y c (flip a)
      (s.rig.passage d (principal (s.fabric k)) a θ)
      (s'.rig.passage d (principal (s'.fabric k')) a θ')
  shape (a) ⦃θ θ'⦄ : Mirrors flip θ θ' →
    ShapeMatch φ Y c (s.rig.dev a θ) (s'.rig.dev a θ')

variable {φ : Map} {U : Set K4} {Y : Port} {c : K} {flip : t.Note → Bool}
  {s s' : Score t} {k k' : Ink t σ} {d : ℕ}

theorem ScoreSync.eval {π D} (h : ScoreSync φ U Y c flip π D s s' k k')
    (hd : ∀ ⦃n⦄, MI.size n ≤ d → n ∈ D) :
    EvalMatch φ U Y c flip d s s' k k' where
  lambda := h.lambda
  bed := h.bed.eval hd
  seed a := (h.seed a).eval hd
  wave a := (h.wave a).eval hd
  fabric := h.fabric.eval hd
  corr := h.corr.eval hd
  dens := h.dens.eval hd
  h u := (h.h u).eval hd
  e u := (h.e u).eval hd
  ham hu := (h.ham hu).eval hd
  passage a _ _ ht := (h.axis a ht).eval hd
  shape := h.shape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

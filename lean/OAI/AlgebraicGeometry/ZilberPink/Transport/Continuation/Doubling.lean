module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.EndpointData
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.ArchimedeanChart
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof

/-!
Tape realization of signal families and doubling. Cf *Arithmetic estimates* CompositeHeights ArcInput and LuteMap.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane
open VolumeComparison Puiseux CompositeHeights
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {p : Pool} {n r c : ℕ}

abbrev TransportMatrices (p : Pool) (L : TensorBand) := Signal p → MatrixFamily L
abbrev Signal.σ (t : Signal p) := Port.restrictQ t.φ

def PuiseuxRealizable (n : ℕ) (b : TransportMatrices p L) : Prop :=
  0 < n ∧ ∀ᶠ o in atTop, ∃ a : Tape L,
    (∀ l i d, p.MeshSubfield o n d (a l i d)) ∧
    ∀ t : Signal p, p.PuiseuxDomain t.σ t.place → LocalStep.read t.σ t.place a = b t

lemma FourierArray.liquid [FiniteDimensional ℚ E]
    (R : FourierArray m V c) (tax : p.tax = c) {q q' : Port m.P}
    (x : PuiseuxLift R.toKit q p) (y : PuiseuxLift R.toKit q' p) :
    PuiseuxRealizable 1 (fun t => R.step (x.eval t) (y.eval t)) := by
  obtain ⟨o,a,w,e⟩ := R.reliable.arithmetic tax x.wick y.wick x.meter y.meter
  exact ⟨by decide,(eventually_ge_atTop o).mono (fun _ l =>
    ⟨a,fun _ _ _ => .seed ((w ..).mono l),fun t _ => e _ _ t.wet⟩)⟩

variable {b b' : TransportMatrices p L}

lemma PuiseuxRealizable.mono (h : PuiseuxRealizable n b) (l : n ≤ r) : PuiseuxRealizable r b :=
  ⟨h.1.trans_le l, h.2.mono (by rintro _ ⟨a,w,e⟩; exact ⟨a,fun _ _ _ => (w ..).mono l,e⟩)⟩

lemma PuiseuxRealizable.one : PuiseuxRealizable 1 (1 : TransportMatrices p L) :=
  ⟨by decide,.of_forall fun _ => ⟨1,fun _ _ _ => Knot.one,
    fun _ _ => by funext _ _ _; exact Puiseux.evalM_one⟩⟩

-- adapts Pilot
private lemma evalM_pmat {X : Type} [DecidableEq X] (e : Equiv.Perm X)
    {σ : qbar →+* ℂ} {z : Place} :
    evalM σ z (e.pmat _) = e.pmat ℂ := by
  rw [← Equiv.pmat_map e (HahnSeries.C : qbar →+* PuiseuxField),Puiseux.evalM_C,Equiv.pmat_map]

lemma liquid_token (σ : Token L) : PuiseuxRealizable 1 (fun _ : Signal p => token L σ) :=
  ⟨by decide, .of_forall fun _ => ⟨fun _ _ _ => (thump σ).pmat _,fun _ _ _ => .perm _,
    fun _ _ => by funext _ _ _; exact evalM_pmat _⟩⟩

lemma PuiseuxRealizable.mul (h : PuiseuxRealizable n b) (g : PuiseuxRealizable r b') : PuiseuxRealizable (n+r) (b*b') := by
  obtain ⟨n0,u⟩ := h
  obtain ⟨r0,v⟩ := g
  refine ⟨by omega,?_⟩
  filter_upwards [u,v] with o ⟨a,w,e⟩ ⟨a',w',e'⟩
  refine ⟨a*a',fun _ _ _ => (Knot.mul
    (Knot.mono (w ..) (le_max_left n r)) (Knot.mono (w' ..) (le_max_right n r))).mono (by omega),fun t l => ?_⟩
  rw [Pi.mul_apply, ← e t l, ← e' t l]
  funext _ _ _
  exact Puiseux.evalM_mul ((w ..).read l le_rfl).1 ((w' ..).read l le_rfl).1

private lemma evalM_double {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {σ : qbar →+* ℂ} {z : Place} {A B : Matrix (X × Y) (X × Y) PuiseuxField}
    (a : AbsoluteM σ z A) (b : AbsoluteM σ z B) :
    evalM σ z (double A B).val = (double (evalM σ z A) (evalM σ z B)).val := by
  let A' : Matrix (X × Y) (X × Y) (absoluteRing σ z) := .of fun i j => ⟨A i j,a i j⟩
  let B' : Matrix (X × Y) (X × Y) (absoluteRing σ z) := .of fun i j => ⟨B i j,b i j⟩
  have e : (double A' B').val.map _ = (double A B).val :=
    double_map _ _ (absoluteRing σ z).subtype
  rw [← e]
  exact double_map A' B' (evalRingHom σ z)

def pulse {o} (g : MeshData p o n L) (t : Signal p) : L.MetricVelocity :=
  fun u i d => evalM t.σ t.place (g.g u i d).val

lemma liquid_twin {b : Bool → TransportMatrices p L} (h : ∀ i, PuiseuxRealizable n (b i)) :
    ∃ o, ∃ g : MeshData p o (n+8) L,
      ∀ t : Signal p, p.PuiseuxDomain t.σ t.place → pulse g t = twins (fun i => b i t) := by
  have : IsDirectedOrder Extras := ⟨by
    intro i j
    obtain ⟨a,r,r'⟩ := exists_ge_ge i.1 j.1
    obtain ⟨b,s,s'⟩ := exists_ge_ge i.2.1 j.2.1
    obtain ⟨c,t,t'⟩ := exists_ge_ge i.2.2 j.2.2
    exact ⟨(a,b,c),⟨r,s,t⟩,r',s',t'⟩⟩
  obtain ⟨o,⟨f,w,e⟩,l,x,r⟩ := ((h false).2.and (h true).2).exists
  refine ⟨o,⟨fun u i d => double (f u i d) (l u i d),fun _ _ _ =>
    ⟨splice_double (w ..) (x ..),det_double ..⟩⟩, fun t v => ?_⟩
  funext u i d
  unfold twins; dsimp only
  rw [← e t v, ← r t v]
  exact evalM_double ((w ..).read v le_rfl).1 ((x ..).read v le_rfl).1

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

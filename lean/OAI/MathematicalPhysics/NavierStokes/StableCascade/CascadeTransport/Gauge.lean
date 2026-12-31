module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TripLaw
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import OAI.Analysis.AsymptoticField.Matrix

/-!
# Cell coefficients and shot recordings

* `Motor`: coefficient histories in the model field.
* `Stamp`: one cell shot, also on variations.
* `gust`: read off the drift at any spatial point.
* `matrix`: projected symmetric part of the diffusion.
* `Fine`: closed model subspace in which we can go to higher grades.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution Set
open scoped FastCol FastVector

variable [Scale]

abbrev Motor := Col Lane × CCad Mat3

-- Cache instances for work with the parabolic stage.
namespace FastWire
fast_instances Wire [SeminormedAddCommGroup, NormedSpace ℝ]
fast_instances Motor [NormedAddCommGroup, SeminormedAddCommGroup, NormedSpace 𝓡]
@[reducible] scoped instance (priority := high) : Model Motor (fun _ => Wire) := inferInstance
scoped instance (priority := high) : ModelNorm Motor (fun _ => Wire) := inferInstance
end FastWire

open scoped FastWire

section
variable [Params]

namespace Raw

abbrev Parcel (d : Dock) (i : ℕ) := Pkt grade (radius d i)
abbrev Stream (l : Leg) (i : ℕ) := PktStream grade (radius (lands l) i)

def shoot (l : Leg) (i : ℕ) (w : Wire) (z : Parcel (embarks l) i) : Stream l i :=
  cut _ (flow l.start l.stop w z.toSm)

def shot (l : Leg) (i : ℕ) (w : Dot Wire) (z : Dot (Parcel (embarks l) i)) :
    Dot (Stream l i) :=
  (shoot l i w.val z.val,
    cut _ (tangent l.start l.stop w.val z.val.toSm w.vel z.vel.toSm))

end Raw

abbrev Stream (l : Leg) := CStream grade (radius (lands l))

/-- A stamp records that a modeled trajectory matches a real shot (including
variation, and through trim) for any representatives of inputs. -/
def Stamp (l : Leg) (w : Dot Motor) (z : Dot (Parcel (embarks l))) (x : Dot (Stream l)) : Prop :=
  ∀ ⦃w₀ z₀⦄, Represents w₀ w → Represents z₀ z → Represents (fun i => Raw.shot l i (w₀ i) (z₀ i)) x

end

/-! ## Reading coefficients -/

open scoped Matrix Matrix.Norms.Elementwise

def peekL (u : AsymptoticVector3) : Col Sheet →L[𝓡] AsymptoticVector3 :=
  eval3 (fun _ => Sm.eval) u

def peek (x : Col Sheet) (u : AsymptoticVector3) : AsymptoticVector3 := peekL u x

omit [Scale] in
private lemma peek_ok : Eval3OK (fun _ => (Sm.eval : R3 → Sheet →L[ℝ] R3)) :=
  fun _ f => f.bound.order (by decide)

lemma peek_represents {x : Col Sheet} {f u v} (hx : Represents f x) (hu : VRep v u) :
    VRep (fun i => f i (v i)) (peek x u) :=
  peek_ok.rep hx hu

lemma peek_ni : NearlyInternal (Function.uncurry peek) := peek_ok.ni

def gust (x : Col Lane) (u : AsymptoticVector3) : MCad AsymptoticVector3 :=
  MCad.post (Function.uncurry peek) ((Breeze.trace x).prod (.const u))

@[simp] lemma gust_apply (x : Col Lane) (u : AsymptoticVector3) (t) :
    gust x u t = peek (Breeze.trace x t) u := by
  simp [gust, MCad.post_apply peek_ni]

lemma gust_represents {x : Col Lane} {f u v t t₀}
    (hx : Represents f x) (hu : VRep v u) (ht : Represents t₀ t) :
    VRep (fun i => f i (t₀ i) (v i)) (gust x u t) := by
  rw [gust_apply]; exact peek_represents (Breeze.trace_represents hx ht) hu

lemma peek_le (x : Col Sheet) (u : AsymptoticVector3) : ‖peek x u‖ ≤ ‖x‖ :=
  peek_ok.bound ..

lemma gust_le (x : Col Lane) (u : AsymptoticVector3) : ‖gust x u‖ ≤ ‖x‖ := by
  rw [← Breeze.norm_trace x]
  exact MCad.norm_le_iff.mpr fun t => by
    rw [gust_apply]
    exact (peek_le ..).trans (MCad.norm_apply_le ..)

@[simp] lemma peek_zero (u : AsymptoticVector3) : peek 0 u = 0 :=
  map_zero (peekL u)

lemma peek_add (x y : Col Sheet) (u : AsymptoticVector3) :
    peek (x + y) u = peek x u + peek y u :=
  map_add (peekL u) x y

lemma peek_smul (c : 𝓡) (x : Col Sheet) (u : AsymptoticVector3) :
    peek (c • x) u = c • peek x u :=
  map_smul (peekL u) c x

lemma gust_ni : NearlyInternal (Function.uncurry gust) :=
  MCad.ni <| by
    exact ⟨fun _ p => (p.1.1 p.2 (WithLp.toLp 2 p.1.2)).ofLp,
      fun _ _ _ hp => gust_represents hp.1.1 (v := fun _ => WithLp.toLp 2 _) hp.1.2 hp.2⟩

def sym (x : Col Mat3) : AsymptoticMatrix3 :=
  (2 : 𝓡)⁻¹ • (toMc x + (toMc x)ᵀ)

lemma sym_represents {x : Col Mat3} {f} (hx : Represents f x) :
    MRep (fun i => (2 : ℝ)⁻¹ • (f i + transp (f i))) (sym x) :=
  (hx.mc.add hx.mc.transp).smul ((Represents.ofNat 2).inv two_ne_zero)

lemma sym_ni : NearlyInternal sym :=
  ⟨fun _ x => matEquiv.symm ((2 : ℝ)⁻¹ • (x + transp x)), fun _ _ _ => sym_represents⟩

def matrix (w : Motor) : MCad AsymptoticMatrix3 := MCad.post sym w.2

lemma matrix_apply (w : Motor) (t) : matrix w t = sym (w.2 t) :=
  MCad.post_apply sym_ni w.2 t

lemma matrix_represents {w : Motor} {w₀ t t₀} (hw : Represents w₀ w) (ht : Represents t₀ t) :
    MRep (fun i => G (w₀ i) (t₀ i)) (matrix w t) := by
  rw [matrix_apply]; exact sym_represents (Rep.atCad hw.2 ht)

lemma matrix_ni : NearlyInternal matrix :=
    (MCad.ni_post sym_ni).comp (by fun_prop) (Set.mapsTo_univ ..)

/-- Room to apply the real parabolic equation and its estimates. -/
def Roomy [Params] (l : Leg) (w : Motor) : Prop :=
  ∀ w₀, Represents w₀ w →
    Ev i, ParabolicEvolution.Elliptic l.start l.stop (w₀ i) (scalePower (-0.35 * Expo.visc) i) ∧
      ∀ t, ‖(w₀ i).1 t - Sm.const ((w₀ i).1 t 0)‖ ≤ scalePower (-0.5 * Expo.visc) i

/-! ## Even breezes -/

section
variable {m : ℕ} {B C : RepresentativeSequence (Breeze m)}

/-- Grade costs have a single upper power bound. -/
def EvenBreeze (B : RepresentativeSequence (Breeze m)) : Prop :=
  ∃ a : ℝ, ∀ k, (fun i => (B i).atOrder k) ≼ scalePower a

lemma EvenBreeze.sub (h : EvenBreeze B) (g : EvenBreeze C) : EvenBreeze (B - C) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  refine ⟨max a b, fun k => ?_⟩
  simp only [Pi.sub_apply, Breeze.sub_atOrder]
  exact ((ha k).mono_scalePower (le_max_left ..)).sub ((hb k).mono_scalePower (le_max_right ..))

end

/-- Representable by even breezes. Closed in this model norm because we can
sharpen the grade costs. -/
def Fine (x : Col Lane) : Prop :=
  ∃ X, Represents X x ∧ EvenBreeze X

namespace Fine

variable {x y : Col Lane}

theorem zero : Fine 0 :=
  ⟨0, Represents.zero, 0, fun _ => Growth.zero⟩

theorem smul (c : 𝓡) (hx : Fine x) : Fine (c • x) := by
  obtain ⟨X, hX, a, ha⟩ := hx
  obtain ⟨C, hC⟩ := exists_represents c
  obtain ⟨b, hb⟩ := hC.poly
  refine ⟨_, hC.smul hX, b + a, fun k => ?_⟩
  simp only [Breeze.smul_atOrder]
  exact hb.smul_scalePower (ha k)

theorem neg (hx : Fine x) : Fine (-x) := by simpa using hx.smul (-1)

theorem sub (hx : Fine x) (hy : Fine y) : Fine (x - y) :=
  let ⟨_, r, e⟩ := hx
  let ⟨_, s, d⟩ := hy
  ⟨_, r.sub s, e.sub d⟩

theorem add (hx : Fine x) (hy : Fine y) : Fine (x + y) := by
  simpa using hx.sub hy.neg

theorem sharp (hx : Fine x) {a : ℝ} (h : ‖x‖ ≤ Real.exp a) :
    ∃ X, Represents X x ∧ ∀ k, (fun i => (X i).atOrder k) ≼ scalePower a := by
  obtain ⟨X, hX, _, ha⟩ := hx
  exact ⟨X, hX, Breeze.sharpen_flat (hX.norm_le_exp_iff.mp h) ha⟩

theorem isClosed : IsClosed {x | Fine x} := by
  apply isClosed_price (fun k _ f => f.atOrder k) (fun _ => 0)
  · simp only [add_zero]
    exact fun _ h _ => sharp h
  · simp only [add_zero]
    exact fun _ F h a hg => ⟨F, h, a, hg⟩

/-- The fine subspace as histories. -/
def Trace (f : Hyper ℝ → Col Sheet) : Prop := ∃ x, Fine x ∧ ∀ t, Breeze.trace x t = f t

theorem trace (hx : Fine x) : Trace (Breeze.trace x) := ⟨_, hx, fun _ => rfl⟩

theorem Trace.fine (h : Trace (Breeze.trace x)) : Fine x := by
  obtain ⟨y, hy, e⟩ := h
  have : y = x := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← Breeze.norm_trace, map_sub, MCad.ext e]
    simp
  rwa [← this]

theorem Trace.add {f g} (hf : Trace f) (hg : Trace g) : Trace (fun t => f t + g t) := by
  obtain ⟨x, hx, hf⟩ := hf
  obtain ⟨y, hy, hg⟩ := hg
  exact ⟨x + y, hx.add hy, fun _ => by rw [map_add, MCad.add_apply, hf, hg]⟩

theorem Trace.scale (c : MCad 𝓡) {f} (hf : Trace f) : Trace (fun t => c t • f t) := by
  obtain ⟨x, ⟨X, hX, a, ha⟩, hx⟩ := hf
  obtain ⟨C, hC⟩ := exists_represents c
  obtain ⟨b, hb⟩ := hC.poly
  let Y : RepresentativeSequence Lane := fun i => Breeze.mk (fun t => C i t • X i t) fun k =>
    ((C i).isCad.prod ((X i).isCad_all k)).map (continuous_fst.smul continuous_snd)
  have hg (k) : (fun i => (Y i).atOrder k) ≼ scalePower (b + a) := by
    apply hb.mul_bound_scalePower (ha k)
    refine holds_of_all fun i => (Breeze.norm_le_iff _).mpr fun t => ?_
    change ‖C i t • (X i).atOrder k t‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul ((C i).norm_apply_le t) (((X i).atOrder k).norm_apply_le t)
      (norm_nonneg _) (norm_nonneg _)
  obtain ⟨y, hy⟩ : ∃ y : Col Lane, Represents Y y := poly_iff_represents.mp ⟨_, hg _⟩
  refine ⟨y, ⟨Y, hy, _, hg⟩, ?_⟩
  intro t
  obtain ⟨T, hT⟩ := exists_represents t
  dsimp only
  rw [← hx t]
  exact (Breeze.trace_represents hy hT).eq ((Rep.atCad hC hT).smul (Breeze.trace_represents hX hT))

end Fine
end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes

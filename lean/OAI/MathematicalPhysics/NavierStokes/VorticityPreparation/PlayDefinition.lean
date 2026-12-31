module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.Hyperfinite.TimelineDefs
public import OAI.Analysis.AsymptoticField.Thicken
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.NI

/-!
# Motion timelines in a workspace

A good `Play` packages a time-dependent volume map with workspace,
driven there by harmonic **velocity** jets (`VJet 2`). It needn't
start at the identity. The commands and maps are quantitative even
during an elementary synthesis pulse. The path includes excursions
outside the active cylinder; thus we cover ambient stability uses too.

Here we give the definitions, basic API, and an interface `Play.Laws` (or
`Play.API` uniformly in the scale) to replay operations needing the harmonic
polynomial theory. Replay lemmas not needing that theory: see `Regular`.
Elementary pulse construction: see `Pulse`.

Use `open scoped FastCol`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite PlanarIsometry
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic.Wind

open Set
open scoped FastCol

variable [Scale]

/-- A time-dependent spatial map, inverse, and generator. -/
structure Play where
  f : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  b : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  cmd : 𝓡 → Col (VJet 2)

namespace Play

/-- Programmed velocity. -/
def prog (P : Play) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 := VJet.ceval (P.cmd t)

/-- Joint symbol test for a map at one time and one point. Time width `T`,
space width `L`, output width 1. -/
def Maps (T L : ℝ) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  ∀ ⦃d : ℝ⦄, 0 < d → d ≤ 1 → ∀ ⦃p q⦄,
    WDisc t (T * d) p → WDisc x (L * d) q →
      WDisc (f t x) d (fun z => f (p z) (q z))

/-- Pointwise and local-in-time playback constraints (see `Good` for parameters). -/
structure At (P : Play) (W ε T L : ℝ) (t : 𝓡) : Prop where
  left : Function.LeftInverse (P.b t) (P.f t)
  right : Function.RightInverse (P.b t) (P.f t)
  norm (x) : max 1 ‖P.f t x‖ = max 1 ‖x‖
  det (x) : (jacobianWithin univ (P.f t) x).det = 1
  ode {x} : ‖x‖ ≤ W →
    HasDerivAt (fun s => P.f s x) (VJet.ceval (P.cmd t) (P.f t x)) t
  twist : ∃ k : 𝓡, ‖k‖ ≤ 1 ∧ ∀ x : AsymptoticVector3, 1 < ‖x‖ → ‖x‖ ≤ W →
    ‖P.f t x - AsymptoticSynthesis.twist k x‖ ≤ ε
  on_cmd ⦃p⦄ : WDisc t T p → BDisc (fun z => P.cmd (p z)) T⁻¹
  on_f {x} : ‖x‖ ≤ 1 → Maps T L P.f t x
  on_b {x} : ‖x‖ ≤ 1 → Maps (T * L) L P.b t x
  out_f {x} : 1 < ‖x‖ → Maps T T P.f t x
  out_b {x} : 1 < ‖x‖ → Maps T T P.b t x

/--
Valid on a time set, with workspace radius W, exterior twist error ε,
command time width T, inner spatial width L. Widths independently ∈ (0,1];
usually L all the way to 1 at an elementary step, but far smaller than T
for a long composition.

Usually `S` is open and thick at norm scale `T`. Thickness not required here:
the test in `At` already probes the map through the norm `T` collar
(of norm radius `T*L` for the inner inverse).
-/
structure Good (P : Play) (W ε T L : ℝ) (S : Set 𝓡) : Prop where
  workspace : 1 ≤ W
  error : 0 ≤ ε
  time_pos : 0 < T
  space_pos : 0 < L
  time_le : T ≤ 1
  space_le : L ≤ 1
  at' : ∀ t ∈ S, P.At W ε T L t
  ni_f : NearlyInternalOn (Function.uncurry P.f) (S ×ˢ univ)
  ni_b : NearlyInternalOn (Function.uncurry P.b) (S ×ˢ univ)
  ni_cmd : NearlyInternalOn P.cmd S

/-- Joint near-internality of a parameterized family over given (parameter, time) domain. -/
structure Family {I : Type} {I₀ : ℕ → Type} [Model I I₀] (P : I → Play)
    (S : Set (I × 𝓡)) : Prop where
  f : NearlyInternalOn (fun p : (I × 𝓡) × AsymptoticVector3 => (P p.1.1).f p.1.2 p.2) (S ×ˢ univ)
  b : NearlyInternalOn (fun p : (I × 𝓡) × AsymptoticVector3 => (P p.1.1).b p.1.2 p.2) (S ×ˢ univ)
  cmd : NearlyInternalOn (fun p => (P p.1).cmd p.2) S

/-! ## Replay operations -/

def idle : Play where
  f _ := id
  b _ := id
  cmd _ := 0

/-- Replay after a fixed map, typically a prefix of the winding. -/
def pre (P : Play) (e inv : AsymptoticVector3 → AsymptoticVector3) : Play where
  f t := P.f t ∘ e
  b t := inv ∘ P.b t
  cmd := P.cmd

/-- Spatial map on the core with width L and unit output variation. -/
structure MapsSpatial (L : ℝ) (e : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn e {x | ‖x‖ ≤ 1}
  jet {x} : ‖x‖ ≤ 1 → JetBound {v | ‖v‖ ≤ L} (fun y => e y - e x) x 1

/-- Condition on the prefix. -/
structure Prefix (L : ℝ) (e inv : AsymptoticVector3 → AsymptoticVector3) : Prop where
  pos : 0 < L
  le : L ≤ 1
  left : Function.LeftInverse inv e
  right : Function.RightInverse inv e
  outside {x} : 1 < ‖x‖ → e x = x
  ni : NearlyInternal e
  ni_inv : NearlyInternal inv
  det {x} : ‖x‖ ≤ 1 → (jacobianWithin univ e x).det = 1
  maps : MapsSpatial L e
  maps_inv : MapsSpatial L inv

/-- Time `t` here corresponds to time `a + b*t` there. -/
def inTime (P : Play) (a b : 𝓡) : Play where
  f t := P.f (a + b * t)
  b t := P.b (a + b * t)
  cmd t := b • P.cmd (a + b * t)

/-- Change coordinates in a command. Defined by the desired evaluation;
`Conjugate` gives the formula in terms of actions on jets. -/
def renameCmd {d : ℕ} (k : O2) (r : 𝓡) (v : Col (VJet d)) : Col (VJet d) :=
  Classical.epsilon fun v' => ∀ x,
    VJet.ceval v' x = r • k.act (VJet.ceval v (r⁻¹ • (k⁻¹).act x))

/-- Conjugate by a symmetry, dilate the scene by a factor `r` of
sharp norm 1. -/
def conj (P : Play) (k : O2) (r : 𝓡 := 1) : Play where
  f t x := r • k.act (P.f t (r⁻¹ • (k⁻¹).act x))
  b t x := r • k.act (P.b t (r⁻¹ • (k⁻¹).act x))
  cmd t := renameCmd k r (P.cmd t)

/-- Glue along a timeline; times in the pieces already absolute. -/
def splice (T : Timeline) (P : Hyper ℕ → Play) : Play where
  f := T.glue (fun i => (P i).f)
  b := T.glue (fun i => (P i).b)
  cmd := T.glue (fun i => (P i).cmd)

def Same (P Q : Play) (t : 𝓡) : Prop :=
  P.f t = Q.f t ∧ P.b t = Q.b t ∧ P.cmd t = Q.cmd t

/-- Along each seam, agreement on the open collar. -/
def Matches (A : Timeline) (P : Hyper ℕ → Play) (T : ℝ) : Prop :=
  ∀ j, j + 1 < A.n → ∀ t, ‖t - A.t (j + 1)‖ < T → (P j).Same (P (j + 1)) t

/-- Two-piece version of splice. -/
def cut (a : 𝓡) (P Q : Play) : Play where
  f t := if t ≤ a then P.f t else Q.f t
  b t := if t ≤ a then P.b t else Q.b t
  cmd t := if t ≤ a then P.cmd t else Q.cmd t

/-- Sitting at a prescribed map, with no command. -/
structure Rest (P : Play) (t : 𝓡) (map : AsymptoticVector3 → AsymptoticVector3) : Prop where
  f : P.f t = map
  cmd : P.cmd t = 0

/-- An elementary pulse playing a given map in unit time, with no
inner spatial cost, resting on definite collars. -/
structure Pulse (P : Play) (W ε T : ℝ) (map : AsymptoticVector3 → AsymptoticVector3) : Prop where
  good : P.Good W ε T 1 univ
  before : ∀ {t}, t ≤ 1 / 3 → P.Rest t id
  after : ∀ {t}, 2 / 3 ≤ t → P.Rest t map

/-- Width budget for an elementary pulse on a synthesis scale `h`. -/
structure Budget (W ε T h : ℝ) : Prop where
  one_le : 1 ≤ W
  workspace : W < Real.exp h
  error : Real.exp (-h) ≤ ε
  time_pos : 0 < T
  time_le : T ≤ Real.exp (-(2 * AsymptoticSynthesis.cost * h))

omit [Scale] in
lemma Budget.pos {W ε T h} (b : Budget W ε T h) : 0 < h :=
  Real.one_lt_exp_iff.mp (b.one_le.trans_lt b.workspace)

omit [Scale] in
lemma Budget.create {C W ε T h} (cost : AsymptoticSynthesis.cost ≤ C)
    (time : T ≤ Real.exp (-(2 * C * h))) (one_le : 1 ≤ W)
    (workspace : W < Real.exp h) (error : Real.exp (-h) ≤ ε) (pos : 0 < T) :
    Budget W ε T h :=
  ⟨one_le, workspace, error, pos, time.trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost (by norm_num))
      (Real.one_le_exp_iff.mp (one_le.trans workspace.le)))))⟩

/-- Replay operations needing harmonic polynomial theory. -/
class Laws [Scale] : Prop where
  good_idle {W ε T} : 1 ≤ W → 0 ≤ ε → 0 < T → T ≤ 1 →
    idle.Good W ε T 1 univ
  inTime {P : Play} {W ε T L} : P.Good W ε T L univ →
    ∀ (a : 𝓡) {b : 𝓡} {r}, 0 < r → r ≤ T → ‖b‖ * r ≤ T →
      (P.inTime a b).Good W ε r L univ
  conj {P : Play} {W ε T L} : P.Good W ε T L univ →
    ∀ (k : O2) {r : 𝓡}, ‖r‖ = 1 → (P.conj k r).Good W ε T L univ

  ceval_renameCmd {d} (k : O2) (r : 𝓡) (v : Col (VJet d)) (x) :
    VJet.ceval (renameCmd k r v) x = r • k.act (VJet.ceval v (r⁻¹ • k⁻¹.act x))
  renameCmd_zero {d} (k : O2) (r : 𝓡) : renameCmd (d := d) k r 0 = 0

  conj_inTime (P : Play) (k : O2) (a b : 𝓡) (r : 𝓡) :
    (P.inTime a b).conj k r = (P.conj k r).inTime a b
  conj_conj (P : Play) (g k : O2) (r s : 𝓡) :
    (P.conj g r).conj k s = P.conj (k * g) (s * r)
  conj_one (P : Play) : P.conj 1 = P

  family_conj {I : Type} {I₀ : ℕ → Type} [Model I I₀]
      {P : I → Play} {S : Set I} : Family P (S ×ˢ univ) →
    ∀ {k : I → O2} {r : I → 𝓡}, NearlyInternalOn k S → NearlyInternalOn r S → (∀ i ∈ S, ‖r i‖ = 1) →
      Family (fun i => (P i).conj (k i) (r i)) (S ×ˢ univ)

class API : Prop where
  laws [Scale] : Laws

attribute [instance] API.laws

namespace Good
export Laws (inTime conj)
end Good

export Laws (good_idle ceval_renameCmd renameCmd_zero conj_inTime conj_conj conj_one family_conj)

/-! ## Basic API -/

variable {P Q : Play} {W ε T L : ℝ} {S : Set 𝓡} {t : 𝓡}

protected lemma ext (f : P.f = Q.f) (b : P.b = Q.b) (c : P.cmd = Q.cmd) : P = Q := by
  cases P; cases Q; congr

lemma At.b_norm (a : P.At W ε T L t) (x) : max 1 ‖P.b t x‖ = max 1 ‖x‖ := by
  rw [← a.norm, a.right]

lemma conj_f (P : Play) (k : O2) (t : 𝓡) (x) :
    (P.conj k).f t x = k.act (P.f t (k⁻¹.act x)) := by
  simp [conj]

lemma Same.refl (P : Play) (t : 𝓡) : P.Same P t := ⟨rfl, rfl, rfl⟩

lemma Same.f (h : P.Same Q t) : P.f t = Q.f t := h.1
lemma Same.b (h : P.Same Q t) : P.b t = Q.b t := h.2.1
lemma Same.cmd (h : P.Same Q t) : P.cmd t = Q.cmd t := h.2.2

lemma Same.symm (h : P.Same Q t) : Q.Same P t := ⟨h.f.symm, h.b.symm, h.cmd.symm⟩

lemma Same.trans {R : Play} (h : P.Same Q t) (g : Q.Same R t) : P.Same R t :=
  ⟨h.f.trans g.f, h.b.trans g.b, h.cmd.trans g.cmd⟩

lemma Same.rest {e} (h : P.Same Q t) (g : Q.Rest t e) : P.Rest t e :=
  ⟨h.f.trans g.f, h.cmd.trans g.cmd⟩

lemma Good.atAll (h : P.Good W ε T L univ) (t : 𝓡) : P.At W ε T L t :=
  h.at' t (mem_univ _)

lemma Good.same {W' ε' T' L'} (h : P.Good W ε T L univ)
    (g : Q.Good W' ε' T' L' univ) (a : P.f t = Q.f t) (b : P.cmd t = Q.cmd t) :
    P.Same Q t := by
  refine ⟨a, ?_, b⟩
  funext x
  rw [← (g.atAll t).right x, ← a, (h.atAll t).left, a, (g.atAll t).left]

lemma Good.same_rest {W' ε' T' L' e} (h : P.Good W ε T L univ)
    (g : Q.Good W' ε' T' L' univ) (a : P.Rest t e) (b : Q.Rest t e) :
    P.Same Q t :=
  h.same g (a.f.trans b.f.symm) (a.cmd.trans b.cmd.symm)

lemma Rest.inTime {a b : 𝓡} {e} (h : P.Rest (a + b * t) e) :
    (P.inTime a b).Rest t e := by
  refine ⟨h.f, ?_⟩
  change b • P.cmd (a + b * t) = 0
  rw [h.cmd, smul_zero]

lemma Rest.pre {e} (h : P.Rest t e) (f g : AsymptoticVector3 → AsymptoticVector3) :
    (P.pre f g).Rest t (e ∘ f) :=
  ⟨congrArg (fun u => u ∘ f) h.f, h.cmd⟩

lemma Rest.conj [Laws] {e} (h : P.Rest t e) (k : O2) (r : 𝓡) :
    (P.conj k r).Rest t (fun x => r • k.act (e (r⁻¹ • k⁻¹.act x))) := by
  constructor
  · change (fun x => r • k.act (P.f t (r⁻¹ • k⁻¹.act x))) = _
    rw [h.f]
  · change renameCmd k r (P.cmd t) = 0
    rw [h.cmd, renameCmd_zero k r]

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {J : Type} {J₀ : ℕ → Type} [Model J J₀]

lemma Good.family_const (h : P.Good W ε T L S) (U : Set I) :
    Family (fun _ => P) (U ×ˢ S) where
  f := h.ni_f.comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd) fun _ g => ⟨g.1.2, g.2⟩
  b := h.ni_b.comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd) fun _ g => ⟨g.1.2, g.2⟩
  cmd := h.ni_cmd.liftRight

lemma Family.reindex {P : I → Play} {A : Set I} (h : Family P (A ×ˢ S))
    {B : Set J} {i : J → I} (hi : NearlyInternalOn i B) (m : MapsTo i B A) :
    Family (fun j => P (i j)) (B ×ˢ S) := by
  have hc := (hi.liftLeft (t := S)).prod NearlyInternalOn.id.snd
  have hf := (hc.liftLeft (t := (univ : Set AsymptoticVector3))).prod NearlyInternalOn.id.snd
  exact ⟨h.f.comp hf fun _ u => ⟨⟨m u.1.1, u.1.2⟩, u.2⟩,
    h.b.comp hf fun _ u => ⟨⟨m u.1.1, u.1.2⟩, u.2⟩,
    h.cmd.comp hc fun _ u => ⟨m u.1, u.2⟩⟩

omit [Scale]

lemma shell_eq {a b : ℝ} (h : max 1 a = b) (hb : 1 < b) : a = b := by
  subst b
  exact (max_eq_right ((lt_max_iff.mp hb).resolve_left (lt_irrefl _)).le).symm

lemma shell_outer {a b : ℝ} (h : max 1 a = max 1 b) (hb : 1 < b) : a = b :=
  shell_eq (h.trans (max_eq_right hb.le)) hb

lemma shell_le {a b r : ℝ} (h : max 1 a = max 1 b) (hr : 1 ≤ r) (hb : b ≤ r) : a ≤ r :=
  (le_max_right ..).trans (h.trans_le (max_le hr hb))

end Play

def justPlay (g : AsymptoticSynthesis.Piece) : Play where
  f := g.f
  b := g.b
  cmd := g.cmd

/-- Pulse playing a synthesis program in the middle third of a unit interval. -/
def pulsePlay (g : AsymptoticSynthesis.Piece) : Play :=
  (justPlay g).inTime (-1) 3

end VorticityPreparation.Asymptotic.Wind

namespace VorticityPreparation.Quiet

open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol

variable [Scale]

/-- Like `Play.Pulse`, allowing collars to be any width (but the width
has to be in the budget). -/
structure Sound (W ε T : ℝ) (P : Play) : Prop where
  good : P.Good W ε T 1 univ
  before ⦃t⦄ : t ≤ 0 ∨ ‖t‖ < T → P.Rest t id
  after ⦃t⦄ : 1 ≤ t ∨ ‖t - 1‖ < T → P.Rest t (P.f 1)

end VorticityPreparation.Quiet

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Odd
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Arc
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Physical
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Shore
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss

open Euler Hol

/-- Every polynomial vanishing on s vanishes on the special affine group. -/
@[expose] public def PolynomialDense (s : Set Mat) : Prop :=
  ∀ p : MvPolynomial (Fin 3 × Fin 3) ℝ,
    (∀ x ∈ s, MvPolynomial.eval (fun i => x i.1 i.2) p = 0) →
      ∀ g : Mat, Special g → MvPolynomial.eval (fun i => g i.1 i.2) p = 0

@[expose] public def PortHolonomy : Prop :=
  ∀ m : Wedge, m.Ordered →
    ∃ D : Wall, ∀ h : ℝ, h < 0 →
      ∃ H : Harbor, H.split = D.split ∧ H.ParaAt m h ∧
        let P := dock H m h
        IsDock P ∧ Rich P ∧ PolynomialDense P.values

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss

/-!
## Regular passages and the dock laws

* Differential consequences of an `Extends` witness.
* Verification of the abstract passage axioms `IsDock`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set Triple
open scoped ContDiff Matrix.Norms.Operator Real

variable {F G : JSect → Sect} {δ ε : JSect → Plane}
  {f g : Passage} {z : Plane} {H : Harbor} {m : M} {h : ℝ}

namespace Extends

variable (he : Extends F f z)
include he

lemma contDiff : ContDiffAt ℝ ∞ F (onCol (inlet f z)) :=
  he.smooth.self_of_nhds

lemma contDiff_graph : ContDiffAt ℝ ∞ f z :=
  he.smooth_graph.self_of_nhds

lemma diff : DifferentiableAt ℝ F (onCol (inlet f z)) :=
  he.contDiff.differentiableAt (by simp)

lemma continuous_inlet : ContinuousAt (fun u => onCol (inlet f u)) z :=
  onCol.continuous.continuousAt.comp
    (continuousAt_fst.prodMk he.contDiff_graph.continuousAt.fst.fst)

lemma apply : F (onCol (inlet f z)) = (0, outlet f z) :=
  he.matches_graph.self_of_nhds.1

lemma odd_eq : odd F (inlet f z) = (f z).2 :=
  he.matches_graph.self_of_nhds.2

lemma eventually : ∀ᶠ a in 𝓝 z, Extends F f a := by
  filter_upwards [he.continuous_inlet.eventually he.smooth.eventually_nhds,
    he.smooth_graph.eventually_nhds, he.matches_graph.eventually_nhds]
    with _ h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

def phases (f : Passage) (z : Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (fun u => (f u).1) z

lemma dph : HasFDerivAt (fun u => (f u).1) (phases f z) z :=
  (he.contDiff_graph.fst.differentiableAt (by simp)).hasFDerivAt

lemma relation (v : Plane) :
    (fderiv ℝ F (onCol (inlet f z))) (onCol (v.1, (phases f z v).1)) =
      (0, v.2, (phases f z v).2) := by
  have hl := he.diff.hasFDerivAt.comp (f := fun u => onCol (inlet f u)) z
    (onCol.hasFDerivAt.comp z (hasFDerivAt_fst.prodMk he.dph.fst))
  have hr := (hasFDerivAt_const (0 : Plane) z).prodMk (hasFDerivAt_snd.prodMk he.dph.snd)
  have hd := hl.unique (hr.congr_of_eventuallyEq (he.matches_graph.mono fun _ h => h.1))
  exact DFunLike.congr_fun hd v

lemma pivot_mul :
    (phases f z (0, 1)).1 * ((fderiv ℝ F (onCol (inlet f z))) (0, 0, 0, 1)).2.1 = 1 := by
  let a := (phases f z (0, 1)).1
  have heq : (0, a) = a • ((0, 1) : Plane) :=
    Prod.ext (mul_zero _).symm (mul_one _).symm
  have h := he.relation (0, 1)
  rw [heq, map_smul, map_smul] at h
  exact congrArg (fun p : Sect => p.2.1) h

/-- Nonzero derivative from first phase to second binding. -/
public lemma pivot :
    ((fderiv ℝ F (onCol (inlet f z))) (0, 0, 0, 1)).2.1 ≠ 0 :=
  (mul_ne_zero_iff.mp (he.pivot_mul.trans_ne one_ne_zero)).2

lemma dy_ne : (phases f z (0, 1)).1 ≠ 0 :=
  (mul_ne_zero_iff.mp (he.pivot_mul.trans_ne one_ne_zero)).1

open ContinuousLinearMap in
lemma col : ColTangent F (inlet f z) := by
  let L : Plane →L[ℝ] Plane :=
    (fst ..).prod (fst .. ∘L phases f z)
  have hd : L.det ≠ 0 := by
    rw [det_plane]
    change 1 * (phases f z (0, 1)).1 - 0 * _ ≠ 0
    rw [one_mul, zero_mul, sub_zero]
    exact he.dy_ne
  have surj : Function.Surjective L := (L.toLinearMap.equivOfDetNeZero hd).surjective
  intro v
  obtain ⟨w, rfl⟩ := surj v
  exact congrArg Prod.fst (he.relation w)

/-- Read off the linearized action on center variations (including the
effect of spin variations). -/
public lemma center (v : JSect) :
    ((fderiv ℝ F (onCol (inlet f z))) v).1 =
      lin (f z).2 v.2.1 + v.1 • shift (f z).2 := by
  rw [← he.odd_eq]
  exact he.col.center he.diff v

variable (hs : Symp.Preserves (portForm 2) (portForm 2)
  (leafD F (onCol (inlet f z))))
include hs

lemma special : Special (f z).2 := by
  rw [← he.odd_eq]
  exact he.col.special he.diff hs

lemma cross : dx (fun a => (f a).1.2) z ≠ 0 := by
  rw [dx, he.dph.snd.fderiv]
  intro hz
  have hv : leafD F (onCol (inlet f z)) (0, 1, (phases f z (1, 0)).1) = 0 := by
    rw [leafD_apply he.diff]
    exact (he.relation (1, 0)).trans (Prod.ext rfl (Prod.ext rfl hz))
  have e := hs.injective (isSymp_portForm 2) (hv.trans (map_zero _).symm)
  exact one_ne_zero (congrArg (fun v : Sect => v.2.1) e)

end Extends

lemma AtDock.eventually (hf : AtDock H m h F δ f z) :
    ∀ᶠ a in 𝓝 z, AtDock H m h F δ f a := by
  filter_upwards [hf.toExtends.eventually, hf.continuous_inlet.eventually hf.flow.eventually_nhds,
    hf.yaw.eventually_nhds]
    with _ h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

lemma AtDock.symp (hf : AtDock H m h F δ f z) :
    Symp.Preserves (portForm 2) (portForm 2)
      (leafD F (onCol (inlet f z))) := by
  let p := onCol (inlet f z)
  have ht : ContinuousAt (fun x => (p.1, x)) p.2 :=
    continuousAt_const.prodMk continuousAt_id
  obtain ⟨ha, hb, hc, _⟩ := hf.flow.self_of_nhds
  exact SliceAt.preserves (x := p.2) (j := p.1)
    (H.slice ha .past) (hf.diff.continuousAt.comp (f := fun x => (p.1, x)) ht)
    (H.slice hb .future) (hc.comp (f := fun x => (p.1, x)) ht)
    (ht.eventually (hf.flow.mono fun _ hh => hh.2.2.2.1))

/-- One leg from shore i to shore j; includes winding. -/
structure Move (H : Harbor) (m : M) (h : ℝ)
    (i j : Side) (F : JSect → Sect) (δ : JSect → Plane)
    (p q : Plane) (a : Mat) : Prop where
  smooth : ∀ᶠ x in 𝓝 (onCol p), ContDiffAt ℝ ∞ F x
  flow : ∀ᶠ x in 𝓝 (onCol p),
    H.safe 2 m h x ∧ H.safe 2 m h (keepSpin F x) ∧ ContinuousAt δ x ∧
    Hop m h (H.shore 2 i m h x) (H.shore 2 j m h (keepSpin F x)) (δ x) ∧
    0 < (δ x).1
  end_eq : F (onCol p) = (0, q)
  yaw : (δ (onCol p)).2 = 0
  odd_eq : odd F p = a

variable {p q r : Plane} {a b : Mat} {i j k : Side}

lemma move (hf : AtDock H m h F δ f z) :
    Move H m h .past .future F δ (inlet f z) (outlet f z) (f z).2 :=
  ⟨hf.smooth, hf.flow, hf.apply, hf.yaw.self_of_nhds, hf.odd_eq⟩

lemma valid (hs : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ f u)
    (hF : ∀ᶠ u in 𝓝 z, Move H m h .past .future F δ (inlet f u) (outlet f u) (f u).2) :
    (dock H m h).valid f z := by
  have h0 := hF.self_of_nhds
  exact ⟨F, δ, ⟨h0.smooth, hs, hF.mono fun _ h => ⟨h.end_eq, h.odd_eq⟩⟩,
    h0.flow, hF.mono fun _ h => h.yaw⟩

lemma thenMove
    (h₁ : Move H m h i j F δ p q a) (h₂ : Move H m h j k G ε q r b)
    (hc : ColTangent G q) :
    Move H m h i k (G ∘ keepSpin F) (fun x => δ x + ε (keepSpin F x)) p r (b * a) := by
  have he : keepSpin F (onCol p) = onCol q := Prod.ext rfl h₁.end_eq
  have ht : Tendsto (keepSpin F) (𝓝 (onCol p)) (𝓝 (onCol q)) :=
    he ▸ (contDiff_keepSpin h₁.smooth.self_of_nhds).continuousAt
  constructor
  · filter_upwards [h₁.smooth, ht.eventually h₂.smooth]
      with x hf hg using hg.comp x (contDiff_keepSpin hf)
  · filter_upwards [h₁.smooth, h₁.flow, ht.eventually h₂.flow]
    rintro x (hf : ContDiffAt ℝ ∞ F x) ⟨hx, _, hc, hop, hpos⟩ ⟨_, hz, hc', hop', hpos'⟩
    exact ⟨hx, hz, hc.add (hc'.comp (contDiff_keepSpin hf).continuousAt),
      hop.trans hop' (H.slice hx i).pos (.inl rfl), add_pos hpos hpos'⟩
  · exact (congrArg G he).trans h₂.end_eq
  · rw [he, Prod.snd_add, h₁.yaw, h₂.yaw, zero_add]
  · rw [odd_comp_of_colTangent (h₁.smooth.self_of_nhds.differentiableAt (by simp)) h₁.end_eq
      (h₂.smooth.self_of_nhds.differentiableAt (by simp)) hc, h₁.odd_eq, h₂.odd_eq]

def wind (pa : Plane) (n : ℤ) (x : JSect) : Sect :=
  let b := x.2.2.1
  (x.2.1, b, x.2.2.2 - Wind.phase pa b + 2 * π * (-n : ℤ))

def fee (H : Harbor) (m : M) (h : ℝ) (x : JSect) : Plane :=
  (H.duration 2 (m, h, x), 0)

lemma smooth_wind (pa : Plane) (hp : Wind.Pos pa)
    (n : ℤ) (x : JSect) (hb : 0 < x.2.2.1) :
    ContDiffAt ℝ ∞ (wind pa n) x := by
  have hb' : ContDiffAt ℝ ∞ (fun x : JSect => x.2.2.1) x := contDiffAt_snd.snd.fst
  have hpos := mul_pos hb (add_pos (mul_pos zero_lt_two hp.1) hb)
  have hf : ContDiffAt ℝ ∞ (fun x : JSect => Wind.phase pa x.2.2.1) x :=
    contDiffAt_const.div (((hb'.mul (contDiffAt_const.add hb')).sqrt hpos.ne').pow 3)
      (pow_ne_zero _ (Real.sqrt_pos.mpr hpos).ne')
  exact contDiffAt_snd.fst.prodMk (hb'.prodMk
    ((contDiffAt_snd.snd.snd.sub hf).add contDiffAt_const))

lemma move_wind (hs : H.IsSeam)
    (n : ℤ) (hp : H.safe 2 m h (onCol p)) (hb : 0 < p.1)
    (he : wind (H.par m h) n (onCol p) = (0, q)) :
    Move H m h .future .past (wind (H.par m h) n) (fee H m h) p q 1 ∧
      ColTangent (wind (H.par m h) n) p := by
  have ha : Continuous (fun x : JSect => (m, h, x)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hsafe : ∀ᶠ x in 𝓝 (onCol p), H.safe 2 m h x :=
    (ha.continuousAt (x := onCol p)) ((H.isOpen_safe 2).mem_nhds hp)
  have hb' : ∀ᶠ x in 𝓝 (onCol p), 0 < x.2.2.1 :=
    continuous_snd.snd.fst.continuousAt.eventually (lt_mem_nhds hb)
  have hw := hb'.mono fun x hx => smooth_wind _ (hs.pos hp) n x hx
  have hd := hw.self_of_nhds.differentiableAt (by simp)
  refine ⟨⟨hw, ?_, he, rfl, odd_eq_one hd (.of_forall fun _ => rfl)⟩,
    colTangent hd (.of_forall fun _ => rfl)⟩
  filter_upwards [hsafe, hb'] with x hx hb
  rcases x with ⟨j, z, b, φ⟩
  refine ⟨hx, hs.safe_phase hx _,
    ((hs.continuousAt hx hb).comp (f := fun x => (m, h, x)) ha.continuousAt).prodMk continuousAt_const,
    hop_zero_iff.mpr ?_, hs.duration_pos hx hb⟩
  unfold keepSpin wind
  dsimp only
  rw [hs.periodic (hs.safe_phase hx _)]
  exact hs.wind hx hb

lemma phase_eq {p x y : ℝ} {n : ℤ}
    (he : -p + x - y = n * (2 * π)) :
    x - p + 2 * π * (-n : ℤ) = y := by
  rw [Int.cast_neg, mul_neg, mul_comm, ← he, add_comm (-p), ← sub_eq_add_neg x,
    neg_sub, add_sub_cancel]

lemma compose (hs : H.IsSeam)
    {y : Plane → ℝ} (hpos : 0 < y z)
    (hf : (dock H m h).valid f (z.1, y z))
    (hg : (dock H m h).valid g (y z, z.2))
    (hy : ∀ᶠ a in 𝓝 z, ContDiffAt ℝ ∞ y a)
    (n : ℤ)
    (he : ∀ᶠ a in 𝓝 z, matchAngle (dock H m h) f g a (y a) = n * (2 * π)) :
    (dock H m h).valid (glue f g y) z := by
  obtain ⟨F, δ, hf⟩ := hf
  obtain ⟨G, ε, hg⟩ := hg
  let Fw := wind (H.par m h) n ∘ keepSpin F
  let δw := fun x => δ x + fee H m h (keepSpin F x)
  have hc := hy.self_of_nhds.continuousAt
  have hf' : ∀ᶠ a in 𝓝 z, AtDock H m h F δ f (a.1, y a) :=
    (continuousAt_fst.prodMk hc).eventually hf.eventually
  have hg' : ∀ᶠ a in 𝓝 z, AtDock H m h G ε g (y a, a.2) :=
    (hc.prodMk continuousAt_snd).eventually hg.eventually
  apply valid (F := G ∘ keepSpin Fw) (δ := fun x => δw x + ε (keepSpin Fw x))
  · filter_upwards [hf', hg', hy] with a hf hg hy
    have hl := hf.contDiff_graph.comp (f := fun u => (u.1, y u)) a (contDiffAt_fst.prodMk hy)
    have hr := hg.contDiff_graph.comp (f := fun u => (y u, u.2)) a (hy.prodMk contDiffAt_snd)
    exact (hl.fst.fst.prodMk hr.fst.snd).prodMk (hr.snd.mul hl.snd)
  · filter_upwards [hf', hg', he, hc.eventually (lt_mem_nhds hpos)] with a hf hg he hpos
    have hp : H.safe 2 m h (onCol (outlet f (a.1, y a))) := by
      have := hf.flow.self_of_nhds.2.1
      unfold keepSpin at this
      rw [hf.apply] at this
      exact this
    have hphase : wind (H.par m h) n (onCol (outlet f (a.1, y a))) =
        (0, inlet g (y a, a.2)) :=
      Prod.ext rfl (Prod.ext rfl (phase_eq he))
    obtain ⟨hw, hc⟩ := move_wind hs n hp hpos hphase
    have hfw := thenMove (move hf) hw hc
    rw [one_mul] at hfw
    exact thenMove hfw (move hg) hg.col

lemma shear_law (pa : Plane) (hp : Wind.Pos pa) : ∃ f : ℝ → ℝ,
    (∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f y) ∧
    f 0 ≠ 0 ∧
    ∀ y > 0, -Wind.phase pa y = f y / Real.sqrt y ^ 3 := by
  have ht : 0 < 2 * pa.1 + 0 := by rw [add_zero]; exact mul_pos zero_lt_two hp.1
  refine ⟨fun y => -(2 * π * pa.2) / Real.sqrt (2 * pa.1 + y) ^ 3, ?_, ?_, ?_⟩
  · have : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < 2 * pa.1 + y :=
      (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds ht)
    exact this.mono fun _ h =>
      contDiffAt_const.div (((contDiffAt_const.add contDiffAt_id).sqrt h.ne').pow _)
        (pow_ne_zero _ (Real.sqrt_pos.mpr h).ne')
  · exact div_ne_zero (neg_ne_zero.mpr
      (mul_pos (mul_pos zero_lt_two Real.pi_pos) hp.2).ne')
      (pow_ne_zero _ (Real.sqrt_pos.mpr ht).ne')
  · intro y hy
    rw [Wind.phase, Real.sqrt_mul hy.le, mul_pow, div_div,
      neg_div, mul_comm (Real.sqrt y ^ 3)]

theorem isDock (hs : H.IsSeam)
    (hp : Wind.Pos (H.par m h)) : IsDock (dock H m h) where
  smooth := by
    rintro _ _ ⟨_, _, hf⟩
    exact hf.contDiff_graph
  persists := by
    rintro _ _ ⟨F, δ, hf⟩
    exact hf.eventually.mono fun _ h => ⟨F, δ, h⟩
  cross := by
    rintro _ _ ⟨_, _, hf⟩
    exact hf.cross hf.symp
  special := by
    rintro _ _ ⟨_, _, hf⟩
    exact hf.special hf.symp
  period_pos := mul_pos zero_lt_two Real.pi_pos
  shear_law := shear_law _ hp
  compose := compose hs

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

/-!
## Polynomial density of rich transports

An explicit corollary related to Proposition G:port:
given rich parabolic holonomy, the transports themselves are Zariski
dense in the special affine group. Indeed, take the stabilizer of the
right action on their vanishing ideal and use Noetherianity.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Set MvPolynomial
open scoped Matrix.Norms.Operator

namespace PolynomialDensity

abbrev V := Fin 3 × Fin 3
abbrev R := MvPolynomial V ℝ
abbrev E (x : Mat) : R →+* ℝ := eval (fun i => x i.1 i.2)

lemma cont (p : R) : Continuous fun x => E x p :=
  p.continuous_eval.comp (continuous_pi (fun i => (elem i.1 i.2).continuous))

lemma translate (p : R) (g : Mat) : ∃ q : R, ∀ x, E x q = E (x * g) p := by
  use bind₁ (fun i => ∑ k, X (i.1, k) * C (g k i.2)) p
  intro x
  unfold E
  rw [← aeval_eq_eval, aeval_bind₁, aeval_eq_eval]
  simp [Matrix.mul_apply]

variable (s : Set Mat)

/-- Ideal of polynomials vanishing on a right translate of s. -/
def J (g : Mat) : Ideal R :=
  ⨅ x ∈ s, RingHom.ker (E (x * g))

lemma mem {p : R} {g : Mat} : p ∈ J s g ↔ ∀ x ∈ s, E (x * g) p = 0 := by
  simp [J, RingHom.mem_ker]

lemma shift {a b} (h : J s a ≤ J s b) (g : Mat) :
    J s (a * g) ≤ J s (b * g) := by
  intro p hp
  obtain ⟨q, e⟩ := translate p g
  have k : q ∈ J s a := (mem _).mpr fun x hx => by
    rw [e, mul_assoc]
    exact (mem _).mp hp x hx
  exact (mem _).mpr fun x hx => by
    rw [← mul_assoc, ← e]
    exact (mem _).mp (h k) x hx

/-- The translates form an antichain: use a maximal one and shift. -/
lemma reverse {a} (ha : Special a) (h : J s 1 ≤ J s a) :
    J s a ≤ J s 1 := by
  obtain ⟨_, _, ⟨b, hb, rfl⟩, max⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ J s '' {g | Special g}) _ ⟨_, Special.one, rfl⟩
  change Special b at hb
  have h := shift s h b
  rw [one_mul] at h
  have h := shift s (max ⟨_, ha.mul hb, rfl⟩ h) b⁻¹
  rwa [mul_assoc, hb.unit.mul_inv, mul_one] at h

lemma all (hg : GenDense s) (hs : ∀ x ∈ s, Special x)
    (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ closure s) {g} (h : Special g) :
    J s 1 ≤ J s g := by
  let H := {g | Special g} ∩ {g | J s 1 ≤ J s g}
  refine (show g ∈ H from hg H (isClosed_special.inter ?_) ?_
    inter_subset_left ⟨Special.one, le_refl (J s 1)⟩ ?_ ?_ h).2
  · refine isClosed_of_closure_subset fun a ha p hp => (mem _).mpr fun x hx => ?_
    refine closure_minimal ?_
      (isClosed_eq ((cont p).comp (continuous_const.mul continuous_id)) continuous_const) ha
    exact fun _ hh => (mem _).mp (hh hp) x hx
  · exact fun y hy => ⟨hs _ hy, fun p hp => (mem _).mpr fun x hx =>
      closure_minimal (fun z hz => by simpa using (mem _).mp hp z hz)
        (isClosed_eq (cont p) continuous_const) (hm x hx y hy)⟩
  · rintro a ⟨ha : Special a, k⟩
    exact ⟨ha.inv, by simpa [ha.unit.mul_inv] using shift s (reverse s ha k) a⁻¹⟩
  · rintro a ⟨ha : Special a, k⟩ b ⟨hb, l⟩
    exact ⟨ha.mul hb, le_trans l (by simpa using shift s k b)⟩

end PolynomialDensity

open PolynomialDensity

/-- Polynomial density. Any real polynomial relation in the entries shared by
all valid parabolic transports holds throughout the special affine group. -/
public theorem Rich.polynomial {P : Dock} (h : Rich P) (d : IsDock P) :
    PolynomialDense P.values := by
  intro p hp g hg
  have hs : ∀ x ∈ P.values, Special x := by rintro _ ⟨f, hf, rfl⟩; exact d.special hf
  obtain ⟨x, hx, _⟩ := h.unbounded 0
  have a := PolynomialDensity.all _ h.generates hs
    (fun _ a _ b => h.mul _ (subset_closure a) _ (subset_closure b))
    ((hs x hx).inv.mul hg)
  have k : p ∈ J P.values 1 := (mem _).mpr fun y hy => by rw [mul_one]; exact hp y hy
  have e := (mem _).mp (a k) x hx
  rwa [(hs x hx).unit.mul_inv_cancel] at e

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

/-! ## Assembly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss

open Gate Gate.Tangency Hol

public theorem spec (b : Base.Spec) (e : Euler.Spec) : Loss.Spec := by
  refine ⟨directSpec e b, ?_⟩
  let := b.qa
  have s := shoreSpec e b
  let t := e.collinear.tail
  let g := e.collinear.gates
  intro m hm
  obtain ⟨D, M, _, _, ha⟩ := g.arc hm
  use D
  intro h hh H hs hp
  have hA := Wave.isAtlas s e.middle hm.pos t D M
  obtain ⟨bound, r₀, safe₀, crossing⟩ := arc e hm ha hh (A := Wave.atlas m D M) rfl
  have witness := Pos.spec t e.physical e.middle Mel.spec hm.pos hA
    (Wave.hinge s e.middle hm.pos crossing)
  have dockOk := isDock hp.toIsSeam (hp.pos hp.safe_zero)
  refine ⟨dockOk, Hol.spec hA dockOk hh witness ?_⟩
  refine path_to_dock hA.isOpen (isOpen_safe hm.pos t g) (safe_bdd hm.pos g hh)
    (fun _ => domain_of_safe) ?_ safe₀
  intro r lr er nr
  exact frame_exists s e.middle hm.pos hh hs hp bound
    (frontier_double hm.pos g hh er nr (safe₀.1.1.trans_le lr))

public theorem portHolonomy (b : Base.Spec) (l : Loss.Spec) : PortHolonomy := by
  intro m hm
  obtain ⟨D, good⟩ := l.holonomy hm
  use D
  intro h hh
  obtain ⟨H, hs, hp⟩ := b.para D.split hm.pos hh
  obtain ⟨hd, hr⟩ := good hh hs hp
  exact ⟨H, hs, hp, hd, hr, hr.polynomial hd⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss

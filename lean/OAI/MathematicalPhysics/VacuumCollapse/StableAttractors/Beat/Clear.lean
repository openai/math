module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Needle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull

/-!
# Horizontal wavefront

A few facts on fixed fields with horizontal wavefront in phase space;
two uses here of this condition:

* can restrict to a graph over spacetime (`Clear.restrict`);
* gives the vertical oscillatory decay `Bright` of Beat.Needle.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak ER
open scoped Accelerate FastAdditive

variable {x : X 4} {φ : ScalF} {z : Z}

section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]
  {f g : 𝒲 (Z → V)}

/-- Horizontal wavefront at a point. -/
structure Clear (f : 𝒲 (Z → V)) (z : Z) : Prop where
  valid : WAt f z
  horiz (ξ : Z) : WF f z ξ → ξ.2 = 0

namespace Clear

lemma add (hf : Clear f z) (hg : Clear g z) : Clear (fun w => f w + g w) z where
  valid := hf.valid.add hg.valid
  horiz ξ h :=
    (Front.of_add h hf.valid.dummy hg.valid.dummy).elim (hf.horiz ξ) (hg.horiz ξ)

lemma sum {ι : Type} [Fintype ι] {f : ι → 𝒲 (Z → V)}
    (h : ∀ i, Clear (f i) z) : Clear (fun w => ∑ i, f i w) z where
  valid := WAt.sum (fun _ _ => (h _).valid)
  horiz ξ k := by
    obtain ⟨i, -, p⟩ := Front.of_sum (t := Finset.univ) k (fun i _ => (h i).valid.dummy)
    exact (h i).horiz ξ p

lemma op (hf : Clear f z) {a : Z → V →L[ℝ] W} (ha : ∀ᶠ w in 𝓝 z, CAt ⊤ a w) :
    Clear (fun w => a w (f w)) z where
  valid := hf.valid.op ha
  horiz ξ k := hf.horiz ξ (Front.of_op (B := fun p => a p.2) k hf.valid.dummy
    ((continuousAt_snd.eventually ha).mono fun _ h => h.comp _ contDiffAt_snd))

lemma clm (hf : Clear f z) (L : V →L[ℝ] W) : Clear (fun w => L (f w)) z :=
  hf.op (Eventually.of_forall fun _ => contDiffAt_const)

lemma pd (hf : Clear f z) (i) : Clear (pd i f) z where
  valid := hf.valid.pd i
  horiz ξ k := hf.horiz ξ (Front.of_pd_snd (i := i) k hf.valid.dummy)

lemma smul (hf : Clear f z) {a : Z → ℝ} (ha : ∀ᶠ w in 𝓝 z, CAt ⊤ a w) :
    Clear (fun w => a w • f w) z :=
  hf.op (ha.mono fun _ h => h.smul (CAt.const (ContinuousLinearMap.id ℝ V)))

lemma congr (hf : Clear f z) (he : ∀ᶠ w in 𝓝 z, ∀ [Tick], f w = g w) : Clear g z where
  valid := (hf.valid.eq he).right
  horiz ξ k := hf.horiz ξ ((front_congr hf.valid.dummy
    ((continuousAt_snd.eventually he).mono fun _ h _ => h)).mpr k)

lemma lift {f : 𝒲 (X 4 → V)} (hf : WAt f z.1) : Clear (fun w => f w.1) z := by
  have e (ξ : X 4) : Axes.tr (fderiv ℝ Prod.fst z) ξ = (ξ, 0) :=
    Axes.dot_ext fun w => by simp [Axes.tr_dot, fderiv_fst, Axes.dot_prod]
  have h : ∀ ξ, WF f z.1 ξ → Axes.tr (fderiv ℝ Prod.fst z) ξ ≠ 0 := by
    intro ξ k
    rw [e]
    exact fun g => k.ne_zero (congrArg Prod.fst g)
  have t : ∀ᶠ p in 𝓝 z, CAt ⊤ Prod.fst p := Eventually.of_forall fun _ => contDiffAt_fst
  refine ⟨hf.pull t h, fun ξ k => ?_⟩
  obtain ⟨_, -, rfl⟩ := k.of_pull hf t h
  rw [e]

variable (hr : ∀ᶠ y in 𝓝 x, CAt ⊤ (backRay φ) y)
include hr

lemma transverse (hf : Clear f (backRay φ x)) (ξ : Z) (h : WF f (backRay φ x) ξ) :
    Axes.tr (fderiv ℝ (backRay φ) x) ξ ≠ 0 := by
  have d (v : X 4) : (fderiv ℝ (backRay φ) x v).1 = v := by
    have := DFunLike.congr_fun (fderiv.fst (hr.self_of_nhds.diff le_top)) v
    rw [show (fun y => (backRay φ y).1) = id from rfl, fderiv_id] at this
    exact this.symm
  have e := hf.horiz ξ h
  intro hx
  refine h.ne_zero (Prod.ext (Axes.dot_ext fun v => ?_) e)
  simpa [hx, Axes.dot_prod, d, e] using (Axes.tr_dot (fderiv ℝ (backRay φ) x) ξ v).symm

lemma restrict (hf : Clear f (backRay φ x)) : WAt (fun y => f (backRay φ y)) x :=
  hf.valid.pull hr (hf.transverse hr)

lemma restrict_eq (hf : Clear f (backRay φ x)) (hg : Clear g (backRay φ x))
    (he : WEq f g (backRay φ x)) :
    WEq (fun y => f (backRay φ y)) (fun y => g (backRay φ y)) x :=
  he.pull hr (hf.transverse hr) (hg.transverse hr)

end Clear
end

lemma Clear.cmul {f : 𝒲 (Z → ℂ)} (hf : Clear f z) {a : Z → ℂ}
    (ha : ∀ᶠ w in 𝓝 z, CAt ⊤ a w) :
    Clear (fun w => a w * f w) z :=
  hf.op (ha.mono fun _ h => h.clm (ContinuousLinearMap.mul ℝ ℂ))

lemma Clear.bright {u : 𝒲 (Z → ℂ)} (h : Clear u z) : Bright u z := by
  refine ⟨h.valid, fun {φ t} s => ?_⟩
  let ξ := Axes.tr (fderiv ℝ (fun p => φ (t, p)) z) 1
  have nz : ξ.2 ≠ 0 := by
    intro e
    obtain ⟨i, hi⟩ := s.tilt
    apply hi
    rw [StableAttractors.pd, ← one_mul ((fderiv ℝ (fun p => φ (t, p)) z) _), ← Axes.dot_real, ← Axes.tr_dot]
    change Axes.dot ξ _ = 0
    simp [Axes.dot_prod, e]
  have a := rapid_cPair h.valid s.reg (show _ = ξ from rfl)
    (fun e => nz (congrArg Prod.snd e)) fun k => nz (h.horiz _ (Front.rep k h.valid.dummy))
  simpa only [chirp, Complex.ofReal_mul, mul_comm Complex.I] using a

lemma pair_cPair_real (f : 𝒲 (Z → ℂ)) (a : Z → ℝ) :
    pair f a = cPair f (fun z => (a z : ℂ)) := by
  simp only [pair, probe, cPair, Complex.real_smul, smul_eq_mul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

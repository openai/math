module
public import OAI.NumberTheory.EllipticRank.Bisq.Plate

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

variable {I J B : NSA.Obj.{0}}

theorem Pad.d (p : Pad z I) (v w) :
    (p.dab v).d (p.dab w) ^ 2 =
      ravg fun i => (p.value (v i)).d (p.value (w i)) ^ 2 :=
  Spot.d _ _

@[internal] def dress (f : I ⟶ᵢ J) (v : OnEar E I) : OnEar E J :=
  ★(fun i => f (v i))

/-- Readout by a permutation-symmetric aggregate, like a medoid.
Selects within the palette, not necessarily within the input list.
Chooser internal at the alphabet level; preserves dabs in the constant-dab case.
Here `f` codes a sub-palette. -/
structure Medoid (B : NSA.Obj.{0}) (p : Pad z J) (f : I ⟶ᵢ J) where
  pick : (B ⟶ᵢ I) ⟶ᵢ I
  perm (x y) (r : HPerm B) (e : ∀ g, x (r g) = y g) : pick x = pick y
  constant (v : B ⟶ᵢ OnEar z.E I) (w : OnEar z.E I)
    (agree : ∀ g, p.dab (dress f (v g)) = p.dab (dress f w)) :
    p.dab (dress f (opack fun i => pick (opack fun g => v g i))) =
      p.dab (dress f w)


variable [HFinite B] [Nonempty B]

private theorem pick [i : HFinite I] [n : Nonempty I] (c : (I ×ᵢ I) ⟶ᵢ ℝˢ) :
    ∃ m : (B ⟶ᵢ I) ⟶ᵢ I,
      (∀ x y (r : HPerm B), (∀ g, x (r g) = y g) → m x = m y) ∧
      ∀ x a, hexpect (HDist.unif B) (fun g => c (ipair (m x) (x g))) ≤
        hexpect (HDist.unif B) (fun g => c (ipair a (x g))) := by
  standardize with i n
  choose m h using (fun f : I → ℝ => Finite.exists_min f)
  simp only [FProb.eval_uniform]
  let := Fintype.ofFinite B
  exact ⟨fun x => m fun a => (∑ g, c (a,x g)) / _,fun x y r e => by
    apply congrArg
    funext a
    congr 1
    simpa [e] using (r.sum_comp (fun g => c (a,x g))).symm,
    fun x => h (fun a => (∑ g, c (a,x g)) / _)⟩

@[simp] theorem dress_eval (f : I ⟶ᵢ J) (v : OnEar E I) (i) :
    dress f v i = f (v i) := by standardize; rfl

theorem medoid [Testable B] [HFinite I] [Testable I] [Nonempty I] (p : Pad z J) (f : I ⟶ᵢ J) :
    Nonempty (Medoid B p f) := by
  let d (a b) := (p.value (f a)).d (p.value (f b)) ^ 2
  have ld : Legal d := by unfold d; legal
  obtain ⟨c,hc⟩ := Legal.approxRes (f := fun q : I ×ᵢ I => d (ifst q) (isnd q)) (by legal)
  obtain ⟨m,per,min⟩ := pick (B:=B) c
  have min' (x : B ⟶ᵢ I) (a) : (ravg fun g => d (m x) (x g)) ≤ ravg fun g => d a (x g) := by
    have ap (b) : hexpect (HDist.unif B) (fun g => c (ipair b (x g))) =ₐ[topS.v]
        (ravg fun g => d b (x g)).val :=
      reval_approx _ (by legal) fun g => by simpa using hc (ipair b (x g))
    rtrop only [ap (m x),ap a,min x a]
  refine ⟨m,per,?_⟩
  intro v w agree
  let u : OnEar z.E I := opack fun i => m (opack fun g => v g i)
  have dist (t : OnEar z.E I) :
      (ravg fun i => ravg fun g => d (t i) (v g i)) =
      (p.dab (dress f t)).d (p.dab (dress f w)) ^ 2 := by
    apply Eq.trans (reval_comm _ _ (by legal))
    have each g :
        (ravg fun i => d (t i) (v g i)) =
        (p.dab (dress f t)).d (p.dab (dress f w)) ^ 2 := by
      rw [← agree g,p.d]
      simp only [dress_eval]
      rfl
    change (ravg fun g => ravg fun i => d (t i) (v g i)) = _
    simp only [each,ravg_const]
  have le : (p.dab (dress f u)).d (p.dab (dress f w)) ^ 2 ≤
      (p.dab (dress f w)).d (p.dab (dress f w)) ^ 2 := by
    rw [← dist,← dist]
    refine ravg_mono (by legal) (by legal) fun i => ?_
    let x : B ⟶ᵢ I := opack fun g => v g i
    rw [show u i = m x by standardize; rfl]
    have ex (g) : v g i = x g := by standardize; rfl
    simp only [ex]; exact min' x (w i)
  change p.dab (dress f u) = _
  rw [Arena.Pt.d_self] at le
  rw [← Arena.Pt.d_eq_zero]
  rtrop only [le]

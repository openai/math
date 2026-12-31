module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix
public import Mathlib.RingTheory.RingHom.Smooth

/-!
# Vertical quasi-isomorphism for mixed forms via retracting onto a disk
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix

variable {R A : Type} [CommRing R] [CommRing A]
  (d : ℕ) (x : R →+* A) (I : Type)

open Env

lemma lift_smooth (hx : x.FormallySmooth)
    {S T : Type} [CommRing S] [CommRing T]
    (q : S →+* T) (y : R →+* S) (z : A →+* T)
    (hq : ∀ r, q (y r) = z (x r))
    (surj : Function.Surjective q) (nil : IsNilpotent (RingHom.ker q)) :
    ∃ w : A →+* S, (∀ a, q (w a) = z a) ∧ (∀ r, w (x r) = y r) := by
  let := x.toAlgebra
  let := y.toAlgebra
  let := (z.comp x).toAlgebra
  have : Algebra.FormallySmooth R A := hx
  let z' : A →ₐ[R] T := { z with commutes' := fun _ ↦ rfl }
  let q' : S →ₐ[R] T := { q with commutes' := hq }
  let w := Algebra.FormallySmooth.liftOfSurjective z' q' surj nil
  exact ⟨w.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply z' q' surj nil,w.commutes⟩

abbrev large := disk d (eval d x I) Unit

local notation "P" => tube d x I
local notation "U" => large d x I

def collapse : (U).T →+* (P).T :=
  lift 0 (d+1) (eval d x I) Unit (f d x I) (fun _ ↦ const d (.id A) I)
    (eval d (.id A) I) (.id A) (map_zero _) (DFunLike.congr_fun (eval_f ..))
    (fun _ _ ↦ eval_c ..) (eval_nil ..)

lemma collapse_c (b) :
    collapse d x I (const d _ Unit b) = f d x I b := by
  rw [collapse,lift_c]

lemma collapse_v (a) :
    collapse d x I (var d _ Unit () a) = const d (.id A) I a := by
  rw [collapse,lift_v]

lemma eval_collapse :
    (eval d (.id A) I).comp (collapse d x I) = eval d (eval d x I) Unit := by
  refine Env.ext (fun b ↦ ?_) (fun _ _ ↦ ?_)
  · rw [RingHom.comp_apply,collapse_c,eval_c]
    exact DFunLike.congr_fun (eval_f ..) b
  · rw [RingHom.comp_apply,collapse_v,eval_c,eval_v]; rfl

lemma collapse_surj : Function.Surjective (collapse d x I) := by
  intro z
  induction z using Env.induction with
  | cst => exact ⟨_,collapse_v ..⟩
  | atom =>
    rw [← f_v d x]
    exact ⟨_,collapse_c ..⟩
  | add _ _ i j =>
    obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j
    exact ⟨_,map_add _ a b⟩
  | mul _ _ i j =>
    obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j
    exact ⟨_,map_mul _ a b⟩

lemma collapse_nil : IsNilpotent (RingHom.ker (collapse d x I)) := by
  refine ⟨d+1, bot_unique ((Ideal.pow_right_mono ?_ _).trans
    (eval_nil d (eval d x I) Unit).le)⟩
  rw [← eval_collapse]
  intro z hz
  rw [RingHom.mem_ker] at hz ⊢
  rw [RingHom.comp_apply,hz,map_zero]

lemma expand (hx : x.FormallySmooth) :
    ∃ s : (P).T →+* (U).T, (∀ b, s ((P).f b) = (U).f b) ∧
      (∀ z, collapse d x I (s z) = z) := by
  let b := const d (eval d x I) Unit
  obtain ⟨w,hw,hr⟩ := lift_smooth x hx (collapse d x I)
    (b.comp (const d x I)) (const d (.id A) I)
    (fun _ ↦ by unfold b; rw [RingHom.comp_apply,collapse_c,f_c])
    (collapse_surj d x I) (collapse_nil ..)
  have eq (a) : eval d (eval d x I) Unit (w a) = a := by
    rw [← eval_collapse,RingHom.comp_apply,hw,eval_c]
    rfl
  let s := lift 0 (d+1) (.id A) I w (fun i a ↦ b (var d x I i a))
    (eval d (eval d x I) Unit) (.id A) (map_zero _) eq
    (fun _ _ ↦ by unfold b; rw [eval_c,eval_v]; rfl) (eval_nil ..)
  have e : s.comp (f d x I) = b := by
    refine Env.ext (fun _ ↦ ?_) (fun _ _ ↦ ?_)
    · unfold s
      rw [RingHom.comp_apply,f_c,lift_c,hr]
      rfl
    · unfold s
      rw [RingHom.comp_apply,f_v,lift_v]
  refine ⟨s,DFunLike.congr_fun e,?_⟩
  change ∀ z, ((collapse d x I).comp s) z = (.id (P).T : _ →+* _) z
  apply DFunLike.congr_fun
  refine Env.ext (fun _ ↦ ?_) (fun _ _ ↦ ?_)
  · unfold s; rw [RingHom.comp_apply,lift_c,hw]; rfl
  · unfold s b; rw [RingHom.comp_apply,lift_v,collapse_c,f_v]; rfl

lemma poincare [Nonempty I] (hx : x.FormallySmooth)
    (rat : ∀ n : ℕ, 0 < n → IsUnit (n : A)) :
    (P).Poincare := by
  have up : (U).Poincare := by
    apply disk_poincare _ _ _ (eval_surj d x I) (eval_nil ..)
    intro n hn
    obtain ⟨w,_,_⟩ := lift_smooth x hx (eval d x I) (const d x I) (.id A)
      (eval_c d x I) (eval_surj d x I) ⟨_,eval_nil ..⟩
    simpa using (rat n hn).map w
  obtain ⟨s,hs,sec⟩ := expand d x I hx
  let j : Basin.Hom (P) (U) := {
    u := s
    bound := le_rfl
    ideal := by
      intro a ha
      change eval d (eval d x I) Unit (s a) = 0
      rw [← eval_collapse,RingHom.comp_apply,sec]
      exact ha
    zero := fun b ↦ by rw [hs,Basin.slope_const] }
  let r : Basin.Hom (U) (P) := {
    u := collapse d x I
    bound := le_rfl
    ideal := fun {a} h ↦ (DFunLike.congr_fun (eval_collapse d x I) a).trans h
    zero := fun b ↦ by
      change (P).slope ((P).c (collapse d x I (const d (eval d x I) Unit b))) = 0
      rw [collapse_c]
      exact (P).slope_const _ }
  have jb (b) : j.map ((P).base b) = (U).base b :=
    (j.map_c _).trans (congrArg (U).c (hs b))
  have cancel := j.cancel r sec
  have closed (z) (h : (P).slope z = 0) : (U).slope (j.map z) = 0 := by
    rw [← j.map_slope,h,map_zero]
  constructor
  · intro b c e
    apply up.injective
    rw [← jb,← jb,e]
  · intro z hz ez
    obtain ⟨b,hb⟩ := up.closed _ (j.map_bit hz) (closed z ez)
    exact ⟨b,Function.LeftInverse.injective cancel ((jb b).trans hb)⟩
  · intro i z hz ez
    obtain ⟨w,hw,e⟩ := up.exact i _ (j.map_bit hz) (closed z ez)
    exact ⟨_,r.map_bit hw,by rw [← r.map_slope,e,cancel]⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix


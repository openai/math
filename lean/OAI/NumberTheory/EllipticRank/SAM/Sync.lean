module
public import OAI.NumberTheory.EllipticRank.SAM.Spec
public import OAI.NumberTheory.EllipticRank.SAM.Lead

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {c : Clock G} {X Z : C.Obj} {I : NSA.Obj.{0}} [G.Small I]
open scoped Clock
open Hom

@[legal] theorem legal_phaseShift : Legal (phaseShift c) := by unfold phaseShift; legal

@[legal] theorem legal_echo (v : Beat c Z) : Legal (echo (X:=X) (I:=I) v) := by
  unfold echo; legal

namespace Beat

theorem w_neg_comp (v : Beat c Z) (a : ℤˢ) :
    (v.w (-a)).comp (v.w a) = Hom.id Z := by
  rw [← v.add, show -a+a = 0 by standardize; simp,v.zero]

@[simp] theorem dim_image (v : Beat c Z) (a : ℤˢ) (U : Z.Sub) :
    ((v.w a).image U).dim = U.dim := by
  refine le_antisymm (dim_image_le ..) ?_
  have h := (v.w (-a)).dim_image_le ((v.w a).image U)
  rwa [← image_comp, w_neg_comp, show (Hom.id Z).image U = U by ext; simp [mem_image]] at h

theorem Locks.post {u : Beat c X} {v : Beat c Z} {f : X ⟶ₕ Z} (h : u.Locks v f) (a : ℤˢ) :
    u.Locks v ((v.w a).comp f) := by
  intro b
  rw [Hom.comp_assoc,h,←Hom.comp_assoc,←Hom.comp_assoc (v.w b),←v.add,←v.add,
    show a+b=b+a by standardize; ring]

end Beat

namespace Sync
open Convolution

def nd (i j : ℕ) := i-j + (j-i)
@[internal] def lag (i j : ℕˢ) : ℕˢ :=
  ★(nd i j ^ 2)

def A (c : Clock G) (j : ℕˢ) (z : c.Time) :=
  jump c.N (-2 * j * zval z)

def B (c : Clock G) (z : c.Time) :=
  jump c.N (zval z)

@[legal] theorem legal_A : Legal (A c) := by unfold A; legal
@[legal] theorem legal_B : Legal (B c) := by unfold B; legal

private theorem key (a b z : c.Time) (i j : ℕˢ) :
    ∃ k : ℤˢ,
      zval z * (j:ℤˢ)^2 + phaseShift c (A c j z a) (B c z b) i =
      zval z * lag i j + phaseShift c a b i + c.N*k := by
  obtain ⟨l,L⟩ := zval_jump a (-2 * j * zval z)
  obtain ⟨m,M⟩ := zval_jump b (zval z)
  use l*i + m*(i:ℤˢ)^2
  unfold phaseShift A B
  standardize with L M
  have : ((nd i j : ℕ) : ℤ)^2 = ((i:ℤ) - j)^2 := by
    rcases le_total i j with h|h
    · have e : (nd i j : ℤ) = (j:ℤ)-i := by unfold nd; omega
      rw [e]; ring
    have e : (nd i j : ℤ) = (i:ℤ)-j := by unfold nd; omega
    rw [e]
  rw [L,M,Nat.cast_pow,this]; ring

private theorem lag_le {i j : ℕˢ} (hi : (i:ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1)
    (hj : (j:ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1) : lag i j ≤ c.M^2 := by
  have si : i ≤ c.M := by xrtrop +cash
  have sj : j ≤ c.M := by xrtrop +cash
  standardize with si sj
  gcongr
  unfold nd; omega

/-- Vary tones along direction (-2j,1) (using the number of j),
giving delays squared distance
to j up to a global rotation. -/
theorem along (u : Beat c X) (v : Beat c Z) (num : I ⟶ᵢ fixed ℕ)
    (f : I → (X ⟶ₕ Z)) (U : X.Sub)
    (nj : ∀ i j, num i = num j → i = j)
    (nn : ∀ i, (num i : ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1)
    (lf : Legal f) (hl : ∀ i, u.Locks v (f i)) (hu : u.Stable U)
    (j : I) (a b : c.Time) :
    G.res c.T * ((f j).image U).dim ≤ G.res c.N *
    ravg fun z => ((echo v num f (A c (num j) z a) (B c z b)).image U).dim := by
  let d (i : I) := lag (num i) (num j)
  let g (i : I) := (v.w (phaseShift c a b (num i))).comp (f i)
  have good : Good c d g u v := {
    bound i := lag_le (nn i) (nn j)
    lock i := (hl i).post _
    ld := by legal
    lf := by legal }

  have hz : d j = 0 := by unfold d; standardize; simp [nd]
  have hd (i) (ne : i ≠ j) : d i ≠ 0 := by
    have e : num i ≠ num j := fun h => ne (nj i j h)
    unfold d; standardize with e; unfold nd
    exact pow_ne_zero _ (by omega)
  have k (z : c.Time) :
      tuned c v d g z =
      (v.w (zval z * (num j : ℤˢ)^2)).comp
        (echo v num f (A c (num j) z a) (B c z b)) := by
    unfold tuned g d echo
    rw [comp_sum]
    apply Hom.sum_congr; intro i
    obtain ⟨m,e⟩ := key a b z (num i) (num j)
    rw [← Hom.comp_assoc,← Hom.comp_assoc (v.w (zval z * (num j : ℤˢ)^2)),← v.add,← v.add,e,
      Beat.add_period]
  have h := good.leading j hz hd U hu
  simp only [k,image_comp,Beat.dim_image] at h
  simpa only [g,image_comp,Beat.dim_image] using h

private theorem rotate {W : NSA.Obj.{0}} [Testable W] [Nonempty W]
    (L R : W → HPerm W) (F : W → W → G.R)
    (l : Legal L := by legal) (r : Legal R := by legal) (f : Legal F := by legal) :
    ravg (fun a => ravg (F a)) =
      ravg (fun a => ravg (fun b => ravg fun z => F (L z a) (R z b))) := by
  symm
  calc
    _ = ravg fun a => ravg fun z => ravg (F (L z a)) := by
      focus_sum; intro
      rw [ravg_swap _]
      focus_sum; intro z
      exact ravg_equiv (R z) _
    _ = _ := by
      rw [ravg_swap _]
      trans ravg (fun _ : W => ravg (fun a => ravg (F a)))
      · focus_sum; intro z
        exact ravg_equiv (L z) (fun a => ravg (F a))
      simp

end Sync

open Sync in
/-- Parabolic synchronization contract. -/
theorem synchrony (c : Clock G) (C : HX G kx) : Synchrony c C := by
  intro _ _ X Z I _ u v num f U nj nn lf hl hu small j
  have small' : ((f j).image U).dim ≼ₐ[c.d] 1 := by
    trop only [(f j).dim_image_le U, ((f j).image U).dim_nonneg,small]
  apply Clock.lost _ small'
  rw [rotate (A c (num j)) (B c) (fun a b => ((echo v num f a b).image U).dim)]
  focus_sum; intro a
  focus_sum; intro b
  exact along u v num f U nj nn lf hl hu j a b

end OAI.NumberTheory.EllipticRank.SAM

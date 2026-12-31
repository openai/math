module

import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.MassBasic
public import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Driven
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Monitor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Incoming
public import OAI.NumberTheory.Langlands.Probe.Addenda
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat

/-!
# Receiver estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open ArithmeticGeometry.Langlands

open _root_.CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay Slot
open scoped Ac


variable {Y : RatSlot}

structure Listening (G : Sweep.Grid) (R : Receiver Y) : Prop where
  monitor : Monitor (Y.P I) R.q R.see
  heart {V} : (∀ u : Pixel G, R.q.Icc 0 0 ((R.see u).obj V)) →
    ∀ f : ℝ, -(3/4) ≤ f → f ≤ -7/32 → (Y.P I).Ioc f (f+1) V
  dense {V V'} {M : Type} (a : M → (V ⟶ V')) :
    (∀ u : Pixel G, Entry R.q (fun m => (R.see u).map (a m))) →
    ∀ f : ℝ, f ≤ -7/32 → Dense (Y.P I) f a

open DG Probe
variable {G : Sweep.Grid} {R : Receiver Y}

lemma angle_half {d : ℕ} (le : d ≤ G.d) :
    d * (1 - Slot.angle I (-G.h / 2 + 2)) < 1/16 := by
  have : 1048576 * ((d : ℝ)+1) ≤ G.h := by
    exact_mod_cast show 1048576 * (d+1) ≤ G.h by have := G.large; omega
  apply Slot.complement_small (by norm_num)
  norm_num [Slot.reach]
  linarith

lemma passes {d} (le : d ≤ G.d) {Z : RatSlot} {b} (box : Z.Boxes d b)
    {V : Z.Act} (pos : ∀ u : Pixel G, Z.Q.Icc 0 0 ((Z.Γ u).obj V))
    (f : ℝ) (fl : -(3/4) ≤ f) (fr : f ≤ -7/32) : (Z.P I).Ioc f (f+1) V := by
  constructor
  · obtain ⟨s, hs, k⟩ := box.recover_lower I (-G.h / 2 + 2) zero_lt_one
      (show 0 < (1:ℝ)/16 by norm_num)
    have a := k V (-(1/16)) le_rfl fun u hu => by
      apply le_of_eq
      apply Z.Q.mass_of_isZero
      apply Z.Q.lower_zero
      have hu' : -(G.h:ℚ)/2 ≤ u := by
        exact_mod_cast show -(G.h:ℝ)/2 ≤ u by linarith [(abs_lt.mp (hs u hu)).1]
      exact (pos ⟨u,hu'⟩).1 (by norm_num)
    rw [mul_zero] at a
    have h0 := (Z.P I).mass_eq_zero_iff.mp (a.antisymm ((Z.P I).mass_nonneg _))
    exact (Z.P I).high_mono (((Z.P I).cut _ _).high_iff.mpr h0) (by linarith [angle_half le])
  · exact Sweep.low_of_evals box I (-(G.h:ℝ)/2)
      (fun u l => (pos ⟨u, by exact_mod_cast l⟩).2) (by linarith)

lemma hifi_probe [ApertureAPI] {A : DGCat.{0}} [Stable A] {P : Price A.triCat}
    {d : ℕ} {V} (h : Model (one d) (tests ℚ (one d) A) P V) (pc : P.Complete) :
    Monitor (V (here I)) P (tests ℚ (one d) A) := by
  intro L
  obtain ⟨s,k,hs,pos,m⟩ := aperture (one d) (here_mem I)
    (show 0 < (1:ℝ)/8 by norm_num) L
  refine ⟨s,k,hs,fun p f pf fp => ⟨fun u => ?_,pos,?_⟩⟩
  · exact (h.exact u).additive
  · intro X Y a ε pos g
    exact m h.toView pc fp a
      (fun u hu => P.low_mono (g u hu).1 (by linarith)) pos (fun u hu => (g u hu).2)

lemma Driven.listening [ApertureAPI] [FundingAPI] (h : Driven G R) :
    Listening G R := by
  obtain ⟨A,_,P,d,F,j,V,le,pc,h,dF,dj,hj⟩ := h
  let Z := slot (tests ℚ (one d) A) P (fun z => V (here z))
  have box := (h.toView.slot_budget (funds _ h pc)).toBoxes
  constructor
  · apply (((hifi_probe h pc).pre dF).post dj).shift
    · intro u
      have := dF.exact.additive
      have := dj.exact.additive
      have := (h.exact (pt u)).additive
      exact Functor.additive_of_iso (hj u).some
    · exact fun l => ⟨pt l, fun u hu => ⟨u (), hu (), by
        convert hj (u ()) using 5
        show u = pt (u ())
        funext ⟨⟩
        rfl⟩⟩
  · intro X hx f fl fr
    have z (u : Pixel G) : P.Icc 0 0 ((Z.Γ u).obj (F.obj X)) := by
      let i := ((hj u).some.app X).symm
      exact ⟨fun a m => dj.high_iff.mp (R.q.high_iso ((hx u).1 m) i),
        dj.low_iff.mp (R.q.low_iso (hx u).2 i)⟩
    have h := passes (Z := Z) le box z f fl fr
    exact ⟨dF.high_iff.mp h.1, dF.low_iff.mp h.2⟩
  · intro X X' M a ha f fr
    apply (dense_display dF).mp
    apply dense_mesh (S := Z) box fr (angle_half le).le
    intro u hu
    have up : -(G.h:ℚ)/2 ≤ u := by
      exact_mod_cast show -(G.h:ℝ)/2 ≤ u by linarith
    let i := (hj u).some.symm
    exact (entry_display dj).mp ((ha ⟨u,up⟩).iso (i.app X) (i.app X') (fun m => i.hom.naturality (a m)))

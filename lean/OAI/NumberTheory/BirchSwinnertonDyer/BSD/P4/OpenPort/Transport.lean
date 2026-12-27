module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose.Forge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wavelet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Puffs

/-!
# Lifting slots to the steps
-/

set_option autoImplicit false
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

open Pose
variable {B : Basin} {I : Type} {u v : I → ℝ} {c : I → Cove B}
variable {Y : Primary} {M : Mode}

section
local notation "C" => PropCat (Ban ℂ B.R.P.up)
local notation "H" => PropCat.complexify B.R.P.up

/-- Exact interval expansion of a normalized clock dial on a spoke.
The series sums even after arbitrary pre- and post-composition. -/
theorem Cove.sheet (c : Cove B) {a : c.Test} (s : a.Socket) (hs : a.Leaf s.j)
    {l r : ℝ} (h : l ≤ r)
    (ht : ∀ t ∈ a.times, t s.j - t a.center ∈ Set.Icc l r)
    (Y : Primary) (p : Place ℚ) (z : ℂ) :
    let X : C := (H).obj ((c.pondL Y p).obj a)
    let cut : Set ℝ → (X ⟶ X) := fun U =>
      (H).map ((c.pondL Y p).cut a {t | t s.j - t a.center ∈ U})
    let dial : X ⟶ X := (EntCat.eval z).map ((beam _).map (c.clockL Y p s).exp)
    ∃ F : ∀ d, Frame l r z d, ∀ {A D : C} (f : A ⟶ X) (g : X ⟶ D),
      HasSum (fun d => (f ≫ (F d).take cut ≫ g).mat)
        (f ≫ (Real.exp (-typeShift l r z) • dial) ≫ g).mat := by
  let k : Pilot B Y .L := ⟨c,p,a,s,hs,⟨l,r,h,z⟩,ht⟩
  have hfit : Fit (0 : Unit → ℝ) 0 (fun _ => k) :=
    ⟨⟨.refl _, .const ..⟩, .const .., .const .., .constant .., .const ..⟩
  exact ⟨k.q.frame, fun f g => hfit.plan.series () f g⟩

end

private lemma centerStep (c : Cove B) (p : Ticket c Y M)
    {a b : c.Test} (e : c.Step a b) (z : ℂ) :
    let f := (beam _).map (p.keep.twist.step e)
    f.mat.center z 1 = f.mat.comp ((p.keep.clock e.socket).wheel z).mat.formal := by
  intro f
  have h : (EntCat.center z 1).map f =
      f ≫ (EntCat.static _).map ((p.keep.clock e.socket).wheel z) := by
    dsimp only [f]
    rw [Pond.KeepsTime.twist_step, Functor.map_comp, Functor.map_comp, Clock.center_exp]
    erw [beam_static, EntCat.center_static, Category.assoc]
  exact congrArg MatSystem.Hom.mat h

private lemma sails (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    {p : ∀ i, Ticket (c i) Y M} (h : ExpLin v fun i => (p i).num) :
    Pond.Sails (pmSys _) u v (fun i => (p i).keep.twist) :=
  (Ticket.blows hc ⟨hp,he⟩ h).twist hp (Ticket.sails hc ⟨hp,he⟩ h)

private lemma moving
    (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    {p : ∀ i, Ticket (c i) Y M} (h : ExpLin v fun i => (p i).num)
    {a b : ∀ i, (c i).Test}
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (e : ∀ i, (c i).Step (a i) (b i)) (hs : ∀ i, (e i).Simple)
    (hm : ∀ i, (a i).center ≠ (b i).center)
    {η : ℝ} (hη : 0 < η) :
    Wavelet u v (fun i => (e i).lo) (fun i => (e i).upper) η (fun i =>
      ((beam _).map ((p i).keep.twist.step (e i))).mat) := by
  have ticks := ((sails hc hp he h).edge id e ha hb hs).beam
  refine ⟨ticks, ?_⟩
  intro J r w g z hv
  let k (i : J) : Pilot B Y M :=
    { c := c (r i)
      p := p (r i)
      a := b (r i)
      s := (e _).socket
      leaf := ⟨(e _).retained,hm _⟩
      q := ⟨_,_,(e (r i)).lo_le_upper, z i⟩
      timing := fun _ ht =>
        let h := (e _).advance_times ht
        ⟨h.1, h.2.trans ((e _).hi_le_upper)⟩ }
  have fit : Fit (u ∘ r) (v ∘ r) k :=
    ⟨⟨hp.comp _, he.comp _⟩, hc.comp _, h.comp _, hb.comp _,
      ((ticks.poly_b.sub ticks.poly_a).moderate.comp _)⟩
  obtain ⟨l,hl,hf⟩ := (ticks.reindex r).mono hv.size (.refl _)
  obtain ⟨m,hm,hg⟩ := fit.plan.payment hv.size hv.height hv.gain hv.one hη
  have hw := hf.comp hg.pmformal
  simp only [zero_add, add_zero] at hw
  refine ⟨_,(((CruiseG.of_cruise hl hv.one).mul hm
    ((Pond.Step.lin_range e hb).1.neg.exp.comp r))).congr
      (fun _ => add_zero _) (fun _ => add_zero _),
    hw.congr (fun i => (centerStep ..).symm)⟩

private lemma turn
    (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    {p : ∀ i, Ticket (c i) Y M} (h : ExpLin v fun i => (p i).num)
    {a b : ∀ i, (c i).Test}
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (e : ∀ i, (c i).Step (a i) (b i)) (hs : ∀ i, (e i).Simple)
    {η : ℝ} (hη : 0 < η) :
    Wavelet u v (fun i => (e i).lo) (fun i => (e i).upper) η (fun i =>
      ((beam _).map ((p i).keep.twist.step (e i))).mat) := by
  let P (i) := (a i).center = (b i).center
  refine Wavelet.glue P ?_ ?_
  · have hf := ((sails hc hp he h).edge id e ha hb hs).beam
    let S := {i // P i}
    have hl (i : S) := (e i).lo_same i.property
    have hu (i : S) := (e i).upper_same i.property
    exact ((Wavelet.fixed ((hf.reindex Subtype.val).congr_delay hl hu)).relax hη.le).congr_delay
      (fun i => (hl i).symm) (fun i => (hu i).symm)
  · exact moving (hc.comp Subtype.val) (hp.comp _) (he.comp _) (p := fun i => p i.val) (h.comp _)
      (ha.comp _) (hb.comp _) (fun _ => e _) (fun _ => hs _) (fun i => i.property) hη

theorem Cove.Control.turnL_impl
    (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    (Y : Primary) {p : I → Place ℚ} (h : ExpLin v fun i => (p i).size)
    {a b : ∀ i, (c i).Test}
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (e : ∀ i, (c i).Step (a i) (b i)) (hs : ∀ i, (e i).Simple)
    {η : ℝ} (hη : 0 < η) :
    Wavelet u v (fun i => (e i).lo) (fun i => (e i).upper) η (fun i =>
      ((beam _).map (((c i).pmL Y (p i)).step (e i))).mat) :=
  turn (M := .L) (Y := Y) hc hp he (p := p) h ha hb e hs hη

theorem Cove.Control.turnY_impl
    (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    {Y : Primary} (y : ∀ i, Entry (c i).S Y)
    {a b : ∀ i, (c i).Test}
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (e : ∀ i, (c i).Step (a i) (b i)) (hs : ∀ i, (e i).Simple)
    {η : ℝ} (hη : 0 < η) :
    Wavelet u v (fun i => (e i).lo) (fun i => (e i).upper) η (fun i =>
      ((beam _).map (((c i).pmY ⟨Y,y i⟩).step (e i))).mat) :=
  turn (M := .Y) (Y := Y) hc hp he (p := fun i => PLift.up (y i)) (.const _ 0) ha hb e hs hη

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

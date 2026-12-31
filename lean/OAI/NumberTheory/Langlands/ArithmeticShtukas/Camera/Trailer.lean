module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Load
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat
public import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle

/-!
# Crate recovery of stock

At the gap-1 price, generation inside a centered crate uses only
nonpositive-degree cells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory UpperHalfPlane Filter DG
open LatticeModifications PIT Supply Shuttle Replay ArithmeticGeometry.Langlands.Slot Galley

variable {K : Ac.{0}} [Tensor K] {S : Store} {Yr : Type} {U : UFrame Yr} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme Yr}
  {p : Port x T} {m : T.Records} {A : Face} {L : Layout S}
  {X Y : RatSlot}

omit [Serre.Available] in
private lemma fee (G : Sweep.Grid) (A : Face) (s : ℕ → ℕ)
    (deg : (∑ a : A, s a.val.1) ≤ G.d) :
    cost s (fun _ : A => G.gap 1) (-(center G A)) < 1/4 := by
  let t := -(3*(G.h:ℝ)/2)
  have e (a : A) : Probe.real (A.pack (-(center G A))) a = t := by
    change ((- A.pack (center G A) a : ℚ) : ℝ) = _
    rw [center,A.pack_extend]
    push_cast
    rfl
  unfold cost Probe.right
  simp_rw [e]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  apply angle_small (by norm_num)
  rw [G.gap_im,G.gap_re]
  have h : (1048576:ℝ) * ((∑ a : A, s a.val.1 : ℕ) + (1:ℝ)) ≤ G.h := by
    exact_mod_cast (Nat.mul_le_mul_left 1048576 (Nat.add_le_add_right deg 1)).trans G.large
  unfold reach t
  push_cast
  push_cast at h
  linarith

omit [Serre.Available] in
private lemma restrict_single {M : Machine Yr} {H : Hedge M} {v : Viewer M}
    {D : DGCat.{0}} {g : H.grove.graph.Rep D.Obj}
    {j : Enh (cpx (Raw H v)) D} (read : ReadsRaw g j)
    {B : Crate H.st.F} (c : B.cells H v) :
    Nonempty ((B.restrict (fun _ h => h) j).h.obj ((cpx.ι _).obj c) ≅
      g.obj (index ((B.pour _ _ (fun _ h => h)).obj c))) := by
  unfold Crate.restrict
  rw [DGCat.Obj.comp_h, Strict.enh_h, Functor.comp_obj]
  change Nonempty (j.h.obj ((cpx.map _).obj (cpx.single _ c)) ≅ _)
  rw [cpx.map_single]
  exact ⟨Graph.Rep.isoAt read.some (index ((B.pour _ _ (fun _ h => h)).obj c))⟩

variable {G : Sweep.Grid} {B : Crate A}
    {ι : (p.dock m A L .direct).D.Obj ⥤ X.Act} {rx : Carry X}

private lemma Elevated.stocked [TicketLaw]
    (load : Loaded G B ι rx) {W} (el : Elevated G ι W) :
    Stocked (X.P I) (IsRaw (Bins B ι)) W := by
  obtain ⟨_,s,_,age,deg⟩ := load.age
  have gift := age.gift
  let ζ := fun _ : A => ((G.gap 1 : ℍ) : ℂ)
  have mem : ζ ∈ A.cone.tube := fun _ => (G.gap 1).2
  have red : ((p.years L).venue U .direct A m).P.Redeems (A.route A ζ) ζ := by
    rw [Face.route_self]
    exact Lab.Chart.Redeems.self mem
  have gen := gift.face (fun _ h => h) rfl mem red
  obtain ⟨V,hV,⟨i⟩⟩ := el
  have supplies := gen.supplies B _ V 0 (- center G A) hV
    (by rw [neg_neg]; exact load.center)
    (by change _ < _ - cost s ζ _; linarith [fee G A s deg])
  have stock : Stocked (X.P I) (IsRaw (Bins B ι)) (ι.obj V) := by
    refine stocked_supplies supplies load.exact (wash_of_mapBounded load.exact load.bounded) _ fun c => ?_
    have ci := (restrict_single gift.read c).some
    refine ⟨_,ι.mapIso ci, ?_⟩
    let w := (p.bow m).decode A L ⟨index ((B.pour _ _ (fun _ h => h)).obj c),0⟩
    exact ⟨w.y, B.core_width c, w.X,rfl⟩
  obtain ⟨err,e,h⟩ := stock
  refine ⟨err,e,fun n => ?_⟩
  obtain ⟨_,sh,t⟩ := h n
  exact ⟨_,sh,t.of_iso (.refl _) i (.refl _)⟩

lemma Loaded.stocked [TicketLaw] (load : Loaded G B ι rx)
    (v) (hv : rx v) (dry : ∀ W ∈ v, Dry G X W) :
    Meshed (X.P I) v (Stocked (X.P I) (IsRaw (Bins B ι))) :=
  (load.mesh v hv dry).mono fun _ => Elevated.stocked load

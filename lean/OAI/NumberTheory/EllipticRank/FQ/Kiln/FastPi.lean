module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Fast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
variable {z : Input} {I : Obj} {D : I → Obj.{0}}
variable [∀ i, z.G.Small (D i)] {a : ∀ i, D i → z.sig.Wire}

open Extend

theorem Slow.pi (h : FramePi a) {d : I → ℝˢ} (hd : ∀ i, 0 ≤ d i)
    {U : ∀ i j, (C z).Zone (a i j)}
    (l : Slow (fun p => d (index p)) (fun p => U (index p) (h.d.slot p))) :
    Slow (fun i => d i + 4) (fun i => (C z).piZone (U i)) := by
  obtain ⟨t,k,m⟩ := l
  let s : ∀ i j, Stamp (a i j) := h.d.curry t
  have b : Boxed (fun p => s (index p) (h.d.slot p)) := by simpa only [s,h.d.curry_slot]
  have e : ∀ i j, (s i j).Calls (d i) (U i j) := by
    rw [h.d.forall_slot]
    simpa only [s,h.d.curry_slot]
  refine ⟨_,h.stamps b,fun i => ?_⟩
  have l := h.legal_stamp b i
  have v := Stamp.legal_calls (h.legal i) l (d := fun _ => d i) (e i)
  have c := Stamp.calls_many (hd i) (e i) (h.legal i) l
  rw [HX.Zone.pi,ite_eq_left ⟨h.legal i,v⟩] at c
  exact c.mono (by linarith)

theorem Flash.pi (h : FramePi a)
    {U : ∀ i j, (H z).Zone (a i j)}
    (l : Flash (fun p => U (index p) (h.d.slot p))) :
    Flash (fun i => (H z).piZone (U i)) := by
  obtain ⟨F,k,m⟩ := l
  let E : ∀ i j, Plan (a i j) := h.d.curry F
  have b : Wide (fun p => E (index p) (h.d.slot p)) := by simpa only [E,h.d.curry_slot]
  have e : ∀ i j, (ambient z).zone (E i j) = U i j := by
    rw [h.d.forall_slot]
    simpa only [E,h.d.curry_slot]
  exact ⟨_,h.plan (h.legal_plan b) b,fun i => by simp only [Lab.zone_planPi,e]⟩

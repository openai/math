module
public import OAI.NumberTheory.EllipticRank.Low.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

def emit (p) (V : b.J → (b.lane a p).Sub) (hV : Legal V) : Film b.hot a :=
  ⟨fun k => (b.flash a p (b.label k)).image (V (isnd k)),by legal⟩

@[legal] theorem plot_emit {P : Probe} {A : P → b.W} {p : P → b.P}
    {V : ∀ i, b.J → (b.lane (A i) (p i)).Sub}
    {h : ∀ i, Legal (V i)} (hA : Plot A) (hp : Plot p) (hV : Plot V) :
    Plot (fun i => b.emit (p i) (V i) (h i)) := by
  change Plot (fun i k => (b.flash (A i) (p i) (b.label k)).image (V i (isnd k)))
  legal

variable {p : b.P} {V : b.J → (b.lane a p).Sub}

open Classical

theorem zone_flash (U : (b.lane a p).Sub) (l) :
    ((b.flash a p l).image U).zone =
      if p = l then U.zone else (b.lane a l).den := by
  split
  · subst l; rw [flash_self]
    have e : (Hom.id _).image U = U := by ext; simp [hx_mem]
    rw [e]
  · rw [flash,dite_eq_right ‹_›]
    have e : (0 : _ ⟶ₕ b.lane a l).image U = ⊥ := by ext; simp [hx_mem,eq_comm]
    rw [e]; rfl

theorem frame_emit (hV : Legal V) (k) :
    (b.emit p V hV).frame k =
      if p = b.label k then (V (isnd k)).zone else (b.hot.room a k).den :=
  b.zone_flash ..

attribute [local instance] topSmall

theorem montage_emit (hV : Legal V) :
    (b.emit p V hV).montage = (b.pad a p).image (Sub.pi V) := by
  symm
  refine Sub.eq_of_le_of_dim_ge ?_ ?_
  · rw [Sub.le_iff]
    intro x w; obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp w
    rw [Sub.mem_pi] at hx
    rw [Film.mem_montage]
    intro k; rw [get_pad]
    exact Hom.mem_image.mpr ⟨_,hx _,rfl⟩
  rw [(b.mono_pad ..).dim_image, Film.montage,
    Sub.dim_pi (b.emit p V hV).still, Scale.sum_prod (by legal)]
  let d := (Sub.pi V).dim
  have cell (k) : ((b.emit p V hV).still k).dim =
      if p = b.label k then (V (isnd k)).dim else 0 := by
    change ((b.emit p V hV).frame k).dim - ((b.lane a (b.label k)).den).dim = _
    rw [frame_emit]
    split
    · rename_i e; rw [← e]; rfl
    · exact sub_self _
  simp_rw [cell]
  have rows (i : b.I) :
      Scale.sum (fun j : b.J => if p = b.label (ipair i j) then
        (V (isnd (ipair i j))).dim else 0) =
          if p = ival i then d else 0 := by
    by_cases h : p = ival i
    · simp only [label,ifst_ipair,isnd_ipair,ite_eq_left h]
      exact (Sub.dim_pi V).symm
    · simp only [label,ifst_ipair,ite_eq_right h,Scale.sum_const,mul_zero]
  simp_rw [rows]
  by_cases k : ∃ i : b.I, p = ival i
  · obtain ⟨i,h⟩ := k
    have e (j : b.I) : p = ival j ↔ i = j := by rw [h]; exact ⟨ival_inj,by rintro rfl; rfl⟩
    simp only [e]
    exact le_of_eq (Scale.sum_spike i d)
  · simp only [ite_eq_right (fun h => k ⟨_,h⟩),Scale.sum_const,mul_zero]
    exact Sub.dim_nonneg _

end Booth

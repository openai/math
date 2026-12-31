module

public import OAI.Geometry.PlaneColoring.ShortArc.Antipodes

/-!
# Lifted slots

A slot for a pair is the range of directions compatible with the two sign
constraints, once signs are chosen. Here we prepare generic lemmas on intervals
with width less than half a turn.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

structure ArcSlot where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  short : hi < lo + 3

namespace ArcSlot
variable (s : ArcSlot) {t u : ℝ} {z : ℂ}

abbrev box := Icc s.lo s.hi
abbrev ran := ray '' s.box
def tip (b : Bool) := cond b s.hi s.lo

theorem closed : IsClosed s.ran :=
  (isCompact_Icc.image continuous_ray).isClosed

theorem width (ht : t ∈ s.box) (hu : u ∈ s.box) : |t-u| < 3 := by
  obtain ⟨ht₁,ht₂⟩ := ht
  obtain ⟨hu₁,hu₂⟩ := hu
  rw [abs_lt]
  constructor <;> linarith [s.short]

theorem inj : InjOn ray s.box :=
  fun _ ht _ hu => ray_inj ((s.width ht hu).trans (by norm_num))

theorem tip_mem (b : Bool) : s.tip b ∈ s.box := by
  cases b
  · exact ⟨le_rfl,s.lt.le⟩
  · exact ⟨s.lt.le,le_rfl⟩

theorem tip_inj : Function.Injective (fun b => ray (s.tip b)) := by
  intro b c h
  have := s.inj (s.tip_mem b) (s.tip_mem c) h
  cases b <;> cases c <;> simp [tip, s.lt.ne, s.lt.ne'] at *

theorem not_neg (hz : z ∈ s.ran) : -z ∉ s.ran := by
  obtain ⟨t,ht,rfl⟩ := hz
  rintro ⟨u,hu,e⟩
  rw [← ray_add_three] at e
  have h := abs_lt.mp (s.width hu ht)
  have eq := ray_inj (by rw [abs_lt]; constructor <;> linarith) e
  linarith

/-- Lift membership near an actual point of the slot. We allow the
opposite direction as input to membership since that side can't occur nearby. -/
theorem localize (ht : t ∈ s.box) :
    ∀ᶠ u in 𝓝 t, ray u ∈ s.ran ∨ -ray u ∈ s.ran → u ∈ s.box := by
  have h : -ray t ∉ s.ran := s.not_neg ⟨_,ht,rfl⟩
  filter_upwards [
      continuous_ray.neg.continuousAt.eventually (s.closed.isOpen_compl.eventually_mem h),
      Metric.eventually_nhds_iff.mpr
        ⟨3, by norm_num, fun u h => show dist u t < 3 from h⟩] with u hu hd hm
  obtain ⟨v,hv,e⟩ := hm.resolve_right hu
  have := dist_triangle v t u
  rw [dist_comm t, Real.dist_eq v, Real.dist_eq v] at this
  rw [← ray_inj (by linarith [s.width hv ht]) e]
  exact hv

/-- Normalized representation by a short arc. -/
structure Models (a : ShortArc) : Prop where
  ray_start : ray s.lo = ray a.start
  len : a.len = s.hi - s.lo

theorem exists_arc (h : s.hi - s.lo < 1) : ∃ a, s.Models a := by
  obtain ⟨t,ht,e⟩ := exists_ray_eq_Ico 0 (norm_ray s.lo)
  rw [zero_add] at ht
  exact ⟨⟨t,ht,_,sub_pos.mpr s.lt,h⟩,e.symm,rfl⟩

theorem models_of_tips (a : ShortArc)
    (h : ∀ b, ∃ c, ray (s.tip c) = ray (a.ends b)) : s.Models a := by
  obtain ⟨b,hb : ray _ = ray a.start⟩ := h false
  obtain ⟨c,hc : ray _ = ray a.stop⟩ := h true
  have hlen : s.tip c - s.tip b = a.len := by
    apply ray_inj
    · have h := abs_lt.mp (s.width (s.tip_mem c) (s.tip_mem b))
      rw [abs_lt]
      constructor <;> linarith [a.pos,a.short]
    · rw [ray_sub, hb, hc, ← ray_sub, ShortArc.stop, add_sub_cancel_left]
  have lt : s.tip b < s.tip c := by linarith [a.pos]
  have : b = false ∧ c = true := by
    cases b <;> cases c <;> simp [tip, s.lt.not_gt] at lt ⊢
  rcases this with ⟨rfl,rfl⟩
  exact ⟨hb,hlen.symm⟩

namespace Models
variable {s} {a a' : ShortArc} (h : s.Models a)

theorem unique (h : s.Models a) (h' : s.Models a') : a = a' := by
  ext
  · exact ray_injOn_Ico 0 (by simpa using a.mem) (by simpa using a'.mem)
      (h.ray_start.symm.trans h'.ray_start)
  · rw [h.len,h'.len]

include h

theorem ends (b : Bool) : ray (a.ends b) = ray (s.tip b) := by
  cases b
  · exact h.ray_start.symm
  · change ray (_ + _) = ray s.hi
    rw [ray_add, ← h.ray_start, h.len, ← ray_add, add_sub_cancel]

theorem trace {x y : ℂ} : y ∈ a.trace x ↔ y - x ∈ s.ran := by
  rw [a.trace_eq x h.ray_start, h.len, add_sub_cancel]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,(add_sub_cancel_left ..).symm⟩
  · rintro ⟨t,ht,e⟩
    exact ⟨t,ht,by simp [e]⟩

end Models

structure Opposite (s' : ArcSlot) : Prop where
  lo : s'.lo = s.lo + 3
  hi : s'.hi = s.hi + 3

namespace Opposite
variable {s} {s' : ArcSlot} (h : s.Opposite s')
include h

theorem ran : z ∈ s'.ran ↔ -z ∈ s.ran := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    simp only [box,h.lo,h.hi,mem_Icc] at ht
    exact ⟨t-3,by constructor <;> linarith,ray_sub_three _⟩
  · rintro ⟨t,⟨ht,ht'⟩,e⟩
    exact ⟨t+3,by simp [box,h.lo,h.hi,ht,ht'],by rw [ray_add_three,e,neg_neg]⟩

theorem tips (b : Bool) : ray (s'.tip b) = -ray (s.tip b) := by
  cases b <;> simp [tip,h.lo,h.hi]

theorem models {a} (ha : s.Models a) : s'.Models a.antipode :=
  ⟨by rw [h.lo,ray_add_three,ha.ray_start,a.ray_antipode_start],
    by rw [h.hi,h.lo,add_sub_add_right_eq_sub,a.len_antipode,ha.len]⟩

end Opposite
end ArcSlot

end OAI.Geometry.PlaneColoring.Cover

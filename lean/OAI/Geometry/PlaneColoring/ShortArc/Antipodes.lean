module

public import OAI.Geometry.PlaneColoring.ClosedCircularArc
public import OAI.Geometry.PlaneColoring.PolarInnerProduct

/-!
# Geometry of short arcs
-/

public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring.ShortArc
variable (a : ShortArc) {s t : ℝ} {x y z : ℂ}

theorem abs_lt {s t : ℝ} (hs : s ∈ Icc a.start a.stop) (ht : t ∈ Icc a.start a.stop) :
    |s - t| < 1 := by
  simp only [mem_Icc, stop] at hs ht
  exact _root_.abs_lt.mpr ⟨by linarith [a.short], by linarith [a.short]⟩

theorem dist_lt (hy : y ∈ a.trace x) (hz : z ∈ a.trace x) : dist y z < 1 := by
  obtain ⟨s,hs,rfl⟩ := hy
  obtain ⟨t,ht,rfl⟩ := hz
  rw [dist_add_left]
  have h := a.abs_lt hs ht
  exact (dist_ray_lt_one (by linarith)).mpr h

theorem injOn_ray (x : ℂ) :
    InjOn (fun t => x + ray t) (Icc a.start a.stop) := by
  intro s hs t ht h
  exact ray_inj ((a.abs_lt hs ht).trans (by norm_num)) (add_left_cancel h)

theorem ends_injective : Function.Injective a.ends := by
  intro b c
  cases b <;> cases c <;> simp [ends, a.lt.ne, a.lt.ne']

theorem tip_injective (x : ℂ) : Function.Injective (a.tip x) := by
  intro b c h
  exact a.ends_injective (a.injOn_ray x (a.ends_mem b) (a.ends_mem c) h)

theorem tip_not_body (x : ℂ) (b : Bool) : a.tip x b ∉ a.body x := by
  rintro ⟨s,hs,h⟩
  obtain rfl := a.injOn_ray x (Ioo_subset_Icc_self hs) (a.ends_mem b) h
  cases b
  · exact lt_irrefl _ hs.1
  · exact lt_irrefl _ hs.2

theorem ray_antipode_start : ray a.antipode.start = -ray a.start := by
  change ray (if _ then _ else _) = _
  split <;> simp

theorem ray_antipode_ends (b : Bool) : ray (a.antipode.ends b) = -ray (a.ends b) := by
  cases b
  · exact a.ray_antipode_start
  · change ray (_ + _) = -ray (_ + _)
    rw [ray_add, ray_add, a.ray_antipode_start, len_antipode, neg_mul]

theorem antipode_tip (x : ℂ) (b : Bool) :
    a.antipode.tip x b = x + (x - a.tip x b) := by
  simp [tip, ray_antipode_ends]

theorem antipode_mem (hy : y ∈ a.trace x) : x + (x - y) ∈ a.antipode.trace x := by
  obtain ⟨s,hs,rfl⟩ := hy
  refine ⟨a.antipode.start + (s-a.start), ?_, ?_⟩
  · simp only [mem_Icc, stop, len_antipode] at *
    constructor <;> linarith
  · simp only [ray_add, a.ray_antipode_start, neg_mul]
    rw [← ray_add]
    simp

theorem antipode_far (hy : y ∈ a.trace x) (hz : z ∈ a.antipode.trace x) :
    1 < dist y z := by
  have d := a.dist_mem hy
  have e : dist y (x + (x - y)) = 2 := by
    rw [dist_comm, dist_eq_norm, show x+(x-y)-y=(2:ℂ)*(x-y) by ring,
      norm_mul, ←dist_eq_norm, d]
    norm_num
  linarith [dist_triangle y z (x + (x - y)), a.antipode.dist_lt hz (a.antipode_mem hy)]

theorem antipode_disjoint (x : ℂ) : Disjoint (a.trace x) (a.antipode.trace x) :=
  Set.disjoint_left.mpr fun _ hy hz => by
    have h := a.antipode_far hy hz
    rw [dist_self] at h
    exact not_lt_of_ge zero_le_one h

/-- Alternative presentation, starting at any lift. -/
theorem trace_eq (x : ℂ) (hs : ray s = ray a.start) :
    a.trace x = (fun t => x + ray t) '' Icc s (s+a.len) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨s+(t-a.start), ?_, ?_⟩
    · simp only [mem_Icc, stop] at *
      constructor <;> linarith
    · simp only [ray_add, hs]
      rw [← ray_add]
      simp
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨a.start+(t-s), ?_, ?_⟩
    · simp only [mem_Icc, stop] at *
      constructor <;> linarith
    · simp only [ray_add, ← hs]
      rw [← ray_add]
      simp

end OAI.Geometry.PlaneColoring.ShortArc

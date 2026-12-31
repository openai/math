module

public import OAI.AlgebraicGeometry.Langlands.CFF.Fan

/-! # Polar boxes -/

@[expose] public section

noncomputable section
open Topology Set Filter
open OAI.NumberTheory.Langlands.BLine

namespace OAI.AlgebraicGeometry.Langlands.CFF.Fan

variable {K : Type} [NontriviallyNormedField K] {ι : Type}

open Classical

structure Cap (D : Fan K ι) where
  S : Finset ι
  pole_mem : D.pole ∈ S
  r : ι → ℝ
  pos (w) (hw : w ∈ S) : 0 < r w
  lt (w) (hw : w ∈ S) : r w < 1
  strict (w) (hw : w ∈ S) : ∃ a : K, ‖a‖ = r w

namespace Cap

open NumberTheory.Langlands

variable {D : Fan K ι} (c : Cap D)

theorem one_lt : 1 < (c.r D.pole)⁻¹ :=
  (one_lt_inv₀ (c.pos _ c.pole_mem)).mpr (c.lt _ c.pole_mem)

def outer : Disk K where
  c := 0
  r := (c.r D.pole)⁻¹
  pos := zero_lt_one.trans c.one_lt
  strict := by
    obtain ⟨a, ha⟩ := c.strict _ c.pole_mem
    exact ⟨a⁻¹, by rw [norm_inv, ha]⟩

def hole (w) (hw : w ∈ c.S) : Disk K where
  c := D.c w
  r := c.r w
  pos := c.pos _ hw
  strict := c.strict _ hw

def holes : Finset (Disk K) :=
  ((c.S.attach).filter (fun w => w.1 ≠ D.pole)).image (fun w => c.hole w.1 w.2)

theorem mem_holes {d} : d ∈ c.holes ↔ ∃ (w : ι) (hw : w ∈ c.S), w ≠ D.pole ∧ c.hole w hw = d := by
  simp [holes]

def box : Box K where
  outer := c.outer
  holes := c.holes
  inside d hd := by
    obtain ⟨w, hw, -, rfl⟩ := c.mem_holes.mp hd
    change dist (D.c w) 0 ≤ _ ∧ c.r w ≤ _
    rw [dist_zero_right]
    exact ⟨(D.bound w).trans c.one_lt.le, (c.lt _ hw).le.trans c.one_lt.le⟩
  sep d hd e he hne := by
    obtain ⟨w, hw, hw', rfl⟩ := c.mem_holes.mp hd
    obtain ⟨v, hv, hv', rfl⟩ := c.mem_holes.mp he
    have ne : w ≠ v := by rintro rfl; contradiction
    change c.r w ≤ dist (D.c w) (D.c v)
    rw [D.sep hw' hv' ne]
    exact (c.lt _ hw).le

def inner : Set (BLine K) := {x | ∀ w ∈ c.S, c.r w < D.r w x}

variable {x : BLine K}

theorem mem_box : x ∈ c.box.set ↔ ∀ w ∈ c.S, c.r w ≤ D.r w x := by
  have hp : c.r D.pole ≤ D.r D.pole x ↔ x 0 ≤ (c.r D.pole)⁻¹ := by
    rw [D.r_pole, le_inv_comm₀ (c.pos _ c.pole_mem) (by positivity),
      max_le_iff, and_iff_right c.one_lt.le]
  constructor
  · intro h w hw
    by_cases he : w = D.pole
    · subst w; exact hp.mpr h.1
    rw [D.r_ne he]
    exact le_min (c.lt _ hw).le
      (h.2 (c.hole w hw) (c.mem_holes.mpr ⟨w, hw, he, rfl⟩))
  intro h
  refine ⟨hp.mp (h _ c.pole_mem), ?_⟩
  intro d hd
  obtain ⟨w, hw, he, rfl⟩ := c.mem_holes.mp hd
  have := h w hw
  rw [D.r_ne he, le_min_iff] at this
  exact this.2

theorem margin (hx : x ∈ c.inner) :
    x c.box.outer.c < c.box.outer.r ∧ ∀ d ∈ c.box.holes, d.r < x d.c := by
  have hp := hx _ c.pole_mem
  rw [D.r_pole, lt_inv_comm₀ (c.pos _ c.pole_mem) (by positivity), max_lt_iff] at hp
  refine ⟨hp.2, ?_⟩
  intro d hd
  obtain ⟨w, hw, he, rfl⟩ := c.mem_holes.mp hd
  have := hx w hw
  rw [D.r_ne he, lt_min_iff] at this
  exact this.2

theorem isOpen_inner : IsOpen c.inner := by
  simp only [inner, ofPred_forall]
  exact isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (D.continuous_r _)

theorem inner_box : c.inner ⊆ interior c.box.set :=
  interior_maximal (fun _ hx => c.mem_box.mpr fun _ hw => (hx _ hw).le) c.isOpen_inner

theorem subset_inner (b : Cap D) (hs : c.S ⊆ b.S) (hr : ∀ w ∈ c.S, c.r w < b.r w) :
    b.box.set ⊆ c.inner := fun _ hx w hw =>
  (hr _ hw).trans_le (b.mem_box.mp hx w (hs hw))

variable [IsUltrametricDist K]

theorem center_inner : gauss 0 1 ∈ c.inner :=
  fun w hw => by rw [D.r_center]; exact c.lt w hw

theorem box_nhds : c.box.set ∈ 𝓝 (gauss 0 1) :=
  mem_interior_iff_mem_nhds.mp (c.inner_box c.center_inner)

end Cap

end OAI.AlgebraicGeometry.Langlands.CFF.Fan

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Layer

/-!
# Chain-level criterion for purity of a layer

In `Sub.Knots` we avoid passing to subquotients and their cohomology.
This can help prove the condition for a DG built from others.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

variable {A B C : DG} {i j k : ℤ}

namespace Sub

/-- Degree i cycle at a layer. -/
structure Node (s t : A.Sub) (i : ℤ) (x : A) : Prop where
  deg : A.Deg i x
  mem : x ∈ s
  d : A.d x ∈ t

/-- Boundary at a layer. -/
def Thin (s t : A.Sub) (x : A) : Prop :=
  ∃ y ∈ s, x - A.d y ∈ t

def Taut (s t u : A.Sub) : Prop :=
  ∀ i x, s.Node t i x → x ∈ u → s.Thin t x →
    ∃ y ∈ s, y ∈ u ∧ A.Deg (i-1) y ∧ x - A.d y ∈ t

/-- Purity of s/t, expressed on chains. -/
structure Knots (s t : A.Sub) (r : ℤ) (F G : ℤ → A.Sub) : Prop where
  taut_f (p) : s.Taut t (F p)
  taut_g (q) : s.Taut t (G q)
  split (i p x) : s.Node t i x →
    ∃ y z, s.Node t i y ∧ y ∈ F p ∧ s.Node t i z ∧ z ∈ G (i+r+1-p) ∧
      s.Thin t (x - y - z)
  disjoint (i p y z) : s.Node t i y → y ∈ F p →
    s.Node t i z → z ∈ G (i+r+1-p) →
    s.Thin t (y-z) → s.Thin t y

variable {s t u : A.Sub} {x y z : A}

theorem cycle_π (s t : A.Sub) {x} :
    (s.layer t).Cycle (s.π t x) ↔ A.d x ∈ t := by
  rw [Cycle, Hom.d_apply₀, π_eq_zero, coe_d]

theorem lifts_π (s t : A.Sub) {x y} :
    (s.layer t).d (s.π t y) = s.π t x ↔ (x : A) - A.d y ∈ t := by
  rw [eq_comm, Hom.d_apply₀, π_eq, coe_d]

theorem boundary_π (s t : A.Sub) {x} :
    (s.layer t).Boundary (s.π t x) ↔ s.Thin t x := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := s.surjective_π t y
    exact ⟨y,y.property,(s.lifts_π t).mp hy⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨s.π t ⟨y,hy⟩,(s.lifts_π t).mpr h⟩

namespace Node

theorem sub (h : s.Node t i x) (k : s.Node t i y) : s.Node t i (x-y) where
  deg := h.deg.sub k.deg
  mem := s.sub_mem h.mem k.mem
  d := by rw [map_sub]; exact t.sub_mem h.d k.d

theorem cycle (h : s.Node t i x) :
    (s.layer t).Cycle (s.π t ⟨x,h.mem⟩) := (s.cycle_π t).mpr h.d

theorem deg_π (h : s.Node t i x) :
    (s.layer t).Deg i (s.π t ⟨x,h.mem⟩) := (s.π t).deg₀ (dg_deg.mpr h.deg)

def cls (h : s.Node t i x) : (s.layer t).H :=
  (s.layer t).cl _ h.cycle

theorem deg_cls (h : s.Node t i x) : (s.layer t).H.Deg i h.cls :=
  h.deg_π.cl _

theorem cls_mem (h : s.Node t i x) (hx : x ∈ u) :
    h.cls ∈ (s.layerSub t u).hIm :=
  cl_hIm _ h.cycle (π_layerSub _ hx)

theorem cls_eq_zero (h : s.Node t i x) :
    h.cls = 0 ↔ s.Thin t x :=
  (cl_eq_zero _).trans (boundary_π ..)

theorem cls_sub (h : s.Node t i x) (k : s.Node t i y) :
    (h.sub k).cls = h.cls - k.cls := by
  unfold cls
  rw [← cl_sub]
  exact cl_congr (map_sub (s.π t) ⟨x,h.mem⟩ ⟨y,k.mem⟩)

theorem cls_eq (h : s.Node t i x) (k : s.Node t i y) :
    h.cls = k.cls ↔ s.Thin t (x-y) := by
  rw [← sub_eq_zero, ← cls_sub, cls_eq_zero]

theorem cls_split (h : s.Node t i x) (k : s.Node t i y) (l : s.Node t i z) :
    h.cls = k.cls + l.cls ↔ s.Thin t (x-y-z) := by
  rw [← sub_eq_zero, ← sub_sub, ← cls_sub, ← cls_sub, cls_eq_zero]

end Node

theorem exists_node_mem {a} (da : (s.layer t).H.Deg i a) (ha : a ∈ (s.layerSub t u).hIm) :
    ∃ x, ∃ h : s.Node t i x, x ∈ u ∧ h.cls = a := by
  obtain ⟨b,hb,hu,db,rfl⟩ := hIm_deg ha da
  obtain ⟨x,hx,dx,rfl⟩ := layerSub_deg hu db
  exact ⟨x,⟨dx,x.property,(s.cycle_π t).mp hb⟩,hx,rfl⟩

theorem exists_node {a} (da : (s.layer t).H.Deg i a) :
    ∃ x, ∃ h : s.Node t i x, h.cls = a := by
  obtain ⟨x,h,_,e⟩ := exists_node_mem (u := ⊤) da (by simp)
  exact ⟨x,h,e⟩

theorem adapted_iff_taut :
    (s.layerSub t u).Adapted ↔ s.Taut t u := by
  constructor
  · intro h i x hx xu th
    obtain ⟨z,hz,dz,e⟩ := h.lift_deg (π_layerSub _ xu) ((s.boundary_π t).mpr th) hx.deg_π
    obtain ⟨y,hy,dy,rfl⟩ := layerSub_deg hz dz
    exact ⟨y,y.property,hy,dy,(s.lifts_π t).mp e⟩
  · intro h
    apply adapted_iff_deg.mpr
    intro i a da ha hb
    obtain ⟨x,xu,dx,rfl⟩ := layerSub_deg ha da
    obtain ⟨y,hy,yu,_,e⟩ := h i x ⟨dx,x.property,(s.cycle_π t).mp hb.cycle⟩ xu
      ((s.boundary_π t).mp hb)
    exact ⟨s.π t ⟨y,hy⟩, π_layerSub _ yu, (s.lifts_π t).mpr e⟩

theorem pure_iff_knots {F G : ℤ → A.Sub} {r} :
    (s.layer t).Pure r (fun p ↦ s.layerSub t (F p)) (fun p ↦ s.layerSub t (G p)) ↔
    s.Knots t r F G := by
  constructor
  · intro h
    refine ⟨fun p ↦ adapted_iff_taut.mp (h.adapted_f p),
      fun q ↦ adapted_iff_taut.mp (h.adapted_g q), ?_, ?_⟩
    · intro i p x hx
      obtain ⟨a,b,da,ha,db,hb,e⟩ := h.split_deg i p hx.deg_cls
      obtain ⟨y,hy,yf,rfl⟩ := exists_node_mem da ha
      obtain ⟨z,hz,zg,rfl⟩ := exists_node_mem db hb
      exact ⟨y,z,hy,yf,hz,zg,(hx.cls_split hy hz).mp e⟩
    · intro i p y z hy yf hz zg th
      apply hy.cls_eq_zero.mp
      exact h.disjoint i p _ hy.deg_cls (hy.cls_mem yf)
        (by rw [(hy.cls_eq hz).mpr th]; exact hz.cls_mem zg)
  · intro h
    refine ⟨fun p ↦ adapted_iff_taut.mpr (h.taut_f p),
      fun q ↦ adapted_iff_taut.mpr (h.taut_g q), ?_, ?_⟩
    · intro i p a da
      obtain ⟨x,hx,rfl⟩ := exists_node da
      obtain ⟨y,z,hy,yf,hz,zg,e⟩ := h.split i p x hx
      exact ⟨_,hy.cls_mem yf,_,hz.cls_mem zg,(hx.cls_split hy hz).mpr e⟩
    · intro i p a da af ag
      obtain ⟨y,hy,yf,rfl⟩ := exists_node_mem da af
      obtain ⟨z,hz,zg,e⟩ := exists_node_mem da ag
      exact hy.cls_eq_zero.mpr (h.disjoint i p y z hy yf hz zg ((hy.cls_eq hz).mp e.symm))

end Sub
end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Langlands.DG.GermFamily.Cat

/-! H⁰ germ calculation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.GermFamily

open Filter DGCat CategoryTheory

variable (s : GermFamily) {x y : s.P.Obj}

theorem q_wt (f : s.P.hom x y) :
    (s.cat.hom ..).wt (s.q.map f) = s.q.map ((s.P.hom ..).wt f) := by
  induction f using Gr.induction with
  | pure _ _ h => rw [s.q.map.deg h,h,map_smul]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

theorem q_deg {n} (f : s.P.hom x y) :
    Deg n (s.q.map f) ↔ ∀ᶠ i in s.l, Deg n ((s.p i).map f) := by
  rw [Deg,q_wt,← map_smul,q_eq]
  simp only [p_wt,map_smul,Deg]

theorem q_zmap_surjective (x y) :
    Function.Surjective (@Strict.zmap _ _ s.q x y) := by
  classical
  rintro ⟨f,h,k⟩
  obtain ⟨t,rfl⟩ := s.q_surj_map x y f
  have h' := (s.q_deg (n := 0) t).mp h
  have k := k
  change (s.cat.hom ..).d _ = 0 at k
  rw [Chain.d,← map_zero s.q.map.val,s.q_eq] at k
  let val (i) := (s.p i).map t
  let Z (i) := (s.C i).Z ((s.p i).obj x) ((s.p i).obj y)
  let a (i) : Z i := if e : val i ∈ Z i then ⟨_,e⟩ else 0
  refine ⟨piCycle a,Subtype.ext ((s.q_eq (piCycle a).1 t).mpr ?_)⟩
  refine (h'.and k).mono fun i ⟨hi,ki⟩ => ?_
  rw [map_zero,← Chain.d] at ki
  change (a i).1 = val i
  have w : val i ∈ Z i := ⟨hi,ki⟩
  rw [show a i = ⟨_,w⟩ from dite_eq_left w]

theorem q_h_surjective (x y) :
    Function.Surjective (@s.q.h.map x y) := by
  intro f
  obtain ⟨f,rfl⟩ := s.cat.π_surjective f
  obtain ⟨f,rfl⟩ := s.q_zmap_surjective x y f
  exact ⟨s.P.π f,rfl⟩

theorem of_q_h {f g : x ⟶ y} (h : s.q.h.map f = s.q.h.map g) :
    ∀ᶠ i in s.l, (s.p i).h.map f = (s.p i).h.map g := by
  obtain ⟨f,rfl⟩ := s.P.π_surjective f
  obtain ⟨g,rfl⟩ := s.P.π_surjective g
  rw [Strict.h_map_π,Strict.h_map_π] at h
  obtain ⟨t,ht,e⟩ := s.cat.π_eq_iff.mp h
  obtain ⟨t,rfl⟩ := s.q_surj_map x y t
  rw [q_deg] at ht
  change (s.cat.hom ..).d _ = s.q.map f.1 - s.q.map g.1 at e
  rw [Chain.d,← map_sub,s.q_eq] at e
  refine (ht.and e).mono fun i ⟨a,b⟩ => ?_
  rw [← Chain.d,map_sub] at b
  rw [Strict.h_map_π,Strict.h_map_π]
  exact (s.C i).π_eq_iff.mpr ⟨_,a,b⟩

end OAI.NumberTheory.Langlands.DG.GermFamily

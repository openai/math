module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Skip

/-!
# Pinwheel bracket

A bracket means that the distances from the tips of one knot to the center of the
other have minimum at most one and maximum at least one.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

variable {H : Cover} {x y : H.Knot}

def Visible (x y : H.Knot) : Prop :=
  H.Double x.x → ∀ i, dist (x.tip i) y.x ≤ 1

def Bracket (x y : H.Knot) : Prop :=
  (∃ i, dist (x.tip i) y.x ≤ 1) ∧ ∃ i, 1 ≤ dist (x.tip i) y.x

namespace Pin

variable [H.Knots]

theorem select (C : Cap x.x y.x) (vx : Visible x y)
    {z : ℂ} (hd : dist y.x z = 1)
    (h : ∃ k : H.Knot, k.x = x.x ∧ z ∈ k.trace) : z ∈ x.trace := by
  obtain ⟨k,hx,hz⟩ := h
  by_cases e : k = x
  · rwa [← e]
  have f := vx (x.double_of_ne hx.symm (Ne.symm e))
  have far : 1 < dist z y.x := C.antipode_outside x.arc f (by
    rwa [← k.arc_eq_antipode hx e, ← hx])
  rw [dist_comm] at hd
  exact (far.ne' hd).elim

omit [H.Knots] in
theorem bracket (C : Cap x.x y.x)
    (assign : ∀ z, dist x.x z = 1 → dist y.x z = 1 → z ∈ x.trace ∨ z ∈ y.trace) :
    Bracket x y := by
  have : ∃ i, x.x + C.dir i ∈ x.trace := by
    by_contra! h
    have hy (i) : x.x + C.dir i ∈ y.trace := (assign _
      (dist_add_ray ..) ((dist_comm _ _).trans (C.dist_dir i))).resolve_left (h i)
    have lt := y.arc.dist_lt (hy false) (hy true)
    rw [dist_add_left] at lt
    exact (C.separate false (t := 0) (by norm_num) (by linarith [C.lo])).not_ge lt.le
  obtain ⟨i,hi⟩ := this
  obtain ⟨hl,hr⟩ := C.bracket i x.arc hi
  exact ⟨⟨_,hr⟩,⟨_,hl⟩⟩

theorem both (vx : Visible x y) (vy : Visible y x) (hd : dist x.x y.x ≤ 1)
    (no : ¬(x.P ∩ y.M).Nonempty) (yes : (x.R ∩ y.R).Nonempty) :
    Bracket x y ∧ Bracket y x := by
  have ne : x.x ≠ y.x := by
    obtain ⟨a,ha⟩ : (H.narrow x.x).Nonempty := Finset.card_pos.mp (by simp [x.crown.narrow_card])
    intro e
    exact no ⟨a,Finset.mem_inter.mpr ⟨ha,by rw [Knot.M,←e]; exact x.crown.narrow_subset ha⟩⟩
  obtain ⟨C⟩ := Cap.exists_of_dist ne hd
  have eq : H.narrow x.x = H.outside y.x := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      exact mem_outside.mpr (fun h => no ⟨b,Finset.mem_inter.mpr ⟨hb,h⟩⟩)
    · rw [x.crown.narrow_card,y.crown.outside_card]
  obtain ⟨a,ha⟩ := yes
  obtain ⟨ax,ay⟩ := Finset.mem_inter.mp ha
  let p := insert a (H.narrow x.x)
  have hp : p.card = 3 := by
    have hn := Finset.disjoint_left.mp x.crown.narrow_disjoint.symm ax
    unfold p
    rw [Finset.card_insert_of_notMem hn, x.crown.narrow_card]
  have lx : H.Legal x.x p := x.crown.legal_insert ax
  have ly : H.Legal y.x pᶜ := by
    rw [y.crown.legal_iff]
    constructor
    · intro b hb
      by_contra h
      exact (Finset.mem_compl.mp hb) (Finset.mem_insert_of_mem
        (by rw [eq]; exact mem_outside.mpr h))
    · intro ss
      exact (Finset.mem_compl.mp (ss ay)) (Finset.mem_insert_self ..)
  have assign z (hx : dist x.x z = 1) (hy : dist y.x z = 1) : z ∈ x.trace ∨ z ∈ y.trace := by
    rcases lx.pinwheel ly hp ne (by linarith) hx hy with h|h|⟨k,-,h⟩
    · exact .inl (select C vx hy h)
    · exact .inr (select C.flip vy hx h)
    · rcases h with h|h
      · exact (k.body_not_crown h.1 x.crown).elim
      · exact (k.body_not_crown h.1 y.crown).elim
  exact ⟨bracket C assign, bracket C.flip (fun _ h h' => (assign _ h' h).symm)⟩

end Pin
end OAI.Geometry.PlaneColoring.Cover.Ribbon

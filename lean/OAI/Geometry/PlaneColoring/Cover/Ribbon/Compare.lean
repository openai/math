module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Skip

/-!
# Skip comparison

`Plus` extends distance comparison through quiet and W ties by majority
near sign (and is declared false on the remaining ties). `Front` tests
the side of a skip: at either endpoint, `Plus` agrees with `Front` up
to a correction for a W tie, whenever we can compare using an appropriate
shared color. A point on the skip with strict comparison
removes any ambiguity about the side.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

def Plus (H : Cover) (x y : ℂ) : Prop :=
  dist x y < 1 ∨ (H.QTie x y ∧ ∃ c, H.Near x y c) ∨ (H.WTie x y ∧ ¬H.WPos x y)

variable {H : Cover}

def Front (p : H.Knot) (y : ℂ) : Prop :=
  ∃ z ∈ p.trace, dist z y < 1

variable {x y : ℂ} {c : Color}

namespace Plus

theorem le (h : Plus H x y) : dist x y ≤ 1 := by
  rcases h with h | ⟨h,-⟩ | ⟨h,-⟩
  · exact h.le
  · exact h.dist_eq.le
  · exact h.dist_eq.le

variable [H.Knots]

theorem symm (h : Plus H x y) : Plus H y x := by
  rcases h with h | ⟨h,c,hc⟩ | ⟨h,hn⟩
  · exact .inl (by rwa [dist_comm])
  · exact .inr (.inl ⟨h.symm,c,h.toCTie.near_symm.mp hc⟩)
  · exact .inr (.inr ⟨h.symm,mt h.toCTie.wpos_symm.mpr hn⟩)

theorem blocked (h : H.CTie x y) (hn : H.narrow x ⊆ H.M y) : ¬ Plus H x y := by
  rintro (lt | ⟨q,-⟩ | ⟨w,-⟩)
  · exact lt.ne h.dist_eq
  · exact q.left_n hn
  · exact w.not_narrow hn

theorem quiet (q : H.QTie x y) (hc : c ∈ H.M x ∩ H.M y) :
    Plus H x y ↔ H.Near x y c := by
  constructor
  · rintro (lt | ⟨-,b,hb⟩ | ⟨w,-⟩)
    · exact (lt.ne q.dist_eq).elim
    · exact (q.unanimous hc (Finset.mem_inter.mpr hb.1.2)).mpr hb
    · exact (q.left_w w.left_sub).elim
  · exact fun h => .inr (.inl ⟨q,c,h⟩)

omit [H.Knots] in
theorem wide (w : H.WTie x y) : Plus H x y ↔ ¬ H.WPos x y := by
  constructor
  · rintro (lt | ⟨q,-⟩ | ⟨-,hn⟩)
    · exact (lt.ne w.dist_eq).elim
    · exact (q.left_w w.left_sub).elim
    · exact hn
  · exact fun h => .inr (.inr ⟨w,h⟩)

/-- If c is another shared wide color (wide on just one side),
its near sign is opposite to WPos. -/
theorem side (w : H.WTie x y)
    (hx : c ∈ H.wide x) (hy : c ∉ H.wide y) :
    H.Near x y c ↔ Plus H x y := by
  obtain ⟨b,hb⟩ := nonempty_of_one w.w_meet
  rw [wide w, w.pos_iff hb]
  obtain ⟨bx,by'⟩ := Finset.mem_inter.mp hb
  have ne : c ≠ b := by rintro rfl; contradiction
  have e : ({c,b} : Palette) = H.wide x := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr bx)
    · simp [w.leftC.wide_card, ne]
  exact w.toCTie.opposite (by rw [e]; exact w.leftC.wide_blocker)
    (w.left_sub hx) (w.left_sub bx)

theorem twist (w : H.WTie x y) (hc : c ∈ H.M x ∩ H.M y) :
    (H.Near x y c ↔ Plus H x y) ↔ c ∉ H.wide x ∩ H.wide y := by
  constructor
  · intro eq hw
    rw [wide w,w.pos_iff hw] at eq
    exact iff_not_self eq
  · intro hn
    have e : H.wide x ∪ H.wide y = H.M x ∩ H.M y := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset
          (Finset.subset_inter w.leftC.wide_subset w.left_sub)
          (Finset.subset_inter w.right_sub w.rightC.wide_subset)
      · rw [w.card, Finset.card_union, w.leftC.wide_card,w.rightC.wide_card,w.w_meet]
    rw [← e] at hc
    rw [Finset.mem_inter] at hn
    rcases Finset.mem_union.mp hc with hx|hy
    · exact side w hx (fun h => hn ⟨hx,h⟩)
    · rw [w.toCTie.near_symm, side w.symm hy (fun h => hn ⟨h,hy⟩)]
      exact ⟨symm,symm⟩

end Plus

namespace Front

variable {p : H.Knot}

theorem tie (hp : c ∈ p.P) (hy : c ∈ H.M y) (ne : p.x ≠ y)
    (hx : x ∈ p.trace) (hd : dist x y = 1) :
    Front p y ↔ H.Near x y c := by
  have sub : p.trace ⊆ connectedComponentIn (H c) x :=
    (p.arc.isConnected_trace _).isPreconnected.subset_connectedComponentIn hx (Knot.trace_subset_color hp)
  constructor
  · rintro ⟨z,hz,d⟩
    exact ⟨⟨hd,p.covers hx hp,hy⟩,z,sub hz,d⟩
  · rintro ⟨-,z,hz,d⟩
    by_contra hf
    have hi : p.trace.Infinite := (Icc_infinite p.arc.lt).image (p.arc.injOn_ray _)
    apply hi
    apply (sphere_inter_finite ne 1 1).subset
    intro w hw
    constructor
    · exact (dist_comm _ _).trans (p.arc.dist_mem hw)
    · change dist w y = 1
      rcases lt_trichotomy (dist w y) 1 with h|h|h
      · exact (hf ⟨w,hw,h⟩).elim
      · exact h
      · exact (H.straddle isPreconnected_connectedComponentIn
          (connectedComponentIn_subset _ _) ⟨z,hz, by rwa [dist_comm]⟩
          ⟨w,sub hw, by rwa [dist_comm]⟩ (H.mem_M.mp hy)).elim

theorem compare [H.Knots] (hp : c ∈ p.P) (hy : c ∈ H.M y) (ne : p.x ≠ y)
    (hx : x ∈ p.trace) (cx : H.Crown x) (cy : H.Crown y)
    (hn : ¬H.NTie x y) (hs : ¬H.Shaft x y) (ht : ¬H.Shaft y x) :
    (Front p y ↔ Plus H x y) ↔ ¬(H.WTie x y ∧ c ∈ H.wide x ∩ H.wide y) := by
  rcases lt_trichotomy (dist x y) 1 with d|d|d
  · exact iff_of_true (iff_of_true ⟨x,hx,d⟩ (.inl d)) (fun h => d.ne h.1.dist_eq)
  · have h : H.CTie x y := ⟨cx,cy,d⟩
    have hc := Finset.mem_inter.mpr ⟨p.covers hx hp,hy⟩
    rw [tie hp hy ne hx d]
    rcases h.cases_table with q|_|w|_|_ <;> try contradiction
    · exact iff_of_true (Plus.quiet q hc).symm (fun h => q.left_w h.1.left_sub)
    · rw [Plus.twist w hc, and_iff_right w]
  · refine iff_of_true (iff_of_false ?_ (fun h => d.not_ge h.le)) (fun h => d.ne' h.1.dist_eq)
    rintro ⟨z,hz,dz⟩
    exact H.straddle (p.arc.isConnected_trace _).isPreconnected
      (Knot.trace_subset_color hp) ⟨_,hz, by rwa [dist_comm]⟩ ⟨_,hx, by rwa [dist_comm]⟩ (H.mem_M.mp hy)

/-- Compress color-by-color corrections. For a W tie, the edge p-x
shares some narrow color of p with the wides at x, hence with y.
Agreement corresponds to a narrow-narrow match p-y. If there is
no such match, p must also hit y's outside.
-/
theorem rule [H.Knots] {x y : H.Knot} (hx : p.Adj x) (ne : p.x ≠ y.x)
    (pm : (p.P ∩ y.M).Nonempty)
    (hn : ¬H.NTie x.x y.x) (hs : ¬H.Shaft x.x y.x) (ht : ¬H.Shaft y.x x.x) :
    ((Front p y.x ↔ Plus H x.x y.x) ↔ ¬H.WTie x.x y.x ∨ (p.P ∩ y.P).Nonempty) ∧
    (H.WTie x.x y.x → ¬(p.P ∩ y.P).Nonempty → (p.P ∩ y.J).Nonempty) := by
  have test {c} (hp : c ∈ p.P) (hy : c ∈ y.M) :=
    compare hp hy ne hx.mem x.crown y.crown hn hs ht
  by_cases w : H.WTie x.x y.x
  · by_cases pp : (p.P ∩ y.P).Nonempty
    · refine ⟨iff_of_true ?_ (.inr pp), fun _ h => (h pp).elim⟩
      obtain ⟨c,h⟩ := pp
      obtain ⟨hp,hy⟩ := Finset.mem_inter.mp h
      rw [test hp (y.crown.narrow_subset hy)]
      exact fun ⟨_,h⟩ => Finset.disjoint_left.mp y.crown.narrow_disjoint hy
        (Finset.mem_inter.mp h).2
    · have diff : ¬(Front p y.x ↔ Plus H x.x y.x) := by
        obtain ⟨c,h⟩ := nonempty_of_one hx.ntie.corner
        obtain ⟨hp,hr⟩ := Finset.mem_inter.mp h
        rw [test hp (w.left_sub hr), not_not]
        rcases y.crown.mem_iff_pairs.mp (w.left_sub hr) with h|h
        · exact (pp ⟨c,Finset.mem_inter.mpr ⟨hp,h⟩⟩).elim
        · exact ⟨w,Finset.mem_inter.mpr ⟨hr,h⟩⟩
      refine ⟨iff_of_false diff (by tauto), fun _ _ => ?_⟩
      obtain ⟨c,h⟩ := nonempty_of_one hx.ntie.n_meet
      obtain ⟨hp,hx⟩ := Finset.mem_inter.mp h
      refine ⟨c,Finset.mem_inter.mpr ⟨hp, mem_outside.mpr (fun hy => diff ?_)⟩⟩
      rw [test hp hy]
      exact fun ⟨_,h⟩ => Finset.disjoint_left.mp x.crown.narrow_disjoint hx
        (Finset.mem_inter.mp h).1
  · refine ⟨iff_of_true ?_ (.inl w), fun h => (w h).elim⟩
    obtain ⟨c,h⟩ := pm
    obtain ⟨hp,hy⟩ := Finset.mem_inter.mp h
    exact (test hp hy).mpr (fun h => w h.1)

end Front
end OAI.Geometry.PlaneColoring.Cover.Ribbon

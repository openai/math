module

public import OAI.NumberTheory.EllipticRank.Geo.Bobbin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Bobbin
variable (X Z : Bobbin p)

/-- Cable panel (one copy, simple scores). -/
abbrev drum (a : Tag) : Panel p.e p.stock where
  I := X.xs
  R := Z.xs
  J := Unit
  T := Unit
  tile := id
  X i _ := {i.val}
  Z r _ := {r.val}
  Y r i _ := {Sum.inl (i.val,r.val,a)}
  z := X.cell.z
  t := X.jump Z
  tag := X.cell.tag
  shift := Z.cell.tag - X.cell.tag
  active := a
  w := X.cell.box.w
  c _ := X.cell.box.c
  b _ := Z.cell.box.c - X.cell.box.c
  fx _ _ := 0
  fy _ _ := 0
  fz _ _ := 0

private theorem singletonWeight (x : Slot p) :
    p.stock.weight {x} = x.booth.payload := by
  rw [Stock.weight,finsum_eq_single _ x]
  · simp
  · intro y ne; simp [ne]

namespace Sends
variable {X Z : Bobbin p} {a : Tag} (h : X.Sends Z a)
include h

theorem valid (hne : X.xs.Nonempty) :
    (X.drum Z a).Valid (X.line Z a) where
  z_lo := X.good.z_lo
  z_hi := X.good.z_hi
  t_lo := le_trans (by as_aux_lemma => grows) h.lo
  t_hi := h.hi
  tag_bdd := X.good.tag_bdd
  shift_bdd := h.plug.shift_bdd
  shift_step := h.active
  shift_zero := by change Z.cell.tag 0 - X.cell.tag 0 = 0; rw [X.zero,Z.zero,sub_self]
  w_lo := X.good.lo
  w_hi i := (X.good.hi i).trans (by as_aux_lemma => grows)
  c_near _ i := (X.good.near i).trans (by as_aux_lemma => grows)
  b_near _ := X.shift_near Z
  cols u := by
    apply le_trans _ (X.many hne)
    change (Nat.card {j : Unit // j = u} : ℝ) ≤ 1
    exact_mod_cast Nat.card_unique (α := {j : Unit // j = u}) |>.le
  rows := by
    rw [mul_assoc]
    exact (h.rows.up.widen (by as_aux_lemma => grows)).lower
  room i _ := by
    change Up _ (p.stock.weight {i.val}) X.cell.payload
    rw [singletonWeight,X.same _ i.property]
    exact (Up.refl (X.good.payload_pos p.valid).le).widen (by as_aux_lemma => grows)
  inside_x i _ := Set.singleton_subset_iff.mpr i.property
  inside_y r i _ := Set.singleton_subset_iff.mpr ⟨_,i.property,_,r.property,rfl⟩
  inside_z r _ := Set.singleton_subset_iff.mpr r.property
  full x hx := ⟨⟨x,hx⟩,(),rfl⟩
  interchange_x _ _ _ _ _ _ h1 h2 := by rw [Eq.trans h1 (Eq.symm h2)]; exact id
  interchange_y _ _ _ _ _ _ _ h1 h2 := by rw [Eq.trans h1 (Eq.symm h2)]; exact id
  interchange_z _ _ _ _ _ _ h1 h2 := by rw [Eq.trans h1 (Eq.symm h2)]; exact id
  match_edge i r _ _ _ _ hx hy hz := by
    rw [Set.mem_singleton_iff.mp hx,Set.mem_singleton_iff.mp hz,Set.mem_singleton_iff.mp hy]
    exact ⟨i.property,r.property,rfl⟩
  cover_x i _ q hq := by
    refine ⟨i.val,rfl,?_⟩
    rw [stock_place,X.same _ i.property]
    refine ⟨rfl,fun j => (hq j).trans ?_⟩
    gcongr
    exact mul_le_of_le_one_left (by as_aux_lemma => grows : 0 ≤ X.cell.box.w j) (sub_le_self _ (by as_aux_lemma => grows))
  cover_y r i _ q hq := by
    refine ⟨_,rfl,?_⟩
    rw [h.brick i.property r.property]
    refine ⟨rfl,rfl,fun j => (hq j).trans ?_⟩
    gcongr
    exact mul_le_of_le_one_left (by as_aux_lemma => grows [h.lo] : 0 ≤ X.jump Z * X.cell.box.w j)
      (sub_le_self _ (by as_aux_lemma => grows))
  cover_z r _ q hq := by
    refine ⟨r.val,rfl,?_⟩
    rw [stock_place,Z.same _ r.property]
    refine ⟨(add_sub_cancel _ _).symm,fun j => ?_⟩
    have t := hq j
    change |q j - (X.cell.box.c j + (Z.cell.box.c j - X.cell.box.c j))| ≤ _ at t
    rw [add_sub_cancel] at t
    apply t.trans
    gcongr
    exact X.width_ge Z j
  fx_cont _ := continuous_const
  fy_cont _ := continuous_const
  fz_cont _ := continuous_const
  score_eq _ _ _ := add_zero 0
  select := by
    rintro i ⟨⟩ r i' ⟨⟩ r' ⟨⟩ ⟨_,rfl,_,rfl,_,rfl,-,-,e⟩ _ _ _ _ _ _
    have eq := Sum.inl.inj e
    exact ⟨Subtype.ext (congrArg Prod.fst eq.symm),
      Subtype.ext (congrArg (fun v => v.2.1) eq),rfl,rfl⟩

theorem packed : (X.line Z a).Packed p.e := by
  by_cases hx : X.xs.Nonempty
  · exact Piece.packed h.good _ (h.valid hx)
  rw [Set.not_nonempty_iff_eq_empty] at hx
  have hz : Z.xs = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    intro g
    have pos : 0 < (Nat.card Z.xs : ℝ) := by
      exact_mod_cast Nat.card_pos_iff.mpr ⟨g.to_subtype,inferInstance⟩
    have e := h.rows.down.pos pos
    rw [hx] at e
    simp at e
  let P : Empty → Piece p.stock := Empty.elim
  have e : X.line Z a = Piece.union P := by
    ext <;> simp [line,Piece.union,hx,hz]
  rw [e]
  exact Piece.Packed.union (fun k => k.elim) { x := by rintro ⟨⟩, y := by rintro ⟨⟩, z := by rintro ⟨⟩ }

end Sends
end Bobbin

end OAI.NumberTheory.EllipticRank.Geo

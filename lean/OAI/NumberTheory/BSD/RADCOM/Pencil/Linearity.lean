module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd

/-! Linearity can be checked on a cofinal set. Thus it persists by completion. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} [C.Linear KB] {F : Pen T C}

section
variable [T.Laws] [Steps] {u v : HMat ℕ}

lemma Lex.linear_of_le (h : F.Lex) (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hle : u ≤ v) (a : KB)
    (ha : F.map v v (algebraMap KB T.A a) = (F.obj v).sca a) :
    F.map u u (algebraMap KB T.A a) = (F.obj u).sca a := by
  let z := algebraMap KB T.A a
  refine h.toDomain.walk_down (P := fun w => F.map w w z = (F.obj w).sca a) hu hv hle ha ?_
  intro w hw d hd hs hwd
  have hd' := h.toDomain.add_step hw hd hs
  have hz (u) : z ∈ T.H (u-u) := by rw [sub_self]; exact T.scalar_mem a
  have eq {r} (hr : r ∈ T.H (w+d-w)) :
      F.map w (w+d) r ⊚ F.map w w z = F.map w (w+d) r ⊚ (F.obj w).sca a := by
    rw [h.map_comp hw hw hd' (hz w) hr, mul_comm,
      ← h.map_comp hw hd' hd' hr (hz (w+d)), hwd,
      Arr.sca_comp _ (tgt_map ..), Arr.comp_sca _ (src_map ..)]
  obtain ⟨s, t, p⟩ := T.exists_pencil hs
  have hsA := (F.obj w).sca_on a
  exact Arr.ext (by wt) (by wt) fun x =>
    (h.lexAt hw hd hs p).inj (by wt) (by wt)
      (Arr.congr_apply (eq (p.left_at w)) x)
      (Arr.congr_apply (eq (p.right_at w)) x)

lemma Lex.linear_of_cofinal (h : F.Lex) {D : Set (HMat ℕ)} (hc : Cofinal F.supp D)
    (hl : (F.over D).Linear) : F.Linear where
  map_sca hu a := by
    obtain ⟨v, hv, hw, hle⟩ := hc _ (h.width hu)
    exact h.linear_of_le hu (h.upper hu hw hle) hle a (hl.map_sca hv a)

end

variable [T.Laws] [Laws] [C.Reg]

lemma RawLex.fill_linear (h : F.RawLex) (hl : F.Linear) (hne : F.dom.Nonempty) :
    F.fill.Linear :=
  h.fills.toLex.linear_of_cofinal (h.toGrid.cofinal hne) <|
    EqOn.linear ⟨fun hu => h.fill_eqOn.obj hu, fun hu hv => h.fill_eqOn.map hu hv⟩
      hl Set.Subset.rfl

lemma RawLex.up_linear (h : F.RawLex) (hl : F.Linear) : F.up.Linear where
  map_sca hu a := by
    obtain ⟨hw, _, hv, _⟩ := mem_hull.mp hu
    exact (h.fill_linear hl ⟨_, hv⟩).map_sca hw a

end OAI.NumberTheory.BSD.RADCOM.Pen

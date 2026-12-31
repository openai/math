module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
# Half-spaces on apartment overlaps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}
variable {q : Plane}

variable [SpectrumLaw M] {a' : Apt N} {ℓ ℓ' : Plane}
open scoped RealInnerProductSpace

lemma cut_iff {h : C.CanCut ℓ b} :
    (M.cuts w s a).On (C.cut ℓ b h) x ↔
      (M.cuts w s a).On C x ∧ ∀ r ≥ b, ∀ hr,
        (M.cuts w s a).On (Cell.halfCell ℓ r hr) x := by
  constructor
  · exact fun hx => ⟨hx.mono (Cell.cut_le h),fun _ hr _ =>
      hx.mono fun _ hz => (Cell.mem_cut.mp hz).2.trans_le hr⟩
  rintro ⟨hx,k⟩
  by_cases hb : b ≠ 0
  · exact hx.inf (k b le_rfl hb)
  obtain rfl := not_ne_iff.mp hb
  obtain ⟨hn,hc⟩ := h.resolve_left hb
  have ht : ∀ᶠ q in field, q ∈ C → ⟪ℓ,q⟫ ≠ 0 := by
    have ht : ∀ᵐ q ∂volume, ⟪ℓ,q⟫ ≠ 0 :=
      ae_iff.mpr (by simp only [ne_eq,not_not]; exact volume_inner_eq (.inl hn))
    exact ⟨ht.mono fun _ h _ => h,show (0 : Plane) ∈ C → _ from fun h => (hc h).elim⟩
  rw [on_iff]
  filter_upwards [on_iff.mp hx,ht] with q hx ht hn
  by_cases hq : q ∈ C
  swap; · exact hx hq
  have hp := lt_of_le_of_ne (not_lt.mp (fun r => hn ⟨hq,r⟩)) (ht hq).symm

  obtain ⟨r,hr,hlt⟩ := exists_between hp
  refine level_off_closure (k r hr.le hr.ne') ?_
  have closed : IsClosed {z | ⟪ℓ,z⟫ ≤ r} := isClosed_le (by fun_prop) continuous_const
  intro hz
  refine hlt.not_ge (closure_minimal ?_ closed hz)
  exact fun z g => (show ⟪ℓ,z⟫ < r from g).le

lemma cut_overlap {h : C.CanCut ℓ b} {h' : D.CanCut ℓ' b}
    (eq : a.site ℓ = a'.site ℓ') (he : (M.cuts w s a).On C x ↔ (M.cuts w s a').On D x) :
    (M.cuts w s a).On (C.cut ℓ b h) x ↔ (M.cuts w s a').On (D.cut ℓ' b h') x := by
  rw [cut_iff,cut_iff,he]
  exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => SpectrumLaw.half_iff eq x)

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

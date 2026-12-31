module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Curve
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Shadow

/-! # Depth shadows on principal parts and Laurent tails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

variable {E : Point} {C : Curve E.R} {F : C.Fil}
    {S : Finset VPlace}

lemma deep (ne : S.Nonempty) (d : Holes) (c : ℝ) :
    ∃ e, Here S e ∧ c ≤ charge e ∧ ∀ v ∈ S, d v ≤ e v := by
  classical
  obtain ⟨v,hv⟩ := ne
  let x := d.filter (· ∈ S)
  let m := max 0 (c - charge x)
  refine ⟨x + Finsupp.single v m, ?_, ?_, ?_⟩
  · intro w hw
    simp [x, hw,
      Finsupp.single_eq_of_ne (show w ≠ v from by rintro rfl; contradiction)]
  · rw [map_add, charge_single]
    exact (sub_le_iff_le_add'.mp (le_max_right ..))
  · intro w hw
    rw [Finsupp.add_apply]
    have : x w = d w := by simp [x, hw]
    rw [this]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (le_max_left ..) w)

lemma stack_le (F : C.Fil) {d e : Holes} (h : ∀ v ∈ S, d v ≤ e v) :
    (F.stack S (F.mer S) e).range ≤ (F.stack S (F.mer S) d).range := by
  rintro _ ⟨z,rfl⟩
  exact ⟨fun v => ⟨(z v).1,F.anti v (h v v.prop) (z v).2⟩,rfl⟩

lemma shadow_p (ne : S.Nonempty) (g : F.Good) (p : E.Stone (F.P S))
    (tail : ∀ v t, E.Stone (F.tail v t)) :
    Shadow (fun d => (F.stack S (F.mer S) d).range) := by
  refine ⟨p, fun d => (Point.Stone.pi fun v : ↥S => tail v (d v)).linear_range _,
    fun _ _ h => stack_le F (fun v _ => h v), ?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := g.rates
  obtain ⟨d,hd,le,-⟩ := deep ne 0 c
  exact g.stack_sep (hc.cold d le) hd x (fun _ _ _ => hx _)

lemma shadow_l (g : F.Good) (v t)
    (tail : ∀ s, E.Stone (F.tail v s)) :
    Shadow (fun s => (F.tail v s).comap (F.tail v t).subtype) := by
  refine ⟨tail t,?_, fun _ _ h => Submodule.comap_mono (F.anti v h),
    fun x hx => Subtype.ext (g.sep v _ hx)⟩
  intro s
  let m := max t s
  have mt := F.anti v (show t ≤ m from le_max_left ..)
  have :
      (F.tail v s).comap (F.tail v t).subtype = (Submodule.inclusion mt).range := by
    apply le_antisymm
    · intro x hx
      refine ⟨⟨x,?_⟩,rfl⟩
      rcases max_choice t s with e|e
      · rw [show m=t from e]; exact x.prop
      · rw [show m=s from e]; exact hx
    · rintro _ ⟨x,rfl⟩
      exact F.anti v (le_max_right ..) x.prop
  rw [this]
  exact (tail _).linear_range _

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

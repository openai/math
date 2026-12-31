module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.StripDay

/-!
# Scalar-overlap at fixed horizontal width

For a model capped on `d`, add scalar constraints disjoint from
`d`, of principal vertical degree. Adding is exactly twisting;
the Hilbert width difference therefore evaluates the overlap with
those scalar constraints. In the limit it's simply mass times charge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Fam

open Filter Topology

variable {D : DivSys} {F : Fam D} {d : D} {i : Bool} {M : F.Model}

variable [F.Sound] [BasicAPI]

theorem Fort.duo (h : Fort d M) {e : D} (sep : d ⊓ e = 0) :
    M ⊓ F.line (-e) = twist (-e) M := by
  have he : 0 ≤ e := sep ▸ inf_le_right
  apply le_antisymm
  · apply LeOff.le _ _ sep
    · refine ⟨1, zero_le_one, inf_le_of_right_le ?_⟩
      apply le_trans _ ((twist _).monotone ((twist _).monotone h.lower))
      rw [F.basic.twist_line, F.basic.twist_line, one_smul,
        add_left_comm, add_neg_cancel, add_zero]
    · refine ⟨1, zero_le_one, ?_⟩
      rw [one_smul, twist_neg']
      exact inf_le_left
  · refine le_inf ?_ ?_
    · simpa using twist_mono (neg_nonpos.mpr he) M
    · apply le_trans ((twist _).monotone h.upper)
      rw [free, F.basic.twist_line, add_zero]

omit [F.Sound] [BasicAPI] in
theorem coSlot_pr (p : D.pr) (w : Width) :
    coSlot w (F.scalar p) = vol w - vol (w - D.deg p) := by
  rw [coSlot, F.ell_pr, ENNReal.toReal_ofReal (vol_nonneg _)]

theorem Fort.pr_overlap (h : Fort d M) (p : D.pr) (sep : d ⊓ p.val = 0) (w : Width) :
    coSlot w (M.val ⊔ F.scalar p) = coSlot w M.val - coSlot (w - D.deg p) M.val := by
  have e : M.val ⊓ F.scalar p = F.cut p M.val := by
    have k := F.basic.twist_pr (-p) M
    simpa [← h.duo sep] using k
  have j : F.ell w (M.val ⊓ F.scalar p) ⊥ = F.ell (w - D.deg p) M.val ⊥ := by
    rw [e, ← F.ell_cut]; simp
  have m := coSlot_modular (w := w) M.small (F.small_scalar p)
  rw [coSlot_pr] at m
  unfold coSlot at *
  rw [j] at m
  linarith

theorem Fort.overlap_limit [AxisAPI] (h : Fort d M) (p : D.pr) (sep : d ⊓ p.val = 0)
    (pure : D.deg p (!i) = 0) {a} (ha : D.deg d (!i) ≤ a) :
    Tendsto (fun b => coSlot (wp i b a) (M.val ⊔ F.scalar p)) atTop
      (𝓝 (D.deg p i * -M.charges (!i))) := by
  have s : Tendsto (fun b => b - D.deg p i) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have l := ((h.intercept ha).sub ((h.intercept ha).comp s)).add_const
    (D.deg p i * -M.charges (!i))
  rw [sub_self, zero_add] at l
  apply l.congr
  intro b
  have e : wp i b a - D.deg p = wp i (b - D.deg p i) a :=
    width_ext i (by simp) (by simp [pure])
  rw [h.pr_overlap p sep, e, Function.comp_apply]
  ring

end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato

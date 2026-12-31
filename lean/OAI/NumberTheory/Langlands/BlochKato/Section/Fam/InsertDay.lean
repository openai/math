module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ScalarOverlap

/-!
# One vertical cube at a time

The overlap with a vertical cube converges, and it's unchanged
by having already inserted vertical cubes on other primes: as a
sublength of overlap with a whole scalar pole it inherits the
invariance from the scalar-overlap calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Fam

open Filter Topology

variable {D : DivSys} {F : Fam D} {i : Bool} {d e : D} {M V : F.Model}

theorem Glass.fort (h : Glass i d M) : Fort d M :=
  ⟨h.nonneg,h.lower,h.upper,by rw [Model.FiniteChi, h.eq]; simp⟩

variable [F.Sound] [AxisAPI]

namespace Fort

theorem inf (h : Fort d M) (k : Fort e V) : Fort (d+e) (M ⊓ V) where
  nonneg := add_nonneg h.nonneg k.nonneg
  lower := le_inf
    ((F.line_mono (neg_le_neg (le_add_of_nonneg_right k.nonneg))).trans h.lower)
    ((F.line_mono (neg_le_neg (le_add_of_nonneg_left h.nonneg))).trans k.lower)
  upper := inf_le_of_left_le h.upper
  alive := by
    intro bot
    have t := F.ax.chi_super M V
    rw [bot, EReal.add_bot, le_bot_iff] at t
    simp [show M.chi ≠ ⊥ from h.alive, show V.chi ≠ ⊥ from k.alive] at t

variable [BasicAPI]

omit [AxisAPI] in
theorem near (h : Fort d M) : Near d F.free M := by
  refine ⟨⟨1,zero_le_one,?_⟩,LeOff.of_le h.upper⟩
  rw [le_twist_iff, free, F.basic.twist_line, add_zero, one_smul]
  exact h.lower

omit [AxisAPI] in
theorem sup_eq (h : Fort d M) (k : Fort e V) (sep : d ⊓ e = 0) :
    M ⊔ V = F.free := by
  apply le_antisymm (sup_le h.upper k.upper)
  apply LeOff.le _ _ sep
  · exact h.near.1.trans (LeOff.of_le le_sup_left)
  · exact k.near.1.trans (LeOff.of_le le_sup_right)

theorem charge_inf (h : Fort d M) (k : Fort e V) (sep : d ⊓ e = 0) :
    (M ⊓ V).charges = M.charges + V.charges := by
  rw [F.ax.charges_modular, h.sup_eq k sep, F.ax.charges_free, zero_add]

theorem debt_increase (h : Fort d M) (k : Glass i e V) (sep : d ⊓ e = 0)
    {w} (hw : D.deg e ≤ w) :
    debt M w - debt (M ⊓ V) w = coSlot w (M.val ⊔ V.val) := by
  have c := coSlot_modular (w := w) M.small V.small
  rw [k.coSlot_eq hw] at c
  rw [debt, debt, h.charge_inf k.fort sep, Model.val_inf]
  have z := k.toWall.transverse
  cases i <;> simp only [polar, Pi.add_apply, Bool.not_true, Bool.not_false] at * <;>
    rw [z] <;> linear_combination -c

theorem insert (h : Fort d M) (k : Glass i e V) (sep : d ⊓ e = 0)
    {a} (ha : D.deg d (!i) ≤ a) :
    Tendsto (fun b => coSlot (wp i b a) (M.val ⊔ V.val)) atTop
      (𝓝 (day M i a - day (M ⊓ V) i a)) := by
  have ge : D.deg (d+e) (!i) ≤ a := by simpa [k.pure]
  apply ((h.today ha).sub ((h.inf k.fort).today ge)).congr'
  filter_upwards [eventually_ge_atTop (D.deg e i)] with b hb
  apply h.debt_increase k sep
  exact width_le i (by simpa) (by simpa [k.pure] using (D.deg_nonneg h.nonneg _).trans ha)

/-- Previously added cubes (strengthening M, leaving transverse charge unchanged)
don't affect this insertion increment. -/
theorem insert_invariant (h : Fort d M)
    {N : F.Model} {f} (g : Fort f N) (le : N ≤ M)
    (ch : N.charges (!i) = M.charges (!i))
    (p : D.pr) (k : Glass i p.val V)
    (s : d ⊓ p.val = 0) (t : f ⊓ p.val = 0)
    {a} (ad : D.deg d (!i) ≤ a) (af : D.deg f (!i) ≤ a) :
    day M i a - day (M ⊓ V) i a = day N i a - day (N ⊓ V) i a := by
  have m := h.insert k s ad
  have n := g.insert k t af
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto' m n fun _ =>
      coSlot_anti (M.small.sup V.small) (sup_le_sup le le_rfl)
  have u := (g.overlap_limit p t k.pure af).sub (h.overlap_limit p s k.pure ad)
  rw [ch, sub_self] at u
  apply sub_nonpos.mp
  apply le_of_tendsto_of_tendsto' (n.sub m) u
  intro b
  rw [coSlot_sub (M.small.sup V.small) (sup_le_sup le le_rfl),
    coSlot_sub (M.small.sup (F.small_scalar p)) (sup_le_sup le le_rfl)]
  apply ENNReal.toReal_mono ((M.small.sup (F.small_scalar p)).finite _ _).ne
  rw [Gap.sup_diag, Gap.sup_diag]
  apply Gap.anti_right
  apply sup_le_sup le_rfl
  simpa using ((Model.le_def ..).mp k.lower)

end Fort
end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato

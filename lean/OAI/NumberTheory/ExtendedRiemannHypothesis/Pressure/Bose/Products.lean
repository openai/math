module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Mono
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Split

/-!
# Basic pressure laws and products

Here we derive the simpler Bose pressure laws from corresponding results
of the sector calculus. Also, just adding rows doesn't change pressure.
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

attribute [local implicit_reducible] empty comap model prod addRows

variable {R K L L' X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)

section
variable [Graded.Law] [Finite L] [Finite L'] [Finite X]

lemma press_comap (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).reindex _ _ e (.refl _) ?_
    (View.ext (fun _ _ _ => Iff.rfl)) ?_ (fun _ => rfl)
  · refine View.ext fun s l m => ?_
    simp only [View.rel_center, View.rel_comap, Equiv.apply_eq_iff_eq]
    rfl
  · intro l d
    simp only [table, entry, powers_comap]
    rfl

lemma press_empty [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V) := by
  let a : Graded K L Empty Empty := (empty R V).table P t 1
  have h : (fun l => a.coeff l 0) = 1 := by
    funext l
    simp [a, table, entry]
  have hn : a.coeff ≠ 0 := by
    intro hzero
    rw [hzero] at h
    exact zero_ne_one (congrFun h (Classical.arbitrary L))
  rw [← table_pressure, (Graded.Law.press P.price).finite a hn, h]
  rfl

lemma wire {t : ℝ} (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ) := by
  let T : Bose R Unit Unit := model (fun _ => r) (fun _ : Unit => a) (fun _ _ => 1)
  rw [← table_pressure]
  refine (Graded.Law.press P.price).wire (I := Unit) (T.table P t 1) () () ?_
    (div_neg_of_neg_of_pos (sub_neg.mpr h) ht) ?_
  · intro l d
    have htap : T.tap () = Signal.var () := by simp [T, model, Signal.lin]
    simp only [table, entry, Pi.one_apply, one_mul]
    rw [Finsupp.unique_single d.2, powers_single, htap, map_pow, series_var,
      MvPowerSeries.coeff_X_pow]
    simp [Finsupp.ext_iff, Unique.forall_iff]
  · intro d hd
    simp [table, score, T, model, Finsupp.sum_fintype, hd]
    ring

end

/-! ## Products -/

lemma series_comap (f : L' → L) (z : Signal R L X) (l : L') :
    series P l (Signal.comap f z) = series P (f l) z := rfl

section
variable (T : Bose R L X) (U : Bose R L' Y)

lemma powers_prod (i : T.I →₀ ℕ) (j : U.I →₀ ℕ) :
    (T.prod U).powers (i.sumElim j) =
      Signal.comap Prod.fst (Signal.rename Sum.inl (T.powers i)) *
      Signal.comap Prod.snd (Signal.rename Sum.inr (U.powers j)) := by
  simp only [powers, prod, Finsupp.prod_sumElim, map_finsuppProd, map_pow]
  rfl

private lemma score_prod (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).score t (Graded.split.symm (d, e)) = T.score t d + U.score t e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod, Finsupp.sum_sumElim]
  rw [add_sub_add_comm, add_div]
  rfl

variable [Finite X] [Finite Y] (w : BoseWeight K L X) (v : BoseWeight K L' Y)

private lemma entry_prod (l : L × L') (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).entry P (BoseWeight.prod w v) l (Graded.split.symm (d, e)) =
      T.entry P w l.1 d * U.entry P v l.2 e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, entry, powers_prod, map_mul, series_comap, series_rename,
    BoseWeight.prod, Pi.mul_apply, BoseWeight.comap_apply, BoseWeight.rename_apply]
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul ..

lemma table_prod :
    (T.prod U).table P t (BoseWeight.prod w v) =
      (T.table P t w).prod (U.table P t v) := by
  refine Graded.ext rfl (funext ?_) (funext ?_) ?_ (funext fun l => funext fun d => ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · apply AddMonoidHom.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp [Graded.prod, table, score_prod]
  · obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp only [table, Graded.prod, entry_prod, AddEquiv.apply_symm_apply]

lemma press_prod [Graded.Law] [Finite L] [Finite L'] :
    (T.prod U).press P t (BoseWeight.prod w v) = T.press P t w + U.press P t v := by
  rw [← table_pressure, ← table_pressure, ← table_pressure, table_prod]
  exact (Graded.Law.press P.price).prod ..

end

/-! ## Extra rows -/

section
variable [Finite X] [Finite Y] (T : Bose R L X) (r : Y → Pair)
  (w : BoseWeight K L X)

open scoped Classical in
private lemma entry_addRows (l : L) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).entry P (BoseWeight.rename Sum.inl w) l (splitRows.symm (d, n)) =
      T.entry P w l d * P.map (if n = 0 then 1 else 0) := by
  simp only [entry, splitRows_symm, powers_addRows, series_rename,
    BoseWeight.rename_apply, ← map_mul]
  simpa [MvPowerSeries.coeff_one] using!
    OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul d.1 n (w l * series P l (T.powers d.2)) 1

lemma press_addRows [Graded.Law] [Finite L] (ht : 0 < t) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  classical
  refine le_antisymm ?_ (press_mono P ht (T.embeds_addRows r) w)
  -- Reverse: discard positive degrees in new rows.
  refine press_le_pull P t T (T.addRows r) w _
    (fun e => (splitRows e).1) (fun _ e => if (splitRows e).2 = 0 then 1 else 0)
    le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    exact ⟨fun x hx => h.1 (.inl x) hx, h.2⟩
  · let := Fintype.ofFinite Y
    refine (View.pure_prod (s := Finset.univ)
      (T := fun y z => if (splitRows z.2).2 y = 0 then 1 else 0) ?_).congr (fun z => ?_)
    · intro y _
      apply View.Has.pure (s := (r y).site)
      intro _ _ h
      exact congrArg (fun n : ℕ => if n = 0 then (1 : R) else 0) (h.2.1 (.inr y) rfl)
    · simp only [Finset.prod_boole, Finset.mem_univ, true_implies,
        Finsupp.ext_iff, Finsupp.zero_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry_addRows, AddEquiv.apply_symm_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [score_addRows, AddEquiv.apply_symm_apply]
    by_cases hn : n = 0 <;> simp [hn]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

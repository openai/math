module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-!
# Strict additivity of reduction on bundles

For bundles `A`, `B`, reduction preserves their chosen biproduct strictly
(even though generically zero for nonnegative reduction parameter).
This follows using roofs. More generally, this works for any two
"live" objects (e.g. bundles or local objects).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable {W : Coh} (v : W.Place)

/-- Reduction at every positive duration detects that the object is
nonzero (or the object is zero to begin with). -/
@[expose] def Place.Live (A : W.C.Ob) : Prop :=
  ∀ ⦃h⦄, 0 < h → v.red h A = 0 → A = 0

variable [W.Strict] {A B : W.C.Ob}

@[wt] theorem Bundle.live (a : W.Bundle A) : v.Live A :=
  fun _ p e => by_contra fun n => v.red_ne_zero p a n e

namespace Place

/-- Having zero reduction at one positive duration implies this at
every nonnegative duration. -/
theorem red_eq_zero_of_red_eq_zero {h} (p : 0 < h) (e : v.red h A = 0)
    {k} (q : 0 ≤ k) : v.red k A = 0 := by
  have iff (t) : v.red t A = 0 ↔ v.power t A = A.full := by
    rw [red_eq_quot, quot_eq_zero (v.power_le ..)]
  have mul (n : ℕ) : v.power (n*h) A = A.full := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, power_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm,
          v.power_add p.le (mul_nonneg (Nat.cast_nonneg n) p.le),
          ih, power_one_mul, (iff h).mp e]
  obtain ⟨n, hn⟩ := exists_nat_gt (k/h)
  rw [iff]
  apply le_antisymm (v.power_le ..)
  exact le_trans (mul n).ge (v.power_anti q ((div_lt_iff₀ p).mp hn).le A)

variable {v} in
@[wt] theorem Local.live (a : v.Local A) : v.Live A := by
  intro h p e
  obtain ⟨_, k⟩ := a
  exact k.red_eq.symm.trans (v.red_eq_zero_of_red_eq_zero p e k.nonneg)

variable {v} in
theorem Live.roof_red (a : v.Live A) {h} (p : h ≠ 0) :
    W.roof (v.red h A) = v.reduce h A ⊚ W.roof A := by
  rcases p.lt_or_gt with n|p
  · rwₒ [v.red_of_neg n, v.reduce_of_neg n, id_comp]
  by_cases z : A = 0
  · have k := v.killed_zero p.le
    rwₒ [z, k.red_eq, k.reduce_eq, id_comp]
  exact v.roof_red h (v.red_not_bundle p.le (fun e => z (a p e)))

variable (h : ℝ)

private theorem reduce_plus_aux (A B : W.C.Ob) :
    (v.tape h).mulPlus A B ⊚ v.reduce h (A ⊞ B) =
      v.reduce h A ⊞ v.reduce h B := by
  rwₒ [reduce, ← id_plus_id, mulPlus_nat_on (X := A) (Y := B)
    (by wt) (by wt) (v.tapeProj_on h),
    one_mulPlus, comp_id]
  rfl

theorem tape_mulPlus (a : v.Live A) (b : v.Live B) :
    (v.tape h).mulPlus A B = (v.tape h * (A ⊞ B)).id := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.tape_of_neg n, one_mulPlus, one_mul]
  change (v.tape h).mulPlus A B = (v.red h (A ⊞ B)).id
  have on : (v.tape h).mulPlus A B :ₒ v.red h (A ⊞ B) ⟶ v.red h A ⊞ v.red h B :=
    mulPlus_on ..
  apply W.compare on (iso_mulPlus ..)
  · have t := (v.tor_red p A).plus (v.tor_red p B)
    rw [t.eta_arr_zero on.tgt, on.src, (v.tor_red p _).eta]
    symm
    rw [eq_zero_iff_im (by wt), im_id, full_zero]
  · intro nb
    have ne : h ≠ 0 := by rintro rfl; simp at nb
    rwₒ [v.roof_red h nb, ← comp_assoc, reduce_plus_aux,
      W.roof_plus A B, plus_comp_plus, W.roof_plus,
      ← a.roof_red ne, ← b.roof_red ne]

theorem red_plus (a : v.Live A) (b : v.Live B) :
    v.red h (A ⊞ B) = v.red h A ⊞ v.red h B := by
  simpa only [red, tgt_id, tgt_mulPlus] using congrArg Arr.tgt (v.tape_mulPlus h a b).symm

private theorem tape_mulPlus_tgt (a : v.Live A) (b : v.Live B) :
    (v.tape h).mulPlus A B = (v.tape h * A ⊞ v.tape h * B).id :=
  (v.tape_mulPlus h a b).trans (congrArg Ob.id (v.red_plus h a b))

theorem reduce_plus (a : v.Live A) (b : v.Live B) :
    v.reduce h (A ⊞ B) = v.reduce h A ⊞ v.reduce h B := by
  rw [← reduce_plus_aux, v.tape_mulPlus h a b]
  exact (id_comp (v.tgt_reduce h _)).symm

variable {v} in
@[wt] theorem Live.plus (a : v.Live A) (b : v.Live B) : v.Live (A ⊞ B) := by
  have z (X Y : W.C.Ob) : X ⊞ Y = 0 ↔ X = 0 ∧ Y = 0 := by
    rwₒ [← full_eq_bot, ← box_full_full, ← box_bot_bot X Y, box_inj,
      full_eq_bot, full_eq_bot]
  intro k p e
  rw [v.red_plus k a b, z] at e
  exact (z ..).mpr ⟨a p e.1, b p e.2⟩

theorem redArr_fst (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.fst B) = (v.red h A).fst (v.red h B) := by
  have e := (fst_mulPlus (v.tape h) A B).symm
  rwₒ [v.tape_mulPlus_tgt h a b, comp_id] at e
  exact e

theorem redArr_snd (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.snd B) = (v.red h A).snd (v.red h B) := by
  have e := (snd_mulPlus (v.tape h) A B).symm
  rwₒ [v.tape_mulPlus_tgt h a b, comp_id] at e
  exact e

theorem redArr_inl (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.inl B) = (v.red h A).inl (v.red h B) := by
  have e := (mulPlus_inl (v.tape h) A B)
  rwₒ [v.tape_mulPlus h a b, id_comp] at e
  exact e

theorem redArr_inr (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.inr B) = (v.red h A).inr (v.red h B) := by
  have e := (mulPlus_inr (v.tape h) A B)
  rwₒ [v.tape_mulPlus h a b, id_comp] at e
  exact e

variable {f g : W.C.Arr}

theorem redArr_pair (a : v.Live f.tgt) (b : v.Live g.tgt) (s : f.src = g.src) :
    v.redArr h (f.pair g) = (v.redArr h f).pair (v.redArr h g) := by
  have e := mulPlus_pair (f := f) (g := g) rfl rfl (tgt_id (v.tape h)) s
  rwₒ [v.tape_mulPlus h a b, id_comp] at e
  exact e

theorem redArr_copair (a : v.Live f.src) (b : v.Live g.src) (t : f.tgt = g.tgt) :
    v.redArr h (f.copair g) = (v.redArr h f).copair (v.redArr h g) := by
  have e := mul_copair (f := f) (g := g) rfl rfl (src_id (v.tape h)) t
  rwₒ [v.tape_mulPlus_tgt h a b, comp_id] at e
  exact e

theorem redArr_plus (a : v.Live f.src) (b : v.Live g.src)
    (c : v.Live f.tgt) (d : v.Live g.tgt) :
    v.redArr h (f ⊞ g) = v.redArr h f ⊞ v.redArr h g := by
  have e := mulPlus_nat (v.tape h).id f g
  rwₒ [tgt_id, src_id, v.tape_mulPlus h c d, v.tape_mulPlus_tgt h a b,
    id_comp, comp_id] at e
  exact e

theorem map_reduce_graph (a : v.Live f.src) (b : v.Live f.tgt) :
    (v.reduce h (f.src ⊞ f.tgt)).map f.graph = (v.redArr h f).graph := by
  rwₒ [graph, ← v.im_redArr h, redArr_pair, redArr_id, graph, src_redArr]

end Place
end OAI.NumberTheory.BSD.RADCOM.Coh

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Pair
import Mathlib.Tactic.Abel

/-! Calculus of pullback squares within one cut family. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open DC Function

open Studio

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (K : Set D) {x a b z : D}

structure Apart (a b : D) : Prop where
  left : F.Monic K a
  right : F.Monic K b
  clean : F.Monic (insert b K) a

theorem exact_up {d : D} (e : d ≤ z) (eq : z-d = a) :
    Exact (F.up K e).f (F.cut K a z).f := by
  have hd : d = z-a := by rw [← eq]; abel
  subst d
  exact F.exact_cut K (eq ▸ sub_nonneg.mpr e) z

theorem cut_up (e : x ≤ z) (a : D) (v : F.slot K x) :
    (F.cut K a z).f ((F.up K e).f v) = (F.up _ e).f ((F.cut K a x).f v) :=
  F.res_up _ e v

variable {F K}

theorem monic_inj (h : F.Monic K a) (e : x ≤ z) (eq : z-x = a) :
    Injective (F.up K e).f :=
  h.inj_of _ (by rw [← eq]; exact (by abel : z = _).le)

theorem Apart.pullback (h : Apart F K a b)
    {y w : D} (g : Box x y w z)
    (e : y-x = a) (e' : z-w = a) (f : z-y = b) :
    (g.cross F K).Pullback where
  ker _ hy _ := monic_inj h.left g.xa e (hy.trans (map_zero _).symm)
  solve s t eq := by
    change (F.up K g.az).f s = (F.up K g.bz).f t at eq
    have f' : w-x = b := by
      rw [← f]
      calc
        w-x = (z-y) + (y-x) - (z-w) := by abel
        _ = _ := by rw [e, e', add_sub_cancel_right]
    have ht : (F.cut K b w).f t = 0 := by
      apply monic_inj h.clean g.bz e'
      rw [← cut_up, ← eq, map_zero]
      exact (exact_up F K g.az f _).mpr ⟨_, rfl⟩
    obtain ⟨v, rfl⟩ := (exact_up F K g.xb f' t).mp ht
    refine ⟨v, ?_, rfl⟩
    change (F.up K g.xa).f v = s
    apply monic_inj h.right g.az f
    rw [eq, F.up_up, F.up_up]

theorem apart_of (ha : F.Monic K a) (hb : F.Monic K b)
    (H : ∀ z (s : F.slot K (z-a)) (t : F.slot K (z-b)),
      (F.up K (sub_le_self z ha.nonneg)).f s = (F.up K (sub_le_self z hb.nonneg)).f t →
      ∃ v, (F.up K (sub_le_self (z-a) hb.nonneg)).f v = s) :
    Apart F K a b := by
  refine ⟨ha, hb, ha.nonneg, fun z => (injective_iff_map_eq_zero _).mpr ?_⟩
  intro s hs
  obtain ⟨s, rfl⟩ := F.cut_surj _ _ _ s
  rw [← cut_up] at hs
  obtain ⟨t, et⟩ := (F.exact_cut K hb.nonneg z _).mp hs
  exact (F.exact_cut K hb.nonneg _ _).mpr (H z s t et.symm)

theorem Apart.symm (h : Apart F K a b) : Apart F K b a :=
  apart_of h.right h.left fun z s t eq => by
    have g : Box (z-b-a) (z-b) (z-a) z :=
      ⟨sub_le_self _ h.left.nonneg, sub_le_sub_right (sub_le_self _ h.right.nonneg) _,
        sub_le_self _ h.right.nonneg, sub_le_self _ h.left.nonneg⟩
    obtain ⟨v, hv, _⟩ := (h.pullback g (by abel) (by abel) (by abel)).solve s t eq
    exact ⟨v, hv⟩

variable {m : D}

theorem monic_add (ha : F.Monic K a) (hb : F.Monic K b) : F.Monic K (a+b) := by
  refine ⟨add_nonneg ha.nonneg hb.nonneg, fun z s t eq => ?_⟩
  have le : z - (a+b) ≤ z - a := sub_le_sub_left (le_add_of_nonneg_right hb.nonneg) _
  apply monic_inj hb le (by abel)
  apply ha.inj z
  rwa [F.up_up, F.up_up]

theorem Apart.add_left (h : Apart F K a b) (k : Apart F K m b) : Apart F K (a+m) b :=
  ⟨monic_add h.left k.left, h.right, monic_add h.clean k.clean⟩

theorem Apart.add_right (h : Apart F K a b) (k : Apart F K a m) : Apart F K a (b+m) :=
  (h.symm.add_left k.symm).symm

/-- A fee guarded by another substitutes in the pullback test:
the inclusion of the guard factors through the fee, uniformly. -/
theorem Apart.guard (h : Apart F K m b) (ha : F.Monic K a)
    (hg : F.Guard (insert a K) m) : Apart F K a b :=
  apart_of ha h.right fun z s t eq => by
    -- On increasing by m, t admits division by a.
    have ht : z-b ≤ z-b+m := le_add_of_nonneg_right hg.nonneg
    obtain ⟨v, ev⟩ := (F.exact_cut K ha.nonneg _ ((F.up K ht).f t)).mp
      (by rw [cut_up]; exact hg.zero ht le_rfl _)
    have le : z-b+m-a ≤ z-a+m :=
      calc
        _ ≤ z+m-a := sub_le_sub_right (add_le_add_left (sub_le_self _ h.right.nonneg) _) _
        _ = _ := by abel
    apply (F.exact_cut K h.right.nonneg _ _).mp
    apply h.clean.inj_add
    rw [← cut_up, map_zero]
    apply (exact_up F K le (by abel) _).mpr
    refine ⟨v, ?_⟩
    -- Must give s at +m by cancellation paying a.
    apply monic_inj ha (add_le_add_left (sub_le_self z ha.nonneg) m) (by abel)
    rw [F.up_up, F.up_up]
    erw [← F.up_up K (sub_le_self z ha.nonneg)
      (le_add_of_nonneg_right hg.nonneg) s, eq, F.up_up]
    erw [← F.up_up K ht (add_le_add_left (sub_le_self z h.right.nonneg) m) t, ← ev,
      F.up_up]

private theorem inf_assoc {V : DC R} {A C : V.Sub} (B : V.Sub) (h : C ≤ A) :
    A ⊓ B ⊔ C = A ⊓ (B ⊔ C) :=
  DC.Sub.ext (inf_sup_assoc_of_le B.space (show C.space ≤ A.space from h))

theorem apart_crt (ha : F.Monic K a) (hb : F.Monic K b)
    (c : F.CRT a b) : Apart F K a b := by
  refine ⟨ha, hb, (F.monic_iff c.left _).mpr fun d => ?_⟩
  rw [F.den_insert c.right, F.den_insert c.right]
  have le : F.den K d ≤ F.w (d-b) ⊔ F.den K (d-a) :=
    F.den_le fun k hk hn => by
      rw [← c.symm.sup (d-k)]
      apply sup_le_sup
      · exact F.mono (sub_le_sub_right (sub_le_self _ hn) _)
      · rw [sub_right_comm]
        exact F.le_den hk hn _
  refine (inf_le_inf_left _ (sup_le le_sup_left le)).trans ?_
  rw [← inf_assoc _ (F.den_le_w _ _)]
  have i := c.symm.inf (d-a-b)
  rw [show d-a-b+b = d-a by abel, show d-a-b+a = d-b by abel] at i
  rw [i]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

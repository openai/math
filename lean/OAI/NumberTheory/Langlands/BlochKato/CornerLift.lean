module

public import OAI.NumberTheory.Langlands.BlochKato.Corner

/-! # Lift corner inputs along a family hull -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

section

variable {D : DivSys} {A : IntFam D} {F : Fam D} (H : Hull A F)

include H in
theorem ShiftSplit.hull {d a b} (h : ShiftSplit A.cut d a b)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ShiftSplit (fun p => F.cut p) d a b := by
  intro x
  dsimp only
  nth_rw 1 [← F.exhaust_inf x]
  rw [OrderIso.map_iSup]
  refine iSup_le fun p => ?_
  have m : x ⊓ F.scalar p ≤ x := inf_le_left
  refine le_trans ?_ (sup_le_sup ((F.cut a).monotone m)
    ((F.cut b).monotone m))
  apply (F.cut (-p)).le_iff_le.mp
  rw [OrderIso.map_sup, F.cut_comm (-p) d, F.cut_comm (-p) a, F.cut_comm (-p) b]
  rw [OrderIso.map_inf, F.cut_scalar]
  simp only [NegMemClass.coe_neg, neg_add_cancel]
  rw [← H.inc_clip, ← H.cut hd, ← H.cut ha, ← H.cut hb, ← H.inc_sup]
  exact H.inc.monotone (h _)

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {B : Surface G} {p : Nat.Primes}

theorem ScalarExact.hull {A : IntFam B.D} {F : Fam B.D} (H : Hull A F)
    (h : ScalarExact B A.scalar A.ell) : ScalarExact B F.scalar F.ell where
  lower w {f} hf := by
    simpa only [← H.scalar ((B.rel_nonneg).mpr hf), ← H.inc_bot, H.ell] using h.lower w hf
  sharp hf hc := by
    simpa only [← H.scalar ((B.rel_nonneg).mpr hf), ← H.inc_bot, H.ell] using h.sharp hf hc

theorem SplitRules.hull {A : IntFam (B.corner p).D} {F : Fam (B.corner p).D}
    (H : Hull A F) (h : SplitRules B p A.cut) :
    SplitRules B p (fun d => F.cut d) where
  axis i {d a b} hd ha hb hab high := by
    apply ShiftSplit.hull H (h.axis i hd ha hb hab high) <;> simpa
  rectangle f hf {s t} hs ht {a b} ha hb hs' {d e} hd he hd' he' := by
    apply ShiftSplit.hull H (h.rectangle f hf hs ht ha hb hs' hd he hd' he')
    · refine add_nonneg (add_nonneg ?_ ?_) ?_
      · simpa
      · simpa
      · exact (B.corner p).rel.nonneg hf
    · simpa using (B.patch hs).nonneg ha.le
    · simpa using (B.patch ht).nonneg hb.le

variable {A : IntFam B.D} {F : Fam B.D}
variable {Z : IntFam (B.corner p).D} {W : Fam (B.corner p).D}
variable (H : Hull A F) (K : Hull Z W)

/-- Corner extension existence along hulls. -/
theorem liftCornerInc (lift : HasExtLifts)
    (i : IntExtension (B.pushP p) A Z) :
    ∃ j : Extension (B.pushP p) F W, ∀ x, j.hom (H.inc x) = K.inc (i.hom x) :=
  lift H K (B.pushP_mono p) (B.pushP_exists_le p) (fun _ => B.deg_push _ _) i

/-- If symmetries downstairs agree, then any lifts also agree. -/
theorem liftCornerOver
    {i : IntExtension (B.pushP p) A Z}
    {j : Extension (B.pushP p) F W}
    (hj : ∀ x, j.hom (H.inc x) = K.inc (i.hom x))
    {σ : A.Aut} {τ : Z.Aut}
    (h : ∀ x, i.hom (σ x) = τ (i.hom x))
    {s : F.Aut} {t : W.Aut}
    (hs : ∀ x, s (H.inc x) = H.inc (σ x))
    (ht : ∀ y, t (K.inc y) = K.inc (τ y)) (x : F) :
    j.hom (s x) = t (j.hom x) := by
  rw [← F.exhaust_inf x, OrderIso.map_iSup, map_iSup, map_iSup, OrderIso.map_iSup]
  refine iSup_congr fun d => ?_
  apply (W.cut (B.pushP p (-d))).injective
  rw [← j.cut, ← t.cut, ← j.cut, ← s.cut, OrderIso.map_inf, F.cut_scalar]
  simp only [NegMemClass.coe_neg, neg_add_cancel]
  rw [← H.inc_clip, hs, hj, hj, h, ht]

end OAI.NumberTheory.Langlands.BlochKato

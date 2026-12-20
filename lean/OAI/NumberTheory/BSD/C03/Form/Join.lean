module

public import OAI.NumberTheory.BSD.C03.Form.Interval

/-!
# Joins and meets of forms

Forms needn't constitute a lattice: the poset may have different components.
But forms with a common upper bound admit meet and join. These are calculated by
intersection and sum in **any** such upper bound, and have the expected universal
properties for maps into (respectively out of) the form.

In particular we have a valuation (`mass`) on the resulting lattice in each component.
Here we only use the common upper bound condition; below we identify it as being in
the same component (common upper bound iff common lower bound).
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y : A.G.Obj}

namespace Form

@[expose] public section

/-- Commensurable forms. -/
def Close (L M : A.Form X) : Prop := ∃ K, L ≤ K ∧ M ≤ K

theorem Close.symm {L M : A.Form X} : L.Close M → M.Close L :=
  fun ⟨K, hL, hM⟩ => ⟨K, hM, hL⟩

theorem Close.of_le {L M : A.Form X} (h : L ≤ M) : L.Close M :=
  ⟨M, h, le_rfl⟩

theorem Close.refl (L : A.Form X) : L.Close L := Close.of_le le_rfl

end

private def MeetSpec (L M R : A.Form X) : Prop :=
  ∀ {Y} (N : A.Form Y) (f : Y ⟶ₒ X), N.Integral R f ↔ N.Integral L f ∧ N.Integral M f

private def JoinSpec (L M R : A.Form X) : Prop :=
  ∀ {Y} (N : A.Form Y) (f : X ⟶ₒ Y), R.Integral N f ↔ L.Integral N f ∧ M.Integral N f

section

variable {B : A.Bundle} {L M : A.Form B.fiber}

/-- Construct a meet in the ambient bundle and check its universal property. -/
private theorem exists_meet (hL : L ≤ B.form) (hM : M ≤ B.form) :
    ∃ R, MeetSpec L M R ∧ B.observe R = B.observe L ⊓ B.observe M := by
  let R := B.reflect (B.observe L ⊓ B.observe M)
    (B.generic_inf_eq_top (B.generic_observe hL) (B.generic_observe hM))
  have hR : R ≤ B.form := B.reflect_le ..
  have obs : B.observe R = B.observe L ⊓ B.observe M := B.observe_reflect ..
  refine ⟨R, ?_, obs⟩
  intro Y N f
  constructor
  · have h1 : R ≤ L := (Bundle.observe_le_observe hR hL).mp (obs.le.trans inf_le_left)
    have h2 : R ≤ M := (Bundle.observe_le_observe hR hM).mp (obs.le.trans inf_le_right)
    exact fun h => ⟨h.mono le_rfl h1, h.mono le_rfl h2⟩
  · rintro ⟨hl,hm⟩
    let g := (B.lower L hL) ∘ᵦ hl.lift
    apply (Bundle.integral_iff_range_le_observe hR g).mpr
    rw [obs]
    exact le_inf ((Bundle.integral_iff_range_le_observe hL g).mp hl)
      ((Bundle.integral_iff_range_le_observe hM g).mp hm)

/-- Construct a join in the ambient bundle and check its universal property. -/
private theorem exists_join (hL : L ≤ B.form) (hM : M ≤ B.form) :
    ∃ R, JoinSpec L M R ∧ B.observe R = B.observe L ⊔ B.observe M := by
  let R := B.reflect (B.observe L ⊔ B.observe M)
    (B.generic_eq_top_mono (B.generic_observe hL) le_sup_left)
  have hR : R ≤ B.form := B.reflect_le ..
  have obs : B.observe R = B.observe L ⊔ B.observe M := B.observe_reflect ..
  have h1 : L ≤ R := (Bundle.observe_le_observe hL hR).mp (obs.symm ▸ le_sup_left)
  have h2 : M ≤ R := (Bundle.observe_le_observe hM hR).mp (obs.symm ▸ le_sup_right)
  refine ⟨R, ?_, obs⟩
  intro Y N f
  constructor
  · exact fun h => ⟨h.mono h1 le_rfl, h.mono h2 le_rfl⟩
  · rintro ⟨hl,hm⟩
    -- Two jointly surjective arrows to the join; conclude by descent.
    refine Bundle.Hom.integral_desc₂
      (R.bundle.lower L (by rw [bundle_form]; exact h1))
      (R.bundle.lower M (by rw [bundle_form]; exact h2)) ?_ hl hm
    rw [Bundle.range_lower, Bundle.range_lower]
    have inj : Injective (B.lower R hR).obj.map :=
      (show LeftInverse _ _ from Hom.comap_map_of_injective (B.lower_injective R hR)).injective
    apply inj
    rw [Hom.map_top, Bundle.range_lower, Hom.map_sup,
        Bundle.map_lower_observe h1, Bundle.map_lower_observe h2, obs]

end

variable {L M : A.Form X}

private theorem Close.hasMeet (h : L.Close M) : ∃ R, MeetSpec L M R := by
  obtain ⟨B,hL,hM⟩ := h
  rw [← B.bundle_form] at hL hM
  obtain ⟨R,h,_⟩ := exists_meet (B := B.bundle) hL hM
  exact ⟨R,h⟩

private theorem Close.hasJoin (h : L.Close M) : ∃ R, JoinSpec L M R := by
  obtain ⟨B,hL,hM⟩ := h
  rw [← B.bundle_form] at hL hM
  obtain ⟨R,h,_⟩ := exists_join (B := B.bundle) hL hM
  exact ⟨R,h⟩

open Classical in
/-- Meet, defined on close pairs (otherwise junk). -/
public def meet (L M : A.Form X) : A.Form X :=
  if h : L.Close M then h.hasMeet.choose else L

open Classical in
/-- Join, defined on close pairs (otherwise junk). -/
public def join (L M : A.Form X) : A.Form X :=
  if h : L.Close M then h.hasJoin.choose else L

namespace Close

variable (h : L.Close M)
include h

public section

theorem integral_meet_iff {N : A.Form Y} {f : Y ⟶ₒ X} :
    N.Integral (L.meet M) f ↔ N.Integral L f ∧ N.Integral M f := by
  rw [meet, dite_eq_left h]
  exact h.hasMeet.choose_spec _ _

theorem join_integral_iff {N : A.Form Y} {f : X ⟶ₒ Y} :
    (L.join M).Integral N f ↔ L.Integral N f ∧ M.Integral N f := by
  rw [join, dite_eq_left h]
  exact h.hasJoin.choose_spec _ _

theorem le_meet_iff {K : A.Form X} : K ≤ L.meet M ↔ K ≤ L ∧ K ≤ M :=
  h.integral_meet_iff

theorem join_le_iff {K : A.Form X} : L.join M ≤ K ↔ L ≤ K ∧ M ≤ K :=
  h.join_integral_iff

theorem meet_le_left : L.meet M ≤ L :=
  (h.le_meet_iff.mp le_rfl).1

theorem meet_le_right : L.meet M ≤ M :=
  (h.le_meet_iff.mp le_rfl).2

theorem le_join_left : L ≤ L.join M :=
  (h.join_le_iff.mp le_rfl).1

theorem le_join_right : M ≤ L.join M :=
  (h.join_le_iff.mp le_rfl).2

end

private theorem meet_eq {K : A.Form X} (hk : MeetSpec L M K) : L.meet M = K :=
  le_antisymm
    ((hk _ X.id).mpr ⟨h.meet_le_left,h.meet_le_right⟩)
    (h.le_meet_iff.mpr ((hk K X.id).mp (Integral.id K)))

private theorem join_eq {K : A.Form X} (hk : JoinSpec L M K) : L.join M = K :=
  le_antisymm
    (h.join_le_iff.mpr ((hk K X.id).mp (Integral.id K)))
    ((hk _ X.id).mpr ⟨h.le_join_left,h.le_join_right⟩)

end Close

public theorem join_le {K : A.Form X} (hL : L ≤ K) (hM : M ≤ K) :
    L.join M ≤ K :=
  (Close.join_le_iff ⟨_,hL,hM⟩).mpr ⟨hL,hM⟩

end Form

public section

namespace Bundle

variable {B : A.Bundle} {L M : A.Form B.fiber}

theorem observe_meet (hL : L ≤ B.form) (hM : M ≤ B.form) :
    B.observe (L.meet M) = B.observe L ⊓ B.observe M := by
  obtain ⟨R,hR,obs⟩ := Form.exists_meet hL hM
  rw [Form.Close.meet_eq ⟨_,hL,hM⟩ hR, obs]

theorem observe_join (hL : L ≤ B.form) (hM : M ≤ B.form) :
    B.observe (L.join M) = B.observe L ⊔ B.observe M := by
  obtain ⟨R,hR,obs⟩ := Form.exists_join hL hM
  rw [Form.Close.join_eq ⟨_,hL,hM⟩ hR, obs]

end Bundle

namespace Form

theorem Close.mass_val {L M : A.Form X} (h : L.Close M) :
    (L.meet M).mass + (L.join M).mass = L.mass + M.mass := by
  obtain ⟨B,hL,hM⟩ := h
  rw [← B.bundle_form] at hL hM
  have hc : L.Close M := ⟨_,hL,hM⟩
  rw [← B.bundle.dlen_observe (hc.meet_le_left.trans hL),
      ← B.bundle.dlen_observe (join_le hL hM),
      Bundle.observe_meet (B := B.bundle) hL hM, Bundle.observe_join (B := B.bundle) hL hM,
      ← B.bundle.dlen_observe hL, ← B.bundle.dlen_observe hM]
  rw [add_comm, dlen_mod]

end Form

end
end OAI.NumberTheory.BSD.AC

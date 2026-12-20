module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Basic

/-!
# Finite-host induction for fitting cuts
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

open Classical in
theorem FitsCut.cover (ha : FitsCut U A) :
    ∃ S : Finset (∀ i, (C i).Ob), (∀ X ∈ S, Fits U X) ∧
      ∀ᶠ i in (U : Filter ι), ∀ x ∈ (A i).support, ∃ X ∈ S, X i = x := by
  induction ha with
  | @full X hx =>
    refine ⟨{X}, by simpa using hx, .of_forall fun i x h => ⟨X, by simp, ?_⟩⟩
    exact (Finset.mem_singleton.mp (Cut.support_singleton le_rfl h)).symm
  | sup _ _ ih ik =>
    obtain ⟨S,s,c⟩ := ih
    obtain ⟨T,t,d⟩ := ik
    refine ⟨S ∪ T, fun X h => (Finset.mem_union.mp h).elim (s _) (t _), ?_⟩
    filter_upwards [c,d] with i c d x h
    rw [Cut.support_sup, Finset.mem_union] at h
    rcases h with h|h
    · obtain ⟨X,hx,rfl⟩ := c x h
      exact ⟨X, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨X,hx,rfl⟩ := d x h
      exact ⟨X, Finset.mem_union_right _ hx, rfl⟩
  | mono _ h ih =>
    obtain ⟨S,s,c⟩ := ih
    refine ⟨S,s,?_⟩
    filter_upwards [c,h] with i c h x hx
    exact c x (Cut.support_mono h hx)

/-- Induct from single hosts and sup. -/
@[elab_as_elim] theorem FitsCut.induction_sup
    {p : ∀ A : ∀ i, (C i).Cut, FitsCut U A → Prop}
    (single : ∀ (X : ∀ i, (C i).Ob) (A : ∀ i, (C i).Cut) (hx : Fits U X)
        (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full),
      p A (hx.cut h))
    (sup : ∀ A B (ha : FitsCut U A) (hb : FitsCut U B),
      p A ha → p B hb → p _ (ha.sup hb)) (ha : FitsCut U A) :
    p A ha := by
  classical
  obtain ⟨S,s,c⟩ := ha.cover
  let part (T : Finset (∀ i, (C i).Ob)) i := T.sup fun X => A i ⊓ (X i).full
  have aux (T) (ht : T ⊆ S) : ∃ h, p (part T) h := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [part, Finset.sup_empty]
      exact ⟨.bot, single _ _ fits_zero (.of_forall fun _ => bot_le)⟩
    | @insert X T _ ih =>
      rw [Finset.insert_subset_iff] at ht
      obtain ⟨h,pT⟩ := ih ht.2
      simp only [part, Finset.sup_insert]
      have hX := s _ ht.1
      have hi := (hX.full.inf_left (A := A))
      exact ⟨hi.sup h, sup _ _ hi h (single _ _ hX (.of_forall fun _ => inf_le_right)) pT⟩
  obtain ⟨h,pS⟩ := aux S le_rfl
  let err (i : ι) := if part S i = A i then ⊥ else A i
  have eq : (fun i => part S i ⊔ err i) = A := by
    funext i
    unfold err
    split
    · simp [*]
    · exact sup_eq_right.mpr (Finset.sup_le fun _ _ => inf_le_left)
  have e : ∀ᶠ i in (U : Filter ι), err i ≤ (0 : (C i).Ob).full := by
    filter_upwards [c] with i c
    have h' : (A i).support ⊆ S.image (fun X => X i) := fun x hx =>
      Finset.mem_image.mpr (c x hx)
    have hi : part S i = A i := by
      simpa only [part, Finset.sup_image, Function.comp_def] using
        Cut.sup_inf_full_of_subset h'
    simp [err, hi]
  have z : ∃ h, p (fun i => part S i ⊔ err i) h :=
    ⟨h.sup (fits_zero.cut e), sup _ _ h (fits_zero.cut e) pS (single _ _ fits_zero e)⟩
  rw [eq] at z
  exact z.choose_spec

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP

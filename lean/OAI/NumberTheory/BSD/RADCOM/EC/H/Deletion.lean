module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
public import Mathlib.SetTheory.Cardinal.Finite
import OAI.NumberTheory.BSD.RADCOM.EC.H.Raw

/-!
# Čech deletion

Adding a subspace to a family. If the old family has no positive Čech
cohomology after restriction to the added chart, then the addition
does not change Čech cohomology (for covers).

More generally one may add any finite number of charts, assuming the
vanishing condition on all their intersections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


lemma bijective_of_duplicated {α β γ δ : Sort*} {f : α → β} {g : β → γ} {h : γ → δ}
    (h₁ : Bijective (g ∘ f)) (h₂ : Bijective (h ∘ g)) : Bijective f :=
  let hg : Bijective g := ⟨h₂.1.of_comp,h₁.2.of_comp⟩
  (hg.of_comp_iff' f).mp h₁

lemma Bundle.Γpull_bijective_iso (V : Bundle X m) (e : Y ≅ X) : Bijective (V.Γpull e.hom) :=
  bijective_of_duplicated (g := (V.pull e.hom).Γpull e.inv)
    (h := ((V.pull e.hom).pull e.inv).Γpull e.hom)
    (show Bijective (V.Γpull (e.inv ≫ e.hom)) by rw [e.inv_hom_id]; exact bijective_id)
    (show Bijective ((V.pull e.hom).Γpull (e.hom ≫ e.inv)) by rw [e.hom_inv_id]; exact bijective_id)

/-- If `U ≤ V`, the restriction of `V` to `U` equals top. -/
lemma Space.Sub.pull_ι_of_le {U V : X.Sub} (h : U ≤ V) : V.pull U.ι = ⊤ :=
  eq_top_iff.mpr fun _ x _ => h x.1 x.2

/-- If `U ≤ V`, the restriction of `U` to `V` maps isomorphically onto `U`. -/
def Space.Sub.pullIsoOfLe {U V : X.Sub} (h : U ≤ V) :
    (U.pull V.ι).space ≅ U.space where
  hom := U.pullHom V.ι
  inv := (U.pull V.ι).lift (U.incl V h) (fun x => x.2)
  hom_inv_id := rfl
  inv_hom_id := rfl

namespace Cech

variable (V : Bundle X m)

/-- The positive Čech cohomology of the given family vanishes. -/
def ExactCover (V : Bundle X m) (T : ι → X.Sub) : Prop :=
  ∀ n, n ≠ 0 → Subsingleton (HC V T n)

/-- Exactness on restriction. -/
def ExactOn (V : Bundle X m) (T : ι → X.Sub) (U : X.Sub) : Prop :=
  ExactCover (V.pull U.ι) (pull T U.ι)

variable {T : ι → X.Sub} {S : κ → X.Sub} {g : κ → ι} {n : ℕ}

lemma hc_subsingleton_iff : Subsingleton (HC V T n) ↔ Subsingleton ((complex V T).H n) :=
  (equiv V T n).toEquiv.subsingleton_congr

lemma cfPull_val_bijective (T : ι → X.Sub) (u : Y ⟶ X) (w : Word ι n)
    (h : Bijective ((V.pull (meet T w).ι).Γpull ((meet T w).pullHom u))) :
    Bijective ((cfPull V T u).val w) := h

lemma pull_bijective_iso (T : ι → X.Sub) (e : Y ≅ X) (n) :
    Bijective (cPull V T e.hom n) := by
  rw [cPull_eq,trans_bijective]
  exact Cx.Map.h_bijective (fun _ => (cfPull V T e.hom).term_bijective bijective_id
    (fun w => cfPull_val_bijective V T e.hom w
      ((V.pull (meet T w).ι).Γpull_bijective_iso ((meet T w).pullIso e)))) n

lemma ExactCover.iso {V : Bundle X m} (h : ExactCover V T) (e : Y ≅ X) :
    ExactCover (V.pull e.hom) (pull T e.hom) := fun n hn =>
  have := h n hn
  (pull_bijective_iso V T e n).2.subsingleton

lemma ExactOn.inf {V : Bundle X m} {U W : X.Sub} (h : ExactOn V T (U ⊓ W)) :
    ExactOn (V.pull U.ι) (pull T U.ι) (W.pull U.ι) :=
  ExactCover.iso h (U.infIso W).symm

lemma ref_bijective_sub (T : ι → X.Sub) {g : κ → ι} (hg : Bijective g) (n) :
    Bijective (cRef V (.sub T g) n) := by
  rw [cRef_eq,trans_bijective]
  exact Cx.Map.h_bijective (fun _ => (cfRef V (.sub T g)).term_bijective hg
    (fun _ => bijective_id)) n

lemma exactCover_of_top (i : ι) (hi : T i = ⊤) : ExactCover V T := by
  rintro (_|n) hn
  · exact (hn rfl).elim
  rw [hc_subsingleton_iff,Cx.vanish_iff_succ]
  refine (cf V T).exact_of_full i (fun w => ?_) (n+1)
  exact (V.pull (meet T w).ι).Γpull_bijective_iso (Space.Sub.isoOfEq (meet T (cons i w)) (meet T w)
    (by rw [meet_cons,hi,top_inf_eq]))

lemma exactOn_self (i : ι) : ExactOn V T (T i) :=
  exactCover_of_top _ i (Space.Sub.pull_ι_of_le le_rfl)

/-- Restrict along a deletion on the indices and a subspace containing
all deleted charts. The square has the Mayer-Vietoris property. -/
lemma deletion_mv (T : ι → X.Sub) (U : X.Sub) (hg : Injective g)
    (hU : ∀ i, i ∉ Set.range g → T i ≤ U) :
    Cx.MV (cxRef V (.sub T g)) (cxPull V T U.ι) (cxPull V (T ∘ g) U.ι)
      (cxRef (V.pull U.ι) (.sub (pull T U.ι) g)) := by
  refine Coeff.mv (cfRef V (.sub T g)) (cfPull V T U.ι) (cfPull V (T ∘ g) U.ι)
    (cfRef (V.pull U.ι) (.sub (pull T U.ι) g)) hg
    (fun _ _ _ => rfl) (fun _ _ => bijective_id) (fun _ _ => bijective_id) ?_
  intro n v hv
  have : ∃ j, v j ∉ Set.range g := by
    by_contra! h
    choose w hw using h
    exact hv ⟨w,funext hw⟩
  obtain ⟨j,hj⟩ := this
  exact cfPull_val_bijective V T U.ι v ((V.pull (meet T v).ι).Γpull_bijective_iso
    (Space.Sub.pullIsoOfLe ((meet_le T v j).trans (hU _ hj))))

/-! Single deletion, and the cohomological degree bound. -/

abbrev Off (i : ι) := {j // j ≠ i}

abbrev skip (i : ι) : Off i → ι := Subtype.val

lemma card_off_lt [Finite ι] (i : ι) : Nat.card (Off i) < Nat.card ι := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (show ¬ i ≠ i from not_not.mpr rfl)

lemma single_mv (T : ι → X.Sub) (i : ι) :
    Cx.MV (cxRef V (.sub T (skip i))) (cxPull V T (T i).ι)
      (cxPull V (T ∘ skip i) (T i).ι)
      (cxRef (V.pull (T i).ι) (.sub (pull T (T i).ι) (skip i))) := by
  refine deletion_mv V T (T i) Subtype.val_injective (fun j hj => ?_)
  have : j = i := by_contra fun h => hj ⟨⟨j,h⟩,rfl⟩
  rw [this]

lemma subsingleton_of_empty [IsEmpty ι] (T : ι → X.Sub) (n) : Subsingleton (HC V T n) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨_,hx⟩ := exists_rep x
  obtain ⟨_,hy⟩ := exists_rep y
  exact hx.ext hy (fun w => isEmptyElim (w 0))

lemma vanish_deletion (i : ι) (h : Subsingleton (HC V (T ∘ skip i) (n+1)))
    (k : Subsingleton (HC (V.pull (T i).ι) (pull (T ∘ skip i) (T i).ι) n)) :
    Subsingleton (HC V T (n+1)) := by
  have r := exactOn_self V (T := T) i (n+1) (Nat.succ_ne_zero n)
  rw [hc_subsingleton_iff] at h k r ⊢
  exact (single_mv V T i).vanish_succ n

/-- No Čech cohomology at or above the cardinality of the family.
No sorting or alternating quotient needed. -/
lemma subsingleton_of_card_le [Finite ι] (T : ι → X.Sub) (h : Nat.card ι ≤ n) :
    Subsingleton (HC V T n) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing X ι n with
  | h c ih =>
    cases isEmpty_or_nonempty ι with
    | inl => exact subsingleton_of_empty ..
    | inr hι =>
      let i := hι.some
      have hi := (card_off_lt i).trans_eq hc
      cases n with
      | zero => omega
      | succ n =>
        exact vanish_deletion V i (ih _ hi _ _ (by omega) rfl) (ih _ hi _ _ (by omega) rfl)

/-! Criterion for deletion preserving cohomology. -/

lemma ref_bijective_iff (h : Refines S T g) (n) :
    Bijective (cRef V h n) ↔ Bijective ((cxRef V h).h n) := by
  rw [cRef_eq,trans_bijective]

lemma ref_bijective_of_exactCover (h : BasicCover T) (k : BasicCover S)
    (h' : ExactCover V T) (k' : ExactCover V S) (r : Refines S T g) (n) :
    Bijective (cRef V r n) := by
  by_cases hn : n = 0
  · subst n
    exact ref_bijective_zero V h k r
  have := h' n hn
  have := k' n hn
  exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩

lemma ref_bijective_single (h : BasicCover T) (i : ι) (k : BasicCover (T ∘ skip i))
    (e : ExactOn V (T ∘ skip i) (T i)) (n) :
    Bijective (cRef V (.sub T (skip i)) n) := by
  rw [ref_bijective_iff]
  apply (single_mv V T i).bijective_of_right
  intro j
  exact (ref_bijective_iff _ (.sub (pull T (T i).ι) (skip i)) j).mp
    (ref_bijective_of_exactCover _ (basic_pull h (T i).ι) (basic_pull k (T i).ι)
      (exactOn_self V i) e _ j)

lemma ref_bijective_trans {ρ : Type} (T : ι → X.Sub) (g : κ → ι) (f : ρ → κ)
    (hg : Bijective (cRef V (.sub T g) n))
    (hf : Bijective (cRef V (.sub (T ∘ g) f) n)) :
    Bijective (cRef V (.sub T (g ∘ f)) n) := by
  have e : ⇑(cRef V (.sub T (g ∘ f)) n) =
      ⇑(cRef V (.sub (T ∘ g) f) n) ∘ ⇑(cRef V (.sub T g) n) :=
    funext (fun x => (ref_ref (.sub T g) (.sub _ f) x).symm)
  rw [e]
  exact hf.comp hg

lemma exactCover_of_ref (r : Refines S T g) (h : ∀ n, Bijective (cRef V r n))
    (k : ExactCover V S) : ExactCover V T := fun n hn =>
  have := k n hn
  (h n).1.subsingleton

theorem ref_bijective_deletion (h : BasicCover T) (hg : Injective g)
    (k : BasicCover (T ∘ g))
    (he : ∀ {n} (w : Word ι (n+1)), (∀ j, w j ∉ Set.range g) →
      ExactOn V (T ∘ g) (meet T w)) :
    ∀ n, Bijective (cRef V (.sub T g) n) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing X ι with
  | h c ih =>
    by_cases sur : Surjective g
    · exact ref_bijective_sub V T ⟨hg,sur⟩
    obtain ⟨i,hi⟩ := not_forall.mp sur
    have := h.finite
    let f : κ → Off i := fun j => ⟨g j,fun e => hi ⟨j,e⟩⟩
    have hf : Injective f := fun _ _ eq => hg (congrArg Subtype.val eq)
    have hf' (j : Off i) (hj : j ∉ Set.range f) : skip i j ∉ Set.range g := by
      rintro ⟨x,hx⟩
      exact hj ⟨x,Subtype.ext hx⟩
    have k' : BasicCover (T ∘ skip i) := ⟨inferInstance,fun _ => h.basic _,
      (Refines.sub (T ∘ skip i) f).covers k.covers⟩
    have lt := (card_off_lt i).trans_eq hc
    intro n
    refine ref_bijective_trans V T (skip i) f (ref_bijective_single V h i k' ?_ n)
      (ih _ lt V k' hf k
        (fun w hw => he (skip i ∘ w) (fun j => hf' _ (hw j))) rfl n)
    have hi0 : ExactOn V (T ∘ g) (T i) := by
      simpa only [meet_one] using he (n := 0) (fun _ => i) (fun _ => hi)
    refine exactCover_of_ref (V.pull (T i).ι) (.sub (pull (T ∘ skip i) (T i).ι) f)
      (ih _ lt _ (basic_pull k' (T i).ι) hf (basic_pull k (T i).ι) ?_ rfl) hi0
    intro n' w hw
    have : ExactOn V (T ∘ g) (T i ⊓ meet T (skip i ∘ w)) := by
      rw [←meet_cons]
      apply he
      intro j
      cases j using Fin.cases with
      | zero => rw [cons,Fin.cons_zero]; exact hi
      | succ j => rw [cons,Fin.cons_succ]; exact hf' _ (hw j)
    exact this.inf

theorem ref_bijective_inl (h : BasicCover T) (k : BasicCover S)
    (e : ∀ {n} (w : Word κ (n+1)), ExactOn V T (meet S w)) :
    ∀ n, Bijective (cRef V (.inl T S) n) := by
  refine ref_bijective_deletion V (basic_sum h k) Sum.inl_injective h ?_
  intro n w hw
  have this (j) : ∃ i, Sum.inr i = w j := by
    cases eq : w j with
    | inl i => exact (hw j ⟨i,eq.symm⟩).elim
    | inr i => exact ⟨i,rfl⟩
  choose v hv using this
  rw [←show Sum.inr ∘ v = w from funext hv]
  exact e v

theorem ref_bijective_inr (h : BasicCover T) (k : BasicCover S)
    (e : ∀ {n} (w : Word ι (n+1)), ExactOn V S (meet T w)) :
    ∀ n, Bijective (cRef V (.inr T S) n) := by
  refine ref_bijective_deletion V (basic_sum h k) Sum.inr_injective k ?_
  intro n w hw
  have this (j) : ∃ i, Sum.inl i = w j := by
    cases eq : w j with
    | inr i => exact (hw j ⟨i,eq.symm⟩).elim
    | inl i => exact ⟨i,rfl⟩
  choose v hv using this
  rw [←show Sum.inl ∘ v = w from funext hv]
  exact e v

end Cech
end OAI.NumberTheory.BSD.RADCOM.AG

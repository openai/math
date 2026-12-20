module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Power
public import OAI.NumberTheory.BSD.RADCOM.C11.Word.Equiv
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet

/-!
# Power labels

* `proj_power` on rectangles; `law_power`.
* Compatibility with word rename/split/group and unary.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Set MeasureTheory

namespace C11.Word

variable {I J K : Type*} (α : Type*)

lemma renameLabel_symm_preimage_pi (e : J ≃ I) (E : I → Set α) :
    (renameLabel e α).symm ⁻¹' (univ.pi E) = univ.pi (fun j => E (e j)) := by
  ext
  rw [mem_preimage, mem_univ_pi, mem_univ_pi, ← e.forall_congr_right]
  simp [renameLabel_symm]

lemma splitLabel_symm_preimage_pi (e : J ⊕ K ≃ I) (E : I → Set α) :
    (splitLabel e α).symm ⁻¹' (univ.pi E) =
      univ.pi (fun j => E (e (.inl j))) ×ˢ univ.pi (fun k => E (e (.inr k))) := by
  ext
  rw [mem_preimage, mem_univ_pi, ← e.forall_congr_right]
  simp

lemma groupLabel_symm_preimage_pi (e : J × K ≃ I) (E : I → Set α) :
    (groupLabel e α).symm ⁻¹' (univ.pi E) =
      univ.pi (fun j => univ.pi (fun k => E (e (j,k)))) := by
  ext
  rw [mem_preimage, mem_univ_pi, ← e.forall_congr_right]
  simp

variable [MeasurableSpace α]

lemma measurable_unaryLabel : Measurable (unaryLabel α) := measurable_pi_apply ()

lemma measurable_unaryLabel_symm : Measurable (unaryLabel α).symm :=
  Measurable.of_eval (fun _ => measurable_id)

lemma measurable_renameLabel (e : J ≃ I) : Measurable (renameLabel e α) :=
  Measurable.of_eval fun j => measurable_pi_apply (e j)

lemma measurable_renameLabel_symm (e : J ≃ I) : Measurable (renameLabel e α).symm :=
  measurable_renameLabel α e.symm

lemma measurable_splitLabel (e : J ⊕ K ≃ I) : Measurable (splitLabel e α) :=
  (Measurable.of_eval fun j => measurable_pi_apply (e (.inl j))).prodMk
    (Measurable.of_eval fun k => measurable_pi_apply (e (.inr k)))

lemma measurable_splitLabel_symm (e : J ⊕ K ≃ I) : Measurable (splitLabel e α).symm := by
  refine Measurable.of_eval fun i => ?_
  obtain ⟨j|k,rfl⟩ := e.surjective i
  · simpa [Function.comp_def] using
      (measurable_pi_apply j (X := fun _ => α)).comp (measurable_fst (β := K → α))
  · simpa [Function.comp_def] using
      (measurable_pi_apply k (X := fun _ => α)).comp (measurable_snd (α := J → α))

lemma measurable_groupLabel (e : J × K ≃ I) : Measurable (groupLabel e α) :=
  Measurable.of_eval fun j => Measurable.of_eval fun k => measurable_pi_apply (e (j,k))

lemma measurable_groupLabel_symm (e : J × K ≃ I) : Measurable (groupLabel e α).symm :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (X := fun _ => α) (e.symm i).2).comp (measurable_pi_apply (e.symm i).1)

end C11.Word

namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR C11.Word

variable {C : Sheet} [C.Length] {X Y : C.Ob}
variable {α : Type*} [MeasurableSpace α]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

section
variable [C.Ranked] {L : Label X.End (I → α)}

lemma Same.of_proj_pi {M : Label Y.End (I → α)}
    (h : ∀ E : I → Set α, (∀ i, MeasurableSet (E i)) →
      L.proj (univ.pi E) = M.proj (univ.pi E)) : L.Same M := by
  have ho : X = Y := by simpa using congrArg Arr.src (h _ fun _ => .univ)
  subst Y
  apply Same.of_eq
  apply ext_of_generateFrom generateFrom_pi
  rintro _ ⟨E,hE,rfl⟩
  exact Ob.Hom.ext (h E (mem_univ_pi.mp hE))

lemma Intertwines.of_proj_pi {M : Label Y.End (I → α)}
    {f} (hf : f :ₒ X ⟶ Y)
    (h : ∀ E : I → Set α, (∀ i, MeasurableSet (E i)) →
      f ⊚ L.proj (univ.pi E) = M.proj (univ.pi E) ⊚ f) :
    L.Intertwines M f := by
  apply intertwines_of_generateFrom generateFrom_pi hf
  rintro _ ⟨E,hE,rfl⟩
  exact h E (mem_univ_pi.mp hE)

end

variable [C.Complete] [C.Tensor] [C.Rectangle] [C.ProductLength]
variable [Nonempty α] [StandardBorelSpace α] (L : Label X.End α)

private lemma exists_power (I : Type) [Fintype I] :
    ∃ M : Label (X.word I).End (I → α), ∀ E : I → Set α, (∀ i, MeasurableSet (E i)) →
      M.proj (univ.pi E) = Finset.univ.ten (fun i => L.proj (E i)) := by
  rcases isEmpty_or_nonempty I with hem | hne
  · obtain ⟨M⟩ : Nonempty (Label (X.word I).End (I → α)) := inferInstance
    refine ⟨M, fun E _ => ?_⟩
    have : univ.pi E = univ := by ext; simp
    rw [this, proj_univ]
    simp [Ob.word, Ob.id_one]
  refine GoodSplit.induction
    (fun J _ _ => ∃ M : Label (X.word J).End (J → α),
      ∀ E : J → Set α, (∀ j, MeasurableSet (E j)) →
        M.proj (univ.pi E) = Finset.univ.ten (fun j => L.proj (E j)))
    (fun J _ _ => ?_) (fun I J K _ _ _ _ _ _ hj hk e he => ?_) I
  · let f (x : α) (_ : J) := x
    have hf : Measurable f := Measurable.of_eval (fun _ => measurable_id)
    have ho : X.word J = X := Finset.ten_univ_unique _ default
    refine ⟨(L.map f).rehost _, fun E hE => ?_⟩
    have : f ⁻¹' (univ.pi E) = E default := by
      ext
      simp [f, Unique.forall_iff]
    rw [proj_rehost _ ho.symm, proj_map _ hf (.univ_pi hE), this, Finset.ten_univ_unique _ default]
  · obtain ⟨Mj, hj⟩ := hj
    obtain ⟨Mk, hk⟩ := hk
    have ho : X.word I = X.word J * X.word K := he.ten (fun _ => X)
    refine ⟨((Mj.tensor Mk).map (splitLabel e α).symm).rehost _, fun E hE => ?_⟩
    rw [proj_rehost _ ho.symm, proj_map _ (measurable_splitLabel_symm α e) (.univ_pi hE),
      splitLabel_symm_preimage_pi, proj_tensor _ _ (.univ_pi fun _ => hE _) (.univ_pi fun _ => hE _),
      hj _ (fun _ => hE _), hk _ (fun _ => hE _)]
    exact (he.ten (fun i => L.proj (E i))).symm

lemma proj_power {E : I → Set α} (hE : ∀ i, MeasurableSet (E i)) :
    (L.power I).proj (univ.pi E) = Finset.univ.ten (fun i => L.proj (E i)) :=
  pick_spec (L.exists_power I) E hE

lemma law_power (I : Type) [Fintype I] : (L.power I).law = Measure.pi (fun _ => L.law) := by
  symm
  refine Measure.pi_eq fun E hE => ?_
  rw [law_apply _ (.univ_pi hE), rr_event, proj_power L hE,
    Finset.map_ten' (fun a : C.Arr => ENNReal.ofReal (len a)) (by simp [Arr.len_one])
      (by intro a b; rw [Arr.len_mul, ENNReal.ofReal_mul (Arr.len_nonneg _)]), Finset.ten_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [L.law_apply (hE i), rr_event]

lemma cut_power {E : I → Set α} (hE : ∀ i, MeasurableSet (E i)) :
    (L.power I).cut (univ.pi E) = Finset.univ.ten (fun i => L.cut (E i)) := by
  rw [cut, proj_power L hE, Finset.map_ten' Arr.im (by rw [← Ob.id_one]; simp [Ob.full_one]) Arr.im_mul]
  rfl

lemma proj_coord_power [DecidableEq I] (i : I) {E : Set α} (hE : MeasurableSet E) :
    ((L.power I).coord i).proj E =
      Finset.univ.ten (fun j => if j = i then L.proj E else X.id) := by
  let F : I → Set α := Function.update (fun _ => univ) i E
  have hF (j) : MeasurableSet (F j) := by
    by_cases h : j = i
    · simpa [F,h] using hE
    · simp [F,h]
  have eq : (fun x : I → α => x i) ⁻¹' E = univ.pi F := by
    ext x
    rw [mem_preimage, mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = i <;> simp [F,hj,h]
    · intro h
      simpa [F] using h i
  rw [proj_coord _ hE, eq, proj_power L hF]
  refine Finset.ten_congr' fun j _ => ?_
  by_cases h : j = i <;> simp [F,h]

lemma power_unique (I : Type) [Fintype I] [Unique I] :
    (L.power I).Same (L.map (fun x _ => x)) := by
  refine Same.of_proj_pi fun E hE => ?_
  have eq : (fun x _ => x) ⁻¹' (univ.pi E) = E default := by
    ext; simp [Unique.forall_iff]
  rw [proj_power L hE, Finset.ten_univ_unique _ default,
    proj_map _ (Measurable.of_eval (f := fun x _ => x) fun _ => measurable_id) (.univ_pi hE), eq]

lemma power_unary :
    (L.power Unit).Same (L.map (unaryLabel α).symm) :=
  L.power_unique Unit

lemma power_wordRename (e : J ≃ I) :
    (L.power I).Intertwines ((L.power J).map (renameLabel e α).symm) (X.wordRename e) := by
  refine Intertwines.of_proj_pi (X.wordRename_on e) fun E hE => ?_
  rw [proj_power L hE, proj_map _ (measurable_renameLabel_symm ..) (.univ_pi hE),
    renameLabel_symm_preimage_pi, proj_power L (fun _ => hE _)]
  exact Ob.reTen_nat_on e (fun i => L.on_proj (E i))

private lemma split_proj (e : J ⊕ K ≃ I)
    {E : I → Set α} (hE : ∀ i, MeasurableSet (E i)) :
    (((L.power J).tensor (L.power K)).map (splitLabel e α).symm).proj (univ.pi E) =
      Finset.univ.ten (fun j => L.proj (E (e (.inl j)))) *
      Finset.univ.ten (fun k => L.proj (E (e (.inr k)))) := by
  rw [proj_map _ (measurable_splitLabel_symm ..) (.univ_pi hE), splitLabel_symm_preimage_pi,
    proj_tensor _ _ (.univ_pi fun _ => hE _) (.univ_pi fun _ => hE _),
    proj_power L (fun _ => hE _), proj_power L (fun _ => hE _)]

lemma power_wordSplit (e : J ⊕ K ≃ I) :
    (L.power I).Intertwines (((L.power J).tensor (L.power K)).map (splitLabel e α).symm)
      (X.wordSplit e) := by
  refine Intertwines.of_proj_pi (X.wordSplit_on e) fun E hE => ?_
  rw [proj_power L hE, split_proj L e hE]
  exact Ob.splitTen_nat_on e (fun i => L.on_proj (E i))

lemma power_goodSplit {e : J ⊕ K ≃ I} (he : GoodSplit e) :
    (L.power I).Same (((L.power J).tensor (L.power K)).map (splitLabel e α).symm) := by
  refine Same.of_proj_pi fun E hE => ?_
  rw [proj_power L hE, split_proj L e hE, he.ten]

lemma power_wordGroup (e : J × K ≃ I) :
    (L.power I).Intertwines (((L.power K).power J).map (groupLabel e α).symm) (X.wordGroup e) := by
  refine Intertwines.of_proj_pi (X.wordGroup_on e) fun E hE => ?_
  rw [proj_power L hE, proj_map _ (measurable_groupLabel_symm ..) (.univ_pi hE),
    groupLabel_symm_preimage_pi, proj_power _ (fun _ => .univ_pi fun _ => hE _)]
  simp_rw [proj_power L (fun _ => hE _)]
  exact Ob.groupTen_nat_on e (fun i => L.on_proj (E i))

lemma Intertwines.power {L : Label X.End α} {M : Label Y.End α} {f : I → C.Arr}
    (h : ∀ i, L.Intertwines M (f i)) :
    (L.power I).Intertwines (M.power I) (Finset.univ.ten f) := by
  refine Intertwines.of_proj_pi (Arr.ten_on fun i _ => (h i).on) fun E hE => ?_
  rw [proj_power L hE, proj_power M hE,
    Arr.ten_comp_ten (fun i _ => by rw [tgt_proj, (h i).on.src]),
    Arr.ten_comp_ten (fun i _ => by rw [(h i).on.tgt, src_proj])]
  exact Finset.ten_congr' fun i _ => (h i).comm _

lemma map_power (I : Type) [Fintype I]
    {β : Type*} [MeasurableSpace β] [Nonempty β] [StandardBorelSpace β]
    {f : α → β} (hf : Measurable f) :
    (L.power I).map (fun y i => f (y i)) = (L.map f).power I := by
  have hg : Measurable (fun y : I → α => fun i => f (y i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  refine Same.eq (Same.of_proj_pi fun E hE => ?_)
  have eq : (fun y i => f (y i)) ⁻¹' (univ.pi E) = univ.pi (fun i => f ⁻¹' E i) := rfl
  rw [proj_map _ hg (.univ_pi hE), eq, proj_power L (fun i => (hE i).preimage hf), proj_power _ hE]
  exact Finset.ten_congr' fun i _ => (proj_map _ hf (hE i)).symm

end Label
end OAI.NumberTheory.BSD.RADCOM

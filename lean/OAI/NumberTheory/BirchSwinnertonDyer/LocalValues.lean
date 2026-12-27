module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACRefinements
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject
open scoped ENNReal
open ENNReal (ofReal)

namespace BSD.SharedCat

section

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {I : Type*} {Y : I → C} {X A : C}

def jointKernel (f : ∀ i, X ⟶ Y i) := ⨅ i, kernelSubobject (f i)

variable (f : ∀ i, X ⟶ Y i)

lemma le_jointKernel (S : Subobject X) :
    S ≤ jointKernel f ↔ ∀ i, S.arrow ≫ f i = 0 := by
  simp [jointKernel,le_kernel_iff]

lemma jointKernel_pre (g : A ⟶ X) :
    jointKernel (fun i => g ≫ f i) = pull g (jointKernel f) := by
  simp [jointKernel,kernel_comp,pull_iInf]

lemma jointKernel_lift [HasProduct Y] :
    kernelSubobject (Pi.lift f) = jointKernel f := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [le_kernel_iff,le_jointKernel]
  constructor
  · intro h i
    rw [← Pi.lift_comp_π f, ← Category.assoc,h,zero_comp]
  · intro h
    ext; simp [h]

lemma jointKernel_ext (hf : jointKernel f = ⊥) (g g' : A ⟶ X)
    (eq : ∀ i, g ≫ f i = g' ≫ f i) : g = g' := by
  rw [← sub_eq_zero, ← image_eq_bot_iff]
  apply le_bot_iff.mp
  rw [← hf]
  exact le_iInf fun i => image_le_kernel _ _ (by rw [Preadditive.sub_comp,eq,sub_self])

lemma jointKernel_lan :
    ∃ k : ∀ i, (jointKernel f).quot ⟶ Y i,
      jointKernel k = ⊥ ∧ ∀ i, (jointKernel f).proj ≫ k i = f i := by
  let k := fun i => cokernel.desc _ _ ((le_jointKernel f _).mp le_rfl i)
  have eq (i) : (jointKernel f).proj ≫ k i = f i := cokernel.π_desc ..
  refine ⟨k,pull_injective (jointKernel f).proj ?_,eq⟩
  rw [← jointKernel_pre, funext eq, pull_proj_bot]

lemma len_jointKernel :
    ofReal (len (jointKernel f).quot) ≤ ∑' i, ofReal (len (Y i)) := by
  let S i := kernelSubobject (f i)
  have c : Continuous (fun U : Subobject X => ofReal (len X - size U)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_size)
  rw [len_quot]
  refine le_of_tendsto' ((c.tendsto _).comp (tendsto_finset_inf S)) fun s => ?_
  refine le_trans ?_ (ENNReal.sum_le_tsum s)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => len_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.inf_insert,Finset.sum_insert h]
    have : size (S i) + rk (f i) = len X := size_kernel_add_rk _
    linarith [rk_le_len_target (f i), size_inf_add_size_sup (S i) (s.inf S),
      size_le_len (S i ⊔ s.inf S)]

lemma lift_of_jointKernel (hf : jointKernel f = ⊥)
    (l : (∑' i, ofReal (len (Y i))) ≤ ofReal (len X)) (g : ∀ i, A ⟶ Y i) :
    ∃ p : A ⟶ X, ∀ i, p ≫ f i = g i := by
  let F (i) := biprod.desc (f i) (g i)
  let lef : X ⟶ X ⊞ A := biprod.inl
  have e (i) : lef ≫ F i = f i := biprod.inl_desc _ _
  let q := (jointKernel F).proj
  let j := lef ≫ q
  have m : Mono j := kernel_eq_bot_iff.mp (by
    rw [kernel_comp,kernel_proj,← jointKernel_pre, funext e,hf])
  have := isIso_of_mono_of_len_le j
    ((ENNReal.ofReal_le_ofReal_iff (len_nonneg X)).mp ((len_jointKernel F).trans l))
  obtain ⟨k,_,h⟩ := jointKernel_lan F
  refine ⟨biprod.inr ≫ q ≫ inv j, fun i => ?_⟩
  have h' : j ≫ k i = f i := by dsimp only [j,q]; rw [Category.assoc,h,e]
  dsimp only [q]
  rw [← h',Category.assoc,Category.assoc,IsIso.inv_hom_id_assoc,h]
  exact biprod.inr_desc _ _

lemma hasProduct_of_jointKernel
    (l : (∑' i, ofReal (len (Y i))) ≤ ofReal (len (jointKernel f).quot)) :
    HasProduct Y := by
  obtain ⟨k,hk,_⟩ := jointKernel_lan f
  choose m eq using fun g : Fan Y => lift_of_jointKernel k hk l g.proj
  exact ⟨⟨Fan.mk _ k, Fan.IsLimit.mk _ m eq fun g a h =>
    jointKernel_ext k hk _ _ fun i => (h i).trans (eq g i).symm⟩⟩

lemma len_product (Y : I → C) [HasProduct Y] :
    ofReal (len (∏ᶜ Y)) = ∑' i, ofReal (len (Y i)) := by
  classical
  apply le_antisymm
  · have h := len_jointKernel (Pi.π Y)
    have e : Pi.lift (Pi.π Y) = 𝟙 _ := by ext; rw [Pi.lift_π,Category.id_comp]
    rw [← jointKernel_lift,e,kernel_eq_bot_iff.mpr (by infer_instance),len_quot,size_bot,sub_zero] at h
    exact h
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let Z := fun i : s => Y i
  let f i : ⨁ Z ⟶ Y i := if h : i ∈ s then biproduct.π Z ⟨i,h⟩ else 0
  have : Mono (Pi.lift f) := by
    constructor
    intro _ g g' e
    ext i
    have := e =≫ Pi.π Y i
    simpa [Pi.lift_π,f,i.prop] using this
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (len_le_of_mono (Pi.lift f)))
  rw [len_biproduct, ENNReal.ofReal_sum_of_nonneg (fun _ _ => len_nonneg _)]
  exact (Finset.sum_attach s _).symm.le

lemma epi_of_jointKernel [HasProduct Y]
    (l : (∑' i, ofReal (len (Y i))) ≤ ofReal (len (jointKernel f).quot)) :
    Epi (Pi.lift f) := by
  rw [← len_product] at l
  have l' := (ENNReal.ofReal_le_ofReal_iff (len_nonneg _)).mp l
  apply epi_of_len_le_rk
  refine l'.trans ?_
  rw [len_quot, ← jointKernel_lift]
  exact (sub_eq_of_eq_add' (size_kernel_add_rk _).symm).le

omit [Length C] [Length.Complete C] in
lemma hasProduct_restore (i : I) [HasProduct (fun j : {j // j ≠ i} => Y j)] :
    HasProduct Y := by
  classical
  let Z := fun j : {j // j ≠ i} => Y j
  let p j : Y i ⊞ (∏ᶜ Z) ⟶ Y j :=
    if e : j = i then biprod.fst ≫ eqToHom (congrArg Y e.symm) else biprod.snd ≫ Pi.π Z ⟨j,e⟩
  refine ⟨⟨Fan.mk _ p,Fan.IsLimit.mk _ (fun g =>
    biprod.lift (g.proj i) (Pi.lift (f := Z) fun j => g.proj j)) ?_ ?_⟩⟩
  · intro g j
    change biprod.lift _ _ ≫ p j = _
    dsimp only [p]
    split
    · subst j
      simp
    · simp
  · intro g m h
    change g.pt ⟶ Y i ⊞ ∏ᶜ Z at m
    change ∀ j, m ≫ p j = g.proj j at h
    change m = biprod.lift _ _

    ext
    · simpa [p] using h i
    rename_i j
    simpa [p,j.prop,Pi.lift_π] using h j

end

end BSD.SharedCat

namespace BSDSpec.SAC
open BSD

open CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]

variable {W : Pole ⥤ C} (h : Sections weights W)


lemma width_nn {E : Pole} (he : 0 ≤ E) : 0 ≤ weights.width E :=
  P2.Pole.width_nonneg ((poles_nonneg _).mpr he)

include h

/-- Raising B to B+E away from the drop. -/
lemma slot_iso {B x} (a : Auxiliary weights B x) (E : Pole) (he : 0 ≤ E)
    (apart : ∀ l, x.pole.val l * E.val l = 0) :
    ∃ b : Auxiliary weights (B + E) x, Nonempty (slot weights W b ≅ slot weights W a) := by
  let c : Auxiliary weights (B+a.e) x :=
    ⟨E,he,apart,by rw [map_add]; exact a.ample.trans (le_add_of_nonneg_right (width_nn he))⟩
  have eq : B + E + a.e = B + a.e + c.e := add_right_comm ..
  let b : Auxiliary weights (B+E) x :=
    ⟨a.e,a.nonneg,a.disjoint,by rw [eq]; exact c.ample⟩
  have same : slot weights W b = slot weights W c :=
    congrArg (fun A => cokernel (inc W (sub_le_self A x.nonneg))) eq
  refine ⟨b,?_⟩
  rw [same]
  let f := inc W (sub_le_self (B+a.e) x.nonneg)
  let g : _ ⟶ slot weights W c := evaluate weights W c
  have ker : kernelSubobject g = imageSubobject f := h.kernel c
  have z : f ≫ g = 0 := image_le_kernel_iff.mp ker.ge
  let m := cokernel.desc f g z
  have : Mono m := by
    apply kernel_eq_bot_iff.mp
    apply pull_injective (cokernel.π f)
    rw [← kernel_comp,cokernel.π_desc,pull_bot,ker,ker_coker]
  have := SharedCat.isIso_of_mono_of_len_le m ((h.full c).trans (h.full a).symm).le
  exact ⟨(asIso m).symm⟩

section

variable {B : Pole} {I : Type} (x : I → Drop)
    (disjoint : Pairwise fun i j => Disjoint (x i).cell.set (x j).cell.set)
    (a : ∀ i, Auxiliary weights B (x i))

lemma total_value :
    (∑' i, ofReal (SharedCat.len (slot weights W (a i)))) = ∑' i, ofReal (weights.width (x i).pole) :=
  tsum_congr (fun i => congrArg ofReal (h.full (a i)))

include disjoint

lemma high_product (high : (∑' i, ofReal (weights.width (x i).pole)) ≤ ofReal (weights.width B)) :
    let Y := fun i => slot weights W (a i)
    HasProduct Y ∧ ∀ [HasProduct Y], Epi (Pi.lift (f := Y) (fun i => evaluate weights W (a i))) := by
  intro Y
  let f : ∀ i, W.obj B ⟶ Y i := fun i => evaluate weights W (a i)
  have l : (∑' i, ofReal (SharedCat.len (Y i))) ≤
      ofReal (SharedCat.len (SharedCat.jointKernel f).quot) := by
    refine (total_value h x a).le.trans (le_trans ?_ (h.common_kernel B x disjoint a).ge)
    rw [h.length]
    exact le_min (high.trans (ENNReal.ofReal_le_ofReal (le_max_left ..))) le_rfl
  exact ⟨SharedCat.hasProduct_of_jointKernel f l, SharedCat.epi_of_jointKernel f l⟩

lemma has_product (ht : (∑' i, ofReal (weights.width (x i).pole)) < ⊤) :
    HasProduct (fun i => slot weights W (a i)) := by
  let w i := weights.width (x i).pole
  let u := ∑' i, ofReal (w i)
  by_cases pos : ∃ i, 0 < w i
  swap
  · refine (high_product h x disjoint a ?_).1
    push Not at pos
    have : u = 0 := ENNReal.tsum_eq_zero.mpr fun i => ENNReal.ofReal_of_nonpos (pos i)
    exact this.le.trans bot_le
  obtain ⟨i,hi⟩ := pos
  let r := (u.toReal + |weights.width B|) / w i
  let E := r • (x i).pole
  have he : 0 ≤ E := by
    have hr : 0 ≤ r := div_nonneg (by positivity) hi.le
    exact fun l => mul_nonneg hr ((x i).nonneg l)
  have high : u ≤ ofReal (weights.width (B+E)) := by
    refine (ENNReal.ofReal_toReal (a := u) ht.ne).ge.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [map_add,map_smul]
    change u.toReal ≤ _ + r * w i
    rw [div_mul_cancel₀ _ hi.ne']
    linarith [neg_le_abs (weights.width B)]
  let J := {j // j ≠ i}
  have apart (j : J) (l) : (x j).pole.val l * E.val l = 0 := by
    change _ * (r * (x i).pole.val l) = 0
    rw [mul_left_comm,(poles_apart ..).mp (drop_disjoint (disjoint j.prop)) l,mul_zero]
  choose b hb using fun j : J => slot_iso h (a j) E he (apart j)
  have : HasProduct (fun j => slot weights W (b j)) :=
    (high_product h (fun j : J => x j) (fun _ _ e => disjoint (Subtype.val_injective.ne e)) b
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun i => ofReal (w i))).trans high)).1
  have : HasProduct (fun j : J => slot weights W (a j)) :=
    hasLimit_of_iso (F := Discrete.functor (fun j => slot weights W (b j)))
      (Discrete.natIso (fun j => (hb j.as).some))
  exact SharedCat.hasProduct_restore i

end

theorem localValues : LocalValues weights W := by
  intro B I x disjoint a u Y
  have len [HasProduct Y] : ofReal (SharedCat.len (∏ᶜ Y)) = u :=
    (SharedCat.len_product Y).trans (total_value h x a)
  refine ⟨⟨fun _ => ?_,has_product h x disjoint a⟩,?_⟩
  · rw [← len]
    exact ENNReal.ofReal_lt_top
  · intro _
    exact ⟨len,fun high => (high_product h x disjoint a high).2⟩

end BSDSpec.SAC

end OAI.NumberTheory.BirchSwinnertonDyer

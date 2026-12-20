module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Joint
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical


namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
  {X Y Z W : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
  (L : Label X.End α)


variable [Nonempty β] [StandardBorelSpace α] [StandardBorelSpace β]
  (M : Label Y.End β)

@[simp] lemma fst_tensor : (L.tensor M).fst = L.tensorRight Y :=
  fst_pair (L.commutes_cylinders M)

@[simp] lemma snd_tensor : (L.tensor M).snd = M.tensorLeft X :=
  snd_pair (L.commutes_cylinders M)

lemma proj_tensor {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.tensor M).proj (s ×ˢ t) = L.proj s * M.proj t := by
  rw [proj_prod _ hs ht, fst_tensor, snd_tensor, proj_tensorRight, proj_tensorLeft,
    ← Arr.comp_mul_comp (by wt) (by wt)]
  simp

lemma cut_tensor {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.tensor M).cut (s ×ˢ t) = L.cut s * M.cut t := by
  rw [cut, proj_tensor _ _ hs ht, Arr.im_mul]
  rfl

lemma law_tensor : (L.tensor M).law = L.law.prod M.law := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [law_apply _ (hs.prod ht), L.law_apply hs, M.law_apply ht, rr_event, rr_event, rr_event,
    proj_tensor _ _ hs ht, Arr.len_mul, ENNReal.ofReal_mul (Arr.len_nonneg _)]

variable {L M}

lemma Stable.tensor {U V} (h : L.Stable U) (k : M.Stable V) :
    (L.tensor M).Stable (U*V) := by
  apply stable_prod
  · rw [fst_tensor]; exact h.tensorRight k.le_full
  · rw [snd_tensor]; exact k.tensorLeft h.le_full

lemma Intertwines.tensor {L' : Label Z.End α} {M' : Label W.End β}
    {f g} (h : L.Intertwines L' f) (k : M.Intertwines M' g) :
    (L.tensor M).Intertwines (L'.tensor M') (f*g) := by
  apply intertwines_prod
  · rw [fst_tensor, fst_tensor]; exact h.tensorRight k.on
  · rw [snd_tensor, snd_tensor]; exact k.tensorLeft h.on

variable {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] [Nonempty γ] [Nonempty δ]

lemma map_tensor (L : Label X.End α) (M : Label Y.End β)
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (L.tensor M).map (Prod.map f g) = (L.map f).tensor (M.map g) := by
  rw [tensor, map_prodMap_pair (L.commutes_cylinders M) hf hg,
    map_tensorRight _ _ hf, map_tensorLeft _ _ hg]
  rfl

variable (L M)

lemma swap_tensor :
    (L.tensor M).Intertwines ((M.tensor L).map Prod.swap) (X.swap Y) := by
  have e₁ : ((M.tensor L).map Prod.swap).fst = L.tensorLeft Y :=
    ((M.tensor L).map_map measurable_fst measurable_swap).trans (snd_tensor _ _)
  have e₂ : ((M.tensor L).map Prod.swap).snd = M.tensorRight X :=
    ((M.tensor L).map_map measurable_snd measurable_swap).trans (fst_tensor _ _)
  apply intertwines_prod
  · rw [fst_tensor, e₁]; exact L.swap_tensorRight Y
  · rw [snd_tensor, e₂]; exact M.swap_tensorLeft X

lemma Commutes.tensor [StandardBorelSpace γ] [StandardBorelSpace δ]
    {L : Label X.End α} {M : Label Y.End β}
    {L' : Label X.End γ} {M' : Label Y.End δ}
    (h : L.Commutes L') (k : M.Commutes M') :
    (L.tensor M).Commutes (L'.tensor M') := by
  refine commutes_prod (.symm (commutes_prod ?_ ?_)) (.symm (commutes_prod ?_ ?_))
  · simpa using h.symm.tensorRight Y
  · simpa using L'.commutes_cylinders M
  · simpa using (L.commutes_cylinders M').symm
  · simpa using k.symm.tensorLeft X

lemma tensor_const (x : α) (y : β) :
    (const X.End x).tensor (const Y.End y) = const (X*Y).End (x,y) := by
  apply ext_prod
  · rw [fst_tensor, const_tensorRight, fst, const_map measurable_fst]
  · rw [snd_tensor, const_tensorLeft, snd, const_map measurable_snd]

omit [C.Tensor] [C.Rectangle] [C.ProductLength] [Nonempty α] [Nonempty β]
  [StandardBorelSpace α] [StandardBorelSpace β] in
private lemma same_prod {J : Label X.End (α × β)} {K : Label Y.End (α × β)}
    (h : J.fst.Same K.fst) (k : J.snd.Same K.snd) : J.Same K := by
  cases h.obj
  exact .of_eq (ext_prod h.eq k.eq)

lemma tensor_assoc [StandardBorelSpace γ] (N : Label Z.End γ) :
    (((L.tensor M).tensor N).map MeasurableEquiv.prodAssoc).Same (L.tensor (M.tensor N)) := by
  let J := (L.tensor M).tensor N
  let J' := J.map MeasurableEquiv.prodAssoc
  have e₁ : J'.fst = J.fst.fst :=
    (J.map_map measurable_fst (MeasurableEquiv.measurable _)).trans
      (J.map_map measurable_fst measurable_fst).symm
  apply same_prod
  · rw [show ((J.map MeasurableEquiv.prodAssoc)).fst = _ from e₁]
    unfold J
    rw [fst_tensor, fst_tensor, fst, map_tensorRight _ _ measurable_fst,
      ← fst, fst_tensor]
    exact L.tensorRight_mul _ _
  · rw [snd_tensor]
    apply same_prod
    · have e : J'.snd.fst = J.fst.snd := by
        unfold fst snd J'
        rw [map_map _ measurable_snd (MeasurableEquiv.measurable _),
          map_map _ measurable_fst (measurable_snd.comp (MeasurableEquiv.measurable _)),
          map_map _ measurable_snd measurable_fst]
        rfl
      change J'.snd.fst.Same _
      rw [e]
      unfold J
      rw [fst_tensor, fst, map_tensorLeft _ _ measurable_fst, ← fst, fst_tensor,
        snd, map_tensorRight _ _ measurable_snd, ← snd, snd_tensor]
      exact M.tensorLeft_tensorRight _ _
    · have e : J'.snd.snd = J.snd := by
        unfold snd J'
        rw [map_map _ measurable_snd (MeasurableEquiv.measurable _),
          map_map _ measurable_snd (measurable_snd.comp (MeasurableEquiv.measurable _))]
        rfl
      change J'.snd.snd.Same _
      rw [e]
      unfold J
      rw [snd_tensor, snd, map_tensorLeft _ _ measurable_snd, ← snd, snd_tensor]
      exact (N.tensorLeft_mul _ _).symm

end Label
end OAI.NumberTheory.BSD.RADCOM

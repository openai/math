module
public import OAI.NumberTheory.BSD.C09.Chart.SubquotSpan
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
public import OAI.NumberTheory.BSD.Cat.TensPiBasic
public import OAI.NumberTheory.BSD.Cat.NaryBasic
public import OAI.NumberTheory.BSD.Cat.NExact

@[expose] public noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

variable {C : Stage} [C.Tensor] [C.TensorFlat]

section Binary
variable {A B D X Y Z : C.Obj}
variable (q : A.Subquot X) (r : B.Subquot Y)

def tens : (A ⊗ₒ B).Subquot (X ⊗ₒ Y) :=
  ofSpan (q.incl ⊗ₕ r.incl) (q.proj ⊗ₕ r.proj)
    (Hom.tens_injective q.incl_injective r.incl_injective)
    (Hom.tens_surjective q.proj_surjective r.proj_surjective)

theorem span_tens :
    (q.tens r).Span (q.incl ⊗ₕ r.incl) (q.proj ⊗ₕ r.proj) :=
  span_ofSpan ..

/-- Arbitrary presentations may be used to form the tensor. -/
theorem Span.tens {q : A.Subquot X} {r : B.Subquot Y}
    {i : D ⟶ₒ A} {p : D ⟶ₒ X} {j : Z ⟶ₒ B} {s : Z ⟶ₒ Y}
    (h : q.Span i p) (k : r.Span j s) :
    (q.tens r).Span (i ⊗ₕ j) (p ⊗ₕ s) := by
  apply (q.span_tens r).of_iso ((h.iso q.canonical).tens (k.iso r.canonical))
  · rw [Iso.tens_hom, Hom.tens_comp_tens, h.iso_incl, k.iso_incl]
  · rw [Iso.tens_hom, Hom.tens_comp_tens, h.iso_proj, k.iso_proj]

/-! ### Cuts -/

theorem tens_pull_top : (q.tens r).pull ⊤ = q.pull ⊤ ⊗ₛ r.pull ⊤ := by
  rw [(q.span_tens r).pull_top, Hom.range_tens, q.canonical.pull_top, r.canonical.pull_top]

theorem pull_cross' (U : X.Cut) (V : Y.Cut) :
    (q.tens r).pull (U.cross V) =
      q.pull ⊤ ⊗ₛ r.pull ⊤ ⊓ (q.pull U).cross (r.pull V) := by
  rw [(q.span_tens r).pull, Hom.comap_cross, Hom.map_cross,
    q.canonical.pull_top, r.canonical.pull_top]
  rfl

theorem pull_cross (U : X.Cut) (V : Y.Cut) :
    (q.tens r).pull (U.cross V) = q.pull U ⊗ₛ r.pull ⊤ ⊔ q.pull ⊤ ⊗ₛ r.pull V := by
  rw [pull_cross', Cut.tens_inf_cross, inf_eq_right.mpr (q.pull_mono le_top),
    inf_eq_right.mpr (r.pull_mono le_top)]

theorem tens_pull_bot :
    (q.tens r).pull ⊥ = q.pull ⊥ ⊗ₛ r.pull ⊤ ⊔ q.pull ⊤ ⊗ₛ r.pull ⊥ := by
  simpa using q.pull_cross r ⊥ ⊥

theorem pull_tens (U : X.Cut) (V : Y.Cut) :
    (q.tens r).pull (U ⊗ₛ V) = (q.tens r).pull ⊥ ⊔ q.pull U ⊗ₛ r.pull V := by
  rw [(q.span_tens r).pull, Hom.comap_tens, Hom.map_sup, Hom.map_tens,
      (q.span_tens r).pull_bot, Hom.ker_tens]
  rfl

theorem part_tens (U : A.Cut) (V : B.Cut) :
    (q.tens r).part (U ⊗ₛ V) = q.part U ⊗ₛ r.part V := by
  rw [(q.span_tens r).part,
    Hom.comap_tens_of_injective q.incl_injective r.incl_injective, Hom.map_tens]
  rfl

theorem part_cross (U : A.Cut) (V : B.Cut) :
    (q.tens r).part (U.cross V) = (q.part U).cross (r.part V) := by
  rw [(q.span_tens r).part, Hom.comap_cross, Hom.map_cross,
    Hom.range_eq_top.mpr q.proj_surjective, Hom.range_eq_top.mpr r.proj_surjective,
    Cut.top_tens_top, top_inf_eq]
  rfl

/-! ### Functoriality -/

theorem refl_tens (A B : C.Obj) :
    (refl A).tens (refl B) = refl (A ⊗ₒ B) := by
  have h := (span_refl A).tens (span_refl B)
  rw [id_tens_id] at h
  exact h.unique (span_refl _)

section
variable {q r} {A' B' X' Y' : C.Obj} {q' : A'.Subquot X'} {r' : B'.Subquot Y'}

theorem Sq.tens {f : A ⟶ₒ A'} {g : X ⟶ₒ X'} {f' : B ⟶ₒ B'} {g' : Y ⟶ₒ Y'}
    (h : q.Sq q' f g) (k : r.Sq r' f' g') :
    (q.tens r).Sq (q'.tens r') (f ⊗ₕ f') (g ⊗ₕ g') := by
  obtain ⟨m,hf,hg⟩ := q.canonical.exists_sq q'.canonical h
  obtain ⟨n,hf',hg'⟩ := r.canonical.exists_sq r'.canonical k
  exact (q.span_tens r).sq (q'.span_tens r') (m ⊗ₕ n) (hf.tens hf') (hg.tens hg')

theorem SqIso.tens {f : A ≅ₒ A'} {g : X ≅ₒ X'} {f' : B ≅ₒ B'} {g' : Y ≅ₒ Y'}
    (h : q.SqIso q' f g) (k : r.SqIso r' f' g') :
    (q.tens r).SqIso (q'.tens r') (f.tens f') (g.tens g') := by
  obtain ⟨m,hf,hg⟩ := q.canonical.exists_sqIso q'.canonical h
  obtain ⟨n,hf',hg'⟩ := r.canonical.exists_sqIso r'.canonical k
  exact (q.span_tens r).sqIso (q'.span_tens r') (m.tens n) (hf.tens hf') (hg.tens hg')
end

variable (s : D.Subquot Z)

theorem sqIso_assoc :
    ((q.tens r).tens s).SqIso (q.tens (r.tens s)) (assoc A B D) (assoc X Y Z) :=
  ((q.span_tens r).tens s.canonical).sqIso (q.canonical.tens (r.span_tens s))
    (assoc ..) (assoc_sq ..).flip (assoc_sq ..).flip

theorem sqIso_braid :
    (q.tens r).SqIso (r.tens q) (braid A B) (braid X Y) :=
  (q.span_tens r).sqIso (r.span_tens q)
    (braid ..) (braid_sq ..).flip (braid_sq ..).flip

theorem sqIso_unitLeft :
    ((refl C.unit).tens q).SqIso q (unitLeft A) (unitLeft X) :=
  ((span_refl _).tens q.canonical).sqIso q.canonical
    (unitLeft _) (unitLeft_sq _).flip (unitLeft_sq _).flip

theorem sqIso_unitRight :
    (q.tens (refl C.unit)).SqIso q (unitRight A) (unitRight X) :=
  (q.canonical.tens (span_refl _)).sqIso q.canonical
    (unitRight _) (unitRight_sq _).flip (unitRight_sq _).flip

theorem sqIso_prodTens :
    ((q.prod r).tens s).SqIso ((q.tens s).prod (r.tens s)) (prodTens A B D) (prodTens X Y Z) :=
  ((q.canonical.prod r.canonical).tens s.canonical).sqIso
    ((q.span_tens s).prod (r.span_tens s))
    (prodTens ..) (prodTens_sq ..).flip (prodTens_sq ..).flip

theorem sqIso_tensProd :
    (q.tens (r.prod s)).SqIso ((q.tens r).prod (q.tens s)) (tensProd A B D) (tensProd X Y Z) :=
  (q.canonical.tens (r.canonical.prod s.canonical)).sqIso
    ((q.span_tens r).prod (q.span_tens s))
    (tensProd ..) (tensProd_sq ..).flip (tensProd_sq ..).flip

variable {ι : Type} [Finite ι] {M N : ι → C.Obj}

theorem sqIso_piTens (p : ∀ i, (M i).Subquot (N i)) (q : A.Subquot X) :
    ((pi p).tens q).SqIso (pi fun i => (p i).tens q) (piTens M A) (piTens N X) :=
  ((Span.pi fun i => (p i).canonical).tens q.canonical).sqIso
    (Span.pi fun i => (p i).span_tens q)
    (piTens ..) (piTens_sq ..).flip (piTens_sq ..).flip

theorem sqIso_tensPi (q : A.Subquot X) (p : ∀ i, (M i).Subquot (N i)) :
    (q.tens (pi p)).SqIso (pi fun i => q.tens (p i)) (tensPi A M) (tensPi X N) :=
  (q.canonical.tens (Span.pi fun i => (p i).canonical)).sqIso
    (Span.pi fun i => q.span_tens (p i))
    (tensPi ..) (tensPi_sq ..).flip (tensPi_sq ..).flip

end Binary

/-! ## N-ary -/
variable {ι : Type*} [Finite ι]

section
variable {A X : ι → C.Obj} (q : ∀ i, (A i).Subquot (X i))

def tensor : (Obj.tensor A).Subquot (Obj.tensor X) :=
  ofSpan (Hom.tensor fun i => (q i).incl) (Hom.tensor fun i => (q i).proj)
    (Hom.tensor_injective fun i => (q i).incl_injective)
    (Hom.tensor_surjective fun i => (q i).proj_surjective)

theorem span_tensor :
    (tensor q).Span (Hom.tensor fun i => (q i).incl) (Hom.tensor fun i => (q i).proj) :=
  span_ofSpan ..

variable {q}

theorem Span.tensor {Z : ι → C.Obj}
    {j : ∀ i, Z i ⟶ₒ A i} {p : ∀ i, Z i ⟶ₒ X i}
    (h : ∀ i, (q i).Span (j i) (p i)) :
    (tensor q).Span (Hom.tensor j) (Hom.tensor p) := by
  apply (span_tensor q).of_iso (Iso.tensor fun i => (h i).iso (q i).canonical)
  · simp only [Iso.tensor_hom, Hom.tensor_comp_tensor, Span.iso_incl]
  · simp only [Iso.tensor_hom, Hom.tensor_comp_tensor, Span.iso_proj]

theorem tensor_refl (A : ι → C.Obj) :
    tensor (fun i => refl (A i)) = refl (Obj.tensor A) := by
  have h := Span.tensor fun i => span_refl (A i)
  rw [tensor_id] at h
  exact h.unique (span_refl _)

variable {B Y : ι → C.Obj} {r : ∀ i, (B i).Subquot (Y i)}

theorem Sq.tensor
    {f : ∀ i, A i ⟶ₒ B i} {g : ∀ i, X i ⟶ₒ Y i}
    (h : ∀ i, (q i).Sq (r i) (f i) (g i)) :
    (tensor q).Sq (tensor r) (Hom.tensor f) (Hom.tensor g) := by
  choose m hf hg using fun i => (q i).canonical.exists_sq (r i).canonical (h i)
  exact (span_tensor q).sq (span_tensor r) (Hom.tensor m) (.tensor hf) (.tensor hg)

theorem SqIso.tensor
    {f : ∀ i, A i ≅ₒ B i} {g : ∀ i, X i ≅ₒ Y i}
    (h : ∀ i, (q i).SqIso (r i) (f i) (g i)) :
    (tensor q).SqIso (tensor r) (Iso.tensor f) (Iso.tensor g) := by
  choose m hf hg using fun i => (q i).canonical.exists_sqIso (r i).canonical (h i)
  exact (span_tensor q).sqIso (span_tensor r) (Iso.tensor m) (.tensor hf) (.tensor hg)

variable (q r)

theorem sqIso_tensorTens :
    (tensor fun i => (q i).tens (r i)).SqIso ((tensor q).tens (tensor r))
      (tensorTens A B) (tensorTens X Y) :=
  (Span.tensor fun i => (q i).span_tens (r i)).sqIso
    ((span_tensor q).tens (span_tensor r))
    (tensorTens ..) (tensorTens_sq ..).flip (tensorTens_sq ..).flip

end

variable {κ : Type*} [Finite κ] {n : ℕ}

theorem sqIso_tensorEquiv (e : ι ≃ κ) {A X : κ → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor fun i => q (e i)).SqIso (tensor q) (tensorEquiv e A) (tensorEquiv e X) :=
  (span_tensor _).sqIso (span_tensor q)
    (tensorEquiv e fun i => (q i).span)
    (tensorEquiv_sq e fun i => (q i).incl).flip (tensorEquiv_sq e fun i => (q i).proj).flip

theorem sqIso_tensorEmpty [IsEmpty ι] {A X : ι → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso (refl C.unit) (tensorEmpty A) (tensorEmpty X) :=
  (span_tensor q).sqIso (span_refl _) (tensorEmpty _)
    (tensorEmpty_sq _).flip (tensorEmpty_sq _).flip

theorem sqIso_tensorOne [Unique ι] {A X : ι → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso (q default) (tensorOne A) (tensorOne X) :=
  (span_tensor q).sqIso (q default).canonical
    (tensorOne _) (tensorOne_sq _).flip (tensorOne_sq _).flip

theorem sqIso_tensorBool {A X : Bool → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((q false).tens (q true))
      (tensorBool A) (tensorBool X) :=
  (span_tensor q).sqIso
    ((q false).canonical.tens ((q true).canonical))
    (tensorBool _) (tensorBool_sq ..).flip (tensorBool_sq ..).flip

theorem sqIso_tensorFinTwo {A X : Fin 2 → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((q 0).tens (q 1))
      (tensorFinTwo A) (tensorFinTwo X) :=
  (span_tensor q).sqIso
    ((q 0).canonical.tens ((q 1).canonical))
    (tensorFinTwo _) (tensorFinTwo_sq ..).flip (tensorFinTwo_sq ..).flip

theorem sqIso_tensorOption {A X : Option ι → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((q none).tens (tensor fun i => q (some i)))
      (tensorOption A) (tensorOption X) :=
  (span_tensor q).sqIso
    ((q none).canonical.tens (span_tensor fun i => q (some i)))
    (tensorOption _) (tensorOption_sq ..).flip (tensorOption_sq ..).flip

theorem sqIso_tensorFinSucc {A X : Fin (n+1) → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((q 0).tens (tensor fun i : Fin n => q i.succ))
      (tensorFinSucc A) (tensorFinSucc X) :=
  (span_tensor q).sqIso
    ((q 0).canonical.tens (span_tensor fun i : Fin n => q i.succ))
    (tensorFinSucc _) (tensorFinSucc_sq ..).flip (tensorFinSucc_sq ..).flip

theorem sqIso_tensorSplit (i : ι) {A X : ι → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((q i).tens (tensor fun j : {j // j ≠ i} => q j.val))
      (tensorSplit i A) (tensorSplit i X) :=
  (span_tensor q).sqIso
    ((q i).canonical.tens (span_tensor fun j : {j // j ≠ i} => q j.val))
    (tensorSplit i _) (tensorSplit_sq ..).flip (tensorSplit_sq ..).flip

theorem sqIso_tensorSubtype (p : ι → Prop) {A X : ι → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((tensor fun i : {i // p i} => q i.val).tens (tensor fun i : {i // ¬p i} => q i.val))
      (tensorSubtype p A) (tensorSubtype p X) :=
  (span_tensor q).sqIso
    ((span_tensor fun i : {i // p i} => q i.val).tens (span_tensor fun i : {i // ¬p i} => q i.val))
    (tensorSubtype p _) (tensorSubtype_sq ..).flip (tensorSubtype_sq ..).flip

theorem sqIso_tensorSum {A X : ι ⊕ κ → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((tensor fun i => q (.inl i)).tens (tensor fun i => q (.inr i)))
      (tensorSum A) (tensorSum X) :=
  (span_tensor q).sqIso
    ((span_tensor fun i => q (.inl i)).tens (span_tensor fun i => q (.inr i)))
    (tensorSum _) (tensorSum_sq ..).flip (tensorSum_sq ..).flip

theorem sqIso_tensorProd {A X : ι × κ → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((tensor fun i : ι => tensor fun j => q (i,j)))
      (tensorProd A) (tensorProd X) :=
  (span_tensor q).sqIso
    (Span.tensor fun i : ι => span_tensor fun j => q (i,j))
    (tensorProd _) (tensorProd_sq ..).flip (tensorProd_sq ..).flip

theorem sqIso_tensorSigma {β : ι → Type*} [∀ i, Finite (β i)] {A X : Sigma β → C.Obj}
    (q : ∀ i, (A i).Subquot (X i)) :
    (tensor q).SqIso
      ((tensor fun i : ι => tensor fun j : β i => q ⟨i,j⟩))
      (tensorSigma A) (tensorSigma X) :=
  (span_tensor q).sqIso
    (Span.tensor fun i : ι => span_tensor fun j : β i => q ⟨i,j⟩)
    (tensorSigma _) (tensorSigma_sq ..).flip (tensorSigma_sq ..).flip

variable {A X : ι → C.Obj} {B Y : κ → C.Obj}
  {q : ∀ i, (A i).Subquot (X i)} {r : ∀ j, (B j).Subquot (Y j)}

theorem Sq.tensorEquiv (e : ι ≃ κ)
    {f : ∀ i, A i ⟶ₒ B (e i)} {g : ∀ i, X i ⟶ₒ Y (e i)}
    (h : ∀ i, (q i).Sq (r (e i)) (f i) (g i)) :
    (Subquot.tensor q).Sq (Subquot.tensor r) (Hom.tensorEquiv e f) (Hom.tensorEquiv e g) :=
  fun _ _ hr => (sqIso_tensorEquiv e r).hom (Sq.tensor h hr)

theorem SqIso.tensorEquiv (e : ι ≃ κ)
    {f : ∀ i, A i ≅ₒ B (e i)} {g : ∀ i, X i ≅ₒ Y (e i)}
    (h : ∀ i, (q i).SqIso (r (e i)) (f i) (g i)) :
    (Subquot.tensor q).SqIso (Subquot.tensor r) (Iso.tensorEquiv e f) (Iso.tensorEquiv e g) :=
  fun a x => (SqIso.tensor h a x).trans (sqIso_tensorEquiv e r _ _)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

module

public import OAI.NumberTheory.BSD.C05.Sep.StageFlag
public import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
public import OAI.NumberTheory.BSD.Cat.Mat.ReindexCut
public import OAI.NumberTheory.BSD.Cat.CutProd

/-!
# Flag biproduct operations

* More lemmas on `Hom.mapF`, `Iso.mapF`.
* `Flt.prod`.
* Further operations on `Flt.pi`, including reindexing and exchange.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function HeckeWeil.AR
open scoped unitInterval

variable {C : Stage} [C.Full] {X Y : C.Obj}

namespace Hom
variable {f : X ⟶ₒ Y} (hf : Surjective f)
include hf

lemma mapF_shift (x : X.Flt) (s : ℝ) :
    f.mapF (shift x s) = shift (f.mapF x) s :=
  (push_map hf).push_shift (X := X.Flt) (Y := Y.Flt) x s

lemma mapF_dil (s : ℝ) (x : X.Flt) :
    f.mapF (dil s x) = dil s (f.mapF x) :=
  (push_map hf).push_dil (X := X.Flt) (Y := Y.Flt) s x

lemma mapF_anchor (s : ℝ) :
    f.mapF (anchor s) = anchor s :=
  (push_map hf).push_anchor (X := X.Flt) (Y := Y.Flt) s

lemma mapF_ind (U : X.Cut) :
    f.mapF (ind U) = ind (f.map U) :=
  (push_map hf).push_ind (X := X.Flt) (Y := Y.Flt) U

lemma mapF_clip (x : X.Flt) (a b : ℝ) :
    f.mapF (clip x a b) = clip (f.mapF x) a b :=
  (push_map hf).push_clip (X := X.Flt) (Y := Y.Flt) x a b

lemma inCap_mapF {x : X.Flt} {a b : ℝ} (hx : InCap a b x) :
    InCap a b (f.mapF x) := by
  constructor
  · rw [← mapF_anchor hf]; exact mapF_mono hf hx.1
  · rw [← mapF_anchor hf]; exact mapF_mono hf hx.2

end Hom

namespace Hom
variable {f : Y ⟶ₒ X} (hf : Injective f)
include hf

lemma comapF_shift (x : X.Flt) (s : ℝ) :
    f.comapF (shift x s) = shift (f.comapF x) s :=
  (push_comap hf).push_shift (X := X.Flt) (Y := Y.Flt) x s

lemma comapF_dil (s : ℝ) (x : X.Flt) :
    f.comapF (dil s x) = dil s (f.comapF x) :=
  (push_comap hf).push_dil (X := X.Flt) (Y := Y.Flt) s x

lemma comapF_anchor (s : ℝ) :
    f.comapF (anchor s) = anchor s :=
  (push_comap hf).push_anchor (X := X.Flt) (Y := Y.Flt) s

lemma comapF_ind (U : X.Cut) :
    f.comapF (ind U) = ind (f.comap U) :=
  (push_comap hf).push_ind (X := X.Flt) (Y := Y.Flt) U

lemma comapF_clip (x : X.Flt) (a b : ℝ) :
    f.comapF (clip x a b) = clip (f.comapF x) a b :=
  (push_comap hf).push_clip (X := X.Flt) (Y := Y.Flt) x a b

lemma inCap_comapF {x : X.Flt} {a b : ℝ} (hx : InCap a b x) :
    InCap a b (f.comapF x) := by
  constructor
  · rw [← comapF_anchor hf]; exact comapF_mono hf hx.1
  · rw [← comapF_anchor hf]; exact comapF_mono hf hx.2

end Hom

namespace Iso
variable (f : X ≅ₒ Y)

lemma mapF_shift (x : X.Flt) (s : ℝ) :
    f.mapF (shift x s) = shift (f.mapF x) s :=
  f.embed_map.toPush.push_shift (X := X.Flt) (Y := Y.Flt) x s

lemma mapF_dil (s : ℝ) (x : X.Flt) :
    f.mapF (dil s x) = dil s (f.mapF x) :=
  f.embed_map.toPush.push_dil (X := X.Flt) (Y := Y.Flt) s x

lemma mapF_anchor (s : ℝ) :
    f.mapF (anchor s) = anchor s :=
  f.embed_map.toPush.push_anchor (X := X.Flt) (Y := Y.Flt) s

lemma mapF_ind (U : X.Cut) :
    f.mapF (ind U) = ind (f.hom.map U) :=
  f.embed_map.toPush.push_ind (X := X.Flt) (Y := Y.Flt) U

lemma mapF_clip (x : X.Flt) (a b : ℝ) :
    f.mapF (clip x a b) = clip (f.mapF x) a b :=
  f.embed_map.toPush.push_clip (X := X.Flt) (Y := Y.Flt) x a b

lemma mapF_cadd (x y : X.Flt) :
    f.mapF (cadd x y) = cadd (f.mapF x) (f.mapF y) :=
  f.embed_map.push_cadd (X := X.Flt) (Y := Y.Flt) x y

lemma mapF_chord (x y : X.Flt) (t : I) :
    f.mapF (chord x y t) = chord (f.mapF x) (f.mapF y) t :=
  f.embed_map.push_chord (X := X.Flt) (Y := Y.Flt) x y t

lemma mapF_inf (x y : X.Flt) :
    f.mapF (x ⊓ y) = f.mapF x ⊓ f.mapF y :=
  f.embed_map.push_inf (X := X.Flt) (Y := Y.Flt) x y

lemma mapF_sup (x y : X.Flt) :
    f.mapF (x ⊔ y) = f.mapF x ⊔ f.mapF y :=
  f.embed_map.push_sup (X := X.Flt) (Y := Y.Flt) x y

lemma inCap_mapF {x : X.Flt} {a b : ℝ} (hx : InCap a b x) :
    InCap a b (f.mapF x) := by
  constructor
  · rw [← f.mapF_anchor]; exact f.mapF_mono hx.1
  · rw [← f.mapF_anchor]; exact f.mapF_mono hx.2

lemma inCap_mapF_iff {x : X.Flt} {a b : ℝ} :
    InCap a b (f.mapF x) ↔ InCap a b x :=
  ⟨fun h => by simpa using f.symm.inCap_mapF h, f.inCap_mapF⟩

lemma simple_mapF_iff {x : X.Flt} : Simple (f.mapF x) ↔ Simple x :=
  ⟨fun h => by simpa using f.symm.simple_mapF h, f.simple_mapF⟩

def orderIsoF : X.Flt ≃o Y.Flt where
  toFun := f.mapF
  invFun := f.symm.mapF
  left_inv := f.symm_mapF_mapF
  right_inv := f.mapF_symm_mapF
  map_rel_iff' := f.mapF_le_mapF

lemma mapF_bijective : Bijective f.mapF := f.orderIsoF.bijective

lemma mapF_eq_iff {x : X.Flt} {y : Y.Flt} :
    f.mapF x = y ↔ x = f.symm.mapF y :=
  ⟨fun h => by rw [← h, symm_mapF_mapF], fun h => by rw [h, mapF_symm_mapF]⟩

lemma comapF_eq (y : Y.Flt) : f.hom.comapF y = f.symm.mapF y := by
  apply cut_ext
  intro t
  rw [Hom.cut_comapF f.bijective.1, cut_mapF]
  symm
  apply Iso.map_eq_of_mem
  intro a
  rw [Hom.mem_comap, Iso.hom_apply, Iso.apply_symm_apply]

@[fun_prop] lemma continuous_mapF : Continuous f.mapF := f.isometry_mapF.continuous

end Iso

variable {ι κ : Type} {A : ι → C.Obj}

namespace Flt
variable [Finite ι]

lemma pi_le_pi {x y : ∀ i, (A i).Flt} : pi x ≤ pi y ↔ ∀ i, x i ≤ y i := by
  simp only [le_iff_cut, cut_pi]
  exact ⟨fun h i t => Cut.pi_le_pi.mp (h t) i, fun h t => Cut.pi_le_pi.mpr (fun i => h i t)⟩

lemma pi_zero (A : ι → C.Obj) : pi (A := A) (fun _ => 0) = 0 := by
  apply cut_ext
  intro t
  rw [cut_pi, cut_zero]
  simp_rw [cut_zero]
  by_cases h : t ≤ 0 <;> simp [h]

lemma pi_shift (x : ∀ i, (A i).Flt) (s : ℝ) :
    pi (fun i => shift (x i) s) = shift (pi x) s := by
  apply cut_ext
  intro t
  simp only [cut_pi, cut_shift]

lemma pi_anchor (A : ι → C.Obj) (s : ℝ) :
    pi (A := A) (fun _ => anchor s) = anchor s := by
  rw [anchor, ← pi_zero A, ← pi_shift]; rfl

lemma pi_ind (U : ∀ i, (A i).Cut) :
    pi (A := A) (fun i => ind (U i)) = ind (Cut.pi U) := by
  apply cut_ext
  intro t
  rw [cut_pi, cut_ind]
  simp_rw [cut_ind]
  by_cases h : t ≤ 0
  · simp [h]
  · by_cases h' : t ≤ 1 <;> simp [h,h']

lemma pi_dil (s : ℝ) (x : ∀ i, (A i).Flt) :
    pi (fun i => dil s (x i)) = dil s (pi x) := by
  cases nonempty_fintype ι
  let X : F (parts A) := WProd.join x
  have h : (WProd.join (fun i => dil s (x i)) : F (parts A)) = dil s X := by
    apply WProd.get_ext
    intro i
    simp [X]
  simp only [pi_eq_merge, h]
  exact embed_pi.toPush.push_dil (X := F (parts A)) (Y := (C.pi A).Flt) s X

lemma pi_inf (x y : ∀ i, (A i).Flt) :
    pi (fun i => x i ⊓ y i) = pi x ⊓ pi y := by
  apply cut_ext
  intro t
  simp only [cut_pi, cut_inf]
  exact Cut.pi_inf _ _

lemma pi_sup (x y : ∀ i, (A i).Flt) :
    pi (fun i => x i ⊔ y i) = pi x ⊔ pi y := by
  apply cut_ext
  intro t
  simp only [cut_pi, cut_sup]
  exact Cut.pi_sup _ _

lemma pi_cadd (x y : ∀ i, (A i).Flt) :
    pi (fun i => cadd (x i) (y i)) = cadd (pi x) (pi y) := by
  cases nonempty_fintype ι
  let X : F (parts A) := WProd.join x
  let Y : F (parts A) := WProd.join y
  have h : (WProd.join (fun i => cadd (x i) (y i)) : F (parts A)) = cadd X Y := by
    apply WProd.get_ext
    intro i
    simp [X, Y]
  simp only [pi_eq_merge, h]
  exact embed_pi.push_cadd (X := F (parts A)) (Y := (C.pi A).Flt) X Y

lemma pi_chord (x y : ∀ i, (A i).Flt) (t : I) :
    pi (fun i => chord (x i) (y i) t) = chord (pi x) (pi y) t := by
  cases nonempty_fintype ι
  let X : F (parts A) := WProd.join x
  let Y : F (parts A) := WProd.join y
  have h : (WProd.join (fun i => chord (x i) (y i) t) : F (parts A)) = chord X Y t := by
    apply WProd.get_ext
    intro i
    simp [X, Y]
  simp only [pi_eq_merge, h]
  exact embed_pi.push_chord (X := F (parts A)) (Y := (C.pi A).Flt) X Y t

lemma pi_clip (x : ∀ i, (A i).Flt) (a b : ℝ) :
    pi (fun i => clip (x i) a b) = clip (pi x) a b := by
  rw [clip, ← pi_anchor A a, ← pi_anchor A b, ← pi_inf, ← pi_sup]
  rfl

lemma inCap_pi {x : ∀ i, (A i).Flt} {a b : ℝ} :
    InCap a b (pi x) ↔ ∀ i, InCap a b (x i) := by
  rw [InCap, ← pi_anchor A a, ← pi_anchor A b, pi_le_pi, pi_le_pi]
  exact forall_and.symm

@[fun_prop] lemma continuous_pi : Continuous (pi (A := A)) := by
  cases nonempty_fintype ι
  rw [show pi (A := A) = merge (A := A) ∘ WProd.join from funext pi_eq_merge]
  exact (embed_pi.toPush.continuous_push (X := F (parts A)) (Y := (C.pi A).Flt)).comp
    WProd.continuous_join

lemma single_pi [DecidableEq ι] (x : ∀ i, (A i).Flt) (i) :
    (single A i).comapF (pi x) = x i := by
  apply cut_ext
  intro t
  rw [Hom.cut_comapF (single_injective ..), cut_pi, Cut.single_comap_pi]

end Flt

namespace Flt

abbrev pairObj (X Y : C.Obj) : Bool → C.Obj
  | false => X
  | true => Y

def pairFlag (x : X.Flt) (y : Y.Flt) : ∀ i, (pairObj X Y i).Flt
  | false => x
  | true => y

def prod (x : X.Flt) (y : Y.Flt) : (X ×ₒ Y).Flt :=
  (piBool (pairObj X Y)).mapF (pi (pairFlag x y))

variable (x x' : X.Flt) (y y' : Y.Flt)

@[simp] lemma cut_prod (t : ℝ) :
    cut (prod x y) t = Cut.prod (cut x t) (cut y t) := by
  rw [prod, Iso.cut_mapF, cut_pi, piBool_map_pi]
  rfl

lemma simple_prod {x : X.Flt} {y : Y.Flt} (hx : Simple x) (hy : Simple y) :
    Simple (prod x y) :=
  Iso.simple_mapF _ (simple_pi (by rintro (_|_); exact hx; exact hy))

lemma prod_le_prod : prod x y ≤ prod x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [prod, prod, Iso.mapF_le_mapF, pi_le_pi, Bool.forall_bool]
  rfl

lemma inCap_prod {a b : ℝ} :
    InCap a b (prod x y) ↔ InCap a b x ∧ InCap a b y := by
  rw [prod, Iso.inCap_mapF_iff, inCap_pi, Bool.forall_bool]
  rfl

lemma len_prod :
    len (prod x y) = len x + len y := by
  rw [prod, Iso.len_mapF, len_pi, Fintype.sum_bool, add_comm]
  rfl

lemma size_sq_prod :
    size (prod x y) ^ 2 = size x ^ 2 + size y ^ 2 := by
  rw [prod, Iso.size_mapF, size_sq_pi, Fintype.sum_bool, add_comm]
  rfl

lemma pair_prod :
    pair (prod x y) (prod x' y') = pair x x' + pair y y' := by
  rw [prod, prod, Iso.pair_mapF, pair_pi, Fintype.sum_bool, add_comm]
  rfl

lemma gap_prod :
    gap (prod x y) (prod x' y') = gap x x' + gap y y' := by
  rw [prod, prod, Iso.gap_mapF, gap_pi, Fintype.sum_bool, add_comm]
  rfl

lemma dist_sq_prod :
    dist (prod x y) (prod x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [prod, prod, Iso.dist_mapF, dist_sq_pi, Fintype.sum_bool, add_comm]
  rfl

lemma prod_zero : prod (0 : X.Flt) (0 : Y.Flt) = 0 := by
  have h : pairFlag (0 : X.Flt) (0 : Y.Flt) = (fun _ => 0) := by
    funext i; cases i <;> rfl
  rw [prod, h, pi_zero, Iso.mapF_zero]

lemma prod_anchor (s : ℝ) :
    prod (anchor s : X.Flt) (anchor s : Y.Flt) = anchor s := by
  have h : pairFlag (anchor s : X.Flt) (anchor s : Y.Flt) = (fun _ => anchor s) := by
    funext i; cases i <;> rfl
  rw [prod, h, pi_anchor, Iso.mapF_anchor]

lemma prod_shift (s : ℝ) :
    prod (shift x s) (shift y s) = shift (prod x y) s := by
  unfold prod
  rw [← Iso.mapF_shift, ← pi_shift]
  apply congrArg
  apply congrArg
  funext i; cases i <;> rfl

lemma prod_dil (s : ℝ) :
    prod (dil s x) (dil s y) = dil s (prod x y) := by
  unfold prod
  rw [← Iso.mapF_dil, ← pi_dil]
  apply congrArg
  apply congrArg
  funext i; cases i <;> rfl

lemma prod_clip (a b : ℝ) :
    prod (clip x a b) (clip y a b) = clip (prod x y) a b := by
  unfold prod
  rw [← Iso.mapF_clip, ← pi_clip]
  apply congrArg
  apply congrArg
  funext i; cases i <;> rfl

lemma prod_inf :
    prod (x ⊓ x') (y ⊓ y') = (prod x y) ⊓ (prod x' y') := by
  unfold prod
  rw [← Iso.mapF_inf, ← pi_inf]
  apply congrArg
  apply congrArg
  funext i; cases i <;> rfl

lemma prod_sup :
    prod (x ⊔ x') (y ⊔ y') = (prod x y) ⊔ (prod x' y') := by
  unfold prod
  rw [← Iso.mapF_sup, ← pi_sup]
  apply congrArg
  apply congrArg
  funext i; cases i <;> rfl

lemma prod_cadd :
    prod (cadd x x') (cadd y y') = cadd (prod x y) (prod x' y') := by
  unfold prod
  rw [← Iso.mapF_cadd, ← pi_cadd]
  apply congrArg
  apply congrArg
  funext i; cases i <;> rfl

lemma prod_chord (t : I) :
    prod (chord x x' t) (chord y y' t) = chord (prod x y) (prod x' y') t := by
  unfold prod
  rw [← Iso.mapF_chord, ← pi_chord]
  apply congrArg
  apply congrArg
  funext i; cases i <;> rfl

lemma prod_ind (U : X.Cut) (V : Y.Cut) :
    prod (ind U : X.Flt) (ind V : Y.Flt) = ind (U.prod V) := by
  let P : ∀ i, (pairObj X Y i).Cut
    | false => U
    | true => V
  have h : pairFlag (ind U : X.Flt) (ind V : Y.Flt) = fun i => ind (P i) := by
    funext i; cases i <;> rfl
  rw [prod, h, pi_ind, Iso.mapF_ind, piBool_map_pi]

lemma continuous_prod : Continuous (Function.uncurry (prod (X := X) (Y := Y))) := by
  refine (Iso.continuous_mapF _).comp (continuous_pi.comp ?_)
  exact continuous_pi_iff.mpr (by rintro (_|_); exact continuous_fst; exact continuous_snd)

lemma fst_prod : (fst X Y).mapF (prod x y) = x := by
  apply cut_ext
  intro t
  rw [Hom.cut_mapF fst_surjective, cut_prod, fst_map_prod]

lemma snd_prod : (snd X Y).mapF (prod x y) = y := by
  apply cut_ext
  intro t
  rw [Hom.cut_mapF snd_surjective, cut_prod, snd_map_prod]

end Flt

/-! ### Reindexing -/

lemma piBool_mapF_pi {A : Bool → C.Obj} (U : ∀ i, (A i).Flt) :
    (piBool A).mapF (Flt.pi U) = (U false).prod (U true) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi, Flt.cut_prod]
  exact piBool_map_pi ..

lemma piOne_mapF_pi [Unique ι] {A : ι → C.Obj} (U : ∀ i, (A i).Flt) :
    (piOne A).mapF (Flt.pi U) = U default := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact piOne_map_pi ..

variable [Finite ι] [Finite κ] {B : κ → C.Obj}

lemma Iso.pi_mapF_pi {B : ι → C.Obj} (e : ∀ i, A i ≅ₒ B i) (U : ∀ i, (A i).Flt) :
    (Iso.pi e).mapF (Flt.pi U) = Flt.pi (fun i => (e i).mapF (U i)) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact Iso.pi_map_pi ..

lemma piEquiv_mapF_pi (e : ι ≃ κ) (U : ∀ j, (B j).Flt) :
    (piEquiv e B).mapF (Flt.pi (fun i => U (e i))) = Flt.pi U := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact piEquiv_map_pi e (fun j => cut (U j) t)

lemma Iso.piEquiv_mapF_pi (e : ι ≃ κ) (f : ∀ i, A i ≅ₒ B (e i))
    (U : ∀ i, (A i).Flt) (V : ∀ j, (B j).Flt)
    (h : ∀ i, (f i).mapF (U i) = V (e i)) :
    (piEquiv e f).mapF (Flt.pi U) = Flt.pi V := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  apply Iso.piEquiv_map_pi
  intro i
  rw [← Iso.cut_mapF, h]

lemma copiesEquiv_mapF_pi (e : ι ≃ κ) (U : ι → X.Flt) :
    (copiesEquiv e X).mapF (Flt.pi U) = Flt.pi (fun j => U (e.symm j)) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact copiesEquiv_map_pi ..

lemma piProd_mapF_pi {A : ι × κ → C.Obj} (U : ∀ i, (A i).Flt) :
    (piProd A).mapF (Flt.pi U) = Flt.pi (fun i => Flt.pi (fun j => U (i,j))) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact piProd_map_pi ..

lemma piSigma_mapF_pi {K : ι → Type} [∀ i, Finite (K i)]
    {A : Sigma K → C.Obj} (U : ∀ i, (A i).Flt) :
    (piSigma A).mapF (Flt.pi U) = Flt.pi (fun i => Flt.pi (fun j => U ⟨i,j⟩)) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact piSigma_map_pi ..

lemma piSum_mapF_pi {A : ι ⊕ κ → C.Obj} (U : ∀ i, (A i).Flt) :
    (piSum A).mapF (Flt.pi U) =
      (Flt.pi (fun i => U (.inl i))).prod (Flt.pi (fun j => U (.inr j))) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi, Flt.cut_prod]
  exact piSum_map_pi ..

lemma piFiber_mapF_pi (p : ι → κ) (U : ∀ i, (A i).Flt) :
    (piFiber p A).mapF (Flt.pi U) =
      Flt.pi (fun j => Flt.pi (fun i : {i // p i = j} => U i)) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact piFiber_map_pi ..

lemma piSet_mapF_pi (s : Set ι) (U : ∀ i, (A i).Flt) :
    (piSet s A).mapF (Flt.pi U) =
      (Flt.pi (fun i : s => U i)).prod (Flt.pi (fun j : ↥(sᶜ) => U j)) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi, Flt.cut_prod]
  exact piSet_map_pi ..

lemma piSwap_mapF_pi {A : ι → κ → C.Obj} (U : ∀ i j, (A i j).Flt) :
    (piSwap A).mapF (Flt.pi (fun i => Flt.pi (U i))) =
      Flt.pi (fun j => Flt.pi (fun i => U i j)) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi]
  exact piSwap_map_pi ..

lemma piProdPi_mapF_pi {B : ι → C.Obj} (U : ∀ i, (A i).Flt) (V : ∀ i, (B i).Flt) :
    (piProdPi A B).mapF (Flt.pi (fun i => (U i).prod (V i))) =
      (Flt.pi U).prod (Flt.pi V) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, Flt.cut_pi, Flt.cut_prod]
  exact piProdPi_map_pi ..

lemma piPull_mapF_pi {p : ι → κ} (hp : Injective p) (U : ∀ j, (B j).Flt) :
    (piPull p B).mapF (Flt.pi U) = Flt.pi (fun i => U (p i)) := by
  apply cut_ext
  intro t
  rw [Hom.cut_mapF (piPull_surjective hp), Flt.cut_pi, Flt.cut_pi]
  exact piPull_map_pi hp _

lemma piPull_comapF_pi {p : ι → κ} (hp : Surjective p) (U : ∀ j, (B j).Flt) :
    (piPull p B).comapF (Flt.pi (fun i => U (p i))) = Flt.pi U := by
  apply cut_ext
  intro t
  rw [Hom.cut_comapF (piPull_injective hp), Flt.cut_pi, Flt.cut_pi]
  exact piPull_comap_pi hp (fun j => cut (U j) t)

namespace Hom
variable {B : ι → C.Obj} {f : ∀ i, A i ⟶ₒ B i}

lemma piMap_mapF_pi (hf : ∀ i, Surjective (f i)) (U : ∀ i, (A i).Flt) :
    (piMap f).mapF (Flt.pi U) = Flt.pi (fun i => (f i).mapF (U i)) := by
  apply cut_ext
  intro t
  rw [cut_mapF (surjective_piMap hf), Flt.cut_pi, Flt.cut_pi, Cut.piMap_map_pi]
  congr 1
  funext i
  exact (cut_mapF (hf i) _ _).symm

lemma piMap_comapF_pi (hf : ∀ i, Injective (f i)) (U : ∀ i, (B i).Flt) :
    (piMap f).comapF (Flt.pi U) = Flt.pi (fun i => (f i).comapF (U i)) := by
  apply cut_ext
  intro t
  rw [cut_comapF (injective_piMap hf), Flt.cut_pi, Flt.cut_pi, Cut.piMap_comap_pi]
  congr 1
  funext i
  exact (cut_comapF (hf i) _ _).symm

variable {X' Y' : C.Obj}

lemma prodMap_mapF_prod {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hf : Surjective f) (hg : Surjective g) (x : X.Flt) (y : Y.Flt) :
    (f.prodMap g).mapF (x.prod y) = (f.mapF x).prod (g.mapF y) := by
  have h : Surjective (f.prodMap g) := hf.prodMap hg
  apply cut_ext
  intro t
  rw [cut_mapF h, Flt.cut_prod, Flt.cut_prod, Cut.prodMap_map_prod, cut_mapF hf, cut_mapF hg]

lemma prodMap_comapF_prod {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hf : Injective f) (hg : Injective g) (x : X'.Flt) (y : Y'.Flt) :
    (f.prodMap g).comapF (x.prod y) = (f.comapF x).prod (g.comapF y) := by
  have h : Injective (f.prodMap g) := hf.prodMap hg
  apply cut_ext
  intro t
  rw [cut_comapF h, Flt.cut_prod, Flt.cut_prod, Cut.prodMap_comap_prod,
    cut_comapF hf, cut_comapF hg]

end Hom

lemma Iso.prod_mapF_prod {X' Y' : C.Obj} (f : X ≅ₒ X') (g : Y ≅ₒ Y')
    (x : X.Flt) (y : Y.Flt) :
    (f.prod g).mapF (x.prod y) = (f.mapF x).prod (g.mapF y) :=
  Hom.prodMap_mapF_prod f.bijective.2 g.bijective.2 x y

lemma Flt.inl_prod (x : X.Flt) (y : Y.Flt) :
    (inl X Y).comapF (x.prod y) = x := by
  have h : Injective (inl X Y) := fun _ _ e => congrArg Prod.fst e
  apply cut_ext
  intro t
  rw [Hom.cut_comapF h, Flt.cut_prod, Cut.inl_comap_prod]

lemma Flt.inr_prod (x : X.Flt) (y : Y.Flt) :
    (inr X Y).comapF (x.prod y) = y := by
  have h : Injective (inr X Y) := fun _ _ e => congrArg Prod.snd e
  apply cut_ext
  intro t
  rw [Hom.cut_comapF h, Flt.cut_prod, Cut.inr_comap_prod]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

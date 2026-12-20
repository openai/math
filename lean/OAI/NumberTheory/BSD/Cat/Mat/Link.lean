module

public import OAI.NumberTheory.BSD.Cat.LinkCut
public import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
public import OAI.NumberTheory.BSD.Cat.Mat.Mask
public import OAI.NumberTheory.BSD.Cat.Mat.Reindex
public import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Link transport of matrices, sectors, and reindexings

See also `CopowerTensor` for copowers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj

variable {C D : Stage} {F : AddFun C D}
variable {W X Y Z : C.Obj} {w x y z : D.Obj}
variable {k : F.Link W w} {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}

lemma rel_from_prod {f : (X ×ₒ Y) ⟶ₒ Z} {f' : (x ×ₒ y) ⟶ₒ z}
    (hl : l.relHom n (f ∘ₒ inl X Y) (f' ∘ₒ inl x y))
    (hr : m.relHom n (f ∘ₒ inr X Y) (f' ∘ₒ inr x y)) :
    (l.prod m).relHom n f f' :=
  Hom.prod_coext
    ((((l.prod m).rel_map n f).comp (l.rel_inl m)).unique hl)
    ((((l.prod m).rel_map n f).comp (l.rel_inr m)).unique hr)

@[xfer] lemma relIso.prod {f : X ≅ₒ Y} {f' : x ≅ₒ y} {g : W ≅ₒ Z} {g' : w ≅ₒ z}
    (hf : l.relIso m f f') (hg : k.relIso n g g') :
    (l.prod k).relIso (m.prod n) (f.prod g) (f'.prod g') :=
  hf.hom.prodMap hg.hom

@[xfer] lemma relHom.desc {f : X ⟶ₒ Z} {f' : x ⟶ₒ z} {g : Y ⟶ₒ Z} {g' : y ⟶ₒ z}
    (hf : l.relHom n f f') (hg : m.relHom n g g') :
    (l.prod m).relHom n (f.desc g) (f'.desc g') := by
  apply rel_from_prod
  · simpa using hf
  · simpa using hg

@[xfer] abbrev copies (l : F.Link X x) (ι : Type) [Finite ι] :
    F.Link (C.copies ι X) (D.copies ι x) :=
  pi (fun _ => l)

variable {ι κ : Type}
variable {A : ι → C.Obj} {a : ι → D.Obj}
variable {s : ∀ i, F.Link (A i) (a i)}

section
variable [Finite ι]

lemma rel_from_pi [DecidableEq ι] {f : C.pi A ⟶ₒ X} {f' : D.pi a ⟶ₒ x}
    (h : ∀ i, (s i).relHom l (f ∘ₒ single A i) (f' ∘ₒ single a i)) :
    (pi s).relHom l f f' :=
  Hom.pi_coext fun i =>
    (((pi s).rel_map l f).comp (rel_single s i)).unique (h i)

@[xfer] lemma rel_descPi {f : ∀ i, A i ⟶ₒ X} {f' : ∀ i, a i ⟶ₒ x}
    (h : ∀ i, (s i).relHom l (f i) (f' i)) :
    (pi s).relHom l (.descPi f) (.descPi f') := by
  classical
  apply rel_from_pi
  intro i
  simpa using h i

@[xfer] lemma rel_piIso {B : ι → C.Obj} {b : ι → D.Obj}
    {t : ∀ i, F.Link (B i) (b i)}
    {e : ∀ i, A i ≅ₒ B i} {e' : ∀ i, a i ≅ₒ b i}
    (h : ∀ i, (s i).relIso (t i) (e i) (e' i)) :
    (pi s).relIso (pi t) (.pi e) (.pi e') :=
  rel_piMap fun i => (h i).hom

end

variable {B : κ → C.Obj} {b : κ → D.Obj}
variable {t : ∀ i, F.Link (B i) (b i)}

section
variable [Finite ι] [Finite κ]

@[xfer] lemma rel_matrix {f : ∀ i j, A j ⟶ₒ B i} {f' : ∀ i j, a j ⟶ₒ b i}
    (h : ∀ i j, (s j).relHom (t i) (f i j) (f' i j)) :
    (pi s).relHom (pi t) (.matrix f) (.matrix f') :=
  rel_pi fun i => rel_descPi (h i)

@[xfer] lemma relHom.entry {f : C.pi A ⟶ₒ C.pi B} {f' : D.pi a ⟶ₒ D.pi b}
    (h : (pi s).relHom (pi t) f f') (i : κ) (j : ι) :
    (s j).relHom (t i) (f.entry i j) (f'.entry i j) := by
  classical
  exact (rel_eval t i).comp (h.comp (rel_single s j))

lemma rel_iff_entry {f : C.pi A ⟶ₒ C.pi B} {f' : D.pi a ⟶ₒ D.pi b} :
    (pi s).relHom (pi t) f f' ↔ ∀ i j, (s j).relHom (t i) (f.entry i j) (f'.entry i j) :=
  ⟨fun h => h.entry, fun h => by simpa using rel_matrix h⟩

lemma entry_map (s : ∀ i, F.Link (A i) (a i)) (t : ∀ i, F.Link (B i) (b i))
    (f : C.pi A ⟶ₒ C.pi B) (i : κ) (j : ι) :
    ((pi s).map (pi t) f).entry i j = (s j).map (t i) (f.entry i j) :=
  (((pi s).rel_map (pi t) f).entry i j).eq.symm

end

section
variable {K : Type*} [Semiring K]
variable {ρ : K →+* X.End} {σ : K →+* x.End}

@[xfer] lemma rel_objMatrix [Finite ι] [Finite κ] (M : Matrix κ ι K)
    (h : ∀ r, l.relHom l (ρ r) (σ r)) :
    (l.copies ι).relHom (l.copies κ) (X.matrix ρ M) (x.matrix σ M) :=
  rel_matrix fun i j => h (M i j)

@[xfer] lemma rel_matrixIso [Fintype ι] [DecidableEq ι] (M : (Matrix ι ι K)ˣ)
    (h : ∀ r, l.relHom l (ρ r) (σ r)) :
    (l.copies ι).relIso (l.copies ι) (X.matrixIso ρ M) (x.matrixIso σ M) :=
  rel_objMatrix M.val h

variable {S : C.Scalars K} {T : D.Scalars K}

@[xfer low] lemma rel_scalar (l : F.Link X x) (h : F.Linear S T) (r : K) :
    l.relHom l (S.map X r) (T.map x r) :=
  h.rel_scalar l r

@[xfer] lemma relHom.act {f : X ⟶ₒ Y} {f' : x ⟶ₒ y}
    (hf : l.relHom m f f') (h : F.Linear S T) (r : K) :
    l.relHom m (S.act r f) (T.act r f') :=
  (m.rel_scalar h r).comp hf

variable (l)

@[xfer] lemma rel_rat [C.Rational] [D.Rational] (q : ℚ) :
    l.relHom l (C.rat.map X q) (D.rat.map x q) :=
  l.rel_scalar F.linear_rat q

@[xfer] lemma rel_int (q : ℤ) :
    l.relHom l (C.int.map X q) (D.int.map x q) :=
  l.rel_scalar F.linear_int q

@[xfer] lemma rel_intCast (q : ℤ) : l.relHom l (q : X.End) (q : x.End) :=
  _root_.map_intCast (klinLinkRing l) q

@[xfer] lemma rel_natCast (q : ℕ) : l.relHom l (q : X.End) (q : x.End) :=
  _root_.map_natCast (klinLinkRing l) q

@[xfer] lemma rel_ofNat (q : ℕ) [q.AtLeastTwo] :
    l.relHom l (ofNat(q)) (ofNat(q)) :=
  l.rel_natCast q

end

section
variable (s)

@[xfer] lemma rel_maskHom [Finite ι] (u : Set ι) :
    (pi s).relHom (pi s) (maskHom A u) (maskHom a u) := by
  classical
  rw [maskHom_eq_piMap, maskHom_eq_piMap]
  apply rel_piMap
  intro i
  split_ifs
  · exact (s i).rel_one
  · exact (s i).rel_zero _

variable [C.Full] [D.Full] [Fintype ι]

@[xfer] lemma rel_sector_mask (u : Set ι) :
    (pi s).relCut ((sectors A).mask u) ((sectors a).mask u) := by
  classical
  rw [sectors_mask_pi, sectors_mask_pi]
  apply rel_pi_cut
  intro i
  split_ifs
  · exact (s i).rel_top
  · exact (s i).rel_bot

@[xfer] lemma rel_sector_block (i : ι) :
    (pi s).relCut ((sectors A).block i) ((sectors a).block i) := by
  classical
  rw [sectors_block_pi, sectors_block_pi]
  apply rel_pi_cut
  intro j
  split_ifs
  · exact (s j).rel_top
  · exact (s j).rel_bot

end

/-! ### Reindexing -/

section
variable [Finite ι] [Finite κ] (t)

@[xfer] lemma rel_piPull (p : ι → κ) :
    (pi t).relHom (pi (fun i => t (p i))) (piPull p B) (piPull p b) :=
  rel_pi (fun i => rel_eval t (p i))

@[xfer] lemma rel_piPullIso (e : ι ≃ κ) :
    (pi t).relIso (pi (fun i => t (e i))) (piPullIso e B) (piPullIso e b) :=
  rel_piPull t e

@[xfer] lemma rel_piEquiv (e : ι ≃ κ) :
    (pi (fun i => t (e i))).relIso (pi t) (piEquiv e B) (piEquiv e b) :=
  (rel_piPullIso t e).symm

@[xfer] lemma rel_copiesEquiv (l : F.Link X x) (e : ι ≃ κ) :
    (l.copies ι).relIso (l.copies κ) (copiesEquiv e X) (copiesEquiv e x) :=
  rel_piPullIso (fun _ => l) e.symm

@[xfer] lemma rel_hom_piEquiv (e : ι ≃ κ) {f : ∀ i, A i ⟶ₒ B (e i)} {f' : ∀ i, a i ⟶ₒ b (e i)}
    (h : ∀ i, (s i).relHom (t (e i)) (f i) (f' i)) :
    (pi s).relHom (pi t) (.piEquiv e f) (.piEquiv e f') :=
  (rel_piEquiv t e).hom.comp (rel_piMap h)

@[xfer] lemma rel_iso_piEquiv (e : ι ≃ κ) {f : ∀ i, A i ≅ₒ B (e i)} {f' : ∀ i, a i ≅ₒ b (e i)}
    (h : ∀ i, (s i).relIso (t (e i)) (f i) (f' i)) :
    (pi s).relIso (pi t) (.piEquiv e f) (.piEquiv e f') :=
  (rel_piIso h).trans (rel_piEquiv t e)

end

variable (s) in
@[xfer] lemma rel_piOne [Unique ι] :
    (pi s).relIso (s default) (piOne A) (piOne a) :=
  rel_eval s default

variable [Finite ι] [Finite κ]

@[xfer] lemma rel_piProd {A : ι × κ → C.Obj} {a : ι × κ → D.Obj}
    (s : ∀ i, F.Link (A i) (a i)) :
    (pi s).relIso (pi (fun i => pi (fun j => s (i,j)))) (piProd A) (piProd a) :=
  rel_pi fun i => rel_pi fun j => rel_eval s (i,j)

@[xfer] lemma rel_piSigma {K : ι → Type} [∀ i, Finite (K i)]
    {A : Sigma K → C.Obj} {a : Sigma K → D.Obj}
    (s : ∀ i, F.Link (A i) (a i)) :
    (pi s).relIso (pi (fun i => pi (fun j => s ⟨i,j⟩))) (piSigma A) (piSigma a) :=
  rel_pi fun i => rel_pi fun j => rel_eval s ⟨i,j⟩

@[xfer] lemma rel_piSum {A : ι ⊕ κ → C.Obj} {a : ι ⊕ κ → D.Obj}
    (s : ∀ i, F.Link (A i) (a i)) :
    (pi s).relIso ((pi (fun i => s (.inl i))).prod (pi (fun j => s (.inr j))))
      (piSum A) (piSum a) :=
  (rel_piPull s Sum.inl).prod (rel_piPull s Sum.inr)

variable (s)

@[xfer] lemma rel_piFiber (p : ι → κ) :
    (pi s).relIso (pi (fun j => pi (fun i : {i // p i = j} => s i)))
      (piFiber p A) (piFiber p a) :=
  rel_pi fun _ => rel_piPull s Subtype.val

@[xfer] lemma rel_piSet (u : Set ι) :
    (pi s).relIso ((pi (fun i : u => s i)).prod (pi (fun i : ↥(uᶜ) => s i)))
      (piSet u A) (piSet u a) :=
  (rel_piPull s Subtype.val).prod (rel_piPull s Subtype.val)

@[xfer] lemma rel_piSwap {A : ι → κ → C.Obj} {a : ι → κ → D.Obj}
    (s : ∀ i j, F.Link (A i j) (a i j)) :
    (pi (fun i => pi (s i))).relIso (pi (fun j => pi (fun i => s i j)))
      (piSwap A) (piSwap a) :=
  rel_pi fun j => rel_pi fun i =>
    (rel_eval (s i) j).comp (rel_eval (fun i => pi (s i)) i)

@[xfer] lemma rel_piProdPi {B : ι → C.Obj} {b : ι → D.Obj}
    (t : ∀ i, F.Link (B i) (b i)) :
    (pi (fun i => (s i).prod (t i))).relIso ((pi s).prod (pi t))
      (piProdPi A B) (piProdPi a b) :=
  (rel_piMap fun i => (s i).rel_fst (t i)).prod
    (rel_piMap fun i => (s i).rel_snd (t i))

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

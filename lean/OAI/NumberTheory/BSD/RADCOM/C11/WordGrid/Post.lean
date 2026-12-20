module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Transport
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.LinkTen

/-!
# Postcomposition of word grids

`WordEndMap X Y`: algebra maps End(X) → End(Y) and on words,
preserving renaming and splitting compatibility. Give postcomposition on grids.
Instances by linear symmetric link, and by adding another factor (on the left).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet Sheet.Arr Sheet.Ob

variable {C D : Sheet} [C.Tensor] [C.Linear KB] [D.Tensor] [D.Linear KB]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

attribute [local wt] Ob.word_unary

public structure WordEndMap (X : C.Ob) (Y : D.Ob) where
  letter : X.End →ₐ[KB] Y.End
  word (I : Type) [Fintype I] : (X.word I).End →ₐ[KB] (Y.word I).End
  unary (a b) : a.arr ⊚ X.id = X.id ⊚ b.arr →
    (word Unit a).arr ⊚ Y.id = Y.id ⊚ (letter b).arr
  rename {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I)
      (a : (X.word I).End) (b : (X.word J).End) :
    a.arr ⊚ (X.wordRename e).inv = (X.wordRename e).inv ⊚ b.arr →
    (word I a).arr ⊚ (Y.wordRename e).inv = (Y.wordRename e).inv ⊚ (word J b).arr
  split {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (e : J ⊕ K ≃ I)
      (a : (X.word I).End) (b : (X.word J).End) (c : (X.word K).End) :
    a.arr ⊚ (X.wordSplit e).inv = (X.wordSplit e).inv ⊚ b.arr * c.arr →
    (word I a).arr ⊚ (Y.wordSplit e).inv =
      (Y.wordSplit e).inv ⊚ (word J b).arr * (word K c).arr

namespace WordGrid

public section

variable {X : C.Ob} {Y : D.Ob} {α Λ : Type}

@[expose] def post (g : WordGrid X α Λ) (φ : WordEndMap X Y) : WordGrid Y α Λ where
  letter := g.letter.post φ.letter
  word I _ _ _ := (g.word I).post (φ.word I)

theorem Valid.post {g : WordGrid X α Λ} (hg : g.Valid) (φ : WordEndMap X Y) :
    (g.post φ).Valid where
  unary := ⟨by wt, by wt, fun a => φ.unary _ _ (hg.unary.σ a),
    fun f => φ.unary _ _ (hg.unary.B f)⟩
  rename e := ⟨by wt, by wt, fun a => φ.rename e _ _ ((hg.rename e).σ a),
    fun f => φ.rename e _ _ ((hg.rename e).B f)⟩
  split e := ⟨by wt, by wt, fun a => φ.split e _ _ _ ((hg.split e).σ a),
    fun f f' => φ.split e _ _ _ ((hg.split e).B f f')⟩

end

end WordGrid

namespace WordEndMap

open Sheet.Map.Link

section
variable {Φ : C.Map D} [Φ.Linear KB]

private def alg (l : Φ.Link) {X Y} (hx : l.src = X) (hy : l.tgt = Y) : X.End →ₐ[KB] Y.End :=
  hx ▸ hy ▸ l.mapEndAlg KB

omit [C.Tensor] [D.Tensor] in
private theorem alg_arr (l : Φ.Link) {X Y} (hx : l.src = X) (hy : l.tgt = Y) (a) :
    (alg l hx hy a).arr = l.arr l a.arr := by
  subst X Y
  rfl

variable [Φ.Sym] (l : Φ.Link)

local notation "L(" I ")" => Finset.univ.ten (fun _ : I => l)

public def ofLink : WordEndMap l.src l.tgt where
  letter := l.mapEndAlg KB
  word I _ := alg L(I) (src_ten ..) (tgt_ten ..)
  unary a b h := by
    rw [alg_arr, arr_mapEndAlg, Finset.ten_univ_unique _ ()]
    rwₒ [← l.arr_id, ← arr_comp, ← arr_comp, h]
  rename {I J} _ _ e a b h := by
    unfold wordRename at *
    rwₒ [alg_arr, alg_arr, ← arr_reTen (fun _ => l), ← arr_inv, ← arr_comp, ← arr_comp, h]
  split {I J K} _ _ _ e a b c h := by
    unfold wordSplit at *
    rwₒ [alg_arr, alg_arr, alg_arr, ← arr_splitTen (fun _ => l), ← arr_inv, ← arr_mul,
      ← arr_comp, ← arr_comp, h]

public theorem ofLink_letter (a) : ((ofLink l).letter a).arr = l.arr l a.arr := by rfl

public theorem ofLink_word (a) :
    ((ofLink l).word I a).arr = L(I).arr L(I) a.arr :=
  alg_arr ..

end

/-! Adding another tensor factor. -/

variable (X Y : C.Ob) [C.Compatible KB]

local notation "U(" I ")" => unzipTen Finset.univ (fun _ : I => X) (fun _ => Y)

private def whiskerLetter : Y.End →ₐ[KB] (X * Y).End :=
  X.tensorLeft.mapEndAlg KB trivial

private def whiskerWord (I : Type) [Fintype I] : (Y.word I).End →ₐ[KB] ((X * Y).word I).End :=
  ((show U(I).Iso by wt).conjEndAlg KB (by wt)).symm.toAlgHom.comp
    (whiskerLetter (X.word I) (Y.word I))

private theorem whisker_eq (a) :
    (whiskerWord X Y I a).arr = U(I).inv ⊚ (X.word I).id * a.arr ⊚ U(I) :=
  Iso.arr_conjEnd_symm _ _ (whiskerLetter _ _ _)

private theorem unzip_whisker (a) :
    U(I) ⊚ (whiskerWord X Y I a).arr = (X.word I).id * a.arr ⊚ U(I) := by
  rwₒ [whisker_eq, ← comp_assoc, Iso.comp_inv, id_comp]

-- u f = (x*y) U; want w(a) f⁻¹ = f⁻¹ p from u p = (id*b) u
private theorem whisker_transfer {P X' Y' : C.Ob} {f x y u b p : C.Arr}
    (tf : f :ₒ (X * Y).word I ⟶ P) (tx : x :ₒ X.word I ⟶ X') (ty : y :ₒ Y.word I ⟶ Y')
    (tu : u :ₒ P ⟶ X' * Y') (fi : f.Iso) (xi : x.Iso) (yi : y.Iso)
    (eq : u ⊚ f = x * y ⊚ U(I)) (tb : b :ₒ Y' ⟶ Y')
    {a : (Y.word I).End} (hab : a.arr ⊚ y.inv = y.inv ⊚ b)
    (hp : u ⊚ p = X'.id * b ⊚ u) :
    (whiskerWord X Y I a).arr ⊚ f.inv = f.inv ⊚ p := by
  have eq' : U(I) ⊚ f.inv = x.inv * y.inv ⊚ u := by
    apply (xi.mul yi).mono.cancel (by wt) (by wt)
    rwₒ [← comp_assoc, ← eq, comp_assoc, fi.comp_inv, comp_id,
      ← xi.inv_mul yi, ← comp_assoc, Iso.comp_inv, id_comp]
  apply (show U(I).Mono by wt).cancel (by wt) (by wt)
  rwₒ [← comp_assoc, unzip_whisker, comp_assoc, eq',
    ← comp_assoc _ f.inv p, eq', comp_assoc, hp,
    ← comp_assoc, ← comp_mul_comp, id_comp, hab,
    ← comp_assoc (x.inv * _), ← comp_mul_comp, comp_id]

public def whisker : WordEndMap Y (X * Y) where
  letter := whiskerLetter X Y
  word := whiskerWord X Y
  unary a b h := by
    have eu : U(Unit) = (X * Y).id := by rw [Finset.univ_unique, unzipTen_singleton]
    rwₒ [comp_id, id_comp] at h ⊢
    have inv_id (Z : C.Ob) : Z.id.inv = Z.id := Z.iso_id.inv_eq_of_left rfl (comp_id rfl)
    rwₒ [whisker_eq, eu, h, inv_id, X.word_unary, comp_id, id_comp]
    rfl
  rename e a b h :=
    whisker_transfer X Y ((X*Y).wordRename_on e) (X.wordRename_on e) (Y.wordRename_on e)
      (by wt) (by wt) (by wt) (by wt)
      (unzipTen_reTen (fun _ => X) (fun _ => Y) e) b.on h (unzip_whisker ..)
  split {I J K} _ _ _ e a b c h := by
    have eq := unzipTen_splitTen (fun _ => X) (fun _ => Y) e
    rw [← comp_assoc] at eq
    refine whisker_transfer X Y ((X*Y).wordSplit_on e) (X.wordSplit_on e) (Y.wordSplit_on e)
      (by wt) (by wt) (by wt) (by wt) eq (b.on.mul c.on) h ?_
    have idt (Z : C.Ob) : Z.id :ₒ Z ⟶ Z := ⟨rfl,rfl⟩
    rwₒ [comp_assoc, ← comp_mul_comp, unzip_whisker, unzip_whisker,
      comp_mul_comp, ← comp_assoc,
      interchange_nat_on (idt _) b.on (idt _) c.on, comp_assoc, Ob.id_mul]

public theorem whisker_letter (a) : ((whisker X Y).letter a).arr = X.id * a.arr := by rfl

public theorem whisker_word (a) :
    ((whisker X Y).word I a).arr = U(I).inv ⊚ (X.word I).id * a.arr ⊚ U(I) :=
  whisker_eq ..

end WordEndMap
end OAI.NumberTheory.BSD.RADCOM.C11

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample

/-!
# Comparing lens images and columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens

open Mirror Spindle
open scoped Ac

variable {C D : Ac.{0}} {F : AF C D} {X Z : C} {Y T : D}
variable (x : Lens F X Y) (z : Lens F Z T)

lemma send_col_proj (c : Col) (i) :
    (x.col c).send x ((c.pack X).proj i) = (c.pack Y).proj i := by
  induction c with
  | zero => exact Empty.elim i
  | one => exact x.send_aid
  | plus c d hc hd =>
    cases i with
    | inl i =>
      change ((x.col c).plus (x.col d)).send _ (bip.fst ≫ₐ (c.pack X).proj i) = _
      rw [send_seq _ (x.col c),send_fst,hc]
      rfl
    | inr i =>
      change ((x.col c).plus (x.col d)).send _ (bip.snd ≫ₐ (d.pack X).proj i) = _
      rw [send_seq _ (x.col d),send_snd,hd]
      rfl

lemma send_col_inc (c : Col) (i) :
    x.send (x.col c) ((c.pack X).inc i) = (c.pack Y).inc i := by
  induction c with
  | zero => exact Empty.elim i
  | one => exact x.send_aid
  | plus c d hc hd =>
    cases i with
    | inl i =>
      change x.send ((x.col c).plus (x.col d)) ((c.pack X).inc i ≫ₐ bip.inl) = _
      rw [send_seq _ (x.col c),send_inl,hc]
      rfl
    | inr i =>
      change x.send ((x.col c).plus (x.col d)) ((d.pack X).inc i ≫ₐ bip.inr) = _
      rw [send_seq _ (x.col d),send_inr,hd]
      rfl

lemma col_encol (c : Col) : (x.col c).i.hom = Hull.encol F x.i.hom c := by
  refine (c.pack Y).ext_in (fun i => ?_)
  rw [Hull.encol, Pack.map_proj, ← send_col_proj x, commute]
  rfl

lemma send_copies_proj {J : Type} [Fintype J] (j : J) :
    (x.col (Col.num J)).send x ((Col.copies J X).proj j) = (Col.copies J Y).proj j :=
  x.send_col_proj _ (Col.positions J j)

lemma send_copies_inc {J : Type} [Fintype J] (j : J) :
    x.send (x.col (Col.num J)) ((Col.copies J X).inc j) = (Col.copies J Y).inc j :=
  x.send_col_inc _ (Col.positions J j)

lemma send_injective (h : F.Faithful) : Function.Injective (x.send z) := by
  intro f g e
  apply h
  have e' := congrArg (fun k => x.i.hom ≫ₐ k ≫ₐ z.i.inv) e
  simpa [send] using e'

lemma unsend_iso [Abel C] [Abel D] (h : F.Faithful) {f} (hf : (x.send z f).IsIso) :
    f.IsIso := by
  apply h.of_map_isIso
  simpa [send] using x.i.hom_isIso.seq (hf.seq z.i.inv_isIso)

/-- Lens amplified to any pack. -/
def amplify {J : Type} [Fintype J] (p : Pack X Z J) (q : Pack Y T J) : Lens F Z T :=
  ⟨(p.af F).iso q x.i⟩

lemma send_amplify_inc {J : Type} [Fintype J] (p : Pack X Z J) (q : Pack Y T J) (j) :
    x.send (x.amplify p q) (p.inc j) = q.inc j := by
  change x.i.inv ≫ₐ (p.af F).inc j ≫ₐ (p.af F).map q x.i.hom = _
  simp

open scoped Mirror.Space

variable [Space C] [Space D]

def Scalar : Prop := ∀ c, x.send x (Space.scalar X c) = Space.scalar Y c

def algebraHom (h : x.Scalar) : Mor X X →ₐ[ED.K0] Mor Y Y where
  toFun := x.send x
  map_one' := x.send_aid
  map_zero' := x.send_zero x
  map_add' := x.send_add x
  map_mul' f g := x.send_seq x x g f
  commutes' c := by simpa only [Space.algebraMap_apply] using h c

lemma send_smul (h : x.Scalar) (c : ED.K0) (f) :
    x.send x (c • f) = c • x.send x f :=
  map_smul (x.algebraHom h) c f

end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens

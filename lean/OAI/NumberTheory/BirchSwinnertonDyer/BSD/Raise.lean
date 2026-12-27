module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame

/-!
# Potent arrows in arithmetic depth

Sometimes structures and equations live in the *weak* category RCat,
but we also need to use them in contexts where matrix entries admit
common denominators. This file handles pointwise transfer to SCat.

* `X.Integral`, `f.Integral`: entrywise integrality.
* `f.Potent`: integral endpoints, one denominator clears all entries.
* `X.raiseStrong h`, `f.raiseStrong h` upgrade to SCat.
* `viaForget`: check equations after forgetting to RCat.
  Often `exact viaForget weak_identity` works.
  Use `viaForget` before unfolding intermediates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
namespace BSD.Depth

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime} {X Y Z : RCat T r}

namespace MatSystem

def Cat.Integral (X : RCat T r) : Prop := X.seq.Integral
def Hom.Integral (f : X ⟶ Y) : Prop := f.mat.Integral

/-- Integral endpoints, admitting a denominator through all depths. -/
structure Hom.Potent (f : X ⟶ Y) : Prop where
  source : X.Integral
  target : Y.Integral
  clear : ∃ d : ℕ, 0 < d ∧ (d • f.mat).Integral

abbrev Cat.raiseStrong (X : RCat T r) (h : X.Integral) : SCat T r :=
  SCat.of X.seq (X.rseq.integral fun _ => h)

variable {f : X ⟶ Y}

lemma Hom.Integral.potent (h : f.Integral) (hx : X.Integral) (hy : Y.Integral) :
    f.Potent := ⟨hx,hy,1,by decide,by rwa [one_smul]⟩

lemma Hom.potent_iff : f.Potent ↔ IsSRMap T r f.mat := by
  constructor
  · rintro ⟨hx,hy,d,hd,g⟩
    obtain ⟨_,h⟩ := f.rbound
    exact ⟨_,h, fun _ => hx, fun _ => hy, .const hd (fun _ => g)⟩
  · rintro ⟨_,h⟩
    exact ⟨h.source_int (),h.target_int (),h.clear.at_index ()⟩

/-- Upgrade by strengthening the matrix guard; forgets definitionally. -/
abbrev Hom.raiseStrong (f : X ⟶ Y) (h : f.Potent) :
    X.raiseStrong h.source ⟶ Y.raiseStrong h.target :=
  ⟨f.mat,potent_iff.mp h⟩

variable [T.Law] [T.RankComplete]

lemma Hom.Potent.id (h : X.Integral) : Hom.Potent (𝟙 X) :=
  let h' := RWt.id (r := r) (X.rseq.integral fun _ => h)
  h'.strong.isSRMap |> Hom.potent_iff.mpr

lemma Hom.Potent.zero (h : X.Integral) (k : Y.Integral) : (0 : X ⟶ Y).Potent :=
  Hom.Integral.potent (fun _ _ => IntMap.zero) h k

variable [T.integral.RankComplete]

lemma Hom.Potent.add {g : X ⟶ Y} (h : f.Potent) (k : g.Potent) : Hom.Potent (f + g) :=
  Hom.potent_iff.mpr ((f.raiseStrong h + g.raiseStrong k).good)

lemma Hom.Potent.neg (h : f.Potent) : Hom.Potent (-f) :=
  Hom.potent_iff.mpr ((-f.raiseStrong h).good)

lemma Hom.Potent.sub {g : X ⟶ Y} (h : f.Potent) (k : g.Potent) : Hom.Potent (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Hom.Potent.comp {g : Y ⟶ Z} (h : f.Potent) (k : g.Potent) : Hom.Potent (f ≫ g) :=
  Hom.potent_iff.mpr (Hom.good (f.raiseStrong h ≫ g.raiseStrong k))

end MatSystem

lemma SRWt.potent {I : Type} {u : I → ℝ} {l : I → Label}
    {M N : I → RCat T r} {f : ∀ i, M i ⟶ N i}
    (h : SRWt T r u l (fun i => (f i).mat)) (i : I) : (f i).Potent :=
  ⟨h.source_int _,h.target_int _,h.clear.at_index i⟩

lemma RWt.potent {I : Type} {u : I → ℝ} {l : I → Label}
    {M N : I → RCat T r} {f : ∀ i, M i ⟶ N i}
    (h : IRWt T r u l (fun i => (f i).mat)) (i : I) : (f i).Potent :=
  h.strong.potent i

variable [T.Law] [T.RankComplete] [T.integral.RankComplete]

lemma viaForget {A B : SCat T r} {f g : A ⟶ B}
    (h : (SCat.forget T r).map f = (SCat.forget T r).map g) : f = g :=
  (SCat.forget T r).map_injective h

lemma potent_forget {A B : SCat T r} (f : A ⟶ B) :
    ((SCat.forget T r).map f).Potent := MatSystem.Hom.potent_iff.mpr f.good

lemma forget_raiseStrong (f : X ⟶ Y) (h : f.Potent) :
    (SCat.forget T r).map (f.raiseStrong h) = f := rfl

/-- Iso version. -/
abbrev raiseIso (e : X ≅ Y) (h : e.hom.Potent) (k : e.inv.Potent) :
    X.raiseStrong h.source ≅ Y.raiseStrong h.target where
  hom := e.hom.raiseStrong h
  inv := e.inv.raiseStrong k
  hom_inv_id := viaForget e.hom_inv_id
  inv_hom_id := viaForget e.inv_hom_id

namespace RCat
variable (T r) [T.AllObj] [T.AllMap]
omit [T.integral.RankComplete]

lemma potent_core {A B : D} (a : IntObj A) (b : IntObj B) {f : A ⟶ B} {d : ℕ}
    (hd : 0 < d) (h : IntMap (d • f)) :
    ((core T r).map f).Potent :=
  ⟨fun _ => a, fun _ => b, d, hd, fun _ _ => h⟩

lemma potent_core_integral {A B : D} (a : IntObj A) (b : IntObj B) {f : A ⟶ B}
    (h : IntMap f) :
    ((core T r).map f).Potent :=
  potent_core T r a b Nat.one_pos (by rwa [one_smul])

end RCat

omit [T.RankComplete] [T.integral.RankComplete] in
/-- Strong-family matrices with singleton integral object families. -/
lemma SRWt.solo {I : Type} {u : I → ℝ} {l : I → Label} {A B : I → D}
    {f : ∀ i, A i ⟶ B i}
    (a : T.integral.GoodObj u A) (b : T.integral.GoodObj u B) (h : T.strong.GoodMap u f) :
    SRWt T r u l (fun i => Mat.core (f i)) where
  toRWt := .core a.1 b.1 h.1
  source_int i _ := a.2 i
  target_int i _ := b.2 i
  clear := h.2.imp fun _ _ _ hi _ _ => hi

end BSD.Depth

namespace BSD
open Depth

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime} {X Y Z X' Y' : RCat T r}
  [T.Law] [T.RankComplete]

namespace BinSum

structure Potent (s : BinSum X Y) : Prop where
  fst : s.fst.Potent
  snd : s.snd.Potent
  inl : s.inl.Potent
  inr : s.inr.Potent

variable {s : BinSum X Y}

lemma Potent.left (h : s.Potent) : X.Integral := h.fst.target
lemma Potent.right (h : s.Potent) : Y.Integral := h.snd.target
lemma Potent.pt (h : s.Potent) : s.pt.Integral := h.fst.source

variable [T.integral.RankComplete]

abbrev raiseStrong (s : BinSum X Y) (h : s.Potent) :
    BinSum (X.raiseStrong h.left) (Y.raiseStrong h.right) where
  pt := s.pt.raiseStrong h.pt
  fst := s.fst.raiseStrong h.fst
  snd := s.snd.raiseStrong h.snd
  inl := s.inl.raiseStrong h.inl
  inr := s.inr.raiseStrong h.inr
  inl_fst := viaForget s.inl_fst
  inl_snd := viaForget s.inl_snd
  inr_fst := viaForget s.inr_fst
  inr_snd := viaForget s.inr_snd
  total := viaForget s.total

lemma Potent.lift {f : Z ⟶ X} {g : Z ⟶ Y} (h : s.Potent) (hf : f.Potent) (hg : g.Potent) :
    (s.lift f g).Potent :=
  (hf.comp h.inl).add (hg.comp h.inr)

lemma Potent.desc {f : X ⟶ Z} {g : Y ⟶ Z} (h : s.Potent) (hf : f.Potent) (hg : g.Potent) :
    (s.desc f g).Potent :=
  (h.fst.comp hf).add (h.snd.comp hg)

lemma Potent.mat {t : BinSum X' Y'} {a : X ⟶ X'} {b : Y ⟶ X'} {c : X ⟶ Y'} {d : Y ⟶ Y'}
    (h : s.Potent) (k : t.Potent) (ha : a.Potent) (hb : b.Potent) (hc : c.Potent) (hd : d.Potent) :
    (s.mat t a b c d).Potent :=
  k.lift (h.desc ha hb) (h.desc hc hd)

lemma Potent.map {t : BinSum X' Y'} {a : X ⟶ X'} {d : Y ⟶ Y'}
    (h : s.Potent) (k : t.Potent) (ha : a.Potent) (hd : d.Potent) :
    (s.map t a d).Potent :=
  h.mat k ha (.zero h.right k.left) (.zero h.left k.right) hd

lemma forget_raiseStrong (h : s.Potent) :
    (s.raiseStrong h).image (SCat.forget T r) = s := rfl

end BinSum

namespace SumFrame

abbrev Potent (s : SumFrame X Y Z) := s.bin.Potent

variable [T.integral.RankComplete]

abbrev raiseStrong (s : SumFrame X Y Z) (h : s.Potent) :
    SumFrame (X.raiseStrong h.left) (Y.raiseStrong h.right) (Z.raiseStrong h.pt) :=
  (s.bin.raiseStrong h).fixed

lemma forget_raiseStrong {s : SumFrame X Y Z} (h : s.Potent) :
    (s.raiseStrong h).image (SCat.forget T r) = s := rfl

end SumFrame

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

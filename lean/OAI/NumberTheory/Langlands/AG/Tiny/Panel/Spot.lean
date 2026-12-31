module

public import OAI.NumberTheory.Langlands.AG.Tiny.Compare
import OAI.NumberTheory.Langlands.AG.FpqcDesc

/-! # Glue divided panel section -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


open QIdeal hiding pull pull_comp
variable {j : QIdeal X} {h : Y ⟶ X} {w : W ⟶ Y} {H : W ⟶ Z} {D : Stamp Y}

namespace Panel

variable {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
variable (P : Panel z L s) (E : Edge I z L s) (i : ι) {S T : Space k}

private lemma descend {a : Y ⟶ X} (hs : FpqcSurj a) (b : W ⟶ X) {M : QC W}
    (s : ((pull (pb.snd a b)).obj M).Sec)
    (t : ∀ {T : Space k} (A : T ⟶ W) (x y : T ⟶ Y)
      (p : x ≫ a = A ≫ b) (q : y ≫ a = A ≫ b),
      s.pull (pb.lift _ _ p) = s.pull (pb.lift _ _ q)) :
    ∃ r : M.Sec, r.pull (pb.snd a b) = s := by
  let v := pb.snd a b
  let f := pb.snd a (v ≫ b)
  have e := t (f ≫ v) _ (f ≫ pb.fst a b)
    (pb.condition a (v ≫ b)) (congrArg (f ≫ ·) (pb.condition ..))
  obtain ⟨r, hr⟩ := (hs.base (pb.isPullback ..)).joint.exists_sec (fun _ => s) (by
    rintro _ _ C ⟨⟨x, w⟩, hx⟩ ⟨⟨y, w'⟩, hy⟩ h
    change w = w' at h
    subst w'
    exact congrArg (fun s => s.eval ⟨⟨x, ⟨⟨y, w⟩, hy⟩⟩, hx⟩) e)
  exact ⟨r, hr ()⟩

def refl (hz : Center I.vanishing z) (L : ι → Line Z) (s : ∀ i, (L i).sheaf.Sec) :
    Edge I z L s where
  U := X
  f := 𝟙 X
  g := 𝟙 X
  fg := rfl
  V := Z
  v := z
  hv := hz
  F := 𝟙 Z
  G := 𝟙 Z
  sf := rfl
  sg := rfl
  e _ := .refl _
  eq _ := rfl

structure Spot (h : Y ⟶ X) (D : Stamp Y) where
  v : ((pull (pb.snd P.a h)).obj D.L.sheaf).Sec
  eq : v.map ((pull _).map D.e) = (P.t i).pull (pb.fst P.a h)

abbrev goal (_ : Panel z L s) (i) (D : Stamp Y) (w : W ⟶ Y) (H : W ⟶ Z) :=
  ((L i).pull H).mul (D.L.pull w)

namespace Spot

variable {P i E}
variable (R : P.Spot i h D)

section

variable {x : T ⟶ P.U} {a : T ⟶ Y}

def atLift (e : x ≫ P.a = a ≫ h) : ((pull a).obj D.L.sheaf).Sec :=
  R.v.pull (pb.lift _ _ e)

lemma at_eq (e : x ≫ P.a = a ≫ h) :
    (R.atLift e).map ((pull a).map D.e) = (P.t i).pull x :=
  congrArg (Sec.pull (pb.lift _ _ e)) R.eq

lemma at_congr {b : T ⟶ Y} (e : x ≫ P.a = a ≫ h) (e' : x ≫ P.a = b ≫ h) (d : a = b) :
    (R.atLift e).map (pullEq d D.L.sheaf).hom = R.atLift e' := by cases d; rfl

end

variable (sq : H ≫ z = w ≫ h)

lemma trail {x : T ⟶ P.U} {A : T ⟶ W} (sq : H ≫ z = w ≫ h)
    (e : x ≫ P.a = A ≫ w ≫ h) :
    (A ≫ H) ≫ z = x ≫ P.a := by rw [Category.assoc, sq, e]

def piece (R : P.Spot i h D) (sq : H ≫ z = w ≫ h)
    {x : T ⟶ P.U} {A : T ⟶ W} (e : x ≫ P.a = A ≫ w ≫ h) :
    ((pull A).obj (P.goal i D w H).sheaf).Sec :=
  (P.vec i (trail sq e)).tensor (R.atLift (a := A ≫ w) e)

def Fits (R : P.Spot i h D) (sq : H ≫ z = w ≫ h) (r : (P.goal i D w H).sheaf.Sec) : Prop :=
  ∀ {T : Space k} (x : T ⟶ P.U) (A : T ⟶ W) (e : x ≫ P.a = A ≫ w ≫ h),
    r.pull A = R.piece sq e

variable [ChartedAPI k]

lemma stitch (hz : Center I.vanishing z) (c : P.Compares (refl hz L s) i j)
    (hd : Firm D) (hl : j.pull h ≤ D.ideal) :
    ∃ r, R.Fits sq r := by
  let n := pb.snd P.a h
  have hn := P.cov.pb hz.total hd.charted h
  let g := pb.snd P.a (n ≫ h)
  let a := g ≫ n
  have hg := (P.cov.pb hz.total hn.charted (n ≫ h)).comp hn
  let m := pb.fst P.a (n ≫ h)
  let l := g ≫ pb.fst P.a h
  have em : m ≫ P.a = a ≫ h := pb.condition ..
  have el : l ≫ P.a = a ≫ h := congrArg (g ≫ ·) (pb.condition ..)
  obtain ⟨r, hr⟩ := descend P.cover (w ≫ h)
    (M := (P.goal i D w H).sheaf) (R.piece sq (pb.condition ..)) (by
      intro T A x y p q
      let d := pb.lift x (pb.lift y (A ≫ w) (g := h) q) (g := n ≫ h) p
      exact c (a ≫ h) m l em.symm el.symm
        (hd.etale hg.etale hg.charted) (pull_mono a hl)
        _ _ (R.at_eq em) (R.at_eq el) d (A ≫ H) (congrArg (A ≫ ·) sq))
  exact ⟨r, fun x A e => congrArg (Sec.pull (pb.lift _ _ e)) hr⟩

end Spot
end Panel
end Tiny
end OAI.NumberTheory.Langlands.AG

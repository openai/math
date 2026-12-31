module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Psh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ShStalk

/-! # Cohomology of sheaves -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory Function

variable {S : Site} {X Y Z : Spc} {A B C A' B' C' : Sh S X}

/-! ## Underlying presheaf -/

lemma id_psh : A.id.psh = A.psh.id := rfl

lemma Hom.zero_psh : (0 : A.Hom B).psh = 0 := rfl

lemma Hom.add_psh (f g : A.Hom B) : (f+g).psh = f.psh + g.psh := rfl

lemma Hom.comp_psh (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).psh = g.psh.comp f.psh := rfl

@[simps]
def Pair.pull (p : A.Pair B C) (u : Y ⟶ X) :
    (A.pull u).Pair (B.pull u) (C.pull u) where
  pt q := p.pt (q.map u)
  mem := p.mem

def Pair.gamma (p : A.Pair B C) : A.gammaObj →+ B.gammaObj →+ C.gammaObj :=
  bi (fun s t => ⟨_, p.mem s.property t.property⟩)
    (fun s s' t => Subtype.ext <| funext fun q =>
      DFunLike.congr_fun (map_add (p.pt q) (s.1 q) (s'.1 q)) (t.1 q))
    (fun s t t' => Subtype.ext <| funext fun q =>
      map_add (p.pt q (s.1 q)) (t.1 q) (t'.1 q))

def Pair.psh (p : A.Pair B C) : A.psh.Pair B.psh C.psh where
  app u := (p.pull u).gamma
  natural _ _ _ _ := rfl

def Pair.Comm (p : A.Pair B C) (p' : A'.Pair B' C')
    (f : A.Hom A') (g : B.Hom B') (h : C.Hom C') : Prop :=
  ∀ q x y, h.pt q (p.pt q x y) = p'.pt q (f.pt q x) (g.pt q y)

lemma Pair.Comm.psh {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (c : p.Comm p' f g h) : p.psh.Comm p'.psh f.psh g.psh h.psh := by
  unfold Psh.Pair.Comm
  apply Psh.Pair.ext; funext U u
  apply AddMonoidHom.ext; intro s
  apply AddMonoidHom.ext; intro t
  exact Subtype.ext (funext fun q => c (q.map u) (s.1 q) (t.1 q))

/-! ## Complex computing cohomology -/

variable (A)

abbrev R : Cx := A.psh.R S

abbrev H (i : ℕ) : Ab := A.R.H i

abbrev derived : Coeff X := A.psh.derived S

def pullR (u : Y ⟶ X) : A.R.Hom ((A.pull u).R) :=
  A.psh.pullR S u

lemma pullR_id (i x) : (A.pullR (𝟙 X)).f i x = x :=
  A.psh.pullR_id S i x

lemma pullR_pullR (u : Y ⟶ X) (v : Z ⟶ Y) (i x) :
    ((A.pull u).pullR v).f i ((A.pullR u).f i x) = (A.pullR (v ≫ u)).f i x :=
  A.psh.pullR_pullR S u v i x

variable {A}

abbrev Hom.R (f : A.Hom B) : A.R.Hom B.R := f.psh.R S

abbrev Hom.derived (f : A.Hom B) : A.derived.Hom B.derived := f.psh.derived S

lemma id_R : A.id.R = A.R.id := by rw [Hom.R, id_psh, Psh.id_R]

lemma Hom.comp_R (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).R = g.R.comp f.R := by
  rw [R, comp_psh, Psh.Hom.comp_R]

lemma Hom.zero_R : (0 : A.Hom B).R = 0 := by rw [R, zero_psh, Psh.Hom.zero_R]

lemma Hom.add_R (f g : A.Hom B) : (f+g).R = f.R + g.R := by
  rw [R, add_psh, Psh.Hom.add_R]

lemma Hom.pullR (f : A.Hom B) (u : Y ⟶ X) (i x) :
    (B.pullR u).f i (f.R.f i x) = ((f.pull u).R).f i ((A.pullR u).f i x) :=
  f.psh.pullR S u i x

abbrev Pair.R (p : A.Pair B C) : A.R.Pair B.R C.R := p.psh.R S

abbrev Pair.derived (p : A.Pair B C) :
    A.derived.Pair B.derived C.derived := p.psh.derived S

lemma Pair.pullR (p : A.Pair B C) (u : Y ⟶ X) :
    p.R.Comm ((p.pull u).R) (A.pullR u) (B.pullR u) (C.pullR u) :=
  p.psh.pullR S u

variable {p : A.Pair B C} {p' : A'.Pair B' C'} {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}

lemma Pair.Comm.R (c : p.Comm p' f g h) :
    p.R.Comm (p'.R) f.R g.R h.R :=
  c.psh.R S

/-! ## Cohomology -/

variable (A)

abbrev pullH (u : Y ⟶ X) (i) : A.H i →+ (A.pull u).H i :=
  (A.pullR u).H i

lemma pullH_id (i x) : A.pullH (𝟙 X) i x = x := by
  induction x using Cx.induction
  rw [pullH, Cx.Hom.H_cls]
  exact A.R.cls_congr (A.pullR_id ..)

lemma pullH_pullH (u : Y ⟶ X) (v : Z ⟶ Y) (i x) :
    (A.pull u).pullH v i (A.pullH u i x) = A.pullH (v ≫ u) i x := by
  induction x using Cx.induction
  simp only [pullH, Cx.Hom.H_cls]
  exact Cx.cls_congr _ (A.pullR_pullR ..)

variable {A}

abbrev Hom.H (f : A.Hom B) (i) : A.H i →+ B.H i :=
  f.R.H i

lemma id_H (i) : A.id.H i = AddMonoidHom.id _ := by rw [Hom.H, id_R, Cx.Hom.id_H]

lemma Hom.comp_H (g : B.Hom C) (f : A.Hom B) (i) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by rw [H, comp_R, Cx.Hom.comp_H]

lemma Hom.zero_H (i) : (0 : A.Hom B).H i = 0 := by rw [H, zero_R, Cx.Hom.zero_H]

lemma Hom.add_H (f g : A.Hom B) (i) :
    (f+g).H i = f.H i + g.H i := by rw [H, add_R, Cx.Hom.add_H]

lemma Hom.pullH (f : A.Hom B) (u : Y ⟶ X) (i x) :
    B.pullH u i (f.H i x) = (f.pull u).H i (A.pullH u i x) :=
  Cx.comm_H (f.pullR u) i x

variable {i j k : ℕ}

abbrev Pair.cup (p : A.Pair B C) (e : i+j=k) :
    A.H i →+ B.H j →+ C.H k :=
  p.R.H e

lemma Pair.pullH (p : A.Pair B C) (u : Y ⟶ X) (e : i+j=k) (x y) :
    C.pullH u k (p.cup e x y) =
    (p.pull u).cup e (A.pullH u i x) (B.pullH u j y) :=
  (p.pullR u).H e x y

lemma Pair.Comm.cup (c : p.Comm p' f g h) (e : i+j=k) (x y) :
    h.H k (p.cup e x y) = p'.cup e (f.H i x) (g.H j y) :=
  c.R.H e x y

/-! ## Sections in degree 0 -/

variable (A)

def includeCycles : A.gammaObj →+ A.R.cycles 0 :=
  A.psh.includeCycles S

def enter : A.gammaObj →+ A.H 0 :=
  (A.R.π 0).comp A.includeCycles

lemma pullR_include (u : Y ⟶ X) (x) :
    (A.pullR u).f 0 (A.includeCycles x) =
    ((A.pull u).includeCycles (A.gammaPull u x)).1 :=
  A.psh.pullR_include S u x

lemma pullH_enter (u : Y ⟶ X) (x) :
    A.pullH u 0 (A.enter x) = (A.pull u).enter (A.gammaPull u x) :=
  Cx.cls_congr _ (A.pullR_include ..)

variable {A}

lemma Hom.R_include (f : A.Hom B) (x) :
    f.R.f 0 (A.includeCycles x) = (B.includeCycles (f.gamma x)).1 :=
  f.psh.R_include S x

lemma Hom.H_enter (f : A.Hom B) (x) :
    f.H 0 (A.enter x) = B.enter (f.gamma x) :=
  Cx.cls_congr _ (f.R_include ..)

lemma Pair.cup_include (p : A.Pair B C) (x y) :
    p.R.cup (show 0+0=0 from rfl) (A.includeCycles x) (B.includeCycles y) =
    (C.includeCycles (p.gamma x y)).1 :=
  p.psh.cup_include S x y

lemma Pair.cup_enter (p : A.Pair B C) (x y) :
    p.cup rfl (A.enter x) (B.enter y) = C.enter (p.gamma x y) :=
  Cx.cls_congr _ (p.cup_include ..)

/-! ## Long exact sequence -/

lemma bijective_atPoint (A : Sh S X) (q) : Bijective (A.atPoint q) :=
  A.bijective_ε q

lemma Hom.atPoint (f : A.Hom B) (q : S.Pt X) (x) :
    B.atPoint q (f.psh.stalk S q.x x) = f.pt q (A.atPoint q x) := by
  revert q
  apply A.psh.eval_induction
  intro Y u hu q s
  change B.atPoint _ ((f.psh.sh S).pt _ _) = _
  rw [Psh.Hom.sh_eval, Sh.atPoint_eval, Sh.atPoint_eval]
  rfl

lemma Hom.Bijective.psh {f : A.Hom B} (hf : f.Bijective) : f.psh.Local S := by
  intro q
  apply ((B.bijective_atPoint q).of_comp_iff' _).mp
  rw [show B.atPoint q ∘ _ = f.pt q ∘ A.atPoint q from funext (f.atPoint q)]
  exact (hf q).comp (A.bijective_atPoint q)

lemma Hom.Bijective.H {f : A.Hom B} (hf : f.Bijective) (i) :
    Function.Bijective (f.H i) :=
  hf.psh.H i

private lemma reflect_exact {M N P M' N' P' : Ab} {f : M →+ N} {g : N →+ P}
    {f' : M' →+ N'} {g' : N' →+ P'} (s : ShortExact f' g')
    {u : M →+ M'} {v : N →+ N'} {w : P →+ P'}
    (hu : Bijective u) (hv : Bijective v) (hw : Bijective w)
    (hf : ∀ x, v (f x) = f' (u x)) (hg : ∀ y, w (g y) = g' (v y)) :
    ShortExact f g where
  inj := fun _ _ e => hu.1 (s.inj (by rw [← hf, ← hf, e]))
  exact y := by
    constructor
    · intro h
      obtain ⟨x,e⟩ := (s.exact (v y)).mp (by rw [← hg, h, map_zero])
      obtain ⟨x,rfl⟩ := hu.2 x
      exact ⟨x,hv.1 ((hf x).trans e)⟩
    · rintro ⟨x,rfl⟩
      exact hw.1 (by rw [hg, hf, map_zero]; exact s.exact.apply_apply_eq_zero _)
  surj z := by
    obtain ⟨y,e⟩ := s.surj (w z)
    obtain ⟨y,rfl⟩ := hv.2 y
    exact ⟨y,hw.1 ((hg y).trans e)⟩

namespace SES

variable {f : A.Hom B} {g : B.Hom C} (s : SES f g)
include s

lemma psh : Psh.LocalSES S f.psh g.psh :=
  fun q => reflect_exact (s q) (A.bijective_atPoint q) (B.bijective_atPoint q)
    (C.bijective_atPoint q) (f.atPoint q) (g.atPoint q)

lemma R : Cx.SES f.R g.R := s.psh.R

def δ (i : ℕ) : C.H i →+ A.H (i+1) :=
  s.R.δ i

lemma injective : Injective (f.H 0) := s.R.injective

lemma exact_right (i) : Function.Exact (g.H i) (s.δ i) := s.R.exact_right i

lemma exact_left (i) : Function.Exact (s.δ i) (f.H (i+1)) := s.R.exact_left i

lemma exact_middle (i) : Function.Exact (f.H i) (g.H i) := s.R.exact_middle i

lemma pullSES (u : Y ⟶ X) : SES (f.pull u) (g.pull u) :=
  fun q => s (q.map u)

lemma pullH (u : Y ⟶ X) (i x) :
    A.pullH u (i+1) (s.δ i x) = (s.pullSES u).δ i (C.pullH u i x) :=
  (s.R.naturality (s.pullSES u).R (A.pullR u) (B.pullR u) (C.pullR u)
    (fun i x => (f.pullR u i x).symm) (fun i x => (g.pullR u i x).symm) x).symm

lemma naturality {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : SES f' g')
    (a : A.Hom A') (b : B.Hom B') (c : C.Hom C')
    (ha : f'.comp a = b.comp f) (hb : g'.comp b = c.comp g)
    (i x) : s'.δ i (c.H i x) = a.H (i+1) (s.δ i x) := by
  refine s.R.naturality s'.R a.R b.R c.R ?_ ?_ x
  · have : f'.R.comp a.R = b.R.comp f.R := by rw [← Hom.comp_R, ← Hom.comp_R, ha]
    exact fun i y => congrArg (fun k => k.f i y) this
  · have : g'.R.comp b.R = c.R.comp g.R := by rw [← Hom.comp_R, ← Hom.comp_R, hb]
    exact fun i y => congrArg (fun k => k.f i y) this

end SES
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

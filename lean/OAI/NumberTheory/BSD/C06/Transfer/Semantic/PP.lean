module

public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Syn
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.Cat.Retain
public import OAI.NumberTheory.BSD.Cat.Gen.Nat
import OAI.NumberTheory.BSD.Cat.SeedPair
import OAI.NumberTheory.BSD.Cat.Ultra.Sum
import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# Positive primitive cuts and Syn

* `PP X`: normal form for a positive primitive (PP) description of a cut
  on a generator object. An arrow-image of a kernel of an arrow, entirely
  in seed language.
* `Model.retainPP`: retaining the PP cuts; `Syn.exists_pp`: on a single model,
  each Syn cut is represented by a PP.
* `Syn.exists_pp_many`: simultaneous representation for finitely many
  models in one stage.
* Hence, `Syn.natural`: Syn cuts are natural in the model. And scale in
  length if all seed-arrow ranks do. And take a short exact sequence of models
  with additive ranks to a short exact sequence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

open Stage Stage.Obj HeckeWeil.AR

variable {S : AddSeed} {X Y Z : S.Obj} {C : Stage} (M : S.Model C)

/-- PP cut normal form: a module variable in a seed sort V, equation
`f v = 0`, observable `p v` in the indicated sort X. -/
structure PP (X : S.Obj) where
  V : S.Obj
  T : S.Obj
  f : V ⟶ₚ T
  p : V ⟶ₚ X


namespace PP

variable (A : PP X)

def eval : (M.obj X).Cut := (M.map A.p).map (M.map A.f).ker

theorem mem_eval (x : M.obj X) :
    x ∈ A.eval M ↔ ∃ v, M.map A.f v = 0 ∧ M.map A.p v = x := Iff.rfl

def syn : Syn X :=
  ((⊥ : Syn A.T).comap A.f).map A.p

@[simp] theorem eval_syn : A.syn.eval M = A.eval M := rfl

theorem len_eval :
    len (A.eval M) = (M.map (S.pair A.f A.p)).rk - (M.map A.f).rk := by
  have h : (M.prodIso A.T X).hom ∘ₒ M.map (S.pair A.f A.p) =
      (M.map A.f).prod (M.map A.p) :=
    Hom.ext (M.prodIso_map_pair A.f A.p)
  rw [← (M.prodIso A.T X).rk_post, h, Hom.rk_prod, add_sub_cancel_left]
  rfl

def kernel (f : X ⟶ₚ Y) : PP X :=
  ⟨X, Y, f, S.id X⟩

theorem eval_kernel (f : X ⟶ₚ Y) : (kernel f).eval M = (M.map f).ker := by
  simp [kernel, eval]

def map (g : X ⟶ₚ Y) : PP Y :=
  ⟨A.V, A.T, A.f, g ∘ₚ A.p⟩

theorem eval_map (g : X ⟶ₚ Y) :
    (A.map g).eval M = (M.map g).map (A.eval M) := by
  simp [map, eval, Hom.comp_map]

def meetPull (B : PP Y) (g : X ⟶ₚ Y) : PP X where
  V := S.prod A.V B.V
  T := S.prod A.T (S.prod B.T Y)
  f := S.pair (A.f ∘ₚ S.fst _ _) (S.pair (B.f ∘ₚ S.snd _ _)
    (B.p ∘ₚ S.snd _ _ - g ∘ₚ A.p ∘ₚ S.fst _ _))
  p := A.p ∘ₚ S.fst _ _

private theorem eq_zero_pair (a : X ⟶ₚ Y) (b : X ⟶ₚ Z) (v : M.obj X) :
    M.map (S.pair a b) v = 0 ↔ M.map a v = 0 ∧ M.map b v = 0 := by
  rw [← (M.prodIso Y Z).injective.eq_iff, Model.prodIso_map_pair, map_zero]
  exact Prod.ext_iff

theorem eval_meetPull (B : PP Y) (g : X ⟶ₚ Y) :
    (A.meetPull B g).eval M = A.eval M ⊓ (M.map g).comap (B.eval M) := by
  ext x
  rw [Cut.mem_inf, Hom.mem_comap, mem_eval, mem_eval, mem_eval]
  change (∃ v, M.map (S.pair (A.f ∘ₚ S.fst A.V B.V) (S.pair (B.f ∘ₚ S.snd _ _)
    (B.p ∘ₚ S.snd _ _ - g ∘ₚ A.p ∘ₚ S.fst _ _))) v = 0 ∧
    M.map (A.p ∘ₚ S.fst _ _) v = x) ↔ _
  simp only [eq_zero_pair, Model.map_comp, Model.map_sub, Hom.comp_apply,
    Hom.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨v, ⟨a,b,c⟩, rfl⟩
    exact ⟨⟨_,a,rfl⟩,_,b,c⟩
  · rintro ⟨⟨v,a,rfl⟩,w,b,c⟩
    obtain ⟨u,h⟩ := (M.prodIso A.V B.V).surjective (v,w)
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    exact ⟨u,⟨a,b,c⟩,rfl⟩

theorem eval_top :
    (kernel (0 : X ⟶ₚ X)).eval M = ⊤ := by rw [eval_kernel, Model.map_zero, Hom.ker, Hom.zero_comap]

end PP

def Model.retainPP : M.Retain where
  ok X U := ∃ A : PP X, A.eval M = U
  top _ := ⟨_, PP.eval_top M⟩
  bot X := ⟨PP.kernel (S.id X), by rw [PP.eval_kernel, Model.map_id, Hom.ker, Hom.id_comap]⟩
  inf := by
    rintro X _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨A.meetPull B (S.id X), by simp [PP.eval_meetPull]⟩
  map := by
    rintro _ _ f _ ⟨A,rfl⟩
    exact ⟨_,A.eval_map M f⟩
  comap := by
    rintro X _ f _ ⟨A,rfl⟩
    exact ⟨(PP.kernel (0 : X ⟶ₚ X)).meetPull A f, by simp [PP.eval_meetPull, PP.eval_top]⟩

namespace Syn

variable [S.Sized] (A : Syn X)

theorem eval_retain (R : M.Retain) :
    R.cut (A.eval R.model) = A.eval M :=
  (R.forget_cut _).symm.trans (A.eval_post R.model R.forget).symm

theorem ok_eval (R : M.Retain) : R.ok X (A.eval M) :=
  A.eval_retain M R ▸ R.ok_cut _

theorem exists_pp : ∃ P : PP X, P.eval M = A.eval M :=
  A.ok_eval M M.retainPP

/-- Representation on finitely many models by a common PP. -/
theorem exists_pp_many {ι : Type} [Finite ι] (N : ι → S.Model C) :
    ∃ P : PP X, ∀ i, P.eval (N i) = A.eval (N i) := by
  let L := (C.sumTransport ι).model N (fun _ => trivial)
  have ev (B : Syn X) :
      Cut.pi (fun i => B.eval (N i)) = B.eval L :=
    (sumLink_relCut _).unique
      (B.relSmall ((C.sumTransport ι).modelRoot N (fun _ => trivial)))
  obtain ⟨P,hP⟩ := A.exists_pp L
  exact ⟨P, congrFun
    (Cut.pi_injective ((ev P.syn).trans (hP.trans (ev A).symm)))⟩

theorem exists_pp_two (N : S.Model C) :
    ∃ P : PP X, P.eval M = A.eval M ∧ P.eval N = A.eval N := by
  obtain ⟨P,hP⟩ := A.exists_pp_many (fun b : Bool => if b then M else N)
  exact ⟨P,hP true,hP false⟩

theorem exists_pp_three (N L : S.Model C) :
    ∃ P : PP X, P.eval M = A.eval M ∧ P.eval N = A.eval N ∧ P.eval L = A.eval L := by
  obtain ⟨P,hP⟩ := A.exists_pp_many (fun i : Fin 3 => if i = 0 then M else if i = 1 then N else L)
  exact ⟨P,hP 0,hP 1,hP 2⟩

end Syn

/-- All cuts on the generator objects are Syn. -/
def Model.SynFull : Prop := ∀ {X} (U : (M.obj X).Cut), ∃ A : Syn X, A.eval M = U

theorem Model.retainPP_synFull [S.Sized] : M.retainPP.model.SynFull := by
  intro X U
  obtain ⟨P,hP⟩ := M.retainPP.ok_cut U
  exact ⟨P.syn, M.retainPP.kit.cut_injective ((P.syn.eval_retain M _).trans hP)⟩

variable {M} {N L : S.Model C}

theorem Model.SynFull.rel (h : M.SynFull) (R : (M.obj X ×ₒ M.obj Y).Cut) :
    ∃ A : RelSyn X Y, A.eval M = R := by
  obtain ⟨A,hA⟩ := h ((M.prodIso X Y).symm.cut R)
  exact ⟨.ofSyn A, by simp [hA]⟩

/-! ## Naturality for maps of models -/

theorem PP.natural (P : PP X) (t : M.NatTrans N) :
    (t.app X).map (P.eval M) ≤ P.eval N := by
  rw [Hom.gc]
  rintro _ ⟨v,hv,rfl⟩
  change M.map P.f v = 0 at hv
  exact (mem_eval ..).mpr ⟨t.app P.V v,
    by rw [← t.naturality_apply, hv, map_zero],
    (t.naturality_apply P.p v).symm⟩

theorem Syn.natural [S.Sized] (A : Syn X) (t : M.NatTrans N) :
    (t.app X).map (A.eval M) ≤ A.eval N := by
  obtain ⟨P,hm,hn⟩ := A.exists_pp_two M N
  rw [← hm, ← hn]
  exact P.natural t

theorem Syn.naturalIso [S.Sized] (A : Syn X) (e : M.NatIso N) :
    (e.app X).cut (A.eval M) = A.eval N := by
  refine le_antisymm (A.natural e.hom) ?_
  have h : (e.app X).symm.cut (A.eval N) ≤ A.eval M := A.natural e.symm.hom
  simpa using (e.app X).cut.monotone h

theorem RelSyn.natural [S.Sized] (R : RelSyn X Y) (t : M.NatTrans N) :
    ((t.app X).prodMap (t.app Y)).map (R.eval M) ≤ R.eval N := by
  have h :
      (t.app X).prodMap (t.app Y) ∘ₒ (M.prodIso X Y).hom =
      (N.prodIso X Y).hom ∘ₒ t.app _ :=
    Hom.ext fun v => Prod.ext
      (t.naturality_apply (S.fst X Y) v)
      (t.naturality_apply (S.snd X Y) v)
  rw [← R.ofSyn_toSyn, eval_ofSyn, eval_ofSyn,
    Obj.Iso.cut_eq_map, ← Hom.comp_map, h, Hom.comp_map]
  exact (N.prodIso X Y).cut.monotone (R.toSyn.natural t)

theorem RelSyn.naturalIso [S.Sized] (R : RelSyn X Y) (e : M.NatIso N) :
    ((e.app X).prod (e.app Y)).cut (R.eval M) = R.eval N := by
  refine le_antisymm (R.natural e.hom) ?_
  let p := (e.app X).prod (e.app Y)
  have h : p.symm.cut (R.eval N) ≤ R.eval M := by
    rw [show p.symm = _ from Obj.Iso.prod_symm _ _]
    exact R.natural e.symm.hom
  simpa using p.cut.monotone h

/-! ## Rank scaling -/

namespace Model

theorem NatIso.rk_map (e : M.NatIso N) (f : X ⟶ₚ Y) : (M.map f).rk = (N.map f).rk := by
  rw [← (e.app Y).rk_post, e.naturality, (e.app X).rk_pre]

/-- All ranks in N are scaled from M by c. -/
structure ScaleTo (M N : S.Model C) (c : ℝ) : Prop where
  rk {X Y : S.Obj} (f : X ⟶ₚ Y) :
    (N.map f).rk = (M.map f).rk * c

namespace ScaleTo

variable {c c' : ℝ} (h : M.ScaleTo N c)
include h

theorem vol (X : S.Obj) : (N.obj X).vol = (M.obj X).vol * c := by
  simpa using h.rk (S.id X)

theorem len [S.Sized] (A : Syn X) :
    len (A.eval N) = len (A.eval M) * c := by
  obtain ⟨P,hm,hn⟩ := A.exists_pp_two M N
  rw [← hm, ← hn, PP.len_eval, PP.len_eval, h.rk, h.rk, sub_mul]

theorem gap [S.Sized] (A B : Syn X) :
    gap (A.eval N) (B.eval N) = gap (A.eval M) (B.eval M) * c := by
  rw [HeckeWeil.AR.gap, HeckeWeil.AR.gap, ← Syn.eval_inf, ← Syn.eval_inf, h.len, h.len, sub_mul]

theorem trans (k : N.ScaleTo L c') : M.ScaleTo L (c * c') :=
  ⟨fun f => by rw [k.rk, h.rk, mul_assoc]⟩

theorem iso (e : N.NatIso L) : M.ScaleTo L c :=
  ⟨fun f => by rw [← e.rk_map, h.rk]⟩

theorem iso' (e : M.NatIso L) : L.ScaleTo N c :=
  ⟨fun f => by rw [← e.rk_map, h.rk]⟩

theorem pre {T : AddSeed} (F : T.AddFun S) : (M.pre F).ScaleTo (N.pre F) c :=
  ⟨fun f => h.rk (F.map f)⟩

theorem le [S.Sized] [C.Strict] {A B : Syn X} (hM : A.eval M ≤ B.eval M) :
    A.eval N ≤ B.eval N := by
  rw [← gap_eq_zero, h.gap, gap_eq_zero.mpr hM, zero_mul]

theorem eq [S.Sized] [C.Strict] {A B : Syn X} (hM : A.eval M = B.eval M) :
    A.eval N = B.eval N :=
  le_antisymm (h.le hM.le) (h.le hM.ge)

end ScaleTo

/-! ## Pure exactness -/

/-- Short exact with additive ranks. -/
structure PureShort (i : M.NatTrans N) (p : N.NatTrans L) : Prop where
  short (X : S.Obj) : (i.app X).Short (p.app X)
  rk {X Y : S.Obj} (f : X ⟶ₚ Y) :
    (N.map f).rk = (M.map f).rk + (L.map f).rk

namespace PureShort

variable {i : M.NatTrans N} {p : N.NatTrans L} (h : PureShort i p)
include h
variable [S.Sized]

theorem len_add (A : Syn X) :
    len (A.eval N) = len (A.eval M) + len (A.eval L) := by
  obtain ⟨P,hm,hn,hl⟩ := A.exists_pp_three M N L
  rw [← hm, ← hn, ← hl, PP.len_eval, PP.len_eval, PP.len_eval, h.rk, h.rk, add_sub_add_comm]

variable [C.Strict]

private theorem comap_iff_map (A : Syn X) :
    (i.app X).comap (A.eval N) = A.eval M ↔
    (p.app X).map (A.eval N) = A.eval L := by
  have s := h.short X
  have k : len ((i.app X).comap (A.eval N)) + len ((p.app X).map (A.eval N)) =
      len (A.eval M) + len (A.eval L) := by
    rw [← Hom.len_map_of_injective s.injective, Hom.map_comap, s.exact.range,
      inf_comm, add_comm, Hom.rank, h.len_add]
  constructor
  · intro e
    rw [e] at k
    exact eq_of_len_eq (A.natural _) (add_left_cancel k)
  · intro e
    rw [e] at k
    exact (eq_of_len_eq (((i.app X).gc _ _).mp (A.natural _)) (add_right_cancel k).symm).symm

theorem map_ker (f : X ⟶ₚ Y) :
    (p.app X).map (N.map f).ker = (L.map f).ker := by
  suffices (i.app X).comap (N.map f).ker = (M.map f).ker from
    (h.comap_iff_map ((⊥ : Syn Y).comap f)).mp this
  ext x
  rw [Hom.mem_comap, Hom.mem_ker, Hom.mem_ker, ← i.naturality_apply]
  rw [← _root_.map_zero (i.app Y), (h.short Y).injective.eq_iff]

/-- Syn cuts take the sequence to a short exact sequence: surjectivity. -/
theorem map (A : Syn X) : (p.app X).map (A.eval N) = A.eval L := by
  obtain ⟨P,hn,hl⟩ := A.exists_pp_two N L
  rw [← hn, ← hl, PP.eval, PP.eval, ← Hom.comp_map, p.naturality, Hom.comp_map, h.map_ker]

/-- Syn cuts take the sequence to a short exact sequence: restriction. -/
theorem comap (A : Syn X) : (i.app X).comap (A.eval N) = A.eval M :=
  (h.comap_iff_map A).mpr (h.map A)

end PureShort

end Model

end OAI.NumberTheory.ShaFiniteness.AddSeed

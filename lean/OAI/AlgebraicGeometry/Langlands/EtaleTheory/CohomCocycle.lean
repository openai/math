module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafCocycle
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resite

/-! # Čech $H^1$ and low-degree cochain criterion -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {X Y : Spc} {P : Family X} {S T : Site}

private lemma cls_eq (A : Cx) (x y : A.X 1) (hx hy) :
    A.cls x hx = A.cls y hy ↔ ∃ b, A.d 0 b = x - y := by
  rw [← sub_eq_zero, ← A.cls_sub]
  exact ⟨A.exact_of_cls, fun ⟨b,h⟩ => (A.cls_congr h.symm).trans (A.cls_d b)⟩

private lemma single_zero (A : Bix) :
    Surjective (A.single (show 0+0=0 from rfl)) := by
  intro x
  refine ⟨A.coord rfl x, A.ext ?_⟩
  rintro (_|i) (_|j) e <;> try omega
  exact A.coord_single_same ..

private lemma single_one (A : Bix) (x y : A.X 1 0) (a b : A.X 0 1) :
    A.single rfl x + A.single rfl a = A.single rfl b - A.single rfl y ↔
    x = -y ∧ a = b := by
  constructor
  · intro h
    have h1 := congrArg (A.coord (show 1+0=1 from rfl)) h
    have h0 := congrArg (A.coord (show 0+1=1 from rfl)) h
    simp [Bix.coord_single_same, Bix.coord_single_other] at h1 h0
    exact ⟨h1,h0⟩
  · rintro ⟨rfl,rfl⟩
    rw [map_neg, sub_eq_add_neg]
    exact add_comm ..

lemma Coeff.aug_eq_iff (D : Coeff X)
    (x : D.Ob.X 1) (hx)
    (y : (D.cech P).total.X 1) (hy)
    (z : (D.term 0).Cocycle P)
    (e : y = (D.cech P).bix.single (show 1+0=1 from rfl) z.cochain) :
    (D.aug P).H 1 (D.Ob.cls x hx) = (D.cech P).total.cls y hy ↔
      ∃ b : (D.term 0).LocalData P, b.diff = -z ∧ b.map (D.d 0) = .global x := by
  let w (b : (D.term 0).LocalData P) : (D.cech P).total.X 0 :=
    (D.cech P).bix.single (show 0+0=0 from rfl) b.cochain
  have hw : Surjective w := (single_zero _).comp Psh.LocalData.cochain_surjective
  rw [Cx.Hom.H_cls, cls_eq, hw.exists]
  apply exists_congr
  intro b
  rw [e, D.aug_f]
  unfold w
  rw [Bix.d_single, sgn_zero, one_smul, single_one]
  rw [← Psh.Cocycle.cochain_injective.eq_iff, ← Psh.LocalData.cochain_injective.eq_iff,
    ← Psh.LocalData.alt_cochain]
  rfl

namespace Psh

variable (A : Psh X)

/-- Coaugmentation into resolved cochains of degree zero. -/
abbrev includeZero (S : Site) : A.Hom ((A.derived S).term 0) :=
  (A.one.unit S).term 0

lemma d_includeZero (S : Site) (u : Y ⟶ X) (x) :
    ((A.derived S).d 0).app u ((A.includeZero S).app u x) = 0 :=
  ((A.pull u).includeCycles S x).2

variable {A} {B : Psh X}

namespace Cocycle

variable (z z' : A.Cocycle P)

/-- The cochain in total degree one, Čech degree one. -/
def single : (A.one.cech P).total.X 1 :=
  (A.one.cech P).bix.single (show 1+0=1 from rfl) z.cochain

lemma d_single : (A.one.cech P).total.d 1 z.single = 0 := by
  rw [single, Bix.d_single]
  have h : ((A.one.cech P).bix.d 1).f 0 z.cochain = 0 := z.alt_cochain
  have v : ((A.one.cech P).bix.col 1).d 0 z.cochain = 0 := rfl
  rw [h, v, map_zero, map_zero, smul_zero, zero_add]

def cechClass : (A.one.cech P).total.H 1 :=
  (A.one.cech P).total.cls z.single z.d_single

def cls (h : P.Cover S) : A.H S 1 :=
  A.one.fromCech h 1 z.cechClass

lemma cechClass_add : (z + z').cechClass = z.cechClass + z'.cechClass := by
  unfold cechClass
  rw [← Cx.cls_add]
  exact Cx.cls_congr _ (map_add ((A.one.cech P).bix.single (show 1+0=1 from rfl)) _ _)

lemma cechClass_map (f : A.Hom B) :
    (f.one.cech P).total.H 1 z.cechClass = (z.map f).cechClass := by
  unfold cechClass
  rw [Cx.Hom.H_cls]
  exact Cx.cls_congr _ ((f.one.cech P).bix.total_single (show 1+0=1 from rfl) _)

lemma cechClass_pull {Q : Family Y} {u : Y ⟶ X} (g : Q.Hom P u) :
    (A.one.refine g).total.H 1 z.cechClass = (z.pull g).cechClass := by
  unfold cechClass
  rw [Cx.Hom.H_cls]
  refine Cx.cls_congr _ (((A.one.refine g).bix.total_single (show 1+0=1 from rfl) _).trans ?_)
  exact congrArg _ (funext fun w =>
    z.natural (P.meetSlice _ 0) (P.meetSlice _ 1) (g.meet w))

variable (h : P.Cover S)

lemma cls_add : (z + z').cls h = z.cls h + z'.cls h := by
  simp only [cls, cechClass_add, map_add]

def classMap (h : P.Cover S) : A.Cocycle P →+ A.H S 1 :=
  AddMonoidHom.mk' (fun z => z.cls h) (fun z z' => cls_add z z' h)

lemma cls_zero : (0 : A.Cocycle P).cls h = 0 := map_zero (classMap (A := A) h)
lemma cls_neg : (-z).cls h = -z.cls h := map_neg (classMap h) z
lemma cls_sub : (z-z').cls h = z.cls h - z'.cls h := map_sub (classMap h) z z'

lemma cls_resite (i : S.Inclusion T) : A.resite i 1 (z.cls h) = z.cls (i.cover h) :=
  A.one.resite_fromCech i h 1 _

lemma cls_map (f : A.Hom B) : f.H S 1 (z.cls h) = (z.map f).cls h := by
  unfold cls
  rw [← cechClass_map]
  exact f.one.fromCech h 1 z.cechClass

lemma cls_pull {Q : Family Y} (h' : Q.Cover S) {u : Y ⟶ X} (g : Q.Hom P u) :
    A.pullH S u 1 (z.cls h) = (z.pull g).cls h' := by
  unfold cls
  have a := A.one.pull_fromCech h h' g 1 z.cechClass
  rw [cechClass_pull] at a
  exact a

lemma cls_refine {Q : Family X} (h' : Q.Cover S) (g : Q.Hom P (𝟙 X)) :
    z.cls h = (z.pull g).cls h' :=
  (A.pullH_id S 1 _).symm.trans (z.cls_pull h h' g)

/--
Explicit low-degree witness criterion.
In words: $x$ represents $[z]$ iff there are local 0-cochains $b$
with $b_s - b_t = z_{st}$ and $db=x$.
-/
lemma eq_cls_iff (x : (A.R S).X 1) (hx) :
    (A.R S).cls x hx = z.cls h ↔
      ∃ b : ((A.derived S).term 0).LocalData P,
        b.diff = -z.map (A.includeZero S) ∧ b.map ((A.derived S).d 0) = .global x := by
  rw [cls]
  change (A.derived S).Ob.cls x hx = _ ↔ _
  rw [← (A.one.desc_derived h 1).1.eq_iff, A.one.aug_fromCech,
    cechClass, Cx.Hom.H_cls]
  exact (A.derived S).aug_eq_iff x hx _ _ _
    (((A.one.unit S).cech P).bix.total_single (show 1+0=1 from rfl) z.cochain)

lemma pull_member (i) : A.pullH S (P.u i) 1 (z.cls h) = 0 := by
  generalize e : z.cls h = y
  induction y using Cx.induction with
  | cls x hx =>
    obtain ⟨b,_,d⟩ := (z.eq_cls_iff h x hx).mp e.symm
    have t : ((A.pull _).R S).d 0 (b.val (P.slice i)) =
        (A.pullR S (P.u i)).f 1 x := congrArg (fun a => a.val (P.slice i)) d
    rw [pullH, Cx.Hom.H_cls]
    exact (Cx.cls_congr _ t.symm).trans (Cx.cls_d ..)

lemma Coboundary.cls {z : A.Cocycle P} (hc : z.Coboundary) : z.cls h = 0 := by
  obtain ⟨a,rfl⟩ := hc
  symm
  rw [← (A.R S).cls_zero, eq_cls_iff]
  refine ⟨-(a.map (A.includeZero S)), ?_, ?_⟩
  · rw [LocalData.diff_neg, LocalData.diff_map]
  · ext
    simp [d_includeZero]

end Cocycle

/-- Sections compute cohomology in degree zero on all charts. -/
def H0Correct (A : Psh X) (S : Site) : Prop :=
  ∀ ⦃U⦄ (u : U ⟶ X), S.Chart u → Bijective ((A.pull u).enter S)

namespace H0Correct

variable (a : A.H0Correct S)
include a

lemma injective (u : Y ⟶ X) (hu : S.Chart u) :
    Injective ((A.includeZero S).app u) :=
  fun _ _ e => (a u hu).1 (Cx.cls_congr ((A.pull u).R S) e)

lemma lift (u : Y ⟶ X) (hu : S.Chart u) (b)
    (h : ((A.derived S).d 0).app u b = 0) : ∃ x, (A.includeZero S).app u x = b := by
  obtain ⟨x,hx⟩ := (a u hu).2 (((A.pull u).R S).cls b h)
  exact ⟨x, congrArg ((A.pull u).R S).H0 hx⟩

lemma cls_zero_iff (h : P.Cover S) (z : A.Cocycle P) :
    z.cls h = 0 ↔ z.Coboundary := by
  refine ⟨fun e => ?_, fun e => e.cls h⟩
  obtain ⟨b,g,d⟩ := (z.eq_cls_iff h 0 (map_zero _)).mp (by rw [Cx.cls_zero, e])
  choose x hx using fun i => a.lift _ (h.chart i) (b.val (P.slice i))
    ((congrArg (fun c => c.val (P.slice i)) d).trans (map_zero _))
  have f : (LocalData.of x).map (A.includeZero S) = b :=
    LocalData.slice_ext (fun i => by rw [LocalData.map_val, LocalData.of_slice, hx])
  refine ⟨-LocalData.of x, ?_⟩
  have f' : (-LocalData.of x).map (A.includeZero S) = -b := by rw [← f]; ext; simp
  apply Cocycle.map_injective h _ (fun _ => a.injective)
  beta_reduce
  rw [← LocalData.diff_map, f', LocalData.diff_neg, g, neg_neg]

lemma exists_cocycle (h : P.Cover S) (y : A.H S 1)
    (hy : ∀ i, A.pullH S (P.u i) 1 y = 0) :
    ∃ z : A.Cocycle P, y = z.cls h := by
  induction y using Cx.induction with
  | cls x hx =>
    let D := A.derived S
    choose b₀ hb using fun i =>
      (D.val (P.u i)).exact_of_cls (x := (D.ρ (P.u i)).f 1 x)
        (hx := (D.ρ (P.u i)).cocycle hx) (hy i)
    let b : (D.term 0).LocalData P := .of b₀
    have d : b.map (D.d 0) = .global x :=
      LocalData.slice_ext (fun i => by
        simp only [b, LocalData.map_val, LocalData.of_slice]
        exact hb i)
    have db {U} {u : U ⟶ X} (s : P.Slice u) :
        (D.d 0).app u (b.val s) = (D.ρ u).f 1 x := congrArg (fun c => c.val s) d
    obtain ⟨z,hz⟩ := Cocycle.lift h _ (fun _ => a.injective) (-b.diff)
      (fun _ u hu s t => a.lift u hu _ (by
        change (D.d 0).app u (-(b.val t - b.val s)) = 0
        rw [map_neg, map_sub, db, db, sub_self, neg_zero]))
    exact ⟨z, (z.eq_cls_iff h x hx).mpr ⟨b, by rw [hz, neg_neg], d⟩⟩

end H0Correct
end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory

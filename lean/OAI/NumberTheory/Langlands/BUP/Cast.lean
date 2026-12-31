module

public import OAI.NumberTheory.Langlands.PerformLink
public import OAI.NumberTheory.Langlands.BUP.UltraDef
import OAI.NumberTheory.Langlands.BUP.Assemble
import OAI.NumberTheory.Langlands.DG.Component

/-!
# Actions on a bounded ultraproduct

A family of performed actions assembles to an action on the pre-category
if each actor preserves bulk (`Safe.bulk`), then on the quotient if each
preserves negligible (`Safe.neg`). Keep the two performances bundled
as a `Cast` with their compatibility at evaluation and at the quotient.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BUP
open _root_.CategoryTheory DG
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable (K : BUP U C) [Stable K.pre] {A : Ac.{0}} [Tensor A]

abbrev evalAF (i : I) := acFunctor (K.eval i).h

lemma eval_ext {X Y : K.pre.triCat.ac} {f g : Mor X Y}
    (h : ∀ i, (K.evalAF i).map f = (K.evalAF i).map g) : f = g :=
  DGCat.pi_hom_ext (X := X.1) (Y := Y.1) h

lemma eval_iso {X Y : K.pre.triCat.ac} {f : Mor X Y}
    (h : ∀ i, ((K.evalAF i).map f).IsIso) : f.IsIso := by
  have v := (DGCat.isIso_pi (X := X.1) (Y := Y.1) (f := f)).mpr (fun i => ⟨h i⟩)
  exact v.1

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

def strictOver {D E : DGCat.{0}} [Stable D] [Stable E] (F : Strict D E) :
    OverAF (acFunctor F.h) :=
  ⟨.mkDiag F.enh, fun {X Y} u => @Strict.enh_h_map _ _ F X Y u⟩

def pit (i) : OverAF (K.evalAF i) := strictOver (K.eval i)

lemma pit_enh (i) : (K.pit i).enh = (K.eval i).enh := rfl

abbrev qAF := acFunctor K.q.h

/-- Data of a performance assembled and descended. -/
structure Cast (s : ∀ i, Performance (C i) A) where
  pre : Performance K.pre A
  endgame : Performance K.cat A
  eval (i : I) : Meeting pre (s i) (K.pit i)
  quote : Meeting pre endgame (.basic K.q)

/-- Bulk and negligibility criteria for actor-wise assembly.
Defined without requiring pre-stability. -/
structure Safe (s : ∀ i, Performance (C i) A) : Prop where
  bulk (a : A) (X : K.pre.Obj) : K.Bulk fun i => (s i).action (X.1 i) a
  neg (a : A) (X : K.pre.Obj) : K.kernel X → K.Neg fun i => (s i).action (X.1 i) a

section

variable {D : DGCat.{0}} [Stable D]
  {f g : AF D.triCat.ac K.pre.triCat.ac} (F : OverAF f) (G : OverAF g)

private lemma seq_pit (i) :
    (F.seq (K.pit i)).enh = (K.look i).h.obj F.enh :=
  by rw [OverAF.seq_enh, pit_enh]; exact Strict.enh_comp ..

lemma lift_eval
    (t : ∀ i, AT (f.seq (K.evalAF i)) (g.seq (K.evalAF i)))
    (h : ∀ i, (F.seq (K.pit i)).promoted (G.seq (K.pit i)) (t i)) :
    ∃ u, F.promoted G u ∧ ∀ i, u.post (K.evalAF i) = t i := by
  choose a e using h
  obtain ⟨x,p⟩ := K.hom_exists fun i =>
    Aligned.adjust (a i) (K.seq_pit ..) (K.seq_pit ..)
  refine ⟨_, F.promoted_under _ x, fun i => ?_⟩
  rw [← e i]
  refine AT.ext fun X => ?_
  have hpi := ((Aligned.of_eq (p i)).trans (Aligned.adj ..)).vertex X
  have hx : atV ((K.look i).h.map x) X = (K.eval i).h.map (atV x X) :=
    atV_post _ x X
  exact @Aligned.eq (C i).Obj _ ((f X).1 i) ((g X).1 i) _ _
    ((Aligned.of_eq hx.symm).trans hpi)

end

section

variable {f f' : AF K.pre.triCat.ac K.pre.triCat.ac}
  {g g' : ∀ i, AF (C i).triCat.ac (C i).triCat.ac}
  {F : OverAF f} {F' : OverAF f'} {G : ∀ i, OverAF (g i)} {G' : ∀ i, OverAF (g' i)}
  (p : ∀ i, Join (K.pit i) (K.pit i) F (G i))
  (q : ∀ i, Join (K.pit i) (K.pit i) F' (G' i))

private lemma lift_at {b : ∀ i, AT (g i) (g' i)} (h : ∀ i, (G i).promoted (G' i) (b i)) :
    ∃ a, F.promoted F' a ∧ ∀ i, (p i).link.Rel (q i).link a (b i) := by
  obtain ⟨a,t,r⟩ := K.lift_eval _ _ _ (fun i => (p i).give_promoted (q i) (h i))
  exact ⟨a,t, fun i => (p i).rel_give (q i) (r i)⟩

private lemma lift_ai {b : ∀ i, AI (g i) (g' i)} (h : ∀ i, (G i).promoted (G' i) (b i).hom) :
    ∃ a : AI f f', F.promoted F' a.hom ∧ ∀ i, (p i).link.Rel (q i).link a.hom (b i).hom := by
  obtain ⟨a,t,r⟩ := K.lift_at p q h
  refine ⟨a.iso ?_, t, r⟩
  intro X
  exact K.eval_iso fun i => ((r i).isIso_cmp X).mp (IsoA.hom_isIso _)

end

namespace Safe
variable {K} {s : ∀ i, Performance (C i) A} (w : K.Safe s)
include w

private lemma first (a : A) :
    ∃ (f : AF K.pre.triCat.ac K.pre.triCat.ac) (F : OverAF f),
      (∀ i, Nonempty (Join (K.pit i) (K.pit i) F ((s i).perform.obj a))) ∧
      (∀ X, K.kernel X → K.kernel (f X)) := by
  let d (i) := ((s i).perform.obj a).enh.comp (K.pit i).enh
  have h (X) : K.Bulk (fun i => (d i).ob X) := w.bulk a _
  let B : Enh K.pre K.pre := K.assemble d h
  refine ⟨_, .basic B, ?_, fun X => w.neg a X⟩
  intro i
  have e : (K.pit i).enh.comp B = d i := by
    rw [pit_enh, Strict.enh_comp]
    exact K.assemble_proj _ _ i
  exact Join.nonempty (by rw [OverAF.basic_enh]; exact ⟨eqToIso e.symm⟩)

lemma pre_only :
    ∃ r : Performance K.pre A, (∀ i, Nonempty (Meeting r (s i) (K.pit i))) ∧
    (∀ a X, K.kernel X → K.kernel (r.data.obj a X)) := by
  choose f F joins neg using w.first
  let p := fun a i => (joins a i).some
  choose map prom rel using fun a b g =>
    K.lift_at (p a) (p b) (fun i => (s i).perform.arrow g)
  choose assoc promA relA using fun a b =>
    K.lift_ai (fun i => (p a i).seq (p b i)) (p _) (fun i => (s i).perform.assoc a b)
  obtain ⟨unit,promU,relU⟩ := K.lift_ai (p _) (fun _ => .id _) (fun i => (s i).perform.unit)
  let T : Orch K.pre.triCat.ac A := ⟨f, fun {_ _} => map _ _, assoc, unit⟩
  let t : Perform T := ⟨F, fun {_ _} => prom _ _, promA, promU⟩
  let b (i) : Orch.Bridge T (s i).data (K.evalAF i) :=
    ⟨⟨fun a => (p a i).link, fun g => rel _ _ g i⟩, fun a c => relA a c i, relU i⟩
  have sound : T.Sound := by
    intro X v y m n e
    exact K.eval_ext fun i => ((b i).compat m n).mp ((s i).sound _ e)
  exact ⟨⟨T,t,sound⟩, fun i => ⟨⟨b i,fun a => (p a i).prom⟩⟩, neg⟩

/-- The assembled actions. Use with pre-stability installed (`letI := v.pre_stable`). -/
theorem cast (v : K.Valid) : Nonempty (K.Cast s) := by
  obtain ⟨p,g,n⟩ := w.pre_only
  have vv : IsVerdier K.kernel (OverAF.basic K.q).enh := by rw [OverAF.basic_enh]; exact v.verdier
  obtain ⟨t,⟨m⟩⟩ := vv.descend p n
  exact ⟨⟨p,t,fun i => (g i).some,m⟩⟩

end Safe
end OAI.NumberTheory.Langlands.BUP

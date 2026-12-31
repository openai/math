module

public import OAI.NumberTheory.Langlands.AG.Wing.Crest
public import OAI.NumberTheory.Langlands.AG.Wing.Fire.Torch.Passage
public import OAI.NumberTheory.Langlands.AG.Gr.Articulate
public import OAI.NumberTheory.Langlands.AG.Gr.Approximate

/-! # Approximability of the exceptional wing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open Gr GD perfection

def Transfer (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] : Prop :=
  ∀ ⦃X Y : Space k⦄ ⦃G : GD X⦄ ⦃H : GD Y⦄ ⦃f : X ⟶ Y⦄
    (u : G.Map H f) [IsIso f] [IsIso u.arr], Approximable p G ↔ Approximable p H

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
variable {X Y B : Space k} [Gr B] [ChartedAPI k] [Infinite k] [StageAPI k]

lemma pageant (tr : Transfer k p) (hb : Actor B)
    {a : Ac (B.perfection p) (Y.perfection p)} {b : Ac B Y} (hy : b.Stage)
    {i : Y.perfection p ⟶ Y} (hi : PerfectEquiv p i)
    (e : ∀ {A} (g : B.perfection p A) (x : Y.perfection p A),
        i.app (a.act g x) = b.act ((proj p B).app g) (i.app x)) :
    Approximable p a.gd := by
  let j := homLift p i
  let h := Space.prod.map (𝟙 (B.perfection p)) j
  have je : PerfectEquiv p j := .of_comp_right hi (.proj p Y)
  have := (hy.qp.perfection p).qcSepScheme
  have := je.isIso
  have := ((hb.qp.perfection p).prod (hy.qp.perfection p)).charted.isPerfect p
  have w : a.mor ≫ j = h ≫ (b.perfection p).mor :=
    perfection.hom_ext p (Space.hom_ext fun _ z => e z.1 z.2)

  have eq : a.Equivariant (b.perfection p) j :=
    fun _ g x => congrArg (·.app (g, x)) w
  have : IsIso eq.gdMap.arr := (isIso_iff_bijective h).mpr fun A =>
    Function.bijective_id.prodMap ((isIso_iff_bijective j).mp inferInstance A)
  exact (tr eq.gdMap).mpr (hy.approx p hb)


variable [AmpleAPI] [Grass.API] [CartierAPI] [StampAPI]
variable {ι : Type} [Fintype ι] {u : Stem X ι} {F : Fire p u Y} {G : GD Y} {L : F.Torch G}
variable {a : Ac (B.perfection p) (X.perfection p)} {m : a.gd.Map G F.sp}
open ProjSpace

lemma q_approx (tr : Transfer k p) (hb : Actor B) {d} (h : u.Clean d) (ha : IsAffine X)
    (ramp : F.Ramp G) (D : L.Show m) (c : Ac B u.C)
    (eq : articulate D.C = c.perfection p) :
    Approximable p D.Q.gd := by
  let q := articulate D.Q
  have qa : q.Equivariant (c.perfection p) (u.q.perfection p) := eq ▸ articulate_eqv D.q
  have aff := u.closed_c.affine.isAffine ha
  obtain ⟨r, hr⟩ := L.transform ramp
  let mq : q.gd.Map L.act.gd F.rq := (articulateMap D.Q).trans D.rq.map
  let E := L.stamp.L.pull mq
  let x : Glove E.val (O1 u.C (Option ι)) := ⟨proj p u.Q, Iso.refl _⟩

  let z := Space.prod.map (proj p B) (proj p u.C)
  have pe : PerfectEquiv p z := fun A _ =>
    (PerfectEquiv.proj p B A).prodMap (PerfectEquiv.proj p u.C A)
  have red := ((hb.qp.perfection p).prod (h.body_C.qp.perfection p)).charted.reduced
  let j := Space.prod.map (𝟙 (B.perfection p)) (u.q.perfection p)
  let c0 := Space.prod.map (𝟙 (B.perfection p)) (u.c.perfection p) ≫ m.arr

  have feeds : Streams E (fun i => (F.v.v i).pull F.rq)
      (fun i k => (r i k).pull (mq.arr ≫ L.act.map.arr)) :=
    fun {A t _ _} e i => hr (e.push mq)
      ((u.q.perfection p ≫ u.c.perfection p).app t) (congrArg (·.app t) F.rq_π.symm) i
  have coords i : x.read (coord u.C i) = (F.v.v i).pull F.rq := rfl
  have w : mq.arr ≫ L.act.map.arr = j ≫ c0 := rfl
  rw [w] at feeds
  obtain ⟨q', i, hy, hi, w⟩ := crest (a := q) (E := E) hb aff h.body_Q x (.proj p u.Q) z pe red j rfl
    c.mor (Space.hom_ext fun _ b => congrArg ((proj p u.C).app) (qa b.1 b.2))
      (fun i k => (r i k).pull c0) (by rw [funext coords]; exact feeds)
  exact (tr (articulateMap D.Q)).mp (pageant tr hb (a := q) hy hi w)

end OAI.NumberTheory.Langlands.AG.Wing

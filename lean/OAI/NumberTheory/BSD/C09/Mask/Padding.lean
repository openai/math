module

public import OAI.NumberTheory.BSD.C09.Mask.Extract
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Ultra.Exact

/-!
# Matching padded products

Transport rectangles, fixed paints and edges. In particular we can
transfer an entire probe with constant base arms, additional spectator
on the left, and amp'd tape on the right.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj Filter Topology

variable {A B C : AC} [A.Tensor] [B.Tensor] [C.Tensor]
  {p : Path A B C}
  {X Y Z : Index → A.Bundle} {x y z : C.Bundle}

namespace Pair

variable {r : Pair p X x} {s : Pair p Y y} {t : Pair p Z z}
variable {U : (i : Index) → (X i).Cut} {u : x.Cut}
  {V : (i : Index) → (Y i).Cut} {v : y.Cut}

lemma of_mid {a : r.mid.Cut} (h : r.pre.fiber.relCut U a) (k : r.post.fiber.relCut u a) :
    r.Match U u :=
  Eq.trans h (Eq.symm k)

lemma post_cut (r : Pair p X x) (u : x.Cut) :
    r.post.fiber.relCut u (r.post.fiber.cut u) := rfl

lemma Match.tens (h : r.Match U u) (k : s.Match V v) :
    (r.tens s).Match (fun i => U i ⊗ₛ V i) (u ⊗ₛ v) :=
  of_mid ((r.pre.fiber.rel_incl h.rel).tens (s.pre.fiber.rel_incl k.rel)).range
    ((r.post_cut u).tens (s.post_cut v))

lemma Match.cross (h : r.Match U u) (k : s.Match V v) :
    (r.tens s).Match (fun i => (U i).cross (V i)) (u.cross v) :=
  (h.tens s.top).sup (r.top.tens k)

private def Via (r : Pair p X x) (s : Pair p Y y)
    (f : (i : Index) → (X i).fiber ≅ₒ (Y i).fiber) (g : x.fiber ≅ₒ y.fiber) : Prop :=
  ∃ e, r.pre.fiber.relIso s.pre.fiber f e ∧ r.post.fiber.relIso s.post.fiber g e

private lemma Match.via (h : r.Match U u) {f g} (w : Via r s f g) :
    s.Match (fun i => (f i).hom.map (U i)) (g.hom.map u) := by
  obtain ⟨_,a,b⟩ := w
  exact of_mid (a.hom.map h.rel) (b.hom.map (r.post_cut u))

private lemma braid (r : Pair p X x) (s : Pair p Y y) :
    Via (r.tens s) (s.tens r) (fun _ => Obj.braid ..) (Obj.braid ..) :=
  ⟨_, r.pre.fiber.rel_braid s.pre.fiber, r.post.fiber.rel_braid s.post.fiber⟩

private lemma assoc (r : Pair p X x) (s : Pair p Y y) (t : Pair p Z z) :
    Via ((r.tens s).tens t) (r.tens (s.tens t)) (fun _ => Obj.assoc ..) (Obj.assoc ..) :=
  ⟨_, r.pre.fiber.rel_assoc s.pre.fiber t.pre.fiber, r.post.fiber.rel_assoc s.post.fiber t.post.fiber⟩

private lemma turnBack (r : Pair p X x) (s : Pair p Y y) (t : Pair p Z z) :
    Via (s.tens (r.tens t)) (r.tens (s.tens t))
      (fun _ => (turn ..).symm) (turn ..).symm := by
  obtain ⟨_,a,a'⟩ := assoc r s t
  obtain ⟨_,b,b'⟩ := braid r s
  obtain ⟨_,c,c'⟩ := assoc s r t
  exact ⟨_, ((a.symm.trans (b.tens t.pre.fiber.rel_refl)).trans c).symm,
    ((a'.symm.trans (b'.tens t.post.fiber.rel_refl)).trans c').symm⟩

lemma Match.padR {a b} (h : (r.tens s).Match a b) (t : Pair p Z z) :
    (r.tens (s.tens t)).Match (fun i => padR _ (a i)) (padR _ b) :=
  (h.tens t.top).via (assoc ..)

lemma Match.padL {a b} (h : (r.tens s).Match a b) (t : Pair p Z z) :
    ((r.tens t).tens s).Match (fun i => padL _ (a i)) (padL _ b) :=
  ((h.via (braid ..)).padR t).via (braid ..)

end Pair

variable {G : PhaseGroup} {T : Kernel A G} {S : Kernel C G}

namespace Frame

variable (f : Frame p T S)

lemma diag (w v k) :
    ((f.tape w).tens (f.tape v)).Match (fun _ => T.diag w T v k) (S.diag w S v k) := by
  unfold Kernel.diag
  refine Pair.constant_inf _ fun F => Pair.constant_inf _ fun H =>
    Pair.constant_inf _ fun _ => (f.K w F).cross (f.K v H)

lemma fresh (w) (k) (d : Index → Dye T) (e : Dye S)
    (amp : Pair p (fun i => (d i).Q) e.Q) :
    ((f.tape 1).tens ((f.tape w).tens amp)).Match
      (fun i => edge k (T.K 1) ((d i).K w)) (edge k (S.K 1) (e.K w)) := by
  simp only [Dye.edge_eq]
  exact ((f.diag w 1 k).via (Pair.braid ..)).padR amp

end Frame

lemma Realizes.patch {f : Frame p T S} {d e} (m : Realizes f d e) (c : Cell) (k) :
    Nonempty (Realizes f (fun i => (d i).patch c k) (e.patch c k)) := by
  refine ⟨⟨(f.tape 1).tens m.amp, ?_⟩⟩
  intro w q
  simp only [Dye.patch,paint]
  have v := Pair.turnBack (f.tape w) (f.tape 1) m.amp
  have t := (f.tape 1).top.tens (m.masks w q)
  by_cases h : c.x ∈ q
  · simp only [ite_eq_left h]
    exact (t.inf (f.fresh w k d e m.amp)).via v
  · simp only [ite_eq_right h, inf_top_eq]
    exact t.via v

lemma Frame.realize_mesh (f : Frame p T S) (s : Cell → Profile G) (l : List Cell) :
    Nonempty (Realizes f (fun _ => mesh T s l) (mesh S s l)) := by
  induction l with
  | nil => exact ⟨⟨p.unit, fun _ _ => Pair.top _⟩⟩
  | cons c _ ih =>
    obtain ⟨m⟩ := ih
    exact m.patch c (s c)

variable {ι : Type} [Finite ι]

structure Table (p : Path A B C) (a : Arena T ι) (b : Arena S ι) where
  pair : Pair p (fun _ => a.X) b.X
  K (j k) : pair.Match (fun _ => a.K j k) (b.K j k)

namespace Table

variable (f : Frame p T S) {a : Arena T ι} {b : Arena S ι}
  (l : Table p a b) (g : ι → Profile G)

lemma joins (w) :
    (l.pair.tens (f.tape w)).Match
      (fun _ => edges a.K g (T.K w)) (edges b.K g (S.K w)) := by
  unfold edges edge
  refine Pair.constant_inf _ fun j => Pair.constant_inf _ fun k =>
    Pair.constant_inf _ fun v => Pair.constant_inf _ fun _ =>
      (l.K j v).cross (f.K w k)

variable {d : Index → Dye T} {e : Dye S}

lemma joins_ext (r : Pair p X x) (m : Realizes f d e) (w) :
    ((l.pair.tens r).tens ((f.tape w).tens m.amp)).Match
      (fun i => edges (fun j k => a.K j k ⊗ₛ ⊤) g ((d i).K w))
      (edges (fun j k => b.K j k ⊗ₛ ⊤) g (e.K w)) := by
  have h := ((l.joins f g w).padL r).padR m.amp
  simp only [padL_edges, padR_edges] at h
  exact h

/-- Read transfer. All left-side targets lift once, independently of the mesh. -/
lemma read (r : Pair p X x) (m : Realizes f d e) (w)
    (lift : (i : Index) → (b.X ⊗ᵦ x).Cut → (a.X ⊗ᵦ X i).Cut)
    (M : (b.X ⊗ᵦ x).Cut) (P : Tags (b.X ⊗ᵦ x).Cut)
    (hM : (l.pair.tens r).Match (fun i => lift i M) M)
    (hP : ∀ u ∈ P, (l.pair.tens r).Match (fun i => lift i u.2) u.2) :
    Tendsto (fun i => (d i).read w (arenaTest a (X i) g (lift i M) (P.on (lift i))))
      net (𝓝 (e.read w (arenaTest b x g M P))) := by
  have h := (hM.tens (((f.tape w).tens m.amp).top)).inf (l.joins_ext f g r m w)
  have h' := (h.inf (((l.pair.tens r).tens ((f.tape w).tens m.amp)).tagInf P
    (fun i q y => (lift i y).cross ((d i).m w q))
    (fun q y => y.cross (e.m w q)) fun u hu => (hP u hu).cross (m.masks w u.1))).len
  simp only [Dye.read, probe, arenaTest, Tags.inf_on]
  exact h'

lemma diag (i j : ι) (k) :
    l.pair.Match (fun _ => a.diag i j k) (b.diag i j k) := by
  unfold Arena.diag
  refine Pair.constant_inf _ fun _ => Pair.constant_inf _ fun _ =>
    Pair.constant_inf _ fun _ => (l.K i _).sup (l.K j _)

lemma sec (P : PGraph G ι) :
    l.pair.Match (fun _ => a.sec P) (b.sec P) := by
  unfold Arena.sec
  refine Pair.constant_inf _ fun i => Pair.constant_inf _ fun j => l.diag i j _

lemma opp (P : PGraph G ι) :
    l.pair.Match (fun _ => a.opp P g) (b.opp P g) := by
  unfold Arena.opp Arena.slots
  exact (l.sec P).inf (Pair.constant_inf _ fun i => l.K i _)

end Table

end OAI.NumberTheory.BSD.C09.Mask

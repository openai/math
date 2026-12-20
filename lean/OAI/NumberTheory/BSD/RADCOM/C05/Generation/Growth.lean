module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Node
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Clean

/-!
# Growing a grid from a root

Starting with a good node at the empty face, we seek a whole grid, with good
nodes at each face. Choose independently for each face a node "over" the root:
with a universal restriction from the root. Such nodes exist by induction
on face cardinality. The restricted universal property assembles them into a
clean grid; this uses uniqueness to compare the node at each face to a node
constructed by inserting any particular member.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds} {s : Finset ℕ} [C.Linear KB] [C.Length]

public structure Ready (k : Kinds) (s : Finset ℕ) (X : Grid T C) : Prop
    extends Clean k s X where
  cuts : X.Cuts (gd k s)
  rk {F A} : (wd k s).IsFace F → k.Valid s true A →
    (X.X F A).rk = (HMat.diagId s).capacity F.cost A

private structure Over (k : Kinds) (s : Finset ℕ) (root : Node T C)
    (F : Face) (n : Node T C) (q : HMat ℕ → C.Arr) : Prop
    extends n.Good k s F where
  universal : root.wall.Universal (wd k s) F n.wall q
  intertwine : root.mark.Intertwine (wd k s) (k.Allows s) n.mark q

namespace Over

variable {F G : Face} {root n m : Node T C} {q t : HMat ℕ → C.Arr}

private theorem root_over (h : root.Good k s ∅) :
    Over k s root ∅ root (fun A => (root.wall.X A).id) :=
  ⟨h, .empty h.laws, .id h.mark.typed⟩

private theorem kills (h : Over k s root G m t) (u : (wd k s).IsFace F) (r : G.Refines F) :
    m.wall.KillsFace (wd k s) F :=
  h.universal.kills.refines wd_closed h.laws u h.face r

variable [T.BasicLaws] [C.Coker] [C.Ranked] [WallFreezeTheory] [HMat.RegionTheory] {p : Wall ℤ}

private theorem add (h : Over k s root F n q)
    (v : (wd k s).IsFace (insert p F)) (a : p ∉ F) :
    ∃ m : Node T C, ∃ f, n.wall.Freeze (wd k s) p m.wall f ∧
      Over k s root (insert p F) m (fun A => f A ⊚ q A) := by
  have step := v.step (Finset.mem_insert_self ..)
  obtain ⟨m, f, g, z, i⟩ := h.extend v a
  have old : m.wall.KillsFace (wd k s) F :=
    fun _ hp => z.keeps wd_closed step h.laws g.laws (h.face.step hp) (h.universal.kills hp)
  exact ⟨m, f, z, g, h.universal.insert wd_closed step z g.laws old, h.intertwine.trans i⟩

private theorem exists_over (h : root.Good k s ∅) (u : (wd k s).IsFace F) :
    ∃ n q, Over k s root F n q := by
  induction F using Finset.induction_on with
  | empty => exact ⟨_, _, root_over h⟩
  | insert p F a ih =>
    obtain ⟨_, _, w⟩ := ih u.of_insert
    obtain ⟨_, _, _, t⟩ := w.add u a
    exact ⟨_, _, t⟩

private theorem freeze (h : Over k s root F n q) (hm : Over k s root (insert p F) m t)
    (a : p ∉ F) {f} (hf : n.wall.Hom (wd k s) m.wall f)
    (e : ∀ ⦃A⦄, k.Valid s true A → f A ⊚ q A = t A) :
    n.wall.Freeze (wd k s) p m.wall f := by
  have step := hm.face.step (Finset.mem_insert_self ..)
  obtain ⟨n', g, z, v⟩ := h.add hm.face a
  obtain ⟨i, hi, eq⟩ := v.universal.compare hm.universal
  have z' := z.post wd_closed step v.laws.typed hm.laws.typed hi
  exact z'.congr wd_closed step (h.universal.uniq hm.laws
    (hm.kills h.face (Face.refines_insert ..)) z'.toHom hf
    (fun _ b => by rw [Arr.comp_assoc, eq b, e b]))

end Over

variable [T.BasicLaws] [C.Coker] [C.Ranked] [WallFreezeTheory] [HMat.RegionTheory]

public theorem grow {root : Node T C} (h : root.Good k s ∅) :
    ∃ X : Grid T C, X.wall ∅ = root.wall ∧ X.mark ∅ = root.mark ∧ Ready k s X := by
  have seeds (F : Face) : ∃ n q, (F = ∅ → n = root) ∧
      ((wd k s).IsFace F → Over k s root F n q) := by
    by_cases e : F = ∅
    · subst F
      exact ⟨_, _, fun _ => rfl, fun _ => Over.root_over h⟩
    by_cases v : (wd k s).IsFace F
    · obtain ⟨n, q, w⟩ := Over.exists_over h v
      exact ⟨n, q, fun r => (e r).elim, fun _ => w⟩
    exact ⟨root, fun A => (root.wall.X A).id, fun _ => rfl, fun u => (v u).elim⟩
  choose n q e hn using seeds
  have pairs (F G : Face) : ∃ f,
      (wd k s).IsFace F → (wd k s).IsFace G → G.Refines F →
      (n F).wall.Hom (wd k s) (n G).wall f ∧
      (∀ ⦃A⦄, k.Valid s true A → f A ⊚ q F A = q G A) := by
    by_cases b : (wd k s).IsFace F ∧ (wd k s).IsFace G ∧ G.Refines F
    · obtain ⟨u, v, r⟩ := b
      obtain ⟨f, hf⟩ := (hn _ u).universal.lift (hn _ v).laws
        ((hn _ v).kills u r) (hn _ v).universal.toHom
      exact ⟨f, fun _ _ _ => hf⟩
    · exact ⟨q G, fun u v r => (b ⟨u,v,r⟩).elim⟩
  choose f hf using pairs
  have fr {F p} (v : (wd k s).IsFace (insert p F)) (b : p ∉ F) :=
    let u := v.of_insert
    let m := hf _ _ u v (Face.refines_insert ..)
    (hn _ u).freeze (hn _ v) b m.1 m.2
  refine ⟨⟨fun F => (n F).wall, fun F => (n F).mark, f⟩,
    congrArg Node.wall (e _ rfl), congrArg Node.mark (e _ rfl), {
      wall := fun u => (hn _ u).laws
      mark := fun u => (hn _ u).mark
      linear := fun u => (hn _ u).linear
      res_on := fun u v r => (hf _ _ u v r).1.on
      res_d := fun u v r => (hf _ _ u v r).1.comm
      res_mark := fun u v r a l t => (hn _ u).universal.intertwine marked
        (hn _ v).laws ((hn _ v).kills u r)
        (hn _ u).mark (hn _ v).mark (hn _ u).intertwine (hn _ v).intertwine
        (hf _ _ u v r).1 (hf _ _ u v r).2 a l t
      lex := fun u => (hn _ u).lex
      markLex := fun u => (hn _ u).markLex
      mem := fun u a _ m => ((hn _ u).universal.kills m).zero a
      alt := fun u a _ m hp b => ((hn _ u).universal.kills m).alt hp b a
      freeze := fr
      rk := fun u => (hn _ u).rk
      cuts := fun _ _ _ u v a hp b =>
        ⟨(hn _ u).mono v b (wd_closed.back a hp),
         (fr v b).exact wd_closed hp (hn _ u).laws.typed a⟩
      res_self := ?_
      res_trans := ?_ }⟩
  · intro _ _ u a
    have m := hf _ _ u u (.refl _)
    exact (hn _ u).universal.uniq (hn _ u).laws (hn _ u).universal.kills m.1
      (.id (hn _ u).laws.typed)
      (fun _ b => by rw [m.2 b, Arr.id_comp ((hn _ u).universal.on b).tgt]) a
  · intro _ _ _ _ u v w r s a
    have i := hf _ _ u v r
    have j := hf _ _ v w s
    have l := hf _ _ u w (s.trans r)
    exact (hn _ u).universal.uniq (hn _ w).laws ((hn _ w).kills u (s.trans r))
      (i.1.trans j.1) l.1
      (fun _ b => by rw [Arr.comp_assoc, i.2 b, j.2 b, l.2 b]) a

end OAI.NumberTheory.BSD.RADCOM.C05.Generation

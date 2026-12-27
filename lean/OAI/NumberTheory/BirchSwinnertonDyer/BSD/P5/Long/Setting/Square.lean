module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBridge


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4


variable (g : Setting)

abbrev Local (c : ℝ) := (g.rack c).Test

lemma center {c : ℝ} (a : g.Local c) : a.center = c := a.root

lemma pin_graft {c} {a b : g.Test} {j} (f : a.Graft b j)
    (ha : a.center = c) (hb : b.center = c) :
    (g.pin c a ha).Graft (g.pin c b hb) j :=
  ⟨f.fresh,f.face,f.center,f.wind⟩

lemma global_graft {c} {a b : g.Local c} {j} (f : a.Graft b j) :
    (g.global a).Graft (g.global b) j :=
  f.incl _

lemma global_cover {c} {a b : g.Local c} {j i w} (f : a.Cover b j i w) :
    (g.global a).Cover (g.global b) j i w :=
  f.incl _

lemma fixed_laws (c) {C : Type*} [Category* C] [Preadditive C]
    {X : g.Brine C} (l : X.Laws) : (g.localize c X).Laws :=
  l.restrict _

/-- Remove ordinary j via its auxiliary, with attachment i
(localizing i with gate G) through auxiliary window U. -/
@[instance_reducible]
def chain (c : ℝ) (j : ℕ) (i : ℝ) (U : g.Knot) (G : Rack.Gate) :
    Rack.Chain (g.rack c) Job :=
  ⟨g.ordinary j, g.aux j, i, .head, .tail, G, U.w, g.live_aux j, U.short⟩

abbrev Ok (j : ℕ) (i : ℝ) (U : g.Knot) (G : Rack.Gate) {c} (b : g.Local c) :=
  (g.chain c j i U G).Ok g.W b


abbrev sprig {c} (b : g.Local c) (j : ℕ) (U : g.Knot) : g.Local c :=
  b.add (g.aux j) U.w (g.live_aux j) U.short

namespace Ok

variable {g} {c : ℝ} {a b : g.Local c} {j : ℕ} {i : ℝ}
    {U : g.Knot} {G : Rack.Gate}

lemma make (l : b.Leaf (g.ordinary j)) (fr : g.aux j ∉ b.face)
    (m : i ∈ b.face) (ne : i ≠ g.ordinary j)
    (stationary : i = c → g.W .head ≤ U.w)
    (fromLeaf : i ≠ c → Guard (G.wind (b.wind i)) (g.W .head) U.w)
    (tail : Guard U.w (g.W .tail) (b.wind (g.ordinary j))) :
    g.Ok j i U G b := by
  let d := g.sprig b j U
  have e : b.Graft d (g.aux j) := b.graft_add fr ..
  have u : d.Leaf (g.aux j) := Rack.Test.graft_leaf e
  have w : d.wind (g.aux j) = U.w := Rack.Test.wind_add ..
  refine ⟨fr,m,ne,
    ⟨e.restrict.leaf l,u.1,g.aux_ordinary j j,fun eq => ((Rack.Test.leaf_iff.mp u).2 eq).elim,fun _ => ?_⟩,
    ⟨u,e.restrict.sub m,ne_of_mem_of_not_mem m fr,
      fun eq => (stationary eq).trans w.ge,fun k => ?_⟩⟩
  · change Guard (Rack.Gate.all.wind (d.wind (g.aux j))) _ (d.wind (g.ordinary j))
    rwa [Rack.Gate.wind_all,w,e.wind l]

  · have hi : b.Leaf i := Rack.Test.leaf_iff.mpr ⟨m,k⟩
    change Guard (G.wind (d.wind i)) _ (d.wind (g.aux j))
    rw [w,e.wind hi]
    exact fromLeaf k

lemma at_center (l : b.Leaf (g.ordinary j)) (fr : g.aux j ∉ b.face)
    (head : g.W .head ≤ U.w)
    (tail : Guard U.w (g.W .tail) (b.wind (g.ordinary j))) :
    g.Ok j c U .all b :=
  make l fr b.root_mem (Rack.Test.leaf_iff.mp l).2.symm
    (fun _ => head) (fun h => (h rfl).elim) tail

lemma at_leaf (l : b.Leaf (g.ordinary j)) (fr : g.aux j ∉ b.face)
    (m : b.Leaf i) (ne : i ≠ g.ordinary j)
    (head : Guard (G.wind (b.wind i)) (g.W .head) U.w)
    (tail : Guard U.w (g.W .tail) (b.wind (g.ordinary j))) :
    g.Ok j i U G b :=
  make l fr m.1 ne (fun e => ((Rack.Test.leaf_iff.mp m).2 e).elim)
    (fun _ => head) tail

lemma lower (h : g.Ok j i U .all b) (G : Rack.Gate) : g.Ok j i U G b := by
  refine ⟨h.fresh,h.attach,h.ne,h.tok,
    ⟨h.uok.leaf,h.uok.attach,h.uok.ne,h.uok.center,fun e x y hx hy => ?_⟩⟩

  let w := (g.sprig b j U).wind i
  have le : G.wind w x ≤ Rack.Gate.all.wind w x := by
    rw [Rack.Gate.wind_all]
    exact G.wind_le w x
  exact (add_le_add (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le) le_rfl).trans
    (h.uok.cover e _ _ (hx.trans_le le) hy)

/-- The actual two covers. -/
lemma outer (h : g.Ok j i U G b) (f : a.Graft b (g.ordinary j)) :
    (g.sprig a j U).Cover (g.sprig b j U) (g.ordinary j) (g.aux j) (g.W .tail) :=
  h.tok.cover_of_all rfl (h.lift f)

lemma inner (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j)) :
    a.Cover (g.sprig a j U) (g.aux j) i (g.W .head) :=
  (h.uBase f).cover_of_all rfl (h.extendBase f)

lemma sprig (h : g.Ok j i U G b) :
    b.Graft (g.sprig b j U) (g.aux j) := h.extend

end Ok

variable {g} {c c' : ℝ} {j : ℕ} {i : ℝ} {U U' : g.Knot} {G : Rack.Gate}
    {a b : g.Local c} {a' b' : g.Local c'}
    {C : Type*} [Category* C]


/-- Direct three-step word, when the gate is trivial. -/
def stem (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j)) :
    Word g.Step (g.global b) (g.global a) :=
  ((Word.single (.arr (g.global_graft h.sprig).le)).snoc
    (.remove .tail _ _ (g.global_cover (h.outer f)))).snoc
      (.remove .head _ _ (g.global_cover (h.inner f)))

lemma sprig_card {j} (U : g.Knot) (a : g.Local c) :
    (g.sprig a j U).face.card ≤ a.face.card + 1 :=
  Finset.card_insert_le ..

lemma sprig_wind : (g.sprig a j U).wind (g.aux j) = U.w :=
  Rack.Test.wind_add ..

lemma sprig_color (f : a.Graft (g.sprig a j U) (g.aux j)) {S}
    (h : a.ColoredBy S) (k : U.w ∈ S) : (g.sprig a j U).ColoredBy S := by
  intro x l
  rcases (Rack.Test.graft_leaf_iff f).mp l with eq|l
  · subst x
    rw [sprig_wind]
    exact k
  · rw [f.wind l]
    exact h _ l

lemma stem_short (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j))
    {S n} (hu : U.w ∈ S) (ha : a.ColoredBy S) (hb : b.ColoredBy S)
    (len : b.face.card + 1 ≤ n) :
    Rope.Bridge.Short S n (stem h f) where
  length := by simp [stem]
  center :=
    ⟨⟨⟨trivial,h.sprig.center.symm⟩,(h.outer f).center⟩,(h.inner f).center⟩
  simple := by simp [stem]
  windows :=
    ⟨⟨⟨hb,sprig_color h.sprig hb hu⟩,sprig_color (h.extendBase f) ha hu⟩,ha⟩
  card := by
    have al : a.face.card + 1 ≤ n := (Nat.succ_le_succ
      (Finset.card_le_card f.restrict.sub)).trans len
    exact ⟨⟨⟨Nat.le_of_succ_le len, (sprig_card U b).trans len⟩,(sprig_card U a).trans al⟩,
      Nat.le_of_succ_le al⟩


abbrev pull (X : g.Brine C) (h : g.Ok j i U G b) (f : a.Graft b (g.ordinary j)) :
    X.obj (g.global b) ⟶ X.obj (g.global a) :=
  Rack.Chain.run (g.localize c X) h f

variable [Preadditive C]

section
variable {Y : g.fixed c C} (l : Y.Laws)
include l

lemma run_all (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j)) :
    Rack.Chain.run Y h f =
      Y.arr h.sprig.le ≫ Y.remove _ (h.outer f) ≫ Y.remove _ (h.inner f) := by
  rw [Rack.Chain.run, Rack.Ticket.run_eq_remove l h.tok rfl (h.outer f),
    Rack.Ticket.run_eq_remove l (h.uBase f) rfl (h.inner f)]
  rfl

lemma run_lower (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j)) (G : Rack.Gate) :
    Rack.Chain.run Y (h.lower G) f =
      Rack.Chain.run Y h f ≫ Y.cut a (G.region (g.rack c) i) := by
  rw [Rack.Chain.run,
    Rack.Ticket.run_eq_remove l (h.lower G).tok rfl (h.outer f),
    Rack.Ticket.run_direct l ((h.lower G).uBase f) (h.inner f),
    run_all l h f, Category.assoc, Category.assoc]
  rfl

/-- Clip the attachment and use the direct two covers. -/
lemma run_clip (h : g.Ok j i U G b)
    (k : g.Ok j i U .all (G.test b i)) (f : a.Graft b (g.ordinary j)) :
    Rack.Chain.run Y h f ≫ Y.arr (G.test_shrink a i).le =
      Y.arr (G.test_shrink b i).le ≫
        Rack.Chain.run Y k (G.test_graft f i) ≫
          Y.cut (G.test a i) (G.region (g.rack c) i) :=

  (Rack.Chain.run_arr l h (k.lower G) f (G.test_graft f i)
    (G.test_shrink b i).toRestrict).trans (congrArg (_ ≫ ·) (run_lower l k _ _))
end

section
variable {X : g.Brine C} (l : X.Laws)
include l

lemma pull_all (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j)) :
    pull X h f =
      X.arr (g.global_graft h.sprig).le ≫
        X.remove _ (g.global_cover (h.outer f)) ≫
          X.remove _ (g.global_cover (h.inner f)) :=
  run_all (g.fixed_laws _ l) h f

lemma perform_stem (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j)) :
    (stem h f).perform X.obj X.step = pull X h f :=
  (pull_all l h f).symm

lemma section_pull (h : g.Ok j i U .all b) (f : a.Graft b (g.ordinary j)) :
    X.arr (g.global_graft f).le ≫ pull X h f = 𝟙 _ :=
  (Rack.Chain.section_run (g.fixed_laws _ l) h f).trans (l.cut_univ _)

lemma pull_cut (h : g.Ok j i U G b) (f : a.Graft b (g.ordinary j))
    {s} (hs : IsSector a.face s) :
    pull X h f ≫ X.cut (g.global a) s = X.cut (g.global b) s ≫ pull X h f :=
  Rack.Chain.run_cut (g.fixed_laws _ l) h f hs


omit [Preadditive C] l in
private lemma sprig_le
    (ha : a.Graft (g.sprig a j U) (g.aux j))
    (ha' : a'.Graft (g.sprig a' j U') (g.aux j))
    (u : g.global a ≤ g.global a')
    (reach : Reach c (g.global a') U.w U'.w) :
    g.global (g.sprig a j U) ≤ g.global (g.sprig a' j U') := by
  apply Reach.graft_le (g.global_graft ha) (g.global_graft ha') u
  change Reach a.center _ ((g.sprig a j U).wind _) ((g.sprig a' j U').wind _)
  rwa [g.center, sprig_wind, sprig_wind]

/-- Naturality, possibly across a change of center. -/
lemma square
    (h : g.Ok j i U .all b) (k : g.Ok j i U' .all b')
    (f : a.Graft b (g.ordinary j)) (f' : a'.Graft b' (g.ordinary j))
    (u : g.global a ≤ g.global a') (v : g.global b ≤ g.global b')
    (reach : Reach c (g.global a') U.w U'.w) :
    pull X h f ≫ X.arr u = X.arr v ≫ pull X k f' := by
  have p := sprig_le (h.inner f).toGraft (k.inner f').toGraft u reach
  have q := sprig_le h.sprig k.sprig v (reach.graft (g.global_graft f') (u.1 a.root_mem))
  rw [pull_all l, pull_all l, Category.assoc, Category.assoc,
    l.remove_arr _ _ (g.global_cover (k.inner f')) u p,
    l.remove_arr_assoc _ _ (g.global_cover (k.outer f')) p q,
    l.toLaws.arr_arr_assoc,l.toLaws.arr_arr_assoc]


lemma square_stationary
    (h : g.Ok j i U .all b) (k : g.Ok j i U' .all b')
    (f : a.Graft b (g.ordinary j)) (f' : a'.Graft b' (g.ordinary j))
    (u : g.global a ≤ g.global a') (v : g.global b ≤ g.global b')
    (e : c = c') (le : U'.w ≤ U.w) :
    pull X h f ≫ X.arr u = X.arr v ≫ pull X k f' :=
  square l h k f f' u v (.stationary (e.trans (g.center a').symm) le)

/-- A wide auxiliary can always be shrunk. -/
lemma pull_shrink (h : g.Ok j i U .all b) (k : g.Ok j i U' .all b)
    (f : a.Graft b (g.ordinary j))
    (le : U'.w ≤ U.w) :
    pull X h f = pull X k f := by
  have := square_stationary l h k f f le_rfl le_rfl rfl le
  rwa [l.arr_refl,l.arr_refl,Category.id_comp,Category.comp_id] at this

end
end BSD.P5.Long.Setting

/-! ### At an ordinary center -/

namespace BSD.P5.Long.Setting
open CategoryTheory P3.Stars P4

variable (g : Setting)

/-- Fix the center of a Rope test. -/
abbrev lift (a : Rope.Test g.P) {r : ℕ} (hc : a.center = r) :
    g.Local (g.ordinary r) :=
  g.pin _ (a.rename g.route) (congrArg g.ordinary hc)


variable {a b : Rope.Test g.P} {r j k : ℕ}

lemma lift_aux (ha : a.center = r) (j) : g.aux j ∉ (g.lift a ha).face := by
  intro h
  obtain ⟨i,-,e⟩ := Finset.mem_map.mp h
  exact g.aux_ordinary j i e.symm

lemma lift_probe (ha : a.center = r) : g.probe ∉ (g.lift a ha).face := by
  intro h
  obtain ⟨i,-,e⟩ := Finset.mem_map.mp h
  exact g.ordinary_probe i e

lemma lift_leaf (ha : a.center = r) (j) :
    (g.lift a ha).Leaf (g.ordinary j) ↔ a.Leaf j :=
  a.leaf_rename g.route j

lemma lift_wind (ha : a.center = r) (j) :
    (g.lift a ha).wind (g.ordinary j) = a.wind j :=
  a.wind_rename g.route j

lemma lift_graft (f : a.Graft b j) (ha : a.center = r) :
    (g.lift a ha).Graft (g.lift b (f.center.trans ha)) (g.ordinary j) :=
  g.pin_graft (f.rename g.route) _ _

lemma lift_center_ok {U : g.Knot} (f : a.Graft b j) (ha : a.center = r)
    (head : g.W .head ≤ U.w)
    (tail : Guard U.w (g.W .tail) (b.wind j)) :
    g.Ok j (g.ordinary r) U .all (g.lift b (f.center.trans ha)) :=
  .at_center (Rack.Test.graft_leaf (g.lift_graft f ha)) (g.lift_aux _ j) head
    (by rwa [g.lift_wind])


lemma head_ok {b : Rope.Test g.P} (hb : b.center = r)
    (l : b.Leaf j) (le : g.P.F ≤ b.wind j) :
    g.Ok j (g.ordinary r) g.head .all (g.lift b hb) :=
  .at_center ((g.lift_leaf hb j).mpr l) (g.lift_aux _ j) le_rfl
    (by rw [g.lift_wind]; exact g.end_tail.mono le)

lemma rem_ok (f : a.Rem b j) (ha : a.center = r) :
    g.Ok j (g.ordinary r) g.head .all (g.lift b (f.center.trans ha)) :=
  g.lift_center_ok f.toGraft ha le_rfl (g.end_tail.mono f.le_win)

lemma branch_near (f : a.Branch b j r k) : a.wind r = g.P.near k := by
  rw [← f.wind f.attach, f.shape r (f.restrict.leaf f.attach), _root_.ite_eq_left rfl]

lemma branch_ok (f : a.Branch b j r k) :
    g.Ok j (g.ordinary r) (g.branch k) .all (g.lift b f.center) := by
  let e := g.lift_graft f.toGraft rfl
  let l := Rack.Test.graft_leaf e
  have hj := (g.lift_leaf _ j).mp l
  have ne : r ≠ j := ne_of_mem_of_not_mem f.attach.1 f.fresh
  refine .at_leaf l (g.lift_aux _ j) ((g.lift_leaf _ r).mpr (f.restrict.leaf f.attach))
    (fun h => ne (g.ordinary.injective h)) ?_ ?_
  · rw [Rack.Gate.wind_all,g.lift_wind,f.wind f.attach,g.branch_near f]
    exact g.branch_head _
  · rw [g.lift_wind,f.shape j hj,_root_.ite_eq_right ne.symm]
    exact g.branch_tail _


/-- Implementation of the long Rope bridge. -/
def splice : Rope.Bridge g.P g.route g.W where
  direct f := stem (g.rem_ok f.rem rfl) (g.lift_graft f.toGraft rfl)
  branch f := stem (g.branch_ok f) (g.lift_graft f.toGraft rfl)

lemma card_lift (ha : a.center = r) : (g.lift a ha).face.card = a.face.card :=
  Finset.card_map g.ordinary

lemma splice_quality : g.splice.Quality := by
  intro S hS
  let T := (fun k => (g.branch k).w) '' (g.P.near ⁻¹' S)
  have hT : T.Finite := (hS.preimage (g.injective_near.injOn)).image _
  let U := insert g.head.w (S ∪ T)
  have sub : S ⊆ U := fun _ h => .inr (.inl h)
  have col {a : Rope.Test g.P} (h : a.ColoredBy S) {r} (ha : a.center = r) :
      (g.lift a ha).ColoredBy U := (h.mono sub).rename g.route
  refine ⟨U,(hS.union hT).insert _,sub,?_,?_⟩
  · intro a b j f ha hb
    exact stem_short (g.rem_ok f.rem rfl) (g.lift_graft f.toGraft rfl) (.inl rfl)
      (col ha _) (col hb _) (le_of_eq (by rw [g.card_lift]))
  · intro a b j r k f ha hb
    have mem := ha _ f.attach
    rw [g.branch_near f] at mem
    exact stem_short (g.branch_ok f) (g.lift_graft f.toGraft rfl) (.inr (.inr ⟨k,mem,rfl⟩))
      (col ha _) (col hb _) (le_of_eq (by rw [g.card_lift]))


variable {C : Type*} [Category* C] [Preadditive C]
  {X : g.Brine C} (l : X.Laws)
include l

lemma direct_eq (f : a.Direct b j) (ha : a.center = r) :
    (g.splice.sys X).direct f =
      pull X (g.rem_ok f.rem ha) (g.lift_graft f.toGraft ha) := by
  subst r
  exact perform_stem l (g.rem_ok f.rem rfl) (g.lift_graft f.toGraft rfl)

lemma branch_eq (f : a.Branch b j r k) :
    (g.splice.sys X).branch f =
      pull X (g.branch_ok f) (g.lift_graft f.toGraft rfl) :=
  perform_stem l (g.branch_ok f) (g.lift_graft f.toGraft rfl)


omit l in
lemma via_le (e : a ≤ b) : a.rename g.route ≤ b.rename g.route :=
  (Slice.Test.rename_le_rename _).mpr e

lemma descends_direct {w} {U : g.Knot}
    (f : a.Graft b j) (ha : a.center = r)
    (h : g.Ok j (g.ordinary r) U .all (g.lift b (f.center.trans ha)))
    (le : g.W .head ≤ U.w) (d : a.Direct w j) (v : b ≤ w) :
    pull X h (g.lift_graft f ha) =
      (g.splice.sys X).arr v ≫ (g.splice.sys X).direct d := by
  have := square_stationary l h (g.rem_ok d.rem ha)
    (g.lift_graft f ha) (g.lift_graft d.toGraft ha)
    le_rfl (g.via_le v) rfl le
  rw [l.arr_refl,Category.comp_id] at this
  rw [g.direct_eq l d ha]
  exact this

lemma rm_eq (f : a.Rem b j) (ha : a.center = r) :
    (g.splice.sys X).rm f =
      pull X (g.rem_ok f ha) (g.lift_graft f.toGraft ha) :=
  (g.descends_direct l f.toGraft ha (g.rem_ok f ha) le_rfl f.direct f.shrink.le).symm

lemma splice_valid : g.splice.Valid X where
  toLaws := l.toLaws.rename _
  section_direct h := by
    rw [g.direct_eq l h rfl]
    exact section_pull l (g.rem_ok h.rem rfl) (g.lift_graft h.toGraft rfl)

  direct_arr h k u v e := by
    rw [g.direct_eq l h e, g.direct_eq l k rfl]
    exact square_stationary l (g.rem_ok h.rem e) (g.rem_ok k.rem rfl)
      (g.lift_graft h.toGraft e) (g.lift_graft k.toGraft rfl)
      (g.via_le u) (g.via_le v) rfl le_rfl
  direct_cut h _ hs := by
    rw [g.direct_eq l h rfl]
    exact pull_cut l (g.rem_ok h.rem rfl) (g.lift_graft h.toGraft rfl) (hs.rename g.ordinary)
  branch_cut h _ hs := by
    rw [g.branch_eq l h]
    exact pull_cut l (g.branch_ok h) (g.lift_graft h.toGraft rfl) (hs.rename g.ordinary)
  direct_comm {a b c d} {j k} h h' f f' := by
    have ne : j ≠ k := ne_of_mem_of_not_mem
      (show j ∈ b.face from h.face.symm ▸ Finset.mem_insert_self ..) f'.fresh
    rw [g.direct_eq l h' f.center, g.direct_eq l f rfl,
      g.direct_eq l f' h.center, g.direct_eq l h rfl]
    exact Rack.Chain.run_run (g.fixed_laws _ l)
      (g.rem_ok h.rem rfl) (g.rem_ok h'.rem f.center)
      (g.rem_ok f.rem rfl) (g.rem_ok f'.rem h.center)
      (fun e => ne (g.aux.injective e))
      (g.lift_graft h.toGraft rfl) (g.lift_graft h'.toGraft f.center)
      (g.lift_graft f.toGraft rfl) (g.lift_graft f'.toGraft h.center)

  arr_branch {a b v w d} {j r k} f u p z _ e D sh hw := by
    have h := g.lift_center_ok z e (g.boost_head k) (g.boost_tail k hw)
    have reach : Reach (g.ordinary r) (a.rename g.route) (g.boost k).w (g.branch k).w :=
      .moving (fun he => f.attach.2 (g.ordinary.injective he)) (by
        change Through ((g.lift a rfl).wind (g.ordinary r)) _ _
        rw [g.lift_wind,g.branch_near f]
        exact g.boost_reach k)
    rw [g.branch_eq l f, ← Category.assoc _ ((g.splice.sys X).direct D),
      ← g.descends_direct l z e h (g.boost_head k) D sh.le]
    exact (square l h (g.branch_ok f) (g.lift_graft z e) (g.lift_graft f.toGraft rfl)
      (g.via_le u) (g.via_le p) reach).symm

end BSD.P5.Long.Setting

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpRapid

/-!
# Rapid rack: formal consequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open CategoryTheory P3.Stars P4 P4.Slice.Test
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Depth.RankCat

namespace P5.Rack

section
variable {r : Rack} {a b c : Test r} {β : ℝ}

namespace Test

lemma leaf_extra (j) (hj : j ∈ b.face) (nj : j ∉ a.face) : b.Leaf j :=
  leaf_iff.mpr ⟨hj, ne_of_mem_of_not_mem a.root_mem nj |>.symm⟩

lemma Sprout.erase (h : a.Sprout b) {j} (hj : b.Leaf j) (nj : j ∉ a.face) :
    a.Sprout (b.erase hj) :=
  ⟨fun _ hk => Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hk nj,h.sub hk⟩,
    fun _ hk => h.wind hk⟩

lemma Sprout.of_graft (h : a.Sprout c) {j} (g : b.Graft c j) (nj : j ∉ a.face) :
    a.Sprout b := by
  have m : a.face ⊆ b.face := fun _ hk =>
    (Finset.mem_insert.mp (g.face ▸ h.sub hk)).resolve_left (ne_of_mem_of_not_mem hk nj)
  exact ⟨m, fun _ hk =>
    (g.wind (leaf_iff.mpr ⟨m hk.1,(leaf_iff.mp hk).2⟩)).symm.trans (h.wind hk)⟩

lemma Sprout.symm (h : a.Sprout b) (m : b.face ⊆ a.face) : b.Sprout a :=
  ⟨m,fun _ hk => (h.wind (leaf_iff.mpr ⟨m hk.1,(leaf_iff.mp hk).2⟩)).symm⟩

/-- For a broad sprout from a to b, shrink all the new leaves to critical. -/
def trim (a b : Test r) (β : ℝ) : Test r :=
  .mk r b.face b.root_mem b.axes
    (fun j => if j ∈ a.face then b.wind j else (b.wind j).scaleDown β)
    (fun j hj ne => (short (a:=b) (leaf_iff.mpr ⟨hj,ne⟩)).of_le fun _ => by
      split
      · exact le_rfl
      · exact Window.scaleDown_le _ _)

lemma trim_wind (a b : Test r) (β j : ℝ) :
    (a.trim b β).wind j = if j ∈ a.face then b.wind j else (b.wind j).scaleDown β := rfl

lemma trim_face (a b : Test r) (β : ℝ) : (a.trim b β).face = b.face := rfl

lemma trim_shrink (a b : Test r) (β : ℝ) : b.Shrink (a.trim b β) :=
  ⟨⟨le_refl _, b.root, fun _ _ => by rw [trim_wind]; split; exact le_rfl; exact Window.scaleDown_le _ _⟩, rfl⟩

lemma Broad.trim (g : a.Broad b β) (pos : 0 < β) : a.Critical (a.trim b β) β :=
  ⟨⟨g.sub, fun _ hj => by rw [trim_wind,_root_.ite_eq_left hj.1,g.wind hj]⟩,
   fun j hj nj => by rw [trim_wind,_root_.ite_eq_right nj]; exact Window.scaleDown_mass _ pos (g.mass j hj nj)⟩

end Test

namespace CubeRack
variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {M : Type} {W : M → Window} {X : Pond r.domain W C} (x : CubeRack β X)

/-- Retract a broad sprout via trimming the new spokes. -/
def back (g : a.Broad b β) : X.obj b ⟶ X.obj a :=
  X.arr (Test.trim_shrink ..).le ≫ x.undo (g.trim x.pos)

@[reassoc (attr := simp)]
lemma arr_back (g : a.Broad b β) : X.arr g.le ≫ x.back g = 𝟙 _ := by
  rw [back,←Category.assoc,←x.laws.arr_trans]
  exact x.arr_undo _

include x

lemma broad (g : a.Broad b β) : IsSplitMono (X.arr g.le) :=
  ⟨⟨x.back g,x.arr_back g⟩⟩

lemma cut_le (ab : a ≤ b) (ba : b ≤ a) {s} (hs : IsSector a.face s) :
    rk (X.cut b s) ≤ rk (X.cut a s) := by
  refine le_trans ?_ ((rk_comp_le_right (X.arr ba) _).trans
    (rk_comp_le_left _ (X.arr ab)))
  rw [←x.laws.arr_cut ab hs, ←Category.assoc, ←x.laws.arr_trans,x.laws.arr_refl,Category.id_comp]

lemma sprout_rank (g : a.Sprout b) {s} (hs : IsSector a.face s) :
    rk (X.cut b s) = rk (X.cut a s) *
      ∏ j ∈ b.face \ a.face, ((b.wind j).mass / β) := by
  generalize h : b.face \ a.face = d
  induction d using Finset.induction_on generalizing b
  case empty =>
    have k := (g.symm (Finset.sdiff_eq_empty_iff_subset.mp h)).le
    rw [Finset.prod_empty,mul_one]
    exact le_antisymm (x.cut_le g.le k hs) (x.cut_le k g.le (hs.mono g.sub))
  case insert j d hj ih =>
    have mem : j ∈ b.face \ a.face := h ▸ Finset.mem_insert_self ..
    obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp mem
    have bj := Test.leaf_extra j hb ha
    have g' := g.erase bj ha
    have h' : (b.erase bj).face \ a.face = d := by
      change b.face.erase j \ a.face = d
      rw [Finset.erase_sdiff_comm,h, Finset.erase_insert hj]
    rw [x.leafMass (b.graft_erase bj) (hs.mono g'.sub), ih g' h',
      Finset.prod_insert hj,mul_assoc,mul_comm _ ((b.wind j).mass / β)]
    rfl

end CubeRack
end

namespace Gate

lemma ord (g : Gate) : g.interval.OrdConnected := by
  rcases g.basic with h|⟨a,b,h⟩ <;> rw [h] <;> infer_instance

lemma box (g : Gate) {r : Rack} {a : Test r} {i} (hi : i ∈ a.face) :
    BoxSector a.face r.center (g.region r i) :=
  .interval hi a.root_mem g.ord

lemma sparse (g : Gate) {r : Rack} (a : Test r) (i) : a.Sparse (g.test a i) :=
  (g.test_shrink a i).sparse i fun _ ne _ => g.test_ne a ne

variable {I J : Type} {u : I → ℝ} {g : I → Gate}

def Control (u : I → ℝ) (g : I → Gate) : Prop :=
  ∀ ⦃J : Type⦄ (f : J → I), Window.LocalSmooth (u ∘ f) (fun j => (g (f j)).factor)

namespace Control

lemma comp (h : Control u g) (f : J → I) : Control (u ∘ f) (fun j => g (f j)) :=
  fun _ k => h (f ∘ k)

lemma wind (h : Control u g) {w} (l : Window.Light u w) :
    Window.Light u (fun i => (g i).wind (w i)) :=
  l.smaller (l.control.times (h id) (fun _ _ => rfl)) fun _ => wind_le _ _

lemma all : Control u (fun _ => Gate.all) :=
  fun _ _ => .const (.const ..)

lemma intervalCut (lo hi : I → ℝ) {d : I → ℝ} (hd : ∀ i, 0 < d i)
    (di : ExpLin u (fun i => (d i)⁻¹)) :
    Control u (fun i => Gate.intervalCut (lo i) (hi i) (d i) (hd i)) :=
  fun _ f => .plateau _ _ (fun _ => hd _) (di.comp f)

end Control
end Gate
end P5.Rack

namespace P4.Slice.Test.Fit
open P5 P5.Rack

variable {I : Type} {u : I → ℝ} {r : I → Rack} {a b : ∀ i, (r i).Test}

lemma sprout (h : Fit u b) (g : ∀ i, (a i).Sprout (b i)) : Fit u a :=
  h.sub (fun i => (g i).restrict) fun i _ hj => (g i).wind hj

lemma trim (h : Fit u b) (a : ∀ i, (r i).Test) (β : ℝ) :
    Fit u (fun i => (a i).trim (b i) β) := by
  refine ⟨h.card,h.edges.or (h.edges.scaleDown (fun _ => β)) ?_⟩
  rintro ⟨i,j⟩
  dsimp only
  have iff := (Rack.Test.trim_shrink (a i) (b i) β).leaf_iff j
  by_cases hj : (b i).Leaf j
  · rw [edge_leaf hj,edge_leaf (iff.mp hj),Rack.Test.trim_wind]; split <;> simp
  · exact .inl (by rw [edge_not_leaf hj,edge_not_leaf (mt iff.mpr hj)])

lemma small (h : Fit u a) (j : I → ℝ) {w}
    (le : ∀ i, w i ≤ (a i).wind (j i)) (l : Window.Control u w) :
    Fit u (fun i => (a i).small (j i) (w i) (le i)) := by
  let b i := (a i).small (j i) (w i) (le i)
  have e (i) : (a i).Shrink (b i) := Rack.Test.small_shrink ..
  refine h.sparse h.card j ?_ ((h.edge j).smaller ?_ fun i => (e i).edge_le _)
  · intro i k ne hk
    rw [edge_leaf (((e i).leaf_iff _).mpr hk),(a i).small_ne ne]
  · classical
    refine (l.ite (.zero _) (fun i => (b i).Leaf (j i))).congr fun i => ?_
    change _ = (b i).edge _
    split
    · rw [edge_leaf ‹_›]; exact (Rack.Test.small_wind ..).symm
    · exact (edge_not_leaf ‹_›).symm

lemma gate (h : Fit u a) {g} (c : Gate.Control u g) (j : I → ℝ) :
    Fit u (fun i => (g i).test (a i) (j i)) := by
  refine h.sparse h.card j ?_ ((c.wind (h.edge j)).or (.zero _) fun i => ?_)
  · intro i k ne hk
    rw [edge_leaf ((((g i).test_shrink ..).leaf_iff _).mpr hk),(g i).test_ne _ ne]
  · by_cases ha : (a i).Leaf (j i)
    · exact .inl (by rw [edge_leaf ha,edge_leaf ((g i).test_shrink .. |>.leaf ha),Gate.test_wind])
    · exact .inr (edge_not_leaf (mt ((g i).test_shrink .. |>.leaf_iff _).mpr ha))

lemma clipped (h : Fit u a) {M : I → Type} {t : ∀ i, Ticket (M i)}
    (c : Gate.Control u (fun i => (t i).gate)) :
    Fit u (fun i => (t i).clipped (a i)) := h.gate c _

end P4.Slice.Test.Fit

namespace P5.Rack.Quick

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]
variable {I : Type} {r : I → Rack} {M : I → Type} {W : ∀ i, M i → Window}
variable {X : ∀ i, Pond (r i).domain (W i) C}
variable {a b : ∀ i, Test (r i)}
variable {u : I → ℝ} {β : ℝ} (q : Quick u β X)
include q

lemma laws (i) : (X i).Laws := (q.cube i).laws

lemma subQ_back (hb : Fit u b) (g : ∀ i, (a i).Broad (b i) β) :
    SubQ u (fun i => (q.cube i).back (g i)) := by
  have ha := hb.sprout (fun i => (g i).toSprout)
  have hc := hb.trim a β
  exact (q.subQ_arr hb hc _).comp (q.subQ_undo ha hc _)

lemma subQ_broad (hb : Fit u b) (g : ∀ i, (a i).Broad (b i) β) :
    ∃ f, SubQ u f ∧ ∀ i, (X i).arr (g i).le ≫ f i = 𝟙 _ :=
  ⟨_, q.subQ_back hb g, fun i => (q.cube i).arr_back _⟩

lemma cheap_back (hb : Fit u b) (g : ∀ i, (a i).Broad (b i) β)
    (hs : ∀ i, (a i).Sparse (b i)) :
    Cheap u (fun i => (q.cube i).back (g i)) := by
  have ha := hb.sprout (fun i => (g i).toSprout)
  have hc := hb.trim a β
  refine (q.cheap_sparse hb hc ?_).comp (q.cheap_undo ha hc _ ?_)
  · intro i
    obtain ⟨k,hk⟩ := (hs i).thin
    exact (Test.trim_shrink ..).sparse k (fun j ne hj => by
      rw [Test.trim_wind,_root_.ite_eq_left (hk _ ne hj).1.1])
  · intro i
    obtain ⟨k,hk⟩ := (hs i).thin
    have cr := (g i).trim (q.cube i).pos
    refine ⟨cr.restrict,k,fun _ ne hj => ?_⟩
    have ha := (hk _ ne (((Test.trim_shrink ..).leaf_iff _).mpr hj)).1
    exact ⟨ha,cr.wind ha⟩

lemma cheap_graft (hb : Fit u b) {j : I → ℝ} (g : ∀ i, (a i).Graft (b i) (j i)) :
    Cheap u (fun i => (X i).arr (g i).le) :=
  q.cheap_sparse (hb.of_graft g) hb (fun i => (g i).sparse)

variable {s : I → Set (ℝ → ℝ)}

lemma subQ_inv (ha : Fit u a) (hb : Fit u b)
    (e : ∀ i, (a i).Clip (b i) (s i)) (c : SubQ u (fun i => (X i).cut (a i) (s i))) :
    SubQ u (fun i => (X i).inv (e i)) := by
  obtain ⟨f,k,p⟩ := q.subQ_lift ha hb (fun i => (e i).toShrink)
  exact (k.comp c).congr fun i => by
    rw [←(q.laws i).arr_inv (e i), ←Category.assoc,p,Category.id_comp]

lemma subQ_box_inv (ha : Fit u a) (hb : Fit u b)
    (e : ∀ i, (a i).Clip (b i) (s i)) {k : I → ℝ}
    (hs : ∀ i, BoxSector (a i).face (k i) (s i)) :
    SubQ u (fun i => (X i).inv (e i)) :=
  q.subQ_inv ha hb e (q.subQ_box ha hs)

lemma cheap_inv (ha : Fit u a) (hb : Fit u b)
    (e : ∀ i, (a i).Clip (b i) (s i)) (hs : ∀ i, (a i).Sparse (b i))
    (c : Cheap u (fun i => (X i).cut (a i) (s i))) :
    Cheap u (fun i => (X i).inv (e i)) := by
  obtain ⟨f,k,p⟩ := q.cheap_lift ha hb (fun i => (e i).toShrink) hs
  exact (k.comp c).congr fun i => by
    rw [←(q.laws i).arr_inv (e i), ←Category.assoc,p,Category.id_comp]

variable {t : ∀ i, Ticket (M i)}

lemma cheap_gate (ha : Fit u a) (g : I → Gate) {j : I → ℝ}
    (hj : ∀ i, j i ∈ (a i).face) :
    Cheap u (fun i => (X i).cut (a i) ((g i).region (r i) (j i))) :=
  q.cheap_interval ha hj (fun i => (a i).root_mem) (fun i => (g i).ord)

lemma cheap_run (hb : Fit u b) (hc : Fit u (fun i => (t i).clipped (b i)))
    (ok : ∀ i, (t i).Ok (W i) (b i)) (g : ∀ i, (a i).Graft (b i) (t i).j) :
    Cheap u (fun i => Ticket.run (X i) (ok i) (g i)) := by
  have ha := hb.of_graft g
  have cov := fun i => (ok i).covered (g i)
  have hca := hc.of_graft (fun i => (cov i).toGraft)
  have cut := q.cheap_gate ha (fun i => (t i).gate) (fun i => (ok i).mem (g i))
  have v := q.cheap_inv ha hca (fun i => (ok i).clip (g i)) (fun i => Gate.sparse ..) cut
  exact (q.cheap_sparse hb hc (fun _ => Gate.sparse ..)).comp
    ((q.cheap_remove hca hc _ cov).comp (v.comp cut))

lemma cheap_reset (ha : Fit u a) (hc : Fit u (fun i => (t i).clipped (a i)))
    (ok : ∀ i, (t i).Ok (W i) (a i)) :
    Cheap u (fun i => Ticket.reset (X i) (ok i)) :=
  have g := fun i => (a i).graft_erase (ok i).leaf
  (q.cheap_run ha hc ok g).comp (q.cheap_graft ha g)

end P5.Rack.Quick
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

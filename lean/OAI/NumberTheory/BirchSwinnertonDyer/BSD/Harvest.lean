module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.DeluxeAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Ticket.Ticket

/-!
# Simultaneous edits and direct layers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P5

/-! ### Products of endomorphisms -/

section
variable {C : Type*} [Category* C] {X Y : C}
variable {J : Type*} {s : Finset J}

lemma nprod_natural {f : J → End X} {g : J → End Y}
    (u : X ⟶ Y) (h : ∀ j ∈ s, f j ≫ u = u ≫ g j) :
    nprod s f ≫ u = u ≫ nprod s g := by
  suffices ∀ l : List J, (∀ j ∈ l, j ∈ s) →
    (l.map f).prod ≫ u = u ≫ (l.map g).prod from this s.toList (by simp)
  intro l
  induction l with
  | nil => simp [End.one_def]
  | cons j l ih =>
    intro hl
    simp only [List.map_cons,List.prod_cons,End.mul_def,Category.assoc]
    rw [h j (hl j (by simp)), ←Category.assoc, ih (fun k hk => hl k (by simp [hk])),
      Category.assoc]

variable {f : J → End X}

lemma nprod_post (u : X ⟶ Y) (h : ∀ j ∈ s, f j ≫ u = u) :
    nprod s f ≫ u = u := by
  rw [nprod_natural (g := fun _ => 1) u (by simpa [End.one_def])]
  rw [nprod_const,one_pow,End.one_def,Category.comp_id]

lemma nprod_pre (u : Y ⟶ X) (h : ∀ j ∈ s, u ≫ f j = u) :
    u ≫ nprod s f = u := by
  rw [← nprod_natural (f := fun _ => 1) u ?_,nprod_const,one_pow,End.one_def,Category.id_comp]
  intro j hj
  rw [h j hj,End.one_def,Category.id_comp]

lemma nprod_post_one (cf : NComm f) {j : J} (hj : j ∈ s) {p : End X}
    (h : f j ≫ p = f j) : nprod s f ≫ p = nprod s f := by
  classical
  rw [←Finset.insert_erase hj,nprod_insert cf (Finset.notMem_erase _ _),
    End.mul_def,Category.assoc,h]

lemma nprod_pre_one (cf : NComm f) {j : J} (hj : j ∈ s) {p : End X}
    (h : p ≫ f j = f j) : p ≫ nprod s f = nprod s f := by
  classical
  have c : Commute (f j) (nprod (s.erase j) f) := .nprod_right
    fun _ hk => cf (Finset.mem_erase.mp hk).1.symm
  rw [←Finset.insert_erase hj,nprod_insert cf (Finset.notMem_erase _ _),c.eq,
    End.mul_def,←Category.assoc,h]

end

lemma nprod_attach_univ {J C : Type*} [Monoid C] (s : Finset J) (f : J → C)
    (cf : NComm f) :
    nprod s f = nprod Finset.univ (fun j : s => f j) := by
  classical
  rw [← nprod_image cf Subtype.val_injective.injOn]
  congr 1
  ext; simp

end BSD.P5

namespace BSD
open Depth Depth.RankCat P4 P4.Slice.Test P3.Stars
open Finset

namespace P5.Rack

variable {r : Rack} {a : Test r} {β : ℝ}
variable {J : Type} {j : J → ℝ}

namespace Harvest

variable (H : Harvest a j)

open Classical in
def base : Test r :=
  a.on {k ∈ a.face | k ∉ Set.range j}
    (mem_filter.mpr ⟨a.root_mem,fun ⟨i,e⟩ => (Test.leaf_iff.mp (H.leaf i)).2 e⟩)
    (filter_subset ..)

theorem sprout : H.base.Sprout a := a.on_sprout ..

open Classical in
lemma mem_base (k) : k ∈ H.base.face ↔ k ∈ a.face ∧ k ∉ Set.range j :=
  mem_filter

lemma outside (i) : j i ∉ H.base.face :=
  fun h => ((H.mem_base _).mp h).2 ⟨_,rfl⟩

lemma cover (k) (hk : k ∈ a.face) (nk : k ∉ H.base.face) : ∃ i, j i = k := by
  by_contra e
  exact nk ((H.mem_base _).mpr ⟨hk,e⟩)

variable {w : J → Window} (le : ∀ i, w i ≤ a.wind (j i))

include H in
lemma card [Fintype J] : Fintype.card J ≤ a.face.card :=
  card_univ (α:=J) ▸ card_le_card_of_injOn j (fun i _ => (H.leaf i).1) H.inj.injOn

open Classical in
def pick : Test r :=
  let _ := H
  .mk r a.face a.root_mem a.axes
    (fun k => if hk : k ∈ Set.range j then w hk.choose else a.wind k)
    (fun k hk ne => (Test.short (a:=a) (Test.leaf_iff.mpr ⟨hk,ne⟩)).of_le fun _ => by
      dsimp only
      split
      · rename_i h
        exact (le _).trans (by rw [h.choose_spec])
      · exact le_rfl)

lemma pick_face : (H.pick le).face = a.face := rfl

open Classical in
lemma pick_wind_eq (k) : (H.pick le).wind k =
    if hk : k ∈ Set.range j then w hk.choose else a.wind k := rfl

lemma pick_wind (i) : (H.pick le).wind (j i) = w i := by
  have m : j i ∈ Set.range j := ⟨_,rfl⟩
  rw [H.pick_wind_eq,_root_.dite_eq_left m,H.inj m.choose_spec]

lemma shrink : a.Shrink (H.pick le) :=
  ⟨⟨le_refl _, a.root,fun k _ => by
    by_cases hk : k ∈ Set.range j
    · obtain ⟨i,rfl⟩ := hk
      rw [pick_wind]; exact le i
    · rw [pick_wind_eq,_root_.dite_eq_right hk]⟩, rfl⟩

lemma sprout_pick : H.base.Sprout (H.pick le) :=
  ⟨H.sprout.sub,fun k hk => by
    rw [H.pick_wind_eq,_root_.dite_eq_right (((H.mem_base k).mp hk.1).2)]
    exact H.sprout.wind hk⟩

lemma critical (eq : ∀ i, (w i).mass = β) :
    H.base.Critical (H.pick le) β :=
  ⟨H.sprout_pick le,fun k hk nk => by
    obtain ⟨i,rfl⟩ := H.cover k hk nk
    rw [pick_wind,eq]⟩

lemma broad (m : ∀ i, β ≤ (w i).mass) :
    H.base.Broad (H.pick le) β :=
  ⟨H.sprout_pick le,fun k hk nk => by
    obtain ⟨i,rfl⟩ := H.cover k hk nk
    rw [pick_wind]; exact m i⟩

end Harvest
end P5.Rack

namespace P4.Slice.Test.Fit
open P5 P5.Rack

variable {I : Type} {u : I → ℝ} {r : I → Rack} {a : ∀ i, (r i).Test}
variable {J : I → Type} {j : ∀ i, J i → ℝ}

lemma pick (h : Fit u a) (H : ∀ i, Harvest (a i) (j i))
    {w : ∀ i, J i → Window} (le : ∀ i k, w i k ≤ (a i).wind (j i k))
    (c : Window.Control (fun z : Sigma J => u z.1) (fun z => w z.1 z.2)) :
    Fit u (fun i => (H i).pick (le i)) := by
  refine h.shrink (fun i => (H i).shrink (le i)) ⟨h.card.poly,?_⟩
  apply Window.Control.split (fun z => z.2 ∈ Set.range (j z.1))
  · refine (c.comp (fun z : {z : I × ℝ // z.2 ∈ Set.range (j z.1)} =>
        ⟨_,z.property.choose⟩)).congr ?_
    rintro ⟨⟨i,k⟩,hk⟩
    dsimp only
    change k ∈ Set.range (j i) at hk
    have m : (a i).Leaf k := hk.choose_spec ▸ (H i).leaf hk.choose
    rw [edge_leaf (((H i).shrink _).leaf m), (H i).pick_wind_eq, _root_.dite_eq_left hk]
  · refine (h.edges.control.comp Subtype.val).congr ?_
    rintro ⟨⟨i,k⟩,hk⟩
    dsimp only
    by_cases m : (a i).Leaf k
    · rw [edge_leaf m,edge_leaf (((H i).shrink _).leaf m), (H i).pick_wind_eq,_root_.dite_eq_right hk]
    · rw [edge_not_leaf m,edge_not_leaf (mt (((H i).shrink _).leaf_iff _).mpr m)]

end P4.Slice.Test.Fit


namespace P5.Rack
open Deluxe

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] {β : ℝ}

section

variable {r : Rack} {a b : Test r}
variable {M : Type} {W : M → Window} {X : Pond r.domain W C}

namespace Aquifer

variable (q : Aquifer β X)

def reset (j : ℝ) (v : Spring β) (l : a.Leaf j) (le : v.w ≤ a.wind j) : End (X.obj a) :=
  Ticket.reset q.pond (v.ok l le)

open Classical in
private def tryReset (a : Test r) (j : ℝ) (v : Spring β) : End (X.obj a) :=
  if h : a.Leaf j ∧ v.w ≤ a.wind j then q.reset j v h.1 h.2 else 0

private lemma try_eq (j : ℝ) (v : Spring β) (l : a.Leaf j) (le : v.w ≤ a.wind j) :
    q.tryReset a j v = q.reset j v l le := by
  rw [tryReset,_root_.dite_eq_left (And.intro l le)]

variable {J : Type} {j : J → ℝ} (v : J → Spring β)

/-- Direct reset product equals some f followed by simultaneous activation.
If at full windows (and bubbling), can take f a draining. -/
private lemma layer {s : Finset J} (inj : Function.Injective j)
    (e : b.Sprout a)
    (leaf : ∀ i ∈ s, a.Leaf (j i))
    (out : ∀ i ∈ s, j i ∉ b.face)
    (cover : ∀ k ∈ a.face, k ∉ b.face → ∃ i ∈ s, j i = k)
    (le : ∀ i ∈ s, (v i).w ≤ a.wind (j i)) :
    ∃ f, f ≫ X.arr e.le = nprod s (fun i => q.tryReset a (j i) (v i)) ∧
      (∀ t : ℝ, (∀ i ∈ s, (v i).w = a.wind (j i)) →
        (∀ i ∈ s, Bubbles β t (v i).w) → Draining q t f) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have sub : a.face ⊆ b.face := fun k hk => by
      by_contra ne
      simpa using cover k hk ne
    refine ⟨_, ?_,fun _ _ _ => .done (e.symm sub) (Subset.antisymm sub e.sub)⟩
    rw [nprod_empty,q.cube.laws.toLaws.arr_arr,q.cube.laws.arr_refl]
    rfl
  | @insert i s hi ih =>
    have m := mem_insert_self i s
    have l := leaf i m
    let c := a.erase l
    have g := a.graft_erase l
    have d : b.Sprout c := e.erase l (out i m)
    have sub := subset_insert i s
    have leaf' k (hk : k ∈ s) : c.Leaf (j k) :=
      ((Test.graft_leaf_iff g).mp (leaf k (sub hk))).resolve_left
        (inj.ne (ne_of_mem_of_not_mem hk hi))
    have le' k hk := (le k (sub hk)).trans (g.wind (leaf' k hk)).le
    obtain ⟨f,hf,p⟩ := ih d leaf' (fun _ hk => out _ (sub hk)) (fun k hk nk => by
      obtain ⟨i',h,rfl⟩ := cover k (g.restrict.sub hk) nk
      exact ⟨_, (mem_insert.mp h).resolve_left (by rintro rfl; exact g.fresh hk), rfl⟩) le'
    have ok := (v i).ok l (le i m)
    have cv := ok.cover_of_all rfl g
    refine ⟨q.remove (v i) cv ≫ f,?_, fun t eq bub =>
      .erase _ (eq i m) (bub i m) cv (p t
        (fun k hk => (eq k (sub hk)).trans (g.wind (leaf' k hk))) (fun k hk => bub k (sub hk)))⟩
    rw [Category.assoc,q.cube.laws.arr_trans d.le g.le,
      ← Category.assoc _ _ (X.arr g.le),hf]
    rw [nprod_natural (g := fun k => q.tryReset a (j k) (v k)) _ (fun k hk => by
      rw [q.try_eq _ _ (leaf' k hk) (le' k hk),q.try_eq _ _ (leaf k (sub hk)) (le k (sub hk))]
      exact Ticket.reset_arr q.laws _ _ g.restrict)]
    have cc : NComm (fun k => q.tryReset a (j k) (v k)) := by
      intro k k' ne
      simp only [tryReset]
      split
      · split
        · rename_i h h'
          exact Ticket.reset_comm q.laws _ _ ⟨inj.ne ne.symm,
            (Test.leaf_iff.mp h.1).2.symm, (Test.leaf_iff.mp h'.1).2.symm⟩
        · exact .zero_right _
      · exact .zero_left _
    rw [nprod_insert cc hi,(Commute.nprod_right (fun _ hk => cc (ne_of_mem_of_not_mem hk hi).symm)).eq,
      End.mul_def,← Category.assoc]
    dsimp only
    rw [q.try_eq _ _ l (le i m)]
    have h := Ticket.reset_eq q.laws ok g
    rw [Ticket.run_eq_remove q.laws ok rfl cv] at h
    exact congrArg (· ≫ _) h.symm

variable [Fintype J] (H : Harvest a j) (le : ∀ i, (v i).w ≤ a.wind (j i))

lemma out :
    ∃ f, f ≫ X.arr H.sprout.le = nprod univ (fun i => q.reset _ _ (H.leaf i) (le i)) ∧
      (∀ t, Jets t a j v → Draining q t f) := by
  obtain ⟨f,d,p⟩ := q.layer v H.inj H.sprout (fun _ (_ : _ ∈ univ) => H.leaf _)
    (fun i _ => H.outside i) (by simpa using H.cover) (fun i _ => le i)
  exact ⟨f,d.trans (nprod_congr (M := End _) (fun _ _ => q.try_eq ..)),
    fun t z => p t (fun _ _ => z.eq _) (fun _ _ => z.bubbles _)⟩

lemma lands {Z : C} (u : Z ⟶ X.obj a)
    (fixed : ∀ i, u ≫ q.reset _ _ (H.leaf i) (le i) = u) :
    ∃ f, f ≫ X.arr H.sprout.le = u := by
  obtain ⟨f,d,_⟩ := q.out v H le
  exact ⟨u ≫ f, by rw [Category.assoc,d,nprod_pre _ (fun (i) _ => fixed i)]⟩

end Aquifer

section
variable {J : Type} {j : J → ℝ} {t : ℝ}
  {v : J → Spring β}

private lemma Jets.broad (z : Jets t a j v) :
    z.toHarvest.base.Broad a β :=
  ⟨z.toHarvest.sprout, fun k hk nk => by
    obtain ⟨i,rfl⟩ := z.toHarvest.cover k hk nk
    rw [← z.eq]
    exact (v i).gap.le⟩

lemma Harvest.jets (H : Harvest a j)
    (le : ∀ i, (v i).w ≤ a.wind (j i))
    (bub : ∀ i, Bubbles β t (v i).w) : Jets t (H.pick le) j v :=
  ⟨⟨fun i => (H.shrink le).leaf (H.leaf i),H.inj⟩,
   fun i => (H.pick_wind le i).symm,bub⟩

variable [Fintype J]

private lemma Aquifer.drain (q : Aquifer β X) (z : Jets t a j v) :
    let f := q.flush z ≫ q.cube.back z.broad
    Draining q t f ∧ f ≫ X.arr z.toHarvest.sprout.le = q.flush z := by
  obtain ⟨g,d,p⟩ := q.out v z.toHarvest (fun i => (z.eq i).le)
  change _ = q.flush z at d
  dsimp only
  rw [←d,Category.assoc,q.cube.arr_back z.broad,Category.comp_id]
  exact ⟨p t z,rfl⟩

lemma Aquifer.by_shrink (q : Aquifer β X) (H : Harvest a j)
    (le : ∀ i, (v i).w ≤ a.wind (j i))
    (bub : ∀ i, Bubbles β t (v i).w) :
    nprod univ (fun i => q.reset _ _ (H.leaf i) (le i)) =
    X.arr (H.shrink le).le ≫ q.flush (H.jets le bub) ≫
      q.cube.back (H.broad le (fun i => (v i).gap.le)) ≫ X.arr H.sprout.le := by
  obtain ⟨f,d,_⟩ := q.out v H le
  have g := H.broad le (fun i => (v i).gap.le)
  have sq : nprod univ (fun i => q.reset _ _ (H.leaf i) (le i)) ≫ X.arr (H.shrink le).le =
      X.arr (H.shrink le).le ≫ q.flush (H.jets le bub) :=
    nprod_natural _ (fun i _ => Ticket.reset_arr q.laws ((v i).ok (H.leaf i) (le i))
      ((H.jets le bub).ok i) (H.shrink le).toRestrict)
  rw [← Category.assoc,← sq,← d]
  rw [Category.assoc,Category.assoc,q.cube.laws.toLaws.arr_arr_assoc,
    q.cube.arr_back_assoc g]

end
end

namespace Rapid

variable [Price C] {I : Type} {u : I → ℝ} {r : I → Rack}
  {M : I → Type} {W : ∀ i, M i → Window}
  {X : ∀ i, Pond (r i).domain (W i) C} (q : Rapid u β X)
  {a : ∀ i, Test (r i)}
  {J : I → Type} [∀ i, Fintype (J i)]
  {j : ∀ i, J i → ℝ} {v : ∀ i, J i → Spring β}

lemma classy_flush (base : I → ℝ) (ha : Fit u a)
    (z : ∀ i, Jets (u i) (a i) (j i) (v i)) :
    Classy q base (fun i => (q.aq i).flush (z i)) := by
  have g := fun i => (z i).broad
  have hb := ha.sprout fun i => (g i).toSprout
  have d := Deluxe.atom (q:=q) (k:=.layer) ha hb
    ((q.direct ha z).comp (q.here.subQ_back ha g))
    (fun i => .drain ((q.aq i).drain (z i)).1)
  exact ((d.classy base).comp (q.classy_arr base hb ha (fun i => (g i).restrict))).congr
    (fun i => ((q.aq i).drain (z i)).2)

lemma classy_direct (base : I → ℝ) (ha : Fit u a)
    (H : ∀ i, Harvest (a i) (j i))
    (le : ∀ i k, (v i k).w ≤ (a i).wind (j i k))
    (bub : ∀ i k, Bubbles β (u i) (v i k).w)
    (ctrl : Window.Control (fun z : Sigma J => u z.1) (fun z => (v z.1 z.2).w)) :
    Classy q base (fun i => nprod univ (fun k => (q.aq i).reset _ _ ((H i).leaf k) (le i k))) := by
  have p := ha.pick H le ctrl
  have hb := ha.sprout fun i => (H i).sprout
  have l := q.classy_arr base ha p fun i => ((H i).shrink (le i)).toRestrict
  have f := q.classy_flush base p fun i => (H i).jets (le i) (bub i)
  have s := q.classy_back base p fun i => (H i).broad (le i) (fun k => (v i k).gap.le)
  have r := q.classy_arr base hb ha fun i => (H i).sprout.restrict
  exact (l.comp (f.comp (s.comp r))).congr
    (fun i => ((q.aq i).by_shrink (H i) (le i) (bub i)).symm)

end Rapid
end P5.Rack
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

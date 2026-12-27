module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach

/-!
# Element support

Support over a subring on generalized local and global elements
of a wide system, with criteria.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
open CategoryTheory Log
variable {R : Type*} [Ring R] {V : Type}
variable {U U' : Raw R} {S T : Subring R}

namespace Band
variable {X Y : Band (Raw R)} {F : X.Frame} {G : Y.Frame} {k : ℝ}

private lemma suffix_over (hF : F.Over S) {j} (jk : j ≤ k) (l) :
    (F.suffix jk l).retraction.over S :=
  (hF.tame (u := fun _ : Unit => 0)).suffix (.const ..) (.const ..) (.const ..)
    (fun _ => jk) ()

namespace Local

structure Over (x : X.Local U) (S : Subring R) : Prop where
  app {k : ℝ} (hk : x.Depth k) (l) : (x.app hk l).over S

variable {x y : X.Local U}

lemma Over.mono (hx : x.Over S) (e : S ≤ T) : x.Over T :=
  ⟨fun hk l a b => e (hx.app hk l a b)⟩

lemma Over.of_test (hF : F.Over S)
    (test : ∀ l, ∃ (k : ℝ) (hk : x.Depth k), (x.app hk l).over S) : x.Over S := by
  constructor
  intro i hi l
  obtain ⟨k,hk,h⟩ := test l
  rcases le_total i k with hik|hki
  · rw [← x.app_tr hk hik le_rfl]
    exact h.comp (hF.obj.tr hik le_rfl)
  · have h' := h.comp (suffix_over hF hki l)
    rwa [← x.app_tr hi hki le_rfl,Category.assoc,SplitMono.id,Category.comp_id] at h'

lemma Over.of_one_app (hF : F.Over S) (hk : x.Depth k)
    (h : ∀ l, (x.app hk l).over S) : x.Over S :=
  of_test hF fun l => ⟨k,hk,h l⟩

lemma of_over (hF : F.Over S) {f : ∀ l, U ⟶ X.B k l} (hf : Coherent f)
    (h : ∀ l, (f l).over S) : (of f hf).Over S :=
  .of_one_app hF (of_depth f hf) fun l => by rw [of_app]; exact h l

@[simp] lemma Over.zero : (0 : X.Local U).Over S :=
  ⟨fun _ _ => by rw [zero_app]; exact .zero⟩

lemma Over.neg (hx : x.Over S) : (-x).Over S :=
  ⟨fun hk l => (hx.app hk l).neg⟩

lemma Over.add (hx : x.Over S) (hy : y.Over S) (hF : F.Over S) : (x+y).Over S := by
  obtain ⟨_,a,b⟩ := x.both y
  exact of_one_app hF (a.add b) fun l => by rw [add_app a b]; exact (hx.app a l).add (hy.app b l)

lemma Over.sub (hx : x.Over S) (hy : y.Over S) (hF : F.Over S) : (x-y).Over S :=
  hx.add hy.neg hF

lemma Over.sum {I : Type*} (s : Finset I) {z : I → X.Local U}
    (h : ∀ i, (z i).Over S) (hF : F.Over S) : (∑ i ∈ s, z i).Over S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i _ hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih hF


lemma Over.pre (hx : x.Over S) {g : U' ⟶ U} (hg : g.over S) (hF : F.Over S) :
    (x.pre g).Over S := by
  obtain ⟨_,hk⟩ := x.exists_depth
  exact of_one_app hF (hk.pre g) fun l => by rw [pre_app hk]; exact hg.comp (hx.app hk l)

lemma Over.map (hx : x.Over S) {m : X ⟶ Y} (hm : m.Over S) (hG : G.Over S) :
    (x.map m).Over S := by
  obtain ⟨k,hk⟩ := x.exists_depth
  obtain ⟨_,a⟩ := m.low k
  refine of_one_app hG (hk.map a) fun l => ?_
  obtain ⟨_,b⟩ := m.high l
  rw [map_app hk a b]
  exact (hx.app hk _).comp (hm.app a b)

end Local
end Band

variable {X Y : Wide V (Raw R)} {F : X.Frame} {G : Y.Frame} {a : Pole V}

lemma atBand_over (hF : F.Over S) (ha : X.High a) {f : U ⟶ X.E a} (hf : f.over S) (v : V) :
    (atBand ha f v).Over S :=
  .of_one_app (hF.band v) (atBand_depth ..)
    fun l => by rw [atBand_app]; exact hf.comp (hF.obj.read v l ha le_rfl)

namespace Global

structure Over (x : X.Global U) (S : Subring R) : Prop where
  app {a : Pole V} (ha : X.High a) (hk : x.Bound a) : (x.app ha hk).over S

variable {x y : X.Global U}

lemma Over.mono (hx : x.Over S) (e : S ≤ T) : x.Over T :=
  ⟨fun ha hk i j => e (hx.app ha hk i j)⟩


lemma Over.view (hx : x.Over S) (hF : F.Over S) (v : V) : (x.view v).Over S := by
  obtain ⟨a,ha,hk⟩ := x.exists_bound
  rw [← app_atBand ha hk]
  exact atBand_over hF ha (hx.app ha hk) v

lemma Over.of_view (hF : F.Over S) {v : V} (h : (x.view v).Over S) : x.Over S := by
  constructor
  intro a ha hk
  let b := lowerTo X.floor a v
  have hb : X.Low b := lowerTo_deg ..
  have e : Bump v b a := lowerTo_bump ..
  have q := (h.app (hk v) _).comp (hF.detect hb ha e)
  rwa [← app_read ha hk,Category.assoc,SplitMono.id,Category.comp_id] at q

variable [Nonempty V]

lemma Over.of_one_app (hF : F.Over S) (ha : X.High a) (hk : x.Bound a)
    (h : (x.app ha hk).over S) : x.Over S := by
  apply of_view hF (v := Classical.arbitrary V)
  rw [← app_atBand ha hk]
  exact atBand_over hF ha h _

lemma of_over (hF : F.Over S) (ha : X.High a) {f : U ⟶ X.E a}
    (hf : f.over S) : (of ha f).Over S :=
  .of_one_app hF ha (of_bound ha f) (by rw [of_app]; exact hf)

@[simp] lemma Over.zero : (0 : X.Global U).Over S :=
  ⟨fun _ _ => by rw [zero_app]; exact .zero⟩

lemma Over.neg (hx : x.Over S) : (-x).Over S :=
  ⟨fun ha hk => by rw [neg_app ha (show x.Bound _ from hk)]; exact (hx.app ha hk).neg⟩

lemma Over.add (hx : x.Over S) (hy : y.Over S) (hF : F.Over S) : (x+y).Over S := by
  obtain ⟨_,ha,h,g⟩ := x.both y
  apply of_one_app hF ha (h.add g)
  rw [add_app ha h g]
  exact (hx.app ha h).add (hy.app ha g)

lemma Over.sub (hx : x.Over S) (hy : y.Over S) (hF : F.Over S) : (x-y).Over S :=
  hx.add hy.neg hF

lemma Over.sum {I : Type*} (s : Finset I) {z : I → X.Global U}
    (h : ∀ i, (z i).Over S) (hF : F.Over S) : (∑ i ∈ s, z i).Over S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i _ hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih hF

lemma Over.pre (hx : x.Over S) {g : U' ⟶ U} (hg : g.over S) (hF : F.Over S) :
    (x.pre g).Over S := by
  obtain ⟨_,ha,hk⟩ := x.exists_bound
  apply of_one_app hF ha (hk.pre g)
  rw [pre_app ha hk]
  exact hg.comp (hx.app ha hk)

lemma Over.map (hx : x.Over S) {m : X ⟶ Y} (hm : m.Over S) (hG : G.Over S) :
    (x.map m).Over S := by
  obtain ⟨_,ha,hk⟩ := x.exists_bound
  obtain ⟨_,hb,_,e⟩ := m.preserves ha
  apply of_one_app hG hb (hk.map e.allows)
  rw [map_app ha hb hk e.allows]
  exact (hx.app ha hk).comp (hm.onE ha hb e.allows)

end Global
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

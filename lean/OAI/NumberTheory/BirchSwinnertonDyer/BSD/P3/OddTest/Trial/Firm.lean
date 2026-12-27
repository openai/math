module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Plain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Redoubt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
import OAI.NumberTheory.BirchSwinnertonDyer.IndExact

/-!
# Extension around a firm mesh
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial

open Stars P4 Raw SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} (T : Trial C)

open Real

variable {M : T.Rep} {U : Actual C}

@[expose] public section

/-- For this arc, the difference extends meromorphically. -/
def Reconciled (x : T.Pencil M arch U) (e : T.E) : Prop :=
  ∃ y, y ≫ T.loc M e.a arch = T.diff M arch x e

/-- Any tuple reconciled on this finite list is reconciled on all arcs. -/
def Firm (s : Finset T.E) : Prop :=
  ∀ (N : T.Rep) (V : Actual C) (x : T.Pencil N arch V),
    (∀ e ∈ s, T.Reconciled x e) → ∀ e, T.Reconciled x e

end

def flag (x : T.Pencil M arch U) (i : T.I) : U ⟶ (T.redoubt M).obj (T.pt i) :=
  (show U ⟶ (T.hillside M).obj (T.pt i) from x i) ≫ (T.skyline M).app (T.pt i)

def Caught (x : T.Pencil M arch U) (i j : T.I) (a : T.Arc)
    (r : T.pt i ⟶ a) (s : T.pt j ⟶ a) :=
  T.flag x i ≫ (T.redoubt M).map r = T.flag x j ≫ (T.redoubt M).map s

lemma reconciled_caught (x : T.Pencil M arch U) (e : T.E) :
    T.Reconciled x e ↔ T.Caught x e.rt e.lf e.a (homOfLE e.le_rt) (homOfLE e.le_lf) := by
  unfold Caught flag
  rw [Category.assoc, Category.assoc, ← (T.skyline M).naturality, ← (T.skyline M).naturality,
    ← Category.assoc, ← Category.assoc, ← sub_eq_zero, ← Preadditive.sub_comp]
  let h := (T.skyline_ses M).app e.a
  let d : U ⟶ (T.hillside M).obj e.a := T.diff M arch x e
  change (∃ y, y ≫ (T.besiege M).app e.a = d) ↔ d ≫ _ = 0
  refine ⟨?_, fun k => ⟨_, h.lift_f _ k⟩⟩
  rintro ⟨y,hy⟩
  rw [← hy,Category.assoc,h.zero,comp_zero]

lemma two_to_one (x : T.Pencil M arch U) (e : T.E)
    (left : T.Reconciled x (T.shaded T.mask e))
    (right : T.Reconciled x (T.shaded T.mask.other e)) :
    T.Reconciled x e := by
  rw [T.reconciled_caught] at *
  have sub := (T.stable M).regular.subdiv
  refine (sub.pullback _ (T.mask.within (T.road_leaf e))).hom_ext ?_ ?_
  · unfold arrow
    rw [Category.assoc, Category.assoc, ← (T.redoubt M).map_comp,
      ← (T.redoubt M).map_comp]
    exact left
  · unfold arrow
    rw [Category.assoc, Category.assoc, ← (T.redoubt M).map_comp,
      ← (T.redoubt M).map_comp]
    exact right

def Watched (i j : T.I) (a : T.Arc) :=
  ∃ s : Finset T.E, (∀ e ∈ s, Road.Good e) ∧
    ∀ (N : T.Rep) (V : Actual C) (x : T.Pencil N arch V),
    (∀ e ∈ s, T.Reconciled x e) → ∀ r t, T.Caught x i j a r t

lemma watch_road (e : T.E) (h : T.country.Short (log 2) e.a.val) :
    T.Watched e.rt e.lf e.a := by
  classical
  have s := h.2 _ (T.road_leaf e)
  refine ⟨{T.shaded T.mask e, T.shaded T.mask.other e}, ?_, fun _ _ x hx _ _ => ?_⟩
  · intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact T.shaded_good _ e _ T.mask_signed s
    · exact T.shaded_good _ e _ T.other_signed s
  · exact (T.reconciled_caught x e).mp (T.two_to_one x e (hx _ (by simp))
      (hx _ (by simp)))

lemma watch_pair (i j : T.I) (ne : i ≠ j) (a : T.Arc)
    (f : a.val.face = {i.val,j.val}) (h : T.country.Short (log 2) a.val) :
    T.Watched i j a := by
  have mem := a.val.root_mem
  rw [f,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with r|r
  · exact T.watch_road (Road.ofPair i j ne a f r) h
  · obtain ⟨s,k,g⟩ := T.watch_road (Road.ofPair j i ne.symm a
      (f.trans (Finset.pair_comm ..)) r) h
    exact ⟨s,k,fun N V x hx r t => Eq.symm (g N V x hx t r)⟩

lemma invoke_triangle (J : Tests (T.zone.Ok C.model.axes) T.B.J)
    (firm : J.val.Firm (log 2) T.D.width)
    (x : T.Pencil M arch U)
    (h : ∀ i j : T.I, j < i → ∀ r t,
      T.Caught x i j (J.stars.obj (FaceLimit.pair i j)) r t) (e : T.E) :
    T.Reconciled x e := by
  let K : Actual C ⥤ Book C := Pro.const
  rw [T.reconciled_caught]
  unfold Caught
  refine K.map_injective ?_
  rw [K.map_comp,K.map_comp]
  refine FaceLimit.extend_pairwise J.sample (fun i => (T.pt i).property)
    ((T.stable M).post K)
    firm T.B.size (fun i => K.map (T.flag x i)) ?_ e.rt e.lf e.a
    (homOfLE e.le_rt) (homOfLE e.le_lf)
  intro i j lt a r s
  exact (K.map_comp ..).symm.trans ((congrArg K.map (h i j lt r s)).trans (K.map_comp ..))

/-- It suffices to check finitely many good arcs, uniformly in the coefficients. -/
public theorem firm : ∃ s : Finset T.E, (∀ e ∈ s, Road.Good e) ∧ T.Firm s := by
  classical
  obtain ⟨m,k,firm⟩ := exists_firm T.country T.B.J T.B.live
    (show 0 < log 2 by positivity) T.D.width
  let J : Tests (T.zone.Ok C.model.axes) T.B.J :=
    ⟨m,fun s => Node.ok_short _ (k s)⟩
  have step (p : {p : T.I × T.I // p.2 < p.1}) :
      T.Watched p.val.1 p.val.2 (J.stars.obj (FaceLimit.pair p.val.1 p.val.2)) :=
    T.watch_pair _ _ p.property.ne' _ (m.face _) (k _)
  unfold Watched at step
  choose bag good test using step
  refine ⟨Finset.univ.biUnion bag, ?_, fun N V x h => T.invoke_triangle J firm x ?_⟩
  · intro e he
    obtain ⟨p,-,he⟩ := Finset.mem_biUnion.mp he
    exact good p _ he
  · intro i j lt
    exact test ⟨(i,j),lt⟩ N V x fun e he => h e
      (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,he⟩)

/-- We can find translates of one arc, with the same leaf,
allowing an arbitrary cutoff with the height property. -/
public theorem roll (i : T.I) :
    ∃ (j : T.I) (w : Spoke), w.Valid ∧ w ≠ 0 ∧
      ∀ x c, (w.shift x).height ≤ exp c →
        ∃ e : T.E, e.rt = i ∧ e.lf = j ∧ e.Good ∧ e.Deep T.D ∧ e.c = c ∧ e.u = w.shift x := by
  exact T.roll_proof i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial

module

public import OAI.NumberTheory.Langlands.AG.Net.Dock
public import OAI.NumberTheory.Langlands.AG.WK.Tower
import OAI.NumberTheory.Langlands.AG.WBridge
import OAI.NumberTheory.Langlands.AG.Net.Dock.Cast

/-!
# Continuity of the rational group

We assemble continuity for `WK`. To see the relations are enough, we
construct an inverse map into families of `WK` classes modulo eventual
equality. We only need the continuity of `WPerf` diagrams already obtained,
and descent of the support condition (provided separately).
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Filter Space
open scoped InvSystem

namespace Net

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
  {X : Space k} {G : GD X} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}
  {T : G.Tower π} {i : ι}

@[expose] public section

abbrev Win (T : G.Tower π) (i : ι) :=
  WPerf (S.obj i) (T.stage i).steps

def rise {j} (a : i ≤ j) (P : Win T i) : Win T j :=
  P.pullF (T.map a).steps

def lim (P : Win T i) : WPerf X G.steps :=
  P.pullF (T.proj i).steps

lemma pull_eq {Y Z : Space k} {H : GD Y} {I : GD Z}
    {f g : Y ⟶ Z} {u : H.Map I f} {v : H.Map I g}
    (e : f = g) (e' : u.arr = v.arr) (P : WPerf Z I.steps) :
    P.pullF u.steps = P.pullF v.steps := by
  cases e
  cases u; cases v; cases e'; rfl

lemma rise_rise {j l} (a : i ≤ j) (b : j ≤ l) (P : Win T i) :
    rise b (rise a P) = rise (a.trans b) P :=
  pull_eq (u := (T.map b).trans (T.map a)) (v := T.map _) (S.map_trans a b) (T.trans a b) P

lemma lim_rise (h : T.IsAffineLimit) {j} (a : i ≤ j) (P : Win T i) :
    lim (rise a P) = lim P :=
  pull_eq (u := (T.proj j).trans (T.map a)) (v := T.proj i) (h.limit.comm a) (T.comm a) P

abbrev wake (S : InvSystem k ι) (s : Set (S.obj i).Pt) (j : Set.Ici i) : Set (S.obj j).Pt :=
  ptMap (S.map j.property) ⁻¹' s

set_option backward.isDefEq.respectTransparency.types false in
lemma wake_rise {s : Set (S.obj i).Pt} {j l : Set.Ici i} (a : j ≤ l) :
    ptMap (S.map (show j.val ≤ l.val from a)) ⁻¹' wake S s j = wake S s l := by
  ext x
  simp [wake, ← ptMap_comp, S.map_trans]

abbrev endSet (π : ∀ i, X ⟶ S.obj i) (s : Set (S.obj i).Pt) := ptMap (π i) ⁻¹' s

set_option backward.isDefEq.respectTransparency.types false in
lemma end_wake (h : T.IsAffineLimit) {s : Set (S.obj i).Pt} (j : Set.Ici i) :
    ptMap (π j) ⁻¹' wake S s j = endSet π s := by
  ext x
  simp [wake, endSet, ← ptMap_comp, h.limit.comm]

def Detect (T : G.Tower π) (s : Set (S.obj i).Pt) : Prop :=
  ∀ (j : Set.Ici i) (P : Win T j), (lim P).Supp (endSet π s) →
    ∃ (l : Set.Ici i) (a : j.val ≤ l.val), (rise a P).Supp (wake S s l)

end

namespace FleetProof

structure Fleet (T : G.Tower π) (s : Set (S.obj i).Pt) (P : WPerf X G.steps) where
  obj (j : Set.Ici i) : Win T j
  ok (j : Set.Ici i) : (obj j).Supp (wake S s j)
  ev : ∀ᶠ j in atTop, P.Iso (lim (obj j)) ∧
    ∀ (l : Set.Ici i) (b : j.val ≤ l.val), rise b (obj j) = obj l

variable [IsDirectedOrder ι] {s : Set (S.obj i).Pt} {h : T.IsAffineLimit}
    (m : Dock h i) {P Q R : WPerf X G.steps}

lemma exists_fleet (m : Dock h i) (d : Detect T s) (hp : P.Supp (endSet π s)) :
    Nonempty (Fleet T s P) := by
  classical
  obtain ⟨j, E, t, e⟩ := (m.lift_diagram P.whole).exists
  obtain ⟨M, rfl⟩ := WPerf.realize t
  have e : P.Iso (lim (T := T) M) := WPerf.like_iff.mp e
  obtain ⟨l, a, hl⟩ := d j M (WPerf.net_supp e hp)
  refine ⟨{
    obj := fun p => if b : l.val ≤ p.val then rise (a.trans b) M else 0
    ok := ?_
    ev := ?_
    }⟩
  · intro p
    split
    · rename_i b
      rw [← rise_rise a b]
      exact hl.pullF _ (wake_rise (j := l) (l := p) b).subset
    · exact WPerf.supp_zero
  · filter_upwards [eventually_ge_atTop l] with p b
    change l.val ≤ p.val at b
    rw [dite_eq_left b, lim_rise h]
    exact ⟨e, fun q c => by rw [rise_rise, dite_eq_left (b.trans c)]⟩

lemma wk_lift (m : Dock h i) (d : Detect T s) (x : WK (endSet π s) G.steps) :
    ∀ᶠ j : Set.Ici i in atTop,
      ∃ y : WK (wake S s j) (T.stage j).steps,
        WK.pullG (T.proj j) (end_wake h j).subset y = x := by
  induction x using WK.inductionOn with
  | of P hp =>
    obtain ⟨v⟩ := exists_fleet m d hp
    filter_upwards [v.ev] with j e
    refine ⟨WK.of (v.obj j) (v.ok j), ?_⟩
    rw [WK.pullG_of]
    exact (WK.of_iso e.1 _ _).symm
  | zero => exact Eventually.of_forall fun _ => ⟨0, map_zero _⟩
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with j e f
    obtain ⟨x, rfl⟩ := e
    obtain ⟨y, rfl⟩ := f
    exact ⟨x+y, map_add ..⟩
  | smul a _ hx =>
    filter_upwards [hx] with j e
    obtain ⟨x, rfl⟩ := e
    exact ⟨a • x, map_smul ..⟩

lemma tail {j : Set.Ici i} {p : Set.Ici i → Prop}
    (e : ∀ᶠ l : Set.Ici j.val in atTop, p ⟨l.val, le_trans j.property l.property⟩) :
    ∀ᶠ l in atTop, p l := by
  obtain ⟨a, h⟩ := eventually_atTop.1 e
  exact eventually_atTop.2 ⟨⟨a.val, le_trans j.property a.property⟩,
    fun l hl => h ⟨l.val, le_trans a.property hl⟩ hl⟩

lemma reflect (m : Dock h i) {P Q : Win T i}
    (e : (lim P).Iso (lim Q)) :
    ∀ᶠ j : Set.Ici i in atTop, (rise j.property P).Iso (rise j.property Q) :=
  (m.reflect_like P.whole Q.whole (WPerf.like_iff.mpr e)).mono fun _ h => WPerf.like_iff.mp h

lemma triangle (m : Dock h i) {P Q R : Win T i}
    (t : (lim P).Triangle (lim Q) (lim R)) :
    ∀ᶠ j : Set.Ici i in atTop, (rise j.property P).Triangle
      (rise j.property Q) (rise j.property R) :=
  (m.reflect_round P.whole Q.whole R.whole (WPerf.round_iff.mpr t)).mono
    fun _ h => WPerf.round_iff.mp h

include m

lemma rel (p : Fleet T s P) (q : Fleet T s Q) (r : Fleet T s R)
    (t : P.Triangle Q R) :
    ∀ᶠ j in atTop, (p.obj j).Triangle (q.obj j) (r.obj j) := by
  obtain ⟨j, hp, hq, hr⟩ := (p.ev.and (q.ev.and r.ev)).exists
  obtain ⟨n⟩ := m.future j.property
  apply tail (j := j)
  filter_upwards [triangle n (WPerf.net_triangle t hp.1 hq.1 hr.1)] with l v
  let w : Set.Ici i := ⟨l.val, le_trans j.property l.property⟩
  rw [← hp.2 w l.property, ← hq.2 w l.property, ← hr.2 w l.property]
  exact v

set_option backward.isDefEq.respectTransparency.types false in
lemma compare (A : Win T i) (p : Fleet T s (lim A)) :
    ∀ᶠ j : Set.Ici i in atTop, (rise j.property A).Iso (p.obj j) := by
  obtain ⟨j, hp, ep⟩ := p.ev.exists
  obtain ⟨n⟩ := m.future j.property
  apply tail (j := j)
  have hj : (lim (rise j.property A)).Iso (lim (p.obj j)) := by rwa [lim_rise h]
  filter_upwards [reflect n hj] with l v
  let w : Set.Ici i := ⟨l.val, le_trans j.property l.property⟩
  rw [← ep w l.property]
  rw [rise_rise] at v
  exact v

omit m

abbrev Product (T : G.Tower π) (s : Set (S.obj i).Pt) :=
  ∀ j : Set.Ici i, WK (wake S s j) (T.stage j).steps

def eventuallyZero (T : G.Tower π) (s : Set (S.obj i).Pt) : Submodule ℚ (Product T s) where
  carrier := {v | ∀ᶠ j in atTop, v j = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' hx hy := (Eventually.and hx hy).mono
    (fun _ h => by rw [Pi.add_apply, h.1, h.2, zero_add])
  smul_mem' a _ hx := Eventually.mono hx (fun _ h => by rw [Pi.smul_apply, h, smul_zero])

omit [IsDirectedOrder ι] in
lemma germ {x y : Product T s} :
    (eventuallyZero T s).mkQ x = (eventuallyZero T s).mkQ y ↔
      ∀ᶠ j in atTop, x j = y j := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact eventually_congr (Eventually.of_forall fun _ => sub_eq_zero)

lemma kernel (m : Dock h i) (d : Detect T s)
    (x : WK s (T.stage i).steps)
    (z : WK.pullG (T.proj i) Set.Subset.rfl x = 0) :
    ∀ᶠ j : Set.Ici i in atTop, WK.pullG (T.map j.property) Set.Subset.rfl x = 0 := by
  let q := (eventuallyZero T s).mkQ
  let t := endSet π s
  let p (A : WPerf X G.steps) (ha : A.Supp t) := (exists_fleet m d ha).some
  let f (A) (ha) := q (fun j => WK.of _ ((p A ha).ok j))
  let g := WK.lift f (by
    intro A B C a b c u
    unfold f
    rw [← map_add]
    exact germ.mpr ((rel m (p A a) (p B b) (p C c) u).mono
      (fun _ v => WK.of_triangle _ _ _ v)))
  let l : WK s (T.stage i).steps →ₗ[ℚ] Product T s :=
    LinearMap.pi fun j => WK.pullG (T.map j.property) Set.Subset.rfl
  have eq : q.comp l = g.comp (WK.pullG (T.proj i) Set.Subset.rfl) := by
    apply WK.ext
    intro A a
    unfold g
    rw [LinearMap.comp_apply, LinearMap.comp_apply, WK.pullG_of, WK.lift_of]
    refine germ.mpr ?_
    have ha : (lim (T := T) A).Supp t := a.pullF _ Set.Subset.rfl
    filter_upwards [compare m A (p _ ha)] with j e
    rw [show (l (WK.of A a)) j = WK.pullG (T.map j.property) Set.Subset.rfl (WK.of A a) from rfl,
      WK.pullG_of]
    exact WK.of_iso e _ _
  have : q (l x) = q 0 := by
    rw [← LinearMap.comp_apply, eq, LinearMap.comp_apply, z, map_zero, map_zero]
  exact germ.mp this

end FleetProof

/-- Continuity from a pad and a support detection statement. -/
public lemma continuity [IsDirectedOrder ι] {h : T.IsAffineLimit} (p : Dock h i)
    {s : Set (S.obj i).Pt} (d : Detect T s) : WK.TowerContinuous T s where
  lift _ e x := by
    cases e
    obtain ⟨j, y, eq⟩ := (FleetProof.wk_lift p d x).exists
    exact ⟨j, j.property, y, (end_wake h j).subset, eq⟩
  kernel _ e x hx := by
    cases e
    obtain ⟨j, eq⟩ := (FleetProof.kernel p d x hx).exists
    exact ⟨j, j.property, eq⟩

end Net
end OAI.NumberTheory.Langlands.AG

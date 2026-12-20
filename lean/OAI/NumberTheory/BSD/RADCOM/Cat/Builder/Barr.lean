module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Seed
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedBasic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Filter.Basic

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Filter

universe u v w
namespace Seed

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Probe (s : Seed P Cut) where
  X : O
  c : Cut X

variable (s : Seed P Cut)

structure Edge (j k : s.Probe) where
  p : Hom k.X j.X
  hit : s.map p k.c = j.c

inductive Path : s.Probe → Type (max u v w)
  | root (j) : Path j
  | step {j k} (p : Path j) (e : s.Edge j k) : Path k

structure Node where
  j : s.Probe
  p : s.Path j

namespace Node

variable {s}

abbrev child (a : s.Node) {k} (e : s.Edge a.j k) : s.Node := ⟨_, a.p.step e⟩

def Next (a b : s.Node) : Prop :=
  ∃ k, ∃ e : s.Edge a.j k, b = a.child e

instance : Preorder s.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_child (a : s.Node) {k} (e : s.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

theorem induction {a : s.Node} {P : s.Node → Prop}
    (ha : P a)
    (step : ∀ b ≥ a, P b → ∀ k (e : s.Edge b.j k), P (b.child e)) :
    ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩ := g
    exact step _ h ih k e

end Node

def denseFilter : Filter s.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩ := h a
    let ⟨d,hd,j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

theorem eventually_denseFilter {p : s.Node → Prop} :
    (∀ᶠ a in s.denseFilter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c := Iff.rfl

/-- Raw data at a node. -/
abbrev DataAt (X : O) (a : s.Node) := Hom a.j.X X

/-- Compatibility at a node (all immediate extensions pull back). -/
def Compat {X : O} (x : ∀ a, s.DataAt X a) (a : s.Node) : Prop :=
  ∀ (k) (e : s.Edge a.j k), x (a.child e) = P.comp (x a) e.p

abbrev restrictData {X : O} {a : s.Node} (v : s.DataAt X a)
    {k} (e : s.Edge a.j k) : s.DataAt X (a.child e) := P.comp v e.p

theorem section_rec (D : s.Node → Type v)
    (base : ∀ j, D ⟨_, .root j⟩)
    (step : ∀ (a : s.Node) (k) (e : s.Edge a.j k), D a → D (a.child e)) :
    ∃ x : ∀ a, D a,
      (∀ j, x ⟨_, .root j⟩ = base j) ∧
      ∀ a k (e : s.Edge a.j k), x (a.child e) = step a k e (x a) :=
  ⟨fun a => Path.rec (motive := fun j p => D ⟨j,p⟩) base
    (fun p e => step ⟨_,p⟩ _ e) a.p, fun _ => rfl, fun _ _ _ => rfl⟩

/-- If a condition on sections can locally be achieved, and then
persists by restriction, patch solutions into a section which is
eventually compatible and eventually solves the problem. -/
theorem patch {X : O} (Q : ∀ a, s.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, Q b v)
    (persists : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e)) :
    ∃ x : ∀ a, s.DataAt X a, ∀ᶠ a in s.denseFilter, Q a (x a) ∧ s.Compat x a := by
  classical
  let fixAt (a) (v) :=
    if Q a v then v else if h : ∃ v, Q a v then h.choose else v
  have spec a v (h : ∃ v, Q a v) : Q a (fixAt a v) := by
    dsimp only [fixAt]
    rw [dite_eq_left h]; split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩ := s.section_rec (s.DataAt X) (fun _ => fixAt _ 0)
    (fun _ _ e v => fixAt _ (s.restrictData v e))
  have xp a (h : ∃ v, Q a v) : Q a (x a) := by
    rcases a with ⟨j,p⟩
    cases p with
    | root => rw [xroot]; exact spec _ _ h
    | step p e =>
      change Q _ (x ((Node.mk _ p).child e))
      rw [xstep]; exact spec _ _ h
  refine ⟨x, s.eventually_denseFilter.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩ := s.eventually_denseFilter.mp persists a
  obtain ⟨b,hb,v,hv⟩ := exists_loc a'
  have pk : ∀ c ≥ b, Q c (x c) := by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_, H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b, haa.trans hb, fun c hc => ⟨pk c hc, fun k e => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]

variable {A B : O}

/-- Compatible germs before quotienting. -/
def sec (A) : AddSubgroup ((a : s.Node) → s.DataAt A a) where
  carrier := {x | ∀ᶠ a in s.denseFilter, s.Compat x a}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall (fun _ _ _ => (P.zero_comp _ _).symm)
  add_mem' {x y} hx hy := (show (∀ᶠ a in s.denseFilter, s.Compat (x+y) a) from
    ((show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).and hy).mono (by
      rintro a ⟨hx,hy⟩ k e
      rw [Pi.add_apply, Pi.add_apply, hx, hy, P.add_comp]))
  neg_mem' {x} hx := (show (∀ᶠ a in s.denseFilter, s.Compat (-x) a) from
    (show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).mono (by
      intro a hx k e
      rw [Pi.neg_apply, Pi.neg_apply, hx, P.neg_comp]))

theorem ever (x : s.sec A) : ∀ᶠ a in s.denseFilter, s.Compat x.1 a := x.2

def secAct (f : Hom A B) : s.sec A →+ s.sec B :=
  AddMonoidHom.mk'
    (fun x => ⟨fun a => P.comp f (x.1 a), (show (∀ᶠ a in s.denseFilter, s.Compat _ a) from
      (s.ever x).mono (by intro a hx k e; dsimp; rw [hx, P.comp_assoc]))⟩)
    (fun _ _ => Subtype.ext (funext (fun _ => P.comp_add ..)))

/-- Sections contained in a cut. -/
def secCut (u : Cut A) : AddSubgroup (s.sec A) where
  carrier := {x | ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    exact (hx.and hy).mono (fun _ h => (s.map_add _ _ _).trans (sup_le h.1 h.2))
  neg_mem' {x} hx := by
    simpa using hx

theorem secCut_mem (u : Cut A) (x : s.sec A) : x ∈ s.secCut u ↔
    ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u := Iff.rfl

theorem secCut_mono : Monotone (s.secCut (A := A)) := by
  intro _ _ h _ hx
  exact (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 hx).mono (fun _ hx => hx.trans h))

theorem secCut_act (f : Hom A B) (u : Cut A) (x : s.sec A) (h : x ∈ s.secCut u) :
    s.secAct f x ∈ s.secCut (s.map f u) := by
  refine (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 h).mono (fun a ha => ?_))
  exact (s.map_comp f (x.1 a) _).le.trans (s.monotone_map f ha)

def Stable (x : s.sec A) (a : s.Node) := ∀ b ≥ a, s.Compat x.1 b

theorem stable_mem (x : s.sec A) (a : s.Node) (h : s.Stable x a) (u : Cut A)
    (hx : x ∈ s.secCut u) :
    s.map (x.1 a) a.j.c ≤ u := by
  have same : ∀ b ≥ a, s.map (x.1 b) b.j.c = s.map (x.1 a) a.j.c := by
    apply Node.induction
    · rfl
    intro b hba eq k e
    rw [h b hba k e, s.map_comp, e.hit, eq]
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp ((s.secCut_mem _ _).mp hx) a
  exact (same b hba).symm.le.trans (H b le_rfl)

theorem mem_of_stable (x : s.sec A) (u : Cut A)
    (h : ∀ a, s.Stable x a → s.map (x.1 a) a.j.c ≤ u) :
    x ∈ s.secCut u := by
  apply (s.secCut_mem _ _).2
  apply s.eventually_denseFilter.mpr
  intro a
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp (s.ever x) a
  exact ⟨b,hba,fun c hcb => h c (fun d hdc => H d (hcb.trans hdc))⟩

/-- Every probe supplies a section in the probe cut with full support there. -/
theorem generic (j : s.Probe) :
    ∃ x : s.sec j.X, x ∈ s.secCut j.c ∧ ∀ v, x ∈ s.secCut v → j.c ≤ v := by
  classical
  let D (a : s.Node) := {f : Hom a.j.X j.X // s.map f a.j.c ≤ j.c}
  let base (k : s.Probe) : {f : Hom k.X j.X // s.map f k.c ≤ j.c} :=
    if h : j = k then
      h ▸ (show {f : Hom j.X j.X // s.map f j.c ≤ j.c} from ⟨P.id _, by simp⟩)
    else ⟨0, by simp⟩
  obtain ⟨d,rt,st⟩ := s.section_rec D base (fun _ _ e f =>
    ⟨P.comp f.1 e.p, by rw [s.map_comp, e.hit]; exact f.2⟩)
  let x (a : s.Node) := (d a).1
  have hx (a) : s.Compat x a := fun k e => congrArg Subtype.val (st a k e)
  let x0 : s.sec j.X := ⟨x, show ∀ᶠ a in s.denseFilter, s.Compat x a from Eventually.of_forall hx⟩
  refine ⟨x0,(s.secCut_mem _ _).2 (Eventually.of_forall (fun a => (d a).2)),?_⟩
  intro v hv
  have h := s.stable_mem x0 ⟨j,.root j⟩ (fun _ _ => hx _) v hv
  change s.map ((d ⟨j,.root j⟩).1) j.c ≤ v at h
  rw [rt] at h
  simpa [base] using h

theorem lifts (pb : s.WeakPB) (f : Hom A B) (u : Cut A) (y : s.sec B)
    (hy : y ∈ s.secCut (s.map f u)) :
    ∃ x ∈ s.secCut u, y - s.secAct f x ∈ s.secCut ⊥ := by
  let Q (a : s.Node) (v : s.DataAt A a) : Prop :=
    s.map v a.j.c ≤ u ∧ s.map (y.1 a - P.comp f v) a.j.c ≤ ⊥
  have loc (a : s.Node) : ∃ c ≥ a, ∃ v, Q c v := by
    obtain ⟨b,hba,hb⟩ := s.eventually_denseFilter.mp
      ((s.ever y).and ((s.secCut_mem _ _).1 hy)) a
    obtain ⟨compat,image⟩ := hb b le_rfl
    obtain ⟨D,p,q,w,hp,hq,hh⟩ := pb (y.1 b) f _ _ image
    let e : s.Edge b.j ⟨D,w⟩ := ⟨p,hp⟩
    refine ⟨_, hba.trans (b.le_child e), q, hq, ?_⟩
    rw [compat _ e]
    exact hh.le
  have persist : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e) := by
    refine (s.ever y).mono ?_
    rintro a hy v ⟨h1,h2⟩ k e
    unfold Q restrictData
    rw [s.map_comp, e.hit, hy _ e, ← P.comp_assoc, ← P.sub_comp, s.map_comp, e.hit]
    exact ⟨h1,h2⟩
  obtain ⟨x,hx⟩ := s.patch Q loc persist
  let x0 : s.sec A := ⟨x,hx.mono (fun _ h => h.2)⟩
  exact ⟨x0, (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.1)),
    (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.2))⟩

/-- Sections modulo those vanishing on the probe cut eventually. -/
abbrev point (A) := s.sec A ⧸ s.secCut ⊥
abbrev proj (A) : s.sec A →+ s.point A := QuotientAddGroup.mk' _

def pointAct (f : Hom A B) : s.point A →+ s.point B :=
  QuotientAddGroup.map _ _ (s.secAct f) (by
    intro x hx
    change s.secAct f x ∈ s.secCut ⊥
    simpa using s.secCut_act f ⊥ x hx)

theorem pointAct_proj (f : Hom A B) (x : s.sec A) :
    s.pointAct f (s.proj A x) = s.proj B (s.secAct f x) := rfl

def pointCut (u : Cut A) : AddSubgroup (s.point A) := (s.secCut u).map (s.proj A)

theorem pointCut_proj (u : Cut A) (x : s.sec A) :
    s.proj A x ∈ s.pointCut u ↔ x ∈ s.secCut u := by
  constructor
  · rintro ⟨y,hy,h⟩
    have diff : y - x ∈ s.secCut ⊥ := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact (_root_.map_sub (s.proj A) y x).trans (sub_eq_zero.mpr h)
    simpa using (s.secCut u).sub_mem hy (s.secCut_mono bot_le diff)
  · exact fun h => ⟨x,h,rfl⟩

theorem surj_proj (A) : Function.Surjective (s.proj A) := QuotientAddGroup.mk'_surjective _

theorem pointCut_map (pb : s.WeakPB) (f : Hom A B) (u : Cut A) :
    s.pointCut (s.map f u) = (s.pointCut u).map (s.pointAct f) := by
  ext b
  obtain ⟨y,rfl⟩ := s.surj_proj B b
  constructor
  · rw [s.pointCut_proj]
    intro h
    obtain ⟨x,hx,hd⟩ := s.lifts pb f u y h
    refine ⟨s.proj A x,(s.pointCut_proj _ _).mpr hx,?_⟩
    rw [s.pointAct_proj]
    symm
    rw [← sub_eq_zero, ← _root_.map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hd
  · rintro ⟨a,ha,h⟩
    rw [← h]
    obtain ⟨x,rfl⟩ := s.surj_proj A a
    replace ha := (s.pointCut_proj _ _).mp ha
    rw [s.pointAct_proj, s.pointCut_proj]
    exact s.secCut_act f u x ha

theorem pointCut_comap (f : Hom A B) (v : Cut B) :
    s.pointCut (s.comap f v) = (s.pointCut v).comap (s.pointAct f) := by
  ext b
  obtain ⟨x,rfl⟩ := s.surj_proj A b
  rw [s.pointCut_proj, AddSubgroup.mem_comap, s.pointAct_proj, s.pointCut_proj,
    s.secCut_mem, s.secCut_mem]
  apply eventually_congr
  exact Eventually.of_forall fun a =>
    ((s.gc f _ _).symm.trans (by rw [← s.map_comp]; rfl))

def realize (pb : s.WeakPB) : Model s where
  El := s.point
  act := s.pointAct
  sub := s.pointCut
  act_id A := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.id_comp _)))
  act_comp f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.comp_apply, pointAct_proj, pointAct_proj, pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.comp_assoc _ _ _)))
  act_add f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.add_apply, pointAct_proj, pointAct_proj, pointAct_proj, ← _root_.map_add]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.add_comp _ _ _)))
  sub_le {A} u v := by
    constructor
    · intro h
      obtain ⟨x,hx,det⟩ := s.generic ⟨A,u⟩
      exact det v ((s.pointCut_proj _ _).mp (h ((s.pointCut_proj _ _).mpr hx)))
    · intro h
      exact AddSubgroup.map_mono (s.secCut_mono h)
  sub_top A := by
    apply top_unique
    intro a _
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointCut_proj, secCut_mem]
    exact Eventually.of_forall (fun _ => le_top)
  sub_bot A := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    rw [AddSubgroup.mem_bot]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  sub_inf u v := by
    ext a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    simp only [AddSubgroup.mem_inf, pointCut_proj, secCut_mem, le_inf_iff, eventually_and]
  sub_map := s.pointCut_map pb
  sub_comap := s.pointCut_comap

/-- Every seed satisfying the weak pullback rule has a concrete
realization preserving meets, even in the MacNeille sense. -/
public theorem WeakPB.exists_model {s : Seed P Cut} (pb : s.WeakPB) :
    ∃ m : Model.{u,v,w,max u v w} s, m.Intersection := by
  refine ⟨s.realize pb, ?_⟩
  intro A v S h
  change ∀ a : s.point A, (∀ u ∈ S, a ∈ s.pointCut u) → a ∈ s.pointCut v
  intro a
  obtain ⟨x,rfl⟩ := s.surj_proj _ a
  simp only [pointCut_proj]
  intro hx
  exact s.mem_of_stable _ _ (fun _ ha => h _ (fun u hu => s.stable_mem _ _ ha u (hx u hu)))

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder

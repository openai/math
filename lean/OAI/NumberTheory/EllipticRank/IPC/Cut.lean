module

public import OAI.NumberTheory.EllipticRank.IPC.Symmetry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

/-- A sparse transaction. -/
structure Cut (D : Expedition E P) where
  take : D.Box
  give : D.Box
  prop : Finset E.Root
  freeze : Exact E.Ω

namespace Cut

variable (C : D.Cut) (T : D.Stage)

def keep := T.box \ C.take

def hold := T.base C.take + tray C.give

/-- Trace upon entering the transaction (open props). -/
def foyer := T.τ.enlarge C.prop

/-- Cold charge and gains determined by this order. -/
def tape := C.freeze + C.hold T

def charge := (C.foyer T).p (C.tape T)
def rebate := ∑ v, P.K.wt v * (C.foyer T).gain (C.tape T) (D.place v)

def post : D.Stage :=
  ⟨(C.foyer T).step C.freeze (C.hold T), C.keep T ∪ C.give, T.ink⟩

/-- Feasible sparse transaction: conservation of local information, and slot availability
and hygiene. Also carried by any spectator supply expansion avoiding props. -/
structure Feasible : Prop where
  take : C.take ⊆ T.box
  sep : ∀ x ∈ T.box, ∀ y ∈ C.give, x.slot ≠ y.slot
  owned : ∀ y ∈ C.give, owned y.slot
  typed : ∀ y ∈ C.give, typed y.tag
  sites : sites C.give ⊆ (C.foyer T).roots
  dis : Disjoint T.τ.roots C.prop
  ht : (∑ r ∈ C.prop, r.ht) = 0
  out : (C.foyer T).Knows (C.freeze + tray C.give)
    (tray C.take + rootsTest C.prop 0)
  recover : (C.foyer T).Knows (tray C.take + rootsTest C.prop 0)
    (C.freeze + tray C.give)

/-- Obligations on issued tickets. -/
structure Sound : Prop extends C.Feasible T where
  linear : ∀ x ∈ C.give, (C.post T).Linear x
  absorb {t : P.Port} (h : t.stamp.hero = false) {x y : D.Tag (.key t)}
    (hx : x.ticket ∈ C.give) (hy : y.ticket ∈ C.give) (ne : x.ticket ≠ y.ticket) :
    (C.post T).Absorbs x y
  stable (π : E.Perm) (fix : ∀ x ∈ C.take, x.sig ∘ π.act = x.sig)
    (extra : Set.EqOn π.root id C.prop) :
    C.freeze.pull π.act = C.freeze ∧ (∀ x ∈ C.give, x.sig ∘ π.act = x.sig)
  swaps {s} {x y : D.Tag s} (hx : x.ticket ∈ C.give) (hy : y.ticket ∈ C.give)
    (ne : x.ticket ≠ y.ticket) : ∃ π, (C.post T).Switch x y π

lemma sub : C.keep T ⊆ T.box := Finset.sdiff_subset

lemma save : C.keep T ⊆ (C.post T).box := Finset.subset_union_left
lemma mint : C.give ⊆ (C.post T).box := Finset.subset_union_right
lemma take_dis : Disjoint (C.keep T) C.take := Finset.sdiff_disjoint

lemma roots : T.τ.roots ⊆ (C.post T).τ.roots := left_sub ..
lemma post_roots : (C.post T).τ.roots = (C.foyer T).roots := rfl
lemma extends_pre : T.τ.Extends (C.foyer T) := extends_left ..
lemma extends_post : (C.foyer T).Extends (C.post T).τ := extends_step ..

@[simp] lemma hold_stamp : (C.hold T).stamp 0 = C.hold T := by simp [hold]
@[simp] lemma hold_dil (s) : (C.hold T).dil s = C.hold T := by simp [hold]

lemma tape_dil (s) : (C.tape T).dil s = C.freeze.dil s + C.hold T := by simp [tape]
lemma order_eq : order C.freeze (C.hold T) = C.tape T := by simp [order,tape]
lemma charge_eq : (C.foyer T).charge C.freeze (C.hold T) = C.charge T := by
  simp [Trace.charge,order_eq,charge]

lemma y : tap D.y.sym ≤ C.tape T :=
  (T.y_base _).trans ((Test.fst_le (T := tray C.give)).trans Test.snd_le)

namespace Feasible
variable {C T}

lemma apart (h : C.Feasible T) : Disjoint T.box C.give :=
  Finset.disjoint_left.mpr fun _ a b => h.sep _ a _ b rfl

lemma give_dis (h : C.Feasible T) : Disjoint (C.keep T) C.give :=
  h.apart.mono_left (C.sub T)

lemma base (h : C.Feasible T) : (C.post T).base C.give = T.base C.take := by
  have e : (C.post T).box \ C.give = C.keep T := by
    ext x
    simp [post]
    exact ⟨fun m => m.1.resolve_right m.2,fun m => ⟨.inl m, Finset.disjoint_left.mp h.give_dis m⟩⟩
  rw [Stage.base,e]; rfl

lemma foot (h : C.Feasible T) : (C.post T).foot = C.hold T := by
  rw [← Stage.restore _ (C.mint T),h.base]; rfl

lemma good (h : C.Feasible T) (g : T.Safe) : (C.foyer T).Good (C.tape T) := by
  have g' := g.good.enlarge (good_roots _ 0) h.dis
  rw [← T.restore h.take, add_assoc] at g'
  rw [tape,hold,add_left_comm]
  exact g'.transfer
    (.add (.le Test.fst_le) (h.out.up Test.snd_le))
    (.add (.le Test.fst_le) (h.recover.up Test.snd_le))

lemma ready (h : C.Feasible T) (g : T.Safe) : (C.foyer T).Ready C.freeze (C.hold T) :=
  h.good g

lemma safe (h : C.Feasible T) (g : T.Safe) : (C.post T).Safe where
  y := C.roots T g.y
  good := h.foot ▸ (h.ready g).after
  typed x m := (Finset.mem_union.mp m).elim
    (fun n => g.typed x (C.sub T n)) (h.typed x)
  sites := by
    change Expedition.sites (_ ∪ _) ⊆ _
    rw [sites_union]
    exact Finset.union_subset ((sites_mono (C.sub T)).trans (g.sites.trans (C.roots T))) h.sites

lemma spent (h : C.Feasible T) : D.spent (C.post T).τ = D.spent T.τ - C.rebate T := by
  rw [Expedition.spent,Expedition.spent,C.post_roots]
  rw [show (C.foyer T).roots = _ from roots_enlarge T.τ C.prop,Finset.sum_union h.dis,h.ht]
  simp [post,rebate,earned_step,C.order_eq,show (C.foyer T).earned = T.τ.earned from rfl,
    mul_add, Finset.sum_add_distrib, ← sub_sub]

end Feasible
end Cut

end Expedition
end OAI.NumberTheory.EllipticRank.IPC

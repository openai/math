module

public import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic
public import Mathlib.Algebra.Group.Subgroup.Map
public import OAI.NumberTheory.Langlands.PPDefs
import OAI.Logic.Langlands.Stage.StageRealize

/-!
# Representation by subgroups

P7 wave-presentations `Wv:interpolation:A:representation`.
-/

namespace OAI.NumberTheory.Langlands.ArrowSys

open Logic.Langlands

open scoped Ac

universe u

section Order

variable {C : Ac.{u}} {P : C → Type u} [∀ X, PartialOrder (P X)]
  (A : ArrowSys P)

/-- A subgroup representation of the predicate system. -/
public structure Representation extends ModelA.{u,u} C where
  /-- Interpreted predicate subgroup. -/
  sub {X} : P X → AddSubgroup (El X)
  test {X Y} (x : P X) (f : Mor X Y) (y : P Y) :
    A.arr x f y ↔ (sub x).map (act f) ≤ sub y
  sub_fst {X Y} (v : P (bip X Y)) : sub (A.fst v) = (sub v).map (act bip.fst)
  sub_ker {X Y} (v : P (bip X Y)) : sub (A.ker v) = (sub v).comap (act bip.inr)
  sub_top {X} (x : P X) (h : ∀ {Y} (y : P Y) f, A.arr y f x) : sub x = ⊤
  sub_bot {X} (x : P X) (h : ∀ {Y} (y : P Y) f, A.arr x f y) : sub x = ⊥

variable {L X Y Z : C}

/-! ### The stage extension step -/

theorem tr_shear_of_arr {x : P X} {f : Mor X Y} {y : P Y}
    (h : A.arr x f y) : A.tr (bip.shear f) (A.pair x y) = A.pair x y := by
  refine le_antisymm ((A.tr_shear_le ..).mpr h) ?_
  rw [A.le_tr]
  have h' := (A.tr_le ..).mp ((A.tr_shear_le ..).mpr (A.arr_neg h))
  rwa [bip.shear_neg] at h'

theorem fst_tr_iso (e : IsoA L X) (e' : IsoA Y Z) (x : P (bip L Y)) :
    A.fst (A.tr (bip.iso e e') x) = A.tr e (A.fst x) := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [fst_le, tr_le, tr_arr, A.arr_fst]
  simp [bip.iso]

theorem fst_assoc_pair (x : P L) (v : P (bip X Y)) :
    A.fst (A.tr (bip.assoc L X Y).symm (A.pair x v)) = A.pair x (A.fst v) := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [fst_le, tr_arr, pair_arr, pair_le, A.arr_fst]
  apply and_congr
  all_goals
    refine iff_of_eq (congrArg (fun f => A.arr _ f _) ?_)
    apply bip.ext_in <;> simp [bip.assoc]

/-- Given an obligation to lift an element with a specified predicate,
extend the stage with the corresponding extra coordinates, without imposing
new conditions on the old coordinates. -/
theorem step (hb : A.Beck) {w : P L} {g : Mor L X} {v : P (bip X Y)}
    (h : A.arr w g (A.fst v)) :
    ∃ w' : P (bip L Y), A.fst w' = w ∧ A.arr w' (bip.map g (aid Y)) v := by
  -- On LXY inside w ⊕ v impose x = g(l).
  let e := (bip.shear (-g)).trans (bip.swap L X)
  let s := A.tr (bip.iso e (.refl Y)) (A.tr (bip.assoc ..).symm (A.pair w v))
  have hs : A.fst s = A.pair (A.fst v) w := by
    unfold s e
    rw [fst_tr_iso, fst_assoc_pair, tr_trans, A.tr_shear_of_arr (A.arr_neg h), tr_swap_pair]
  refine ⟨A.ker (A.tr (bip.assoc ..) s), ?_, ?_⟩
  · rw [← hb, hs, ker_pair]
  · have k := A.arr_fiber (A.tr (bip.assoc ..) s)
    unfold s at k
    rw [arr_tr, arr_tr, arr_tr, arr_pair] at k
    convert k.2 using 1
    apply bip.ext_in <;> simp [bip.assoc, bip.iso, e, bip.shear, bip.swap, Mor.seq_add]

/-! ### Realization -/

/-- Stages as in the manuscript. Taking as null the arrows which even
after every postcomposition land in every predicate unifies the bounded
and unbounded cases. -/
def stage : Stage C where
  I := Sigma P
  obj := Sigma.fst
  nul i X := {
    carrier := {a | ∀ {Y} (f : Mor X Y) y, A.arr i.2 (a ≫ₐ f) y}
    zero_mem' := by
      intro Y f y
      simpa using A.arr_zero i.2 y
    add_mem' := by
      intro a b ha hb Y f y
      rw [Mor.add_seq]
      exact A.arr_add (ha f y) (hb f y)
    neg_mem' := by
      intro a ha Y f y
      rw [Mor.neg_seq]
      exact A.arr_neg (ha f y)
  }
  nul_seq f ha := by
    intro Y g y
    rw [Mor.seq_assoc]
    exact ha _ _
  refines j i e :=
    ∀ {X} (x : P X) f, A.arr j.2 (e ≫ₐ f) x ↔ A.arr i.2 f x
  nul_refines h _ a := by
    constructor
    · intro k Y f y
      rw [← h, ← Mor.seq_assoc]
      exact k f y
    · intro k Y f y
      rw [Mor.seq_assoc, h]
      exact k f y

def predicate (x : P X) : A.stage.Pred X where
  sub i := {
    carrier := {a | A.arr i.2 a x}
    zero_mem' := A.arr_zero ..
    add_mem' := A.arr_add
    neg_mem' := A.arr_neg
  }
  nul_le i a ha := by
    have k := ha (aid X) x
    erw [Mor.seq_aid] at k
    exact k
  refines h a := h x a

/-- Representation by subgroups, using the general representation
theorem for stages. -/
public theorem representation (hb : A.Beck) : Nonempty A.Representation := by
  obtain ⟨M⟩ := Stage.Realization.exists_model A.stage
  let sub {X} (x : P X) := M.pred (A.predicate x)
  have test {X Y} (x : P X) (f : Mor X Y) (y : P Y) :
      A.arr x f y ↔ (sub x).map (M.act f) ≤ sub y := by
    rw [AddSubgroup.map_le_iff_le_comap]
    change _ ↔ ∀ a, a ∈ M.pred (A.predicate x) → M.act f a ∈ M.pred (A.predicate y)
    rw [M.map_iff]
    refine ⟨fun h _ _ ha => A.arr_seq ha h, fun h => ?_⟩
    have k := h ⟨X, x⟩ (aid X) (A.refl x)
    change A.arr x (aid X ≫ₐ f) y at k
    rwa [Mor.aid_seq] at k
  refine ⟨⟨M.toModelA, sub, test, ?_, ?_, ?_, ?_⟩⟩
  · intro X Y v
    refine le_antisymm ?_ ((test _ _ _).mp (A.arr_proj v))
    intro x hx
    refine M.lifts bip.fst (A.predicate v) (A.predicate (A.fst v)) ?_ x hx
    rintro ⟨L, w⟩ g h
    change A.arr w g (A.fst v) at h
    obtain ⟨w', e, k⟩ := A.step hb h
    refine ⟨⟨bip L Y, w'⟩, bip.fst, bip.map g (aid Y), ?_, k, ?_⟩
    · intro Z z f
      change A.arr w' (bip.fst ≫ₐ f) z ↔ A.arr w f z
      rw [← A.arr_fst, e]
    · erw [bip.map_fst, sub_self]
      apply AddSubgroup.zero_mem
  · intro X Y v
    exact AddSubgroup.ext (M.mem_pre bip.inr (A.predicate (A.ker v)) (A.predicate v)
      fun _ _ => A.arr_ker)
  · intro X x h
    exact top_unique fun a _ => M.mem_top (A.predicate x) (fun i => h i.2) a
  · intro X x h
    refine AddSubgroup.ext fun a => ?_
    rw [AddSubgroup.mem_bot]
    exact M.mem_bot (A.predicate x) (fun i _ hv _ f y => A.arr_seq hv (h y f)) a

public section

namespace Representation

variable {A} (R : A.Representation)

theorem test' (x : P X) (f : Mor X Y) (y : P Y) :
    A.arr x f y ↔ ∀ u, u ∈ R.sub x → R.act f u ∈ R.sub y := by
  rw [R.test, AddSubgroup.map_le_iff_le_comap]
  rfl

theorem sub_le (x y : P X) : R.sub x ≤ R.sub y ↔ x ≤ y := by
  rw [← A.arr_id, R.test']
  simp only [R.act_aid]
  rfl

theorem map_mem {x : P X} {f : Mor X Y} {y : P Y} (h : A.arr x f y)
    {u} (hu : u ∈ R.sub x) : R.act f u ∈ R.sub y :=
  (R.test' ..).mp h u hu

theorem sub_tr (e : IsoA X Y) (x : P X) :
    R.sub (A.tr e x) = (R.sub x).map (R.act e.hom) :=
  le_antisymm (fun u hu => ⟨_, R.map_mem (A.tr_inv ..) hu, by simp [← R.act_seq]⟩)
    ((R.test ..).mp (A.tr_hom ..))

theorem mem_pair (x : P X) (y : P Y) (u) :
    u ∈ R.sub (A.pair x y) ↔ R.act bip.fst u ∈ R.sub x ∧ R.act bip.snd u ∈ R.sub y := by
  refine ⟨fun hu => ⟨R.map_mem (A.pair_fst ..) hu, R.map_mem (A.pair_snd ..) hu⟩,
    fun h => ?_⟩
  simpa only [← R.act_seq, ← R.act_add, bip.total, R.act_aid] using AddSubgroup.add_mem _
    (R.map_mem (A.pair_inl x y) h.1) (R.map_mem (A.pair_inr x y) h.2)

theorem mem_addImage (x : P X) (f : Mor X Y) (y : P Y) (w) :
    w ∈ R.sub (A.addImage x f y) ↔
      ∃ u v, u ∈ R.sub x ∧ v ∈ R.sub y ∧ R.act f u + v = w := by
  constructor
  · rw [addImage, R.sub_fst, R.sub_tr]
    rintro ⟨-, ⟨u, hu, rfl⟩, rfl⟩
    have hu := (R.mem_pair ..).mp hu
    refine ⟨_, _, hu.1, hu.2, ?_⟩
    rw [← R.act_seq, ← R.act_seq, add_comm]
    simp [bip.swap]
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨h, g⟩ := (A.addImage_le x f y _).mp le_rfl
    exact AddSubgroup.add_mem _ (R.map_mem h hu) ((R.sub_le ..).mpr g hv)

theorem mem_tr (e : IsoA X Y) (x : P X) (v) :
    v ∈ R.sub (A.tr e x) ↔ R.act e.inv v ∈ R.sub x :=
  ⟨R.map_mem (A.tr_inv ..), fun h => by simpa [← R.act_seq] using R.map_mem (A.tr_hom e x) h⟩

private theorem act_negative (f : Mor X Y) (u) : R.act (-f) u = -R.act f u := by
  have z : R.act (0 : Mor X Y) u = 0 :=
    add_left_cancel ((R.act_add (0 : Mor X Y) 0 u).symm.trans (by simp))
  exact add_left_cancel ((R.act_add f (-f) u).symm.trans (by simp [z]))

theorem mem_restrict (x : P X) (f : Mor X Y) (y : P Y) (u) :
    u ∈ R.sub (A.restrict x f y) ↔ u ∈ R.sub x ∧ R.act f u ∈ R.sub y := by
  rw [restrict, R.sub_ker, AddSubgroup.mem_comap, R.mem_tr, R.mem_pair]
  simp only [← R.act_seq]
  simp [bip.swap, bip.shear, Mor.seq_add, R.act_negative]

end Representation

end

end Order

variable {C : Ac.{u}} {P : C → Type u} [∀ X, Lattice (P X)] [∀ X, BoundedOrder (P X)]
  (A : ArrowSys P)

/-- The positive primitive system in the bounded case. -/
@[expose] public def rawPP : RawPP C where
  pred := P
  latt := inferInstance
  bound := inferInstance
  map f x := A.addImage x f ⊥
  pre f y := A.restrict ⊤ f y

set_option backward.isDefEq.respectTransparency.types false in
public theorem rawPP_sound (hb : A.Beck) (ho : A.Bounds) : A.rawPP.Sound := by
  obtain ⟨R⟩ := A.representation hb
  have top (X) : R.sub (⊤ : P X) = ⊤ := R.sub_top _ (ho.arr_top)
  have bot (X) : R.sub (⊥ : P X) = ⊥ := R.sub_bot _ (ho.arr_bot)
  exact ⟨{
    toModelA := R.toModelA
    mem x u := u ∈ R.sub x
    le_iff x y := (R.sub_le x y).symm
    mem_top {X} u := by
      change u ∈ R.sub (⊤ : P X)
      rw [top]
      trivial
    mem_bot {X} u := by
      change u ∈ R.sub (⊥ : P X) ↔ _
      rw [bot, AddSubgroup.mem_bot]
    mem_inf {X} x y u := by simpa using! R.mem_restrict x (aid X) y u
    mem_sup {X} x y u := by simpa using! R.mem_addImage x (aid X) y u
    mem_map f x w := by simpa [bot] using! R.mem_addImage x f ⊥ w
    mem_pre f y u := by simpa [top] using! R.mem_restrict ⊤ f y u
    mem_neg x _ := (R.sub x).neg_mem_iff
  }⟩

end OAI.NumberTheory.Langlands.ArrowSys

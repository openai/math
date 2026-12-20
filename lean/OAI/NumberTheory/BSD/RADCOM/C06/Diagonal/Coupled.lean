module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Naturality
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Thin
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear

/-!
# Coupled diagonal transfer

Given stage wall systems with persistent axes `g.l`, correctly scaled,
transfer markers. The narrow limit systems are tensor products of a
spectator (the narrow limit with *only* the persistent axes) and the
original TensorWalls systems. We get marker actions on these tensor
products compatible with splitting.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open C05 Sheet Filter Topology

local notation "R" => WallDom.rat
variable {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]

public structure Stages (T : Tower) (g : Chart) (Y : TensorWalls C) where
  W : ℕ → Padded T C
  stdY : Y.IsStd g.env false
  laws (i) : (W i).Laws g.env g.dom R (fun _ => (R g.l).Valid) Y
  markCover (i) {p : Finset ℕ} : p ⊆ g.env →
    ((W i).wall p).MarkCover (g.dom p) (R g.l).Valid ((W i).mark p)
  std (i) {p : Finset ℕ} : p ⊆ g.env → ((W i).wall p).IsRat (g.l ∪ p) (scale g.l i)

namespace Stages
noncomputable section

variable {T : Tower} {g : Chart} {Y : TensorWalls C} {p t : Finset ℕ} {A B H : HMat ℕ}
variable (s : Stages T g Y)

abbrev systems (p : Finset ℕ) (i : ℕ) := (s.W i).wall p

structure Seat (p : Finset ℕ) where
  batch : Batch g p (s.systems p)
  ink : batch.Ink (fun i => (s.W i).mark p)

theorem seat [WallFreezeTheory] [C.Ranked] [C.Ab] [T.BasicLaws] (hp : g.Scope p) :
    Nonempty (s.Seat p) := by
  obtain ⟨b⟩ := Batch.build_std hp (fun i => s.std i hp.upper)
  obtain ⟨ink⟩ := b.ink (m := fun i => (s.W i).mark p) (fun i =>
    ⟨(s.laws i).markLaws hp.upper, (s.laws i).linear hp.upper, s.markCover i hp.upper⟩)
  exact ⟨⟨b,ink⟩⟩

def core (i : ℕ) : C.Ob := (s.W i).X ∅ (thin g.l i)

def identify (p : Finset ℕ) (A : HMat ℕ) (i : ℕ) : C.Arr :=
  (s.W i).mul ∅ p (thin g.l i) A

theorem thin_ok (g : Chart) (i) : (g.dom ∅).Valid (thin g.l i) :=
  (thin_valid ..).mono Finset.subset_union_left

theorem rank (i) : (s.core i).rk = 1 := by
  unfold core
  rw [(s.std i (Finset.empty_subset _)).rk (thin_ok ..), Finset.union_empty,
    scale_mul_detP_thin]

variable (U : Ultrafilter ℕ)

theorem tendsto : Tendsto (fun i => (s.core i).rk) U (𝓝 1) := by
  simp only [rank]; exact tendsto_const_nhds

theorem fits : UP.Fits U s.core := .of_tendsto (s.tendsto U)

variable [UPTheory]

def S : (Limit U C).Ob := UP.ob U s.core

theorem rank_S : (s.S U).rk = 1 :=
  tendsto_nhds_unique (UP.ob_rk (s.fits U)) (s.tendsto U)

def identifyLim (p : Finset ℕ) (A : HMat ℕ) : (Limit U C).Arr :=
  UP.arr U (s.identify p A)

abbrev thinLim (p : Finset ℕ) := narrow U g.l (s.systems p)

local notation "Y₁" => Y.map (UP.diag U C)

namespace Seat

variable {s} (a : s.Seat p)
include a

omit [UPTheory] in
theorem sub : p ⊆ g.env := a.batch.scope.upper

omit [UPTheory] in
theorem on (ha : (R p).Valid A) (i) :
    s.identify p A i :ₒ s.core i * Y.X p A ⟶ (s.W i).X p (g.strip A i) := by
  have h := (s.laws i).action.on (Finset.empty_subset _) a.sub (by simp) (thin_ok g i) ha
  rw [Finset.empty_union] at h
  exact h

variable [C.Rectangle] [C.ProductLength]

omit [UPTheory] in
theorem fit (ha : (R p).Valid A) : UP.FitsArr U (s.identify p A) :=
  .of_on ((s.fits U).mul (.const ..)) (a.batch.strip_fit U ha) (.of_forall (a.on ha))

variable [C.Ab]

theorem iso : (tensor (s.S U) ((Y₁).wall p)).Iso (R p) (s.thinLim U p) (s.identifyLim U p) where
  on ha := by
    have q := UP.arr_on (U := U) (.of_forall (a.on ha))
    rw [UP.ob_mul (s.fits U) (.const ..)] at q
    exact q
  iso ha := UP.arr_iso (a.fit U ha) (.of_forall fun i =>
    (s.laws i).action.iso (Finset.empty_subset _) a.sub (by simp) (thin_ok g i) ha)
  comm := by
    intro A w ha hw
    have hd : UP.FitsArr U (fun i => (s.W i).d p w (g.strip A i)) :=
      .of_on (a.batch.strip_fit U ha) (a.batch.strip_fit U (ha.step hw))
        (.of_forall fun i => by
          rw [g.strip_add]
          exact ((s.laws i).laws a.sub).on (g.strip_valid ha i) (hw.mono Finset.subset_union_right))
    have eq (i) : s.identify p (A + w.wt) i ⊚ (s.core i).id * Y.d p w A =
        (s.W i).d p w (g.strip A i) ⊚ s.identify p A i := by
      have h := (s.laws i).action.d_right (Finset.empty_subset _) a.sub
        (by simp) (thin_ok g i) ha hw
      rw [Finset.empty_union] at h
      exact h
    have q := UP.arr_congr (U := U) (.of_forall eq)
    rw [UP.arr_comp (a.fit U (ha.step hw)) ((s.fits U).id.mul (.const ..)),
      UP.arr_mul (s.fits U).id (.const ..), UP.arr_id (s.fits U),
      UP.arr_comp hd (a.fit U ha)] at q
    exact q

theorem typed : (tensor (s.S U) ((Y₁).wall p)).Typed (R p) := ⟨fun ha hw =>
  .mul ⟨rfl,rfl⟩ ((UP.diag U C).arr_on ((s.stdY.std a.sub).laws.on ha hw))⟩

variable [FreeUl U] [C.Ranked] [WallRayTheory]

def mark : MarkMap T (Limit U C) := transport (s.identifyLim U p) (a.ink.transfer U)

theorem marks [T.BasicLaws] :
    Acts p g.r (tensor (s.S U) ((Y₁).wall p)) (a.mark U) ∧
    (a.mark U).Intertwine (R p) (R g.r).Valid (a.ink.transfer U) (s.identifyLim U p) :=
  acts_transport (a.iso U) (a.typed U) (a.batch.typed U) (a.ink.acts_transfer U) a.batch.scope.lower

end Seat

variable [C.Rectangle] [C.ProductLength] [C.Ab] [C.Biexact]

def tens (L : C.Ob) : Port U C C where
  F := L.tensorRight
  G := ((UP.diag U C).ob L).tensorRight
  lift := by
    have h : UP.Fits U (fun _ => L) := .const ..
    refine ⟨fun hx => hx.mul h, fun hx => (UP.ob_mul hx h).symm, fun hf => ?_⟩
    have e := UP.arr_mul hf h.id
    rw [UP.arr_id h] at e
    exact e.symm

section Split

variable {s} (a : s.Seat g.r) (b : s.Seat (g.r ∪ t))
  (d : Disjoint g.r t) (v : (R t).Valid B)

def split : Comparison U C a.batch b.batch where
  l := tens U (Y.X t B)
  r := .id U C
  sub := Finset.subset_union_left
  z := B
  valid := v.mono Finset.subset_union_right
  f i A := (s.W i).mul g.r t A B
  hom i := by
    have ht := Finset.subset_union_right.trans b.sub
    constructor
    · intro A ha
      have e := (s.laws i).action.on a.sub ht d ha v
      rw [add_comm] at e
      exact e
    · intro A w ha hw
      have e := (s.laws i).action.d_left a.sub ht d ha v hw
      rw [add_comm A B] at e
      exact e

theorem inter : (split U a b d v).Intertwines
    (fun i => (s.W i).mark g.r) (fun i => (s.W i).mark (g.r ∪ t)) := by
  intro i A H u ha h hu
  rw [show (split U a b d v).z = B from rfl, add_comm B A, g.strip_add]
  exact (s.laws i).compat a.sub (Finset.subset_union_right.trans b.sub)
    d (g.strip_valid ha i) v h hu

/-- The spectator identifications are compatible with the thin map. -/
theorem assoc (ha : (R g.r).Valid A) :
    (split U a b d v).thinMap A ⊚ s.identifyLim U g.r A * ((Y₁).X t B).id =
    s.identifyLim U (g.r ∪ t) (A + B) ⊚ (s.S U).id * (Y₁).mul g.r t A B := by
  have eq (i) : (split U a b d v).f i (g.strip A i) ⊚
        s.identify g.r A i * (Y.X t B).id =
      s.identify (g.r ∪ t) (A + B) i ⊚ (s.core i).id * Y.mul g.r t A B := by
    have h := (s.laws i).action.assoc (Finset.empty_subset _) a.sub
      (Finset.subset_union_right.trans b.sub) (by simp) (by simp) d (thin_ok g i) ha v
    rw [Finset.empty_union] at h
    exact h
  have hv := (ha.mono Finset.subset_union_left).add (v.mono Finset.subset_union_right)
  have hb : UP.Fits U (fun _ => Y.X t B) := .const ..
  have q := UP.arr_congr (U := U) (.of_forall eq)
  rw [UP.arr_comp ((split U a b d v).fits ha) ((a.fit U ha).mul hb.id),
    UP.arr_mul (a.fit U ha) hb.id, UP.arr_id hb,
    UP.arr_comp (b.fit U hv) ((s.fits U).id.mul (.const ..)),
    UP.arr_mul (s.fits U).id (.const ..), UP.arr_id (s.fits U)] at q
  exact q

variable [FreeUl U] [T.BasicLaws] [C.Ranked] [WallRayTheory]
  {u : T.A}

theorem trans (ha : (R g.r).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    (split U a b d v).thinMap (A + H) ⊚ a.ink.transfer U H A u * ((Y₁).X t B).id =
    b.ink.transfer U H (A + B) u ⊚ (split U a b d v).thinMap A := by
  rw [add_comm A B]
  exact (split U a b d v).transfer_comm a.ink b.ink (inter U a b d v) ha h hu

open Arr

include d v in
theorem compatible (ha : (R g.r).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    (s.S U).id * (Y₁).mul g.r t (A + H) B ⊚ a.mark U H A u * ((Y₁).X t B).id =
    b.mark U H (A + B) u ⊚ (s.S U).id * (Y₁).mul g.r t A B := by
  have hv := (ha.mono Finset.subset_union_left).add (v.mono Finset.subset_union_right)
  have hv' := hv.add (h.mono Finset.subset_union_left)
  have hv'' := ha.add h
  have ht := (s.stdY.map (UP.diag U C) (UP.injective_diag_ob U)).coherent.on
    a.sub (Finset.subset_union_right.trans b.sub) d hv'' v
  have w := (b.iso U).on hv'
  apply ((b.iso U).iso hv').mono.cancel
  · rw [tgt_comp, tgt_mul, ht.tgt, add_right_comm, w.src]
    rfl
  · rw [tgt_comp, ((b.marks U).1.laws.on hv h hu).tgt, w.src]
  have e := (a.marks U).1.laws.on ha h hu
  have f := (a.ink.acts_transfer U).laws.on ha h hu
  rw [← comp_assoc, add_right_comm A B H, ← assoc U a b d v hv'', comp_assoc,
    ← comp_mul_id (e.tgt.trans ((a.iso U).on hv'').src.symm), (a.marks U).2 ha h hu,
    comp_mul_id (((a.iso U).on ha).tgt.trans f.src.symm), ← comp_assoc,
    trans U a b d v ha h hu, comp_assoc, assoc U a b d v ha,
    ← comp_assoc, ← (b.marks U).2 hv h hu, add_right_comm A B H, comp_assoc]

end Split

include s in
public theorem spectator [FreeUl U] [T.BasicLaws] [C.Ranked] [WallFreezeTheory]
    (ht : t ⊆ g.env) (d : Disjoint g.r t) :
    ∃ S₀ m n, Spectator (T := T) g.r t (Y.map (UP.diag U C)) S₀ m n := by
  obtain ⟨a⟩ := s.seat g.minScope
  obtain ⟨b⟩ := s.seat (p := g.r ∪ t)
    ⟨Finset.subset_union_left, Finset.union_subset g.sub ht⟩
  exact ⟨_, _, _, s.rank_S U, (a.marks U).1, (b.marks U).1,
    fun ha v => compatible U a b d v ha⟩

end
end Stages
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

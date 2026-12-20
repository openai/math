module

public import OAI.NumberTheory.BSD.C14.Tape.Walk
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
public import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Generic cuts splitting over band subdivision

Shows closure under restriction (even with thickness change);
fixed cuts form a complete sublattice; intersections with subbands
distribute over joins. Good systems split automatically.
-/


@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom


namespace BlocksAux

theorem split_iInf {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]
    {b : Blocks L ι} {α : Sort*} {f : α → L} (h : ∀ i, b.Split (f i)) :
    b.Split (⨅ i, f i) :=
  let s := CompleteSublattice.ofClosed {U | b.Split U} b.split_bot b.split_top
    (fun _ _ => Blocks.Split.sup) (fun _ _ => Blocks.Split.inf) b.isClosed_split
  s.iInf_mem h

variable {C : Stage} [C.Full] {X Y : C.Obj} {ι : Type*} [Fintype ι]
  {b : Blocks Y.DCut ι} {c : Blocks X.DCut ι} {f : X ⟶ₒ Y}
  (hf : ∀ i, f.dmap (b.block i) ≤ c.block i)
include hf

theorem dmap {U : Y.DCut} (h : b.Split U) : c.Split (f.dmap U) := by
  rw [← h, Blocks.glue, Hom.dmap_iSup]
  exact Blocks.Split.iSup fun i => c.split_of_le ((f.dmap_mono inf_le_left).trans (hf i))

theorem block_inf_dmap {U : Y.DCut} (h : b.Split U) (i : ι) :
    c.block i ⊓ f.dmap U = f.dmap (b.block i ⊓ U) := by
  let Z j := f.dmap (b.block j ⊓ U)
  have eq j : c.block j ⊓ Z j = Z j :=
    inf_eq_right.mpr ((f.dmap_mono inf_le_left).trans (hf j))
  have glue : c.glue Z = f.dmap U := calc
    _ = ⨆ j, Z j := iSup_congr eq
    _ = f.dmap (b.glue (fun _ => U)) := (f.dmap_iSup _).symm
    _ = _ := congrArg f.dmap h
  rw [← glue, c.block_inf_glue]
  exact eq i

theorem dcomap {U : X.DCut} (h : c.Split U) : b.Split (f.dcomap U) := by
  have one i : gap (c.block i ⊓ f.dmap ⊤) (c.block i ⊓ U)
      = gap (b.block i) (f.dcomap U) := by
    calc
      _ = gap (c.block i ⊓ f.dmap ⊤) U := by
        rw [HeckeWeil.AR.gap_eq, HeckeWeil.AR.gap_eq, ← inf_assoc,
          inf_eq_left.mpr (inf_le_left (a := c.block i))]
      _ = _ := by rw [block_inf_dmap hf b.split_top, inf_top_eq, Hom.gap_dmap]
  have gl := (dmap hf b.split_top).gap_eq h
  simp_rw [one, Hom.gap_dmap, HeckeWeil.AR.gap_eq] at gl
  rw [top_inf_eq, Finset.sum_sub_distrib, b.mass] at gl
  exact (b.split_iff_len _).mpr (sub_right_inj.mp gl)

end BlocksAux

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}

variable {U W : X.Core B} {ι : Sort*} {u : ι → X.Core B}

section

variable (X) (e : C ≤ B)

theorem incl_bot : X.incl e ⊥ = ⊥ := Hom.dmap_bot _

theorem incl_sup (Z T) :
    X.incl e (Z ⊔ T) = X.incl e Z ⊔ X.incl e T := Hom.dmap_sup _ _ _

theorem incl_iSup (z : ι → _) :
    X.incl e (⨆ i, z i) = ⨆ i, X.incl e (z i) := Hom.dmap_iSup _ _

theorem rest_top : X.rest e ⊤ = ⊤ := Hom.dcomap_top _

theorem rest_inf (Z T) :
    X.rest e (Z ⊓ T) = X.rest e Z ⊓ X.rest e T := Hom.dcomap_inf _ _ _

theorem rest_iInf (z : ι → _) :
    X.rest e (⨅ i, z i) = ⨅ i, X.rest e (z i) := Hom.dcomap_iInf _ _

theorem incl_le_part (Z) : X.incl e Z ≤ X.part e := X.incl_mono e le_top

end

namespace Divide

variable (d : Divide B C D)

/-- Two children, indexed so Bool sums run left then right. -/
def child (_d : Divide B C D) (i : Bool) : Box := cond i C D

theorem sub_child (i : Bool) : Sub (d.child i) B := by
  cases i
  · exact d.right
  · exact d.left

theorem le_child (i : Bool) : d.child i ≤ B := (d.sub_child i).le

theorem pairwise : Pairwise fun i j => (d.child i).Apart (d.child j) := by
  rintro (_ | _) (_ | _) ne
  · exact False.elim (ne rfl)
  · exact d.apart.symm
  · exact d.apart
  · exact False.elim (ne rfl)

theorem sum_m : ∑ i, (d.child i).m = B.m := (Fintype.sum_bool _).trans d.m_add

theorem sub_induction_child (P : ∀ E, Sub E B → Prop)
    (top : P B (.refl B))
    (step : ∀ {E L R} (h : Sub E B) (d : Divide E L R) (i : Bool), P E h →
      P (d.child i) ((d.sub_child i).trans h))
    (E) (h : Sub E B) : P E h :=
  sub_induction P top (fun h d he => ⟨step h d true he, step h d false he⟩) E h

end Divide

theorem fixed_bot (X : Loom V p r) (B : Box) : X.Fixed (⊥ : X.Core B) where
  toInvariant := X.invariant_bot B
  divide _ := by simp

variable [SlotAPI] {Y : Loom V p r}

namespace OK

variable (ok : X.OK)
include ok

section
variable (e : C ≤ B)

theorem res_dinjective (w : ℝ) : Function.Injective (X.res e w).fiber.dapply :=
  Hom.injective_dapply.mpr (ok.res_fiber_surjective e w)

theorem rest_incl (Z) : X.rest e (X.incl e Z) = Z :=
  Hom.dcomap_dmap_of_injective (ok.res_dinjective e 0) Z

theorem rest_part : X.rest e (X.part e) = ⊤ := ok.rest_incl e ⊤

theorem rest_bot : X.rest e ⊥ = ⊥ := by rw [← X.incl_bot e, ok.rest_incl]

theorem incl_injective : Function.Injective (X.incl e) :=
  Function.LeftInverse.injective (ok.rest_incl e)

theorem incl_le_incl_iff {Z T} : X.incl e Z ≤ X.incl e T ↔ Z ≤ T := by
  rw [incl_le_iff, ok.rest_incl]

theorem len_incl (Z) : len (X.incl e Z) = len Z :=
  Hom.len_dmap_of_injective (ok.res_dinjective e 0) Z

theorem len_part : len (X.part e) = X.rho * C.m :=
  (ok.len_incl e ⊤).trans (ok.total_core C)

theorem len_rest (Z) : len (X.rest e Z) = len (Z ⊓ X.part e) := by
  rw [← X.incl_rest, ok.len_incl]

theorem incl_inf (Z T) : X.incl e (Z ⊓ T) = X.incl e Z ⊓ X.incl e T :=
  Hom.dmap_inf_of_injective (ok.res_dinjective e 0) _ _

end

/-- Band split. -/
def blocks (d : Divide B C D) : Blocks (X.Core B) Bool where
  block i := X.part (d.le_child i)
  cover := by
    let Z := ⨆ i, X.part (d.le_child i)
    have h (i : Bool) : (X.res (d.le_child i) 0).fiber.map (ofDual Z) = ⊥ :=
      top_unique ((X.incl_le_iff _).mp (le_iSup (fun j => X.part (d.le_child j)) i))
    have g := ok.len_le_sum d.le_child d.pairwise d.sum_m (ofDual Z)
    simp only [h, len_bot, Finset.sum_const_zero] at g
    exact len_eq_zero.mp (g.antisymm (len_nonneg _))
  mass := by
    simp_rw [ok.len_part, ← Finset.mul_sum, d.sum_m]
    exact (ok.total_core _).symm

theorem blocks_block (d : Divide B C D) (i : Bool) :
    (ok.blocks d).block i = X.part (d.le_child i) := rfl

theorem split_blocks_iff (d : Divide B C D) :
    (ok.blocks d).Split U ↔
      U ⊓ X.part d.le_left ⊔ U ⊓ X.part d.le_right = U := by
  rw [Blocks.Split, Blocks.glue, iSup_bool_eq, inf_comm, inf_comm _ U]
  rfl

theorem fixed_of (h : X.Invariant U)
    (hs : ∀ {L R} (d : Divide B L R), (ok.blocks d).Split U) :
    X.Fixed U :=
  ⟨h, fun d => (ok.split_blocks_iff d).mp (hs d)⟩

theorem fixed_top (B : Box) : X.Fixed (⊤ : X.Core B) :=
  ok.fixed_of (ok.invariant_top B) (fun d => (ok.blocks d).split_top)

end OK

namespace Fixed

variable (ok : X.OK)
include ok

theorem blocks (h : X.Fixed U) (d : Divide B C D) :
    (ok.blocks d).Split U :=
  (ok.split_blocks_iff d).mpr (h.divide d)

theorem len_rest (h : X.Fixed U) (d : Divide B C D) :
    len (X.rest d.le_left U) + len (X.rest d.le_right U) = len U := by
  rw [ok.len_rest, ok.len_rest, inf_comm, inf_comm U, (h.blocks ok d).len_eq,
    Fintype.sum_bool]
  rfl

theorem sup (h : X.Fixed U) (g : X.Fixed W) : X.Fixed (U ⊔ W) :=
  ok.fixed_of (h.toInvariant.sup g.toInvariant) (fun d => (h.blocks ok d).sup (g.blocks ok d))

theorem inf (h : X.Fixed U) (g : X.Fixed W) : X.Fixed (U ⊓ W) :=
  ok.fixed_of (h.toInvariant.inf ok g.toInvariant)
    (fun d => (h.blocks ok d).inf (g.blocks ok d))

theorem iSup (h : ∀ j, X.Fixed (u j)) : X.Fixed (⨆ j, u j) :=
  ok.fixed_of (Invariant.iSup fun j => (h j).toInvariant)
    (fun d => Blocks.Split.iSup fun j => (h j).blocks ok d)

theorem iInf (h : ∀ j, X.Fixed (u j)) : X.Fixed (⨅ j, u j) :=
  ok.fixed_of (Invariant.iInf ok fun j => (h j).toInvariant)
    (fun d => BlocksAux.split_iInf fun j => (h j).blocks ok d)

private theorem incl_blocks {L R L' R'} (e : C ≤ B) (c : Divide C L R) (d : Divide B L' R')
    (l : L ≤ L') (r' : R ≤ R') (i : Bool) :
    (X.res e 0).fiber.dmap ((ok.blocks c).block i) ≤ (ok.blocks d).block i := by
  have hc : c.child i ≤ d.child i := by cases i; exact r'; exact l
  exact (ok.incl_part e (c.le_child i)).le.trans (ok.part_mono (d.le_child i) hc)

theorem rest (h : X.Fixed U) (e : C ≤ B) : X.Fixed (X.rest e U) := by
  apply ok.fixed_of (h.toInvariant.rest ok e)
  intro L R c
  obtain ⟨_, _, d, l, r'⟩ := c.extend e
  exact BlocksAux.dcomap (incl_blocks ok e c d l r') (h.blocks ok d)

theorem incl (h : X.Fixed U) (e : B ≤ C) : X.Fixed (X.incl e U) := by
  apply ok.fixed_of (h.toInvariant.incl ok e)
  intro L R d
  rcases d.restrict e with l | r' | ⟨_, _, b, l, r'⟩
  · exact (ok.blocks d).split_of_le (i := true)
      ((X.incl_le_part e U).trans (ok.part_mono d.le_left l))
  · exact (ok.blocks d).split_of_le (i := false)
      ((X.incl_le_part e U).trans (ok.part_mono d.le_right r'))
  · exact BlocksAux.dmap (incl_blocks ok e b d l r') (h.blocks ok b)

end Fixed

namespace OK

variable (ok : X.OK)
include ok

theorem fixed_part (e : C ≤ B) : X.Fixed (X.part e) := (ok.fixed_top C).incl ok e

/-- The complete sublattice of Fixed cuts. -/
def fixedLat (B : Box) : CompleteSublattice (X.Core B) :=
  .mk' {U | X.Fixed U}
    (fun s h => by rw [sSup_eq_iSup']; exact Fixed.iSup ok fun i => h i.property)
    (fun s h => by rw [sInf_eq_iInf']; exact Fixed.iInf ok fun i => h i.property)

theorem mem_fixedLat : U ∈ ok.fixedLat B ↔ X.Fixed U := Iff.rfl

theorem isClosed_fixed (B : Box) : IsClosed {U : X.Core B | X.Fixed U} :=
  (ok.fixedLat B).isClosed

end OK

section

variable (f : X.toBDiag ⟶ᴰ Y.toBDiag)

omit [SlotAPI] in
theorem incl_dmap (e : C ≤ B) (Z : Y.Core C) :
    X.incl e ((f.slot C 0).fiber.dmap Z) = (f.slot B 0).fiber.dmap (Y.incl e Z) := by
  rw [incl, incl, ← Hom.comp_dmap, ← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber,
    ← AC.Bundle.Hom.comp_fiber, f.natural_res]

omit [SlotAPI] in
theorem dmap_part_le (e : C ≤ B) :
    (f.slot B 0).fiber.dmap (Y.part e) ≤ X.part e :=
  (incl_dmap f e ⊤).ge.trans (X.incl_le_part e _)

omit [SlotAPI] in
theorem rest_dcomap (e : C ≤ B) (Z : X.Core B) :
    Y.rest e ((f.slot B 0).fiber.dcomap Z) = (f.slot C 0).fiber.dcomap (X.rest e Z) := by
  rw [rest, rest, ← Hom.comp_dcomap, ← Hom.comp_dcomap, ← AC.Bundle.Hom.comp_fiber,
    ← AC.Bundle.Hom.comp_fiber, f.natural_res]

end

namespace Fixed

variable (ok : X.OK)
include ok

section
variable (oy : Y.OK) (f : X.toBDiag ⟶ᴰ Y.toBDiag) {Z : Y.Core B}
include oy

private theorem blocks_hom (d : Divide B C D) (i : Bool) :
    (f.slot B 0).fiber.dmap ((oy.blocks d).block i) ≤ (ok.blocks d).block i :=
  dmap_part_le f (d.le_child i)

theorem dmap (h : Y.Fixed Z) : X.Fixed ((f.slot B 0).fiber.dmap Z) :=
  ok.fixed_of (h.toInvariant.dmap ok oy (f.slotRad B)) fun d =>
    BlocksAux.dmap (blocks_hom ok oy f d) (h.blocks oy d)

theorem dcomap (h : X.Fixed U) : Y.Fixed ((f.slot B 0).fiber.dcomap U) :=
  oy.fixed_of (h.toInvariant.dcomap ok oy (f.slotRad B)) fun d =>
    BlocksAux.dcomap (blocks_hom ok oy f d) (h.blocks ok d)

private theorem rest_dmap_child (h : Y.Fixed Z) (d : Divide B C D) (i : Bool) :
    X.rest (d.le_child i) ((f.slot B 0).fiber.dmap Z)
      = (f.slot _ 0).fiber.dmap (Y.rest (d.le_child i) Z) := by
  apply ok.incl_injective (d.le_child i)
  rw [incl_rest, incl_dmap, incl_rest, inf_comm, inf_comm Z]
  exact BlocksAux.block_inf_dmap (c := ok.blocks d)
    (blocks_hom ok oy f d) (h.blocks oy d) i

theorem rest_dmap (h : Y.Fixed Z) (e : Divide.Sub C B) :
    X.rest e.le ((f.slot B 0).fiber.dmap Z) = (f.slot C 0).fiber.dmap (Y.rest e.le Z) := by
  induction C, e using Divide.sub_induction_child with
  | top => rw [ok.rest_self, oy.rest_self]
  | step e d i ih =>
    rw [← ok.rest_rest e.le (d.le_child i), ih, ← oy.rest_rest e.le (d.le_child i)]
    exact rest_dmap_child ok oy f (h.rest oy e.le) d i

end

private theorem rest_iSup_child (h : ∀ j, X.Fixed (u j)) (d : Divide B C D) (i : Bool) :
    X.rest (d.le_child i) (⨆ j, u j) = ⨆ j, X.rest (d.le_child i) (u j) := by
  apply ok.incl_injective (d.le_child i)
  rw [incl_iSup]
  simp only [incl_rest, inf_comm _ (X.part _)]
  exact Blocks.Split.block_inf_iSup (fun j => (h j).blocks ok d) i

theorem rest_iSup (h : ∀ j, X.Fixed (u j)) (e : Divide.Sub C B) :
    X.rest e.le (⨆ j, u j) = ⨆ j, X.rest e.le (u j) := by
  induction C, e using Divide.sub_induction_child with
  | top => simp only [ok.rest_self]
  | step e d i ih =>
    rw [← ok.rest_rest e.le (d.le_child i), ih,
      rest_iSup_child ok (fun j => (h j).rest ok e.le) d i]
    exact iSup_congr fun _ => ok.rest_rest _ _ _

theorem rest_sup (h : X.Fixed U) (g : X.Fixed W) (e : Divide.Sub C B) :
    X.rest e.le (U ⊔ W) = X.rest e.le U ⊔ X.rest e.le W := by
  have a : ∀ i : Bool, X.Fixed (cond i U W) := by rintro (_|_) <;> assumption
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using rest_iSup ok a e

theorem inf_part_iSup (h : ∀ j, X.Fixed (u j)) (e : Divide.Sub C B) :
    (⨆ j, u j) ⊓ X.part e.le = ⨆ j, u j ⊓ X.part e.le := by
  rw [← incl_rest, rest_iSup ok h e, incl_iSup]
  exact iSup_congr fun _ => X.incl_rest _ _

theorem inf_part_sup (h : X.Fixed U) (g : X.Fixed W) (e : Divide.Sub C B) :
    (U ⊔ W) ⊓ X.part e.le = U ⊓ X.part e.le ⊔ W ⊓ X.part e.le := by
  rw [← incl_rest, rest_sup ok h g e, incl_sup, incl_rest, incl_rest]

end Fixed

omit [SlotAPI] in
theorem Fixed.split (h : X.Fixed U) (g : X.Stable U) : X.Split U := ⟨g, h.divide⟩

omit [SlotAPI] in
theorem Fixed.split_of_dgood (h : X.Fixed U) (g : (X.slot B 0).DGood U) :
    X.Split U := h.split ⟨h.toInvariant, g⟩

omit [SlotAPI] in
theorem split_bot (X : Loom V p r) (B : Box) : X.Split (⊥ : X.Core B) :=
  (X.fixed_bot B).split (X.stable_bot B)

theorem OK.split_top (ok : X.OK) (B : Box) : X.Split (⊤ : X.Core B) :=
  (ok.fixed_top B).split (ok.stable_top B)

theorem OK.split_part (ok : X.OK) (e : C ≤ B) : X.Split (X.part e) :=
  (ok.fixed_part e).split (ok.stable_part e)

namespace Split

variable (ok : X.OK)
include ok

theorem sup (h : X.Split U) (g : X.Split W) : X.Split (U ⊔ W) :=
  (h.toFixed.sup ok g.toFixed).split (h.toStable.sup g.toStable)

theorem inf (h : X.Split U) (g : X.Split W) : X.Split (U ⊓ W) :=
  (h.toFixed.inf ok g.toFixed).split (h.toStable.inf ok g.toStable)

theorem rest (h : X.Split U) (e : C ≤ B) : X.Split (X.rest e U) :=
  (h.toFixed.rest ok e).split (h.toStable.rest ok e)

theorem incl (h : X.Split U) (e : B ≤ C) : X.Split (X.incl e U) :=
  (h.toFixed.incl ok e).split (h.toStable.incl ok e)

theorem finset_sup {κ : Type*} (s : Finset κ) {z : κ → X.Core B}
    (h : ∀ i ∈ s, X.Split (z i)) : X.Split (s.sup z) :=
  Finset.sup_induction (X.split_bot B) (fun _ hx _ hy => hx.sup ok hy) h

theorem iSup {κ : Type*} [Finite κ] {z : κ → X.Core B}
    (h : ∀ i, X.Split (z i)) : X.Split (⨆ i, z i) := by
  let := Fintype.ofFinite κ
  rw [← Finset.sup_univ_eq_iSup]
  exact finset_sup ok _ (fun i _ => h i)

variable (oy : Y.OK) (f : X.toBDiag ⟶ᴰ Y.toBDiag)
include oy

theorem dmap {Z : Y.Core B} (h : Y.Split Z) : X.Split ((f.slot B 0).fiber.dmap Z) :=
  (h.toFixed.dmap ok oy f).split (h.toStable.dmap ok oy (f.slotRad B))

theorem dcomap (h : X.Split U) : Y.Split ((f.slot B 0).fiber.dcomap U) :=
  (h.toFixed.dcomap ok oy f).split (h.toStable.dcomap ok oy (f.slotRad B))

end Split

/-- Stable cuts, respected by subbox inclusion and with common fraction. -/
structure Coherent (X : Loom V p r) (z : X.Cuts) (σ : ℝ) : Prop where
  stable (B : Box) : X.Stable (z B)
  le_rest {C B : Box} (h : C ≤ B) : z C ≤ X.rest h (z B)
  len_eq (B : Box) : len (z B) = X.rho * B.m * σ

namespace Coherent

variable {z : X.Cuts} {σ : ℝ} (ok : X.OK) (g : X.Coherent z σ)
include g

omit [SlotAPI] in
theorem incl_le (e : C ≤ B) : X.incl e (z _) ≤ z B :=
  (X.incl_le_iff _).mpr (g.le_rest e)

include ok

theorem children (d : Divide B C D) :
    (⨆ i, X.incl (d.le_child i) (z _)) = z B := by
  apply eq_of_len_eq (iSup_le fun _ => g.incl_le _)
  rw [(ok.blocks d).len_iSup (fun i => X.incl_le_part (d.le_child i) (z _))]
  simp only [ok.len_incl, g.len_eq, ← Finset.sum_mul, ← Finset.mul_sum, d.sum_m]

theorem divide (d : Divide B C D) :
    X.incl d.le_left (z C) ⊔ X.incl d.le_right (z D) = z B := by
  have h := g.children ok d
  rw [iSup_bool_eq] at h
  exact h

theorem fixed (B : Box) : X.Fixed (z B) := by
  apply ok.fixed_of (g.stable B).toInvariant
  intro _ _ d
  rw [← g.children ok d]
  exact Blocks.Split.iSup fun i => (ok.blocks d).split_of_le (i := i) (X.incl_le_part _ _)

theorem split (B : Box) : X.Split (z B) :=
  (g.fixed ok B).split (g.stable B)

private theorem child_rest (d : Divide B C D) (i : Bool) :
    X.rest (d.le_child i) (z B) = z _ := by
  let T j := X.incl (d.le_child j) (z _)
  have e j : (ok.blocks d).block j ⊓ T j = T j :=
    inf_eq_right.mpr (X.incl_le_part _ _)
  have h : (ok.blocks d).glue T = z B := (iSup_congr e).trans (g.children ok d)
  apply ok.incl_injective (d.le_child i)
  rw [incl_rest, inf_comm, ← h]
  exact ((ok.blocks d).block_inf_glue T i).trans (e i)

theorem rest (e : Divide.Sub C B) : X.rest e.le (z B) = z C := by
  induction C, e using Divide.sub_induction_child with
  | top => rw [ok.rest_self]
  | step e d i ih =>
    rw [← ok.rest_rest e.le (d.le_child i), ih, g.child_rest ok d i]

theorem inf_part (e : Divide.Sub C B) :
    z B ⊓ X.part e.le = X.incl e.le (z C) := by
  rw [← incl_rest, g.rest ok e]

end Coherent

theorem OK.split_of_rest (ok : X.OK) {z : X.Cuts} {σ : ℝ}
    (stable : ∀ B, X.Stable (z B))
    (le_rest : ∀ {C B} (h : C ≤ B), z C ≤ X.rest h (z B))
    (len_eq : ∀ B, len (z B) = X.rho * B.m * σ)
    (B : Box) : X.Split (z B) :=
  Coherent.split ok (σ := σ) ⟨stable, le_rest, len_eq⟩ B

namespace Good

variable {z : X.Cuts} {σ : ℝ} (ok : X.OK) (g : X.Good z σ)
include g

omit [SlotAPI] in
theorem coherent : X.Coherent z σ := ⟨g.stable, g.le_rest, g.len_eq⟩

omit [SlotAPI] in
theorem incl_le (e : C ≤ B) : X.incl e (z _) ≤ z B := g.coherent.incl_le e

include ok

theorem children (d : Divide B C D) :
    (⨆ i, X.incl (d.le_child i) (z _)) = z B := g.coherent.children ok d

theorem divide (d : Divide B C D) :
    X.incl d.le_left (z C) ⊔ X.incl d.le_right (z D) = z B := g.coherent.divide ok d

theorem fixed (B : Box) : X.Fixed (z B) := g.coherent.fixed ok B

theorem split (B : Box) : X.Split (z B) := g.coherent.split ok B

theorem rest (e : Divide.Sub C B) : X.rest e.le (z B) = z C := g.coherent.rest ok e

theorem inf_part (e : Divide.Sub C B) :
    z B ⊓ X.part e.le = X.incl e.le (z C) := g.coherent.inf_part ok e

end Good

theorem GoodFlag.split {f : X.Flags} (ok : X.OK) (g : X.GoodFlag f) (B : Box) (s : ℝ) :
    X.Split (cut (f B) s) :=
  let ⟨_, h⟩ := g.good s
  h.split ok B

end OAI.NumberTheory.BSD.C14.Loom

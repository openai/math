module

public import OAI.NumberTheory.BSD.C08.Slot.Transfer
public import OAI.NumberTheory.BSD.C08.Slot.Nary
public import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Ultra.SingleTensor

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Slot

namespace Transport

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Tensor] [D.Tensor] {P : Transport C D} [P.Monoidal]
variable {X Y Z W : ∀ i, (C i).Obj} {x y z w : D.Obj}
variable {l : P.Link X x} {m : P.Link Y y} {n : P.Link Z z} {a : P.Link W w}

section

open Filter
open scoped Topology

variable [P.Exact] {u : Ultrafilter ι}

theorem Limit.slot_congr [D.Strict] {s : ι → ℝ} (h : P.Limit u s) {p p' q}
    (hp : l.relSlot m p q) (e : ∀ᶠ i in (u : Filter ι), p i = p' i) :
    l.relSlot m p' q :=
  h.hom_congr hp.swap (e.mono fun _ he => congrArg Slot.swap he)

theorem Limit.slot_eq [D.Strict] {s : ι → ℝ} (h : P.Limit u s) {p p' q q'}
    (hp : l.relSlot m p q) (k : l.relSlot m p' q') (e : ∀ᶠ i in (u : Filter ι), p i = p' i) :
    q = q' :=
  (h.slot_congr hp e).unique k

variable [∀ i, (C i).TensorVol]

/-- A slot from an object of positive limiting volume has a limiting slot. -/
theorem Ultra.exists_relSlot (h : P.Ultra u) (l : P.Link X x) (m : P.Link Y y)
    (p : ∀ i, Slot (X i) (Y i)) (hx : 0 < x.vol) :
    ∃ q, l.relSlot m p q := by
  obtain ⟨r, hr, hr'⟩ := exists_between hx
  have lim : Tendsto (fun i => (X i).vol) u (𝓝 x.vol) := by simpa using h.tendsto_vol l
  refine l.exists_relSlot m p ?_ (fun i => (p i).backed_aux)
  refine h.adm_of_isBigO m.adm (inv_nonneg.mpr hr.le) ?_
  filter_upwards [lim.eventually (lt_mem_nhds hr')] with i hi
  rw [le_inv_mul_iff₀ hr, (p i).vol]
  exact mul_le_mul_of_nonneg_right hi.le (p i).aux.vol_nonneg

theorem Ultra.exists_relSlot_iff [D.TensorVol] (h : P.Ultra u) (l : P.Link X x) (m : P.Link Y y)
    (p : ∀ i, Slot (X i) (Y i)) :
    (∃ q, l.relSlot m p q) ↔ (0 < y.vol → 0 < x.vol) := by
  refine ⟨fun ⟨q, _⟩ => q.vol_pos, fun hpos => ?_⟩
  rcases y.vol_nonneg.eq_or_lt with hz | hy
  · let := h.strict
    have h₀ : Subsingleton (x ⊗ₒ y) :=
      Obj.vol_eq_zero.mp (by rw [TensorVol.vol_tens, ← hz, mul_zero])
    refine ⟨.of (.ofSubsingleton h₀ (Obj.vol_eq_zero.mp hz.symm)), ?_⟩
    exact Subsingleton.elim ..
  · exact h.exists_relSlot l m p (hpos hy)

end

variable [D.TensorVol] [D.Strict]

namespace Link

@[xfer]
theorem relSlot.end {p q f g} (hp : l.relSlot m p q) (hf : l.relHom l f g) :
    m.relHom m (fun i => (p i).end (f i)) (q.end g) := by
  refine (q.end_unique ⟨?_⟩).symm
  exact (hp.swap.comp (hf.tens m.rel_id)).congr_eq
    ((l.rel_id.tens (m.rel_map m _)).comp hp.swap)
    (fun i => ((p i).swap_end_sq (f i)).w)

@[xfer]
theorem relSlot.cut [P.Exact] {p q U V} (hp : l.relSlot m p q) (hu : l.relCut U V) :
    m.relCut (fun i => (p i).cut (U i)) (q.cut V) := by
  refine (q.cut_unique ?_).symm
  exact (hp.swap.map (hu.tens m.rel_top)).congr_eq (l.rel_top.tens (m.rel_cut _))
    (fun i => (p i).map_swap_cut (U i))

omit [D.TensorVol] [D.Strict] in
private theorem rel_shuffle (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z) :
    (m.tens (l.tens n)).relIso (l.tens (m.tens n))
      (fun i => shuffle (X i) (Y i) (Z i)) (shuffle x y z) :=
  (m.rel_assoc l n).symm.trans (((m.rel_braid l).tens n.rel_refl).trans (l.rel_assoc m n))

omit [D.TensorVol] [D.Strict] in
private theorem rel_nested {p₁ p₂ q₁ q₂} (h : m.relSlot n p₂ q₂) (k : l.relSlot m p₁ q₁) :
    (l.tens (m.tens n)).relHom (l.tens (m.tens n))
      (fun i => nested (p₂ i) (p₁ i)) (nested q₂ q₁) :=
  (l.rel_id.tens h.swap).comp <| (l.rel_assoc m n).hom.comp <|
    (k.swap.tens n.rel_id).comp <| (l.rel_assoc m n).symm.hom.comp (l.rel_id.tens h.swap)

@[xfer]
theorem relSlot.comp {p₁ p₂ q₁ q₂} (h : m.relSlot n p₂ q₂) (k : l.relSlot m p₁ q₁) :
    l.relSlot n (fun i => (p₂ i).comp (p₁ i)) (q₂.comp q₁) := by
  rcases z.vol_nonneg.eq_or_lt with hz | hz
  · have : Subsingleton (x ⊗ₒ z) :=
      Obj.vol_eq_zero.mp (by rw [TensorVol.vol_tens, ← hz, mul_zero])
    exact Subsingleton.elim ..
  let := y.scales_tensLeft.faithful (q₂.vol_pos hz).ne'
  apply y.tensLeft.injective_map
  change y.id ⊗ₕ _ = y.id ⊗ₕ _
  rw [swap_comp]
  have s := rel_shuffle l m n
  exact (m.rel_id.tens ((l.tens n).rel_map (l.tens n) _)).congr_eq
    (s.symm.hom.comp ((rel_nested h k).comp s.hom))
    (fun i => swap_comp (p₂ i) (p₁ i))

variable [∀ i, (C i).TensorVol] [∀ i, (C i).Strict]

theorem relSlot_of_lr {p : ∀ i, Slot (X i ⊗ₒ Y i) (Z i)} {q : Slot (x ⊗ₒ y) z}
    (hl : l.relSlot n (fun i => (p i).comp (left _ _)) (q.comp (left x y)))
    (hr : m.relSlot n (fun i => (p i).comp (right _ _)) (q.comp (right x y))) :
    (l.tens m).relSlot n p q := by
  unfold relSlot
  simp only [swap_lr]
  have s := rel_shuffle l m n
  have t := l.rel_assoc m n
  exact t.symm.hom.comp <| (l.rel_id.tens hr.swap).comp <| s.hom.comp <|
    (m.rel_id.tens hl.swap).comp <| s.symm.hom.comp t.hom

@[xfer]
theorem relSlot.tens {p₁ p₂ q₁ q₂} (h : l.relSlot m p₁ q₁) (k : n.relSlot a p₂ q₂) :
    (l.tens n).relSlot (m.tens a) (fun i => (p₁ i).tens (p₂ i)) (q₁.tens q₂) := by
  apply relSlot_of_lr
  · simp only [tens_comp_left]
    exact (m.relSlot_left a).comp h
  · simp only [tens_comp_right]
    exact (m.relSlot_right a).comp k

theorem relSlot.pair {p₁ p₂ q₁ q₂} (h : l.relSlot n p₁ q₁) (k : m.relSlot n p₂ q₂)
    (ha : ∀ i, (p₁ i).Apart (p₂ i)) (ha' : q₁.Apart q₂) :
    (l.tens m).relSlot n (fun i => (p₁ i).pair (p₂ i) (ha i)) (q₁.pair q₂ ha') := by
  apply relSlot_of_lr
  · simp only [pair_comp_left]; exact h
  · simp only [pair_comp_right]; exact k

section

variable {N : ℕ} {S : Fin N → ∀ i, (C i).Obj} {s : Fin N → D.Obj}
variable (k : ∀ j, P.Link (S j) (s j))

omit [∀ i, (C i).TensorVol] [∀ i, (C i).Strict] in
private theorem relSlot_singleFold (j : Fin N) :
    (k j).relSlot (fold k) (fun i => singleFold (fun r => S r i) j) (singleFold s j) := by
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
      induction j using Fin.cases with
      | zero => exact relSlot_left (k 0) _
      | succ j => exact (relSlot_right (k 0) _).comp (ih (fun r => k r.succ) j)

omit [∀ i, (C i).TensorVol] [∀ i, (C i).Strict] in
private theorem relSlot_singlePack (j : Fin N) :
    (k j).relSlot (pack k) (fun i => singlePack (fun r => S r i) j) (singlePack s j) :=
  (relSlot_iso (rel_packFoldIso k)).comp (relSlot_singleFold k j)

variable {k}

set_option backward.isDefEq.respectTransparency false in
private theorem relSlot_of_singleFold
    {p : ∀ i, Slot (Obj.fold (fun r => S r i)) (X i)} {q : Slot (Obj.fold s) x}
    (h : ∀ j, (k j).relSlot l
      (fun i => (p i).comp (singleFold (fun r => S r i) j))
      (q.comp (singleFold s j))) :
    (fold k).relSlot l p q := by
  induction N with
  | zero =>
      rw [ext_unit q (Slot.unit x)]
      exact l.relSlot_unit.congr fun i => ext_unit _ (p i)
  | succ N ih =>
      refine relSlot_of_lr (h 0) (ih fun j => ?_)
      simp only [comp_assoc]
      exact h j.succ

private theorem relSlot_of_singlePack
    {p : ∀ i, Slot (Obj.pack (fun r => S r i)) (X i)} {q : Slot (Obj.pack s) x}
    (h : ∀ j, (k j).relSlot l
      (fun i => (p i).comp (singlePack (fun r => S r i) j))
      (q.comp (singlePack s j))) :
    (pack k).relSlot l p q := by
  have h' : (fold k).relSlot l
      (fun i => (p i).comp (Slot.iso (Obj.packFoldIso _)))
      (q.comp (Slot.iso (Obj.packFoldIso s))) := by
    apply relSlot_of_singleFold
    intro j
    simp only [comp_assoc]
    exact h j
  simpa only [comp_assoc, iso_comp_symm, comp_id] using
    h'.comp (relSlot_iso (rel_packFoldIso k).symm)

end

variable {J : Type*} [Finite J]
variable {S T : J → ∀ i, (C i).Obj} {s t : J → D.Obj}
variable (k : ∀ j, P.Link (S j) (s j)) {k' : ∀ j, P.Link (T j) (t j)}

omit [∀ i, (C i).TensorVol] [∀ i, (C i).Strict] in
@[xfer]
theorem relSlot_single (j : J) :
    (k j).relSlot (tensor k) (fun i => single (fun r => S r i) j) (single s j) := by
  obtain ⟨j, rfl⟩ := (BSD.Cat.enumFin J).surjective j
  simp only [single_enum]
  exact relSlot_singlePack (fun r => k (BSD.Cat.enumFin J r)) j

variable {k}

theorem relSlot_of_single
    {p : ∀ i, Slot (Obj.tensor (fun r => S r i)) (X i)} {q : Slot (Obj.tensor s) x}
    (h : ∀ j, (k j).relSlot l
      (fun i => (p i).comp (single (fun r => S r i) j))
      (q.comp (single s j))) :
    (tensor k).relSlot l p q := by
  apply relSlot_of_singlePack
  intro j
  have := h (BSD.Cat.enumFin J j)
  simp only [single_enum] at this
  exact this

@[xfer]
theorem relSlot_tensor {p : ∀ j i, Slot (S j i) (T j i)} {q : ∀ j, Slot (s j) (t j)}
    (hp : ∀ j, (k j).relSlot (k' j) (p j) (q j)) :
    (tensor k).relSlot (tensor k')
      (fun i => .tensor fun j => p j i) (.tensor q) := by
  apply relSlot_of_single
  intro j
  simp only [tensor_comp_single]
  exact (relSlot_single k' j).comp (hp j)

theorem relSlot_join {p : ∀ j i, Slot (S j i) (X i)} {q : ∀ j, Slot (s j) x}
    (hp : ∀ j, (k j).relSlot l (p j) (q j))
    (hj : ∀ i, Joint (fun j => p j i)) (gj : Joint q) :
    (tensor k).relSlot l (fun i => .join _ (hj i)) (.join _ gj) := by
  apply relSlot_of_single
  intro j
  simp only [join_comp_single]
  exact hp j

@[xfer]
theorem relSlot_inject (k : ∀ j, P.Link (S j) (s j)) {K : Type*} [Finite K] (e : K ↪ J) :
    (tensor fun j => k (e j)).relSlot (tensor k)
      (fun i => .inject (fun r => S r i) e) (.inject s e) := by
  apply relSlot_of_single
  intro j
  simp only [inject_comp_single]
  exact relSlot_single k (e j)

end Link

namespace Ultra

variable [P.Exact] {u : Ultrafilter ι} [∀ i, (C i).TensorVol] [∀ i, (C i).Strict]

omit [∀ i, (C i).Strict] in
theorem relSlot_apart (h : P.Ultra u) {p₁ p₂ q₁ q₂}
    (hp : l.relSlot n p₁ q₁) (hk : m.relSlot n p₂ q₂)
    (ha : ∀ i, (p₁ i).Apart (p₂ i)) :
    q₁.Apart q₂ := by
  obtain ⟨r, hr⟩ := (h.exists_relSlot_iff (l.tens m) n
    (fun i => (p₁ i).pair (p₂ i) (ha i))).mpr
    (fun hz => by rw [TensorVol.vol_tens]; exact mul_pos (q₁.vol_pos hz) (q₂.vol_pos hz))
  exact ⟨r,
    (hr.comp (l.relSlot_left m)).congr_eq hp (fun i => pair_comp_left ..),
    (hr.comp (l.relSlot_right m)).congr_eq hk (fun i => pair_comp_right ..)⟩

theorem relSlot_joint (h : P.Ultra u)
    {J : Type*} {S : J → ∀ i, (C i).Obj} {s : J → D.Obj}
    {k : ∀ j, P.Link (S j) (s j)}
    {p : ∀ j i, Slot (S j i) (X i)} {q : ∀ j, Slot (s j) x}
    (hp : ∀ j, (k j).relSlot l (p j) (q j))
    (hj : ∀ i, Joint (fun j => p j i)) :
    Joint q := by
  apply joint_of_finset
  intro t
  let K := fun j : t => k j
  obtain ⟨r, hr⟩ := (h.exists_relSlot_iff (Link.tensor K) l
    (fun i => .join _ ((hj i).reindex (fun j : t => j.1) Subtype.val_injective))).mpr
    (fun hx => Obj.vol_tensor_pos fun j => (q j).vol_pos hx)
  exact joint_iff.mpr ⟨r, fun j =>
    (hr.comp (Link.relSlot_single K j)).congr_eq (hp j) (fun i => join_comp_single ..)⟩

end Ultra

end Transport

namespace AddFun.Link

variable {C D : Stage} [C.Tensor] [D.Tensor] [D.TensorVol] [D.Strict]
variable {F : AddFun C D} [F.Monoidal]
variable {X Y Z W : C.Obj} {x y z w : D.Obj}
variable {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z} {a : F.Link W w}

@[xfer]
theorem relSlot.end {p q f g} (hp : l.relSlot m p q) (hf : l.relHom l f g) :
    m.relHom m (p.end f) (q.end g) :=
  hp.transport.end (f := fun _ => f) hf

@[xfer]
theorem relSlot.cut [C.TensorFlat] {p q U V}
    (hp : l.relSlot m p q) (hu : l.relCut U V) :
    m.relCut (p.cut U) (q.cut V) := by
  refine (q.cut_unique ?_).symm
  refine (hp.swap.map_of_injective p.swap_bijective.injective
    (hu.tens_of_injective m.rel_top ?_)).congr_eq
    (l.rel_top.tens_of_injective (m.rel_cut _) ?_) (p.map_swap_cut U)
  all_goals exact Obj.Hom.tens_injective (Obj.Cut.incl_injective _) (Obj.Cut.incl_injective _)

theorem relSlot.cut_of_rExact [F.RExact] {p q U V}
    (hp : l.relSlot m p q) (hu : l.relCut U V) :
    m.relCut (p.cut U) (q.cut V) := by
  refine (q.cut_unique ?_).symm
  exact (hp.swap.map (hu.tens m.rel_top)).congr_eq (l.rel_top.tens (m.rel_cut _)) (p.map_swap_cut U)

@[xfer]
theorem relSlot.comp {p₁ p₂ q₁ q₂} (h : m.relSlot n p₂ q₂) (k : l.relSlot m p₁ q₁) :
    l.relSlot n (p₂.comp p₁) (q₂.comp q₁) :=
  of_transport_relSlot (h.transport.comp k.transport)

theorem relSlot_of_lr {p : Slot (X ⊗ₒ Y) Z} {q : Slot (x ⊗ₒ y) z}
    (hl : l.relSlot n (p.comp (left X Y)) (q.comp (left x y)))
    (hr : m.relSlot n (p.comp (right X Y)) (q.comp (right x y))) :
    (l.tens m).relSlot n p q := by
  have k := (l.tens m).rel_slot n p
  exact ext_lr ((k.comp (l.relSlot_left m)).unique hl) ((k.comp (l.relSlot_right m)).unique hr)

@[xfer]
theorem relSlot.tens [Slot.Core C] {p₁ p₂ q₁ q₂} (h : l.relSlot m p₁ q₁) (k : n.relSlot a p₂ q₂) :
    (l.tens n).relSlot (m.tens a) (p₁.tens p₂) (q₁.tens q₂) := by
  apply relSlot_of_lr
  · simp only [tens_comp_left]
    exact (m.relSlot_left a).comp h
  · simp only [tens_comp_right]
    exact (m.relSlot_right a).comp k

theorem relSlot.apart {p₁ p₂ q₁ q₂} (h : l.relSlot n p₁ q₁) (k : m.relSlot n p₂ q₂)
    (ha : p₁.Apart p₂) :
    q₁.Apart q₂ := by
  obtain ⟨r, h₁, h₂⟩ := ha
  have hr := (l.tens m).rel_slot n r
  exact ⟨_, (hr.comp (l.relSlot_left m)).congr_eq h h₁, (hr.comp (l.relSlot_right m)).congr_eq k h₂⟩

@[xfer]
theorem relSlot.pair {p₁ p₂ q₁ q₂} (h : l.relSlot n p₁ q₁) (k : m.relSlot n p₂ q₂)
    (ha : p₁.Apart p₂) :
    (l.tens m).relSlot n (p₁.pair p₂ ha) (q₁.pair q₂ (h.apart k ha)) := by
  apply relSlot_of_lr
  · simp only [pair_comp_left]
    exact h
  · simp only [pair_comp_right]
    exact k

variable {J : Type*} {S T : J → C.Obj} {s t : J → D.Obj}
variable {k : ∀ j, F.Link (S j) (s j)} {k' : ∀ j, F.Link (T j) (t j)}

section
variable [Finite J]

@[xfer]
theorem relSlot_single (k : ∀ j, F.Link (S j) (s j)) (j : J) :
    (k j).relSlot (tensor k) (single S j) (single s j) := by
  apply of_transport_relSlot
  rw [transport_tensor]
  exact Transport.Link.relSlot_single (fun r => (k r).transport) j

theorem relSlot_of_single {p : Slot (Obj.tensor S) X} {q : Slot (Obj.tensor s) x}
    (h : ∀ j, (k j).relSlot l (p.comp (single S j)) (q.comp (single s j))) :
    (tensor k).relSlot l p q := by
  exact ext_single fun j => (((tensor k).rel_slot l p).comp (relSlot_single k j)).unique (h j)

end

variable [Slot.Core C]

section
variable [Finite J]

@[xfer]
theorem relSlot_tensor {p : ∀ j, Slot (S j) (T j)} {q : ∀ j, Slot (s j) (t j)}
    (h : ∀ j, (k j).relSlot (k' j) (p j) (q j)) :
    (tensor k).relSlot (tensor k') (.tensor p) (.tensor q) := by
  apply relSlot_of_single
  intro j
  simp only [tensor_comp_single]
  exact (relSlot_single k' j).comp (h j)

@[xfer]
theorem relSlot_inject (k : ∀ j, F.Link (S j) (s j)) {K : Type*} [Finite K] (e : K ↪ J) :
    (tensor fun j => k (e j)).relSlot (tensor k) (.inject S e) (.inject s e) := by
  apply relSlot_of_single
  intro j
  simp only [inject_comp_single]
  exact relSlot_single k (e j)

end

theorem relSlot_joint {p : ∀ j, Slot (S j) X} {q : ∀ j, Slot (s j) x}
    (h : ∀ j, (k j).relSlot l (p j) (q j)) (hj : Joint p) :
    Joint q := by
  apply joint_of_finset
  intro t
  obtain ⟨r, hr⟩ := joint_iff.mp (hj.reindex (fun j : t => j.val) Subtype.val_injective)
  let K := fun j : t => k j
  exact joint_iff.mpr ⟨_, fun j =>
    (((tensor K).rel_slot l r).comp (relSlot_single K j)).congr_eq (h j) (hr j)⟩

@[xfer]
theorem relSlot_join [Finite J] {p : ∀ j, Slot (S j) X} {q : ∀ j, Slot (s j) x}
    (h : ∀ j, (k j).relSlot l (p j) (q j)) (hj : Joint p) :
    (tensor k).relSlot l (.join _ hj) (.join _ (relSlot_joint h hj)) := by
  apply relSlot_of_single
  intro j
  simp only [join_comp_single]
  exact h j

end AddFun.Link
end OAI.NumberTheory.ShaFiniteness.Stage

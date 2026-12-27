module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Basic

/-!
# Constructing a relay using removals at arbitrary attachments

This constructor is useful e.g. before specifying a horizon.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Relay
open SharedCat

variable {C : Type*} [Category* C] [Preadditive C]

variable (C) in
/--
Cell operations before passing to chambers. There is an anchor
removal at each possible attachment vertex in the retained face;
anchor operations (at the same attachment) commute, and commute
with insertions on other vertices. Often anchor removal is a
retraction of insertion. For flexibility we ask the retraction
property only for output at times rooted at the anchor.
-/
structure Attach (lo hi : ℝ) where
  X : Face → C
  proj : ∀ I, PartialSectorProj I (X I)
  ins : ∀ {j I J}, Adds j I J → (X I ⟶ X J)
  anchor : ∀ {j I J} (_ : Adds j I J) {r}, r ∈ I → (X J ⟶ X I)
  pos : 0 < lo
  void : (proj ∅).cut Set.univ = 0
  unit_ins : ∀ {j I J} (e : Adds j I J), (proj I).cut Set.univ ≫ ins e = ins e
  cut_ins : ∀ {j I J s} (e : Adds j I J), IsSector I s →
    (proj I).cut s ≫ ins e = ins e ≫ (proj J).cut s
  cut_anchor : ∀ {j I J r s} (e : Adds j I J) (hr : r ∈ I), IsSector I s →
    (proj J).cut s ≫ anchor e hr = anchor e hr ≫ (proj I).cut s

  support : ∀ {j I J r} (e : Adds j I J) (hr : r ∈ I),
    (proj J).cut {t | t j - t r ∈ Set.Icc lo hi} ≫ anchor e hr = anchor e hr
  retract : ∀ {j I J r} (e : Adds j I J) (hr : r ∈ I),
    ins e ≫ anchor e hr ≫ (proj I).cut (chamber I r) = (proj I).cut (chamber I r)
  ins_ins : ∀ {i j I J K L} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L),
    ins e ≫ ins e' = ins f ≫ ins f'
  anchor_anchor : ∀ {i j I J K L r} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L) (hr : r ∈ I),
    anchor e' (e.subset hr) ≫ anchor e hr = anchor f' (f.subset hr) ≫ anchor f hr
  ins_anchor : ∀ {i j I J K L r} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L) (hr : r ∈ I),
    ins e' ≫ anchor f' (f.subset hr) = anchor e hr ≫ ins f

namespace Attach

attribute [reassoc] unit_ins cut_ins cut_anchor support retract ins_ins anchor_anchor ins_anchor

variable {lo hi : ℝ} (A : Attach C lo hi)
  {I J K L : Face} {i j r : ℕ}

@[instance_reducible] noncomputable def ops : Ops C where
  X := A.X
  proj := A.proj
  ins := A.ins
  rm {_ I _} e := ∑ r : I, A.anchor e r.property ≫ (A.proj I).cut (chamber I r)

@[reassoc] lemma pre_anchor (e : Adds j I J) (hr : r ∈ I) {s}
    (hs : IsSector J s) (incl : {t : Times | t j - t r ∈ Set.Icc lo hi} ⊆ s) :
    (A.proj J).cut s ≫ A.anchor e hr = A.anchor e hr := by
  rw [← A.support e hr]
  exact (A.proj J).comp_of_superset_assoc
    (.Icc e.mem (e.subset hr) lo hi) hs incl _

@[reassoc] lemma unit_anchor (e : Adds j I J) (hr : r ∈ I) :
    A.ops.unit J ≫ A.anchor e hr = A.anchor e hr :=
  A.pre_anchor e hr .univ (Set.subset_univ _)

@[reassoc] lemma nonroot_anchor (e : Adds j I J) (hr : r ∈ I) :
    A.ops.cut J (chamber J j)ᶜ ≫ A.anchor e hr = A.anchor e hr := by
  refine A.pre_anchor e hr (sector_chamber ..).compl fun t ht hc => ?_
  exact (sub_pos.mp (A.pos.trans_le ht.1)).not_ge (hc.2 _ (e.subset hr)).le

@[reassoc] lemma root_anchor (e : Adds j I J) (hr : r ∈ I) :
    A.ops.root J r ≫ A.anchor e hr = A.anchor e hr ≫ A.ops.root I r := by
  have : A.ops.root J r =
      A.ops.cut J (chamber I r) ≫ A.ops.cut J (chamber J j)ᶜ := by
    unfold Ops.root
    rw [chamber_on_add e hr]
    exact (A.proj J).inter ((sector_chamber ..).mono e.subset) (sector_chamber ..).compl
  rw [this, Category.assoc, A.nonroot_anchor]
  exact A.cut_anchor e hr (sector_chamber ..)

section
/- The lemmas in this section work with the raw operations;
after assembly one can use the general packet lemmas. -/

lemma rm_eq (e : Adds j I J) :
    A.ops.rm e = ∑ r : I, A.anchor e r.property ≫ A.ops.root I r := rfl

lemma unit_rm (e : Adds j I J) :
    A.ops.unit J ≫ A.ops.rm e = A.ops.rm e := by
  simp [rm_eq, Preadditive.comp_sum, unit_anchor_assoc]

lemma rm_unit (e : Adds j I J) :
    A.ops.rm e ≫ A.ops.unit I = A.ops.rm e := by
  simp [rm_eq, Preadditive.sum_comp, Ops.root_unit]

@[reassoc] lemma rm_root (e : Adds j I J) (hr : r ∈ I) :
    A.ops.rm e ≫ A.ops.root I r = A.anchor e hr ≫ A.ops.root I r := by
  rw [rm_eq, Preadditive.sum_comp, Finset.sum_eq_single (⟨r,hr⟩ : I)]
  · rw [Category.assoc]
    congr 1
    exact (A.proj I).idem (sector_chamber ..)
  · intro x _ ne
    rw [Category.assoc, A.ops.root_root_zero (fun eq => ne (Subtype.ext eq)), Limits.comp_zero]
  · simp

lemma cut_rm (e : Adds j I J) {s} (hs : IsSector I s) :
    A.ops.cut J s ≫ A.ops.rm e = A.ops.rm e ≫ A.ops.cut I s := by
  rw [rm_eq, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (A.proj J).cut s ≫ _ = _
  rw [A.cut_anchor_assoc e _ hs, Category.assoc]
  congr 1
  exact (A.proj I).commute hs (sector_chamber ..)

lemma root_rm_zero (e : Adds j I J) :
    A.ops.root J j ≫ A.ops.rm e = 0 := by
  rw [rm_eq, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun r _ => by
    rw [← A.root_anchor e r.property,
      A.ops.root_root_zero_assoc (fun eq : j = r.val => e.notMem (eq.symm ▸ r.property)),
      Limits.zero_comp]

lemma rm_rm (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L) :
    A.ops.rm e' ≫ A.ops.rm e = A.ops.rm f' ≫ A.ops.rm f := by
  refine A.ops.ext_dst A.void (by rw [Category.assoc, rm_unit])
    (by rw [Category.assoc, rm_unit]) fun r hr => ?_
  have hrj := e.subset hr
  have hrk := f.subset hr
  simp only [Category.assoc]
  rw [A.rm_root e hr, A.rm_root f hr, ← A.root_anchor e hr, ← A.root_anchor f hr,
      A.rm_root_assoc e' hrj, A.rm_root_assoc f' hrk, A.root_anchor e hr, A.root_anchor f hr]
  exact A.anchor_anchor_assoc e e' f f' hr _

lemma leaf_rm_retract (e : Adds j I J) :
    A.ops.leaf e ≫ A.ops.rm e = A.ops.unit I := by
  refine A.ops.ext_dst A.void (by rw [Category.assoc, rm_unit])
    (A.ops.unit_idem _) fun r hr => ?_
  rw [Category.assoc, A.ops.unit_root, A.rm_root e hr, Ops.leaf, Category.assoc,
    A.nonroot_anchor_assoc e hr]
  exact A.retract e hr

lemma leaf_rm (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L) :
    A.ops.leaf e' ≫ A.ops.rm f' = A.ops.rm e ≫ A.ops.leaf f := by
  refine A.ops.ext_dst A.void (by rw [Category.assoc, rm_unit])
    (by rw [Category.assoc, A.ops.leaf_unit]) fun r hrk => ?_
  simp only [Category.assoc]
  rw [A.rm_root f' hrk, ← A.root_anchor f' hrk]
  rcases f.mem_iff.mp hrk with eq | hr
  · subst r
    rw [A.ops.leaf_root_zero_assoc, A.ops.leaf_root_zero, Limits.zero_comp, Limits.comp_zero]
  · have hrj := e.subset hr
    rw [A.ops.leaf_root_assoc e' hrj, A.root_anchor, A.ops.leaf_root f hr,
      ← A.ops.root_leaf_of f hr (A.cut_ins f (sector_chamber ..)), A.rm_root_assoc e hr,
      A.ops.root_leaf_of f hr (A.cut_ins f (sector_chamber ..))]
    exact A.ins_anchor_assoc e e' f f' hr _

end

/-- Assemble a packet using the anchor corresponding to the root. -/
@[instance_reducible] noncomputable def packet : Packet C where
  toOps := A.ops
  void := A.void
  unit_ins := A.unit_ins
  unit_rm := A.unit_rm
  cut_ins := A.cut_ins
  cut_rm e hs := A.cut_rm e hs
  root_rm_zero := A.root_rm_zero
  retract := A.leaf_rm_retract
  ins_ins := A.ins_ins
  rm_rm := A.rm_rm
  leaf_rm := A.leaf_rm

@[reassoc] lemma root_packet_rm (e : Adds j I J) (hr : r ∈ I) :
    A.packet.root J r ≫ A.packet.rm e = A.packet.root J r ≫ A.anchor e hr := by
  rw [A.packet.root_rm e hr]
  exact (A.rm_root e hr).trans (A.root_anchor e hr).symm

lemma window : A.packet.Window lo hi := by
  intro j I J r e hr
  have comm : A.packet.root J r ≫
      A.packet.cut J {t | t j - t r ∈ Set.Icc lo hi} =
      A.packet.cut J {t | t j - t r ∈ Set.Icc lo hi} ≫ A.packet.root J r :=
    (A.proj J).commute (sector_chamber ..) (.Icc e.mem (e.subset hr) ..)
  rw [← Category.assoc, comm, Category.assoc, A.root_packet_rm e hr,
      ← Category.assoc, ← comm, Category.assoc]
  congr 1
  exact A.support e hr

/-- Naturality of attachment assembly. -/
def map (B : Attach C lo hi)
    (f : ∀ I, A.X I ⟶ B.X I)
    (cuts : ∀ {I s}, IsSector I s →
      (A.proj I).cut s ≫ f I = f I ≫ (B.proj I).cut s)
    (insertions : ∀ {j I J} (e : Adds j I J),
      A.ins e ≫ f J = f I ≫ B.ins e)
    (anchors : ∀ {j I J r} (e : Adds j I J) (hr : r ∈ I),
      A.anchor e hr ≫ f I = f J ≫ B.anchor e hr) :
    A.packet.Map B.packet where
  f := f
  cut_f := cuts
  ins_f := insertions
  rm_f {j I J} e := by
    change A.ops.rm e ≫ f I = f J ≫ B.ops.rm e
    rw [rm_eq, rm_eq, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (A.anchor e r.property ≫ (A.proj I).cut (chamber I r)) ≫ f I =
      f J ≫ B.anchor e r.property ≫ (B.proj I).cut (chamber I r)
    rw [Category.assoc, cuts (sector_chamber ..), ← Category.assoc, anchors, Category.assoc]

end Attach
end BSD.P4.Relay

end OAI.NumberTheory.BirchSwinnertonDyer

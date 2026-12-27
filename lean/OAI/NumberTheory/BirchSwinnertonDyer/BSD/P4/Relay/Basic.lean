module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Defs

/-! # Relay operation lemmas -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Relay
open SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {I J K L : Face} {i j r : ℕ} {X : C}

namespace Ops
variable (R : Ops C)

lemma sum_root (void : R.unit ∅ = 0) (I : Face) :
    ∑ r ∈ I, R.root I r = R.unit I := by
  rcases I.eq_empty_or_nonempty with eq|ne
  · rw [eq, Finset.sum_empty, void]
  have cover : ⋃ r ∈ I, chamber I r = Set.univ := by
    ext t
    obtain ⟨r, h⟩ := chamber_exists ne t
    exact iff_of_true (Set.mem_iUnion₂.mpr ⟨r, h.1, h⟩) trivial
  have eq := (R.proj I).biUnion (A := I) (fun _ _ => sector_chamber I _)
    (fun _ _ _ _ ne => chamber_disjoint ne)
  rw [cover] at eq
  exact eq.symm

@[reassoc] lemma leaf_root_zero (e : Adds j I J) :
    R.leaf e ≫ R.root J j = 0 := by
  rw [leaf, Category.assoc]
  change _ ≫ (R.proj J).cut _ ≫ (R.proj J).cut _ = 0
  rw [(R.proj J).comp_of_disjoint (sector_chamber ..).compl (sector_chamber ..)
    disjoint_compl_left, Limits.comp_zero]

lemma ext_dst (void : R.unit ∅ = 0) {f g : X ⟶ R.X I}
    (hf : f ≫ R.unit I = f) (hg : g ≫ R.unit I = g)
    (eq : ∀ r ∈ I, f ≫ R.root I r = g ≫ R.root I r) : f = g := by
  rw [← hf, ← hg, ← R.sum_root void I, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl eq

lemma ext_src (void : R.unit ∅ = 0) {f g : R.X I ⟶ X}
    (hf : R.unit I ≫ f = f) (hg : R.unit I ≫ g = g)
    (eq : ∀ r ∈ I, R.root I r ≫ f = R.root I r ≫ g) : f = g := by
  rw [← hf, ← hg, ← R.sum_root void I, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl eq

@[reassoc] lemma unit_idem (I : Face) : R.unit I ≫ R.unit I = R.unit I :=
  (R.proj I).idem .univ

@[reassoc] lemma root_unit (I : Face) (r : ℕ) :
    R.root I r ≫ R.unit I = R.root I r :=
  (R.proj I).comp_univ (sector_chamber ..)

@[reassoc] lemma unit_root (I : Face) (r : ℕ) :
    R.unit I ≫ R.root I r = R.root I r :=
  (R.proj I).univ_comp (sector_chamber ..)

@[reassoc] lemma root_root_zero (hne : i ≠ j) :
    R.root I i ≫ R.root I j = 0 :=
  (R.proj I).comp_of_disjoint (sector_chamber ..) (sector_chamber ..)
    (chamber_disjoint hne)

@[reassoc] lemma leaf_unit (e : Adds j I J) :
    R.leaf e ≫ R.unit J = R.leaf e := by
  unfold leaf cut unit
  rw [Category.assoc]
  congr 1
  exact (R.proj J).comp_univ (sector_chamber ..).compl

@[reassoc] lemma swap_unit (e : Adds j I J) :
    R.swap e ≫ R.unit J = R.swap e := by
  unfold swap
  rw [Category.assoc, R.root_unit]

@[reassoc] lemma leaf_root (e : Adds j I J) (hr : r ∈ I) :
    R.leaf e ≫ R.root J r = R.ins e ≫ R.root J r := by
  rw [leaf, Category.assoc]
  congr 1
  exact (R.proj J).comp_of_superset (sector_chamber ..) (sector_chamber ..).compl
    (by rw [chamber_on_add e hr]; exact fun _ h => h.2)

/-- The chamber part of an insertion retaining `r` only reads from
the same chamber on input. -/
@[reassoc] lemma root_leaf_of (e : Adds j I J) (hr : r ∈ I)
    (rel : R.root I r ≫ R.ins e = R.ins e ≫ R.cut J (chamber I r)) :
    R.root I r ≫ R.leaf e = R.ins e ≫ R.root J r := by
  rw [leaf, ← Category.assoc, rel, Category.assoc]
  congr 1
  symm
  unfold root
  rw [chamber_on_add e hr]
  exact (R.proj J).inter ((sector_chamber ..).mono e.subset) (sector_chamber ..).compl

end Ops

namespace Packet
variable (R : Packet C)

@[reassoc] lemma ins_unit (e : Adds j I J) : R.ins e ≫ R.unit J = R.ins e :=
  (R.cut_ins e .univ).symm.trans (R.unit_ins e)

@[reassoc] lemma rm_unit (e : Adds j I J) : R.rm e ≫ R.unit I = R.rm e :=
  (R.cut_rm e .univ).symm.trans (R.unit_rm e)

@[reassoc] lemma unit_leaf (e : Adds j I J) : R.unit I ≫ R.leaf e = R.leaf e :=
  R.unit_ins_assoc e _

@[reassoc] lemma unit_swap (e : Adds j I J) : R.unit I ≫ R.swap e = R.swap e :=
  R.unit_ins_assoc e _

@[reassoc] lemma cut_leaf {s} (e : Adds j I J) (hs : IsSector I s) :
    R.cut I s ≫ R.leaf e = R.leaf e ≫ R.cut J s := by
  unfold Ops.leaf
  rw [R.cut_ins_assoc e hs, Category.assoc]
  congr 1
  exact (R.proj J).commute (hs.mono e.subset) (sector_chamber ..).compl

@[reassoc] lemma cut_swap {s} (e : Adds j I J) (hs : IsSector I s) :
    R.cut I s ≫ R.swap e = R.swap e ≫ R.cut J s := by
  unfold Ops.swap
  rw [R.cut_ins_assoc e hs, Category.assoc]
  congr 1
  exact (R.proj J).commute (hs.mono e.subset) (sector_chamber ..)

@[reassoc] lemma root_leaf (e : Adds j I J) (hr : r ∈ I) :
    R.root I r ≫ R.leaf e = R.leaf e ≫ R.root J r := by
  rw [R.leaf_root e hr]
  exact R.root_leaf_of e hr (R.cut_ins e (sector_chamber ..))

@[reassoc] lemma nonroot_rm (e : Adds j I J) :
    R.cut J (chamber J j)ᶜ ≫ R.rm e = R.rm e := by
  unfold Ops.cut
  rw [(R.proj J).compl (sector_chamber ..), Preadditive.sub_comp]
  change R.unit J ≫ R.rm e - R.root J j ≫ R.rm e = _
  rw [R.unit_rm, R.root_rm_zero, sub_zero]

@[reassoc] lemma root_rm (e : Adds j I J) (hr : r ∈ I) :
    R.root J r ≫ R.rm e = R.rm e ≫ R.root I r := by
  calc R.root J r ≫ R.rm e
      = R.cut J (chamber I r) ≫ R.cut J (chamber J j)ᶜ ≫ R.rm e := by
        rw [← Category.assoc]; congr 1
        unfold Ops.root
        rw [chamber_on_add e hr]
        exact (R.proj J).inter ((sector_chamber ..).mono e.subset) (sector_chamber ..).compl
    _ = _ := by rw [R.nonroot_rm]; exact R.cut_rm e (sector_chamber ..)

@[reassoc] lemma ins_rm (e : Adds j I J) : R.ins e ≫ R.rm e = R.unit I := by
  rw [← R.retract e, Ops.leaf, Category.assoc, R.nonroot_rm]

lemma ins_eq (e : Adds j I J) : R.ins e = R.leaf e + R.swap e := by
  unfold Ops.leaf Ops.swap
  rw [← Preadditive.comp_add]
  have : R.cut J (chamber J j)ᶜ + R.root J j = R.unit J := by
    unfold Ops.root Ops.cut
    rw [(R.proj J).compl (sector_chamber ..), sub_add_cancel]
  rw [this, R.ins_unit]

@[reassoc] lemma leaf_leaf (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L) :
    R.leaf e ≫ R.leaf e' = R.leaf f ≫ R.leaf f' := by
  refine R.ext_src R.void (R.unit_leaf_assoc ..) (R.unit_leaf_assoc ..) fun r hr => ?_
  rw [R.root_leaf_assoc e hr, R.leaf_root_assoc e hr, R.root_leaf e' (e.subset hr),
      R.leaf_root e' (e.subset hr), R.ins_ins_assoc e e' f f',
      R.root_leaf_assoc f hr, R.leaf_root_assoc f hr, R.root_leaf f' (f.subset hr),
      R.leaf_root f' (f.subset hr)]

namespace Map
variable {R R' R'' : Packet C}

@[reassoc] lemma leaf_f (m : R.Map R') (e : Adds j I J) :
    R.leaf e ≫ m.f J = m.f I ≫ R'.leaf e := by
  unfold Ops.leaf
  rw [Category.assoc, m.cut_f (sector_chamber ..).compl, m.ins_f_assoc]

@[reassoc] lemma swap_f (m : R.Map R') (e : Adds j I J) :
    R.swap e ≫ m.f J = m.f I ≫ R'.swap e := by
  unfold Ops.swap Ops.root
  rw [Category.assoc, m.cut_f (sector_chamber ..), m.ins_f_assoc]

def id (R : Packet C) : R.Map R where
  f _ := 𝟙 _
  cut_f _ := (Category.comp_id _).trans (Category.id_comp _).symm
  ins_f _ := (Category.comp_id _).trans (Category.id_comp _).symm
  rm_f _ := (Category.comp_id _).trans (Category.id_comp _).symm

def comp (m : R.Map R') (n : R'.Map R'') : R.Map R'' where
  f I := m.f I ≫ n.f I
  cut_f hs := by rw [m.cut_f_assoc hs, n.cut_f hs, Category.assoc]
  ins_f _ := by rw [m.ins_f_assoc, n.ins_f, Category.assoc]
  rm_f _ := by rw [m.rm_f_assoc, n.rm_f, Category.assoc]

/-- Summand identity. -/
def active (R : Packet C) : R.Map R where
  f := R.unit
  cut_f {I _} hs := (R.proj I).commute hs .univ
  ins_f e := (R.cut_ins e .univ).symm
  rm_f e := (R.cut_rm e .univ).symm

@[ext] lemma ext (m n : R.Map R') (h : ∀ I, m.f I = n.f I) : m = n := by
  cases m; cases n; congr
  exact funext h

@[simp] lemma id_f (I : Face) : (id R).f I = 𝟙 _ := rfl

@[simp] lemma comp_f (m : R.Map R') (n : R'.Map R'') (I : Face) :
    (m.comp n).f I = m.f I ≫ n.f I := rfl

@[simp] lemma active_f (I : Face) : (active R).f I = R.unit I := rfl

end Map

variable {R}

lemma Full.isZero_empty (h : R.Full) : Limits.IsZero (R.X ∅) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← h _, R.void]

end Packet
end BSD.P4.Relay

end OAI.NumberTheory.BirchSwinnertonDyer

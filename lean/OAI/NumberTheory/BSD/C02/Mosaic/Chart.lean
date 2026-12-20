module

public import OAI.NumberTheory.BSD.C02.Mosaic.Cover
public import OAI.NumberTheory.BSD.C02.Mosaic.Amplify

/-!
# Charts and refinements

We keep the partition by grades in a flexible form. A chart partitions
the slots of a shape into rows (homogeneous arrays), via chosen gates.
Allowed: repeated grades. A maximal chart is one in which there is a
single row for each grade that occurs. Every chart refines any maximal
one. For instance, after taking products of charts one must group rows,
since even distinct pairs of grades can contribute to the same grade.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

variable {F : Frame}

namespace Atom

def connects (F : Frame) : Setoid (Atom F) where
  r a b := Nonempty (Move a b)
  iseqv := {
    refl := fun a => ⟨Move.refl a⟩
    symm := by rintro _ _ ⟨u⟩; exact ⟨u.symm⟩
    trans := by rintro _ _ _ ⟨u⟩ ⟨v⟩; exact ⟨u.trans v⟩
  }

def Grade (F : Frame) := Quotient (connects F)

def grade (a : Atom F) : Grade F := Quotient.mk _ a

def chief (a : Atom F) : Atom F := Quotient.out a.grade

def toChief (a : Atom F) : Move a a.chief :=
  Classical.choice (Quotient.exact (Quotient.out_eq (s := connects F) a.grade).symm)

theorem Move.grade {a b : Atom F} (u : Move a b) : a.grade = b.grade :=
  Quotient.sound ⟨u⟩

theorem Move.chief {a b : Atom F} (u : Move a b) : a.chief = b.chief :=
  congrArg Quotient.out u.grade

end Atom
open Shape Atom

structure Chart (x : Shape F) where
  R : Slots
  atom : R → Atom F
  J : R → Slots
  e (i : R) : Inc (array (J i) (atom i)) x
  cover : Cover e

def Shape.Cover.partition {x : Shape F} {I : Slots} {a : I → Shape F} {d : ∀ i, Inc (a i) x}
    (h : Cover d) : Partition (fun i => (a i).I) x.I :=
  ⟨fun i => (d i).idx, h.disj, h.cover⟩

namespace Chart

variable {x y : Shape F} (C : Chart x)

abbrev row (i : C.R) := array (C.J i) (C.atom i)

/-- Maximal: no two rows are connected. -/
def Maximal : Prop := ∀ ⦃i j⦄, Move (C.atom i) (C.atom j) → i = j

abbrev single (J : Slots) (a : Atom F) : Chart (array J a) where
  R := .of Unit
  atom _ := a
  J _ := J
  e _ := .id _
  cover := @Cover.single _ _ _ _ _ _ (show Subsingleton Unit from inferInstance)
    (fun _ => .id _)

theorem single_maximal (J : Slots) (a : Atom F) : (single J a).Maximal :=
  fun _ _ _ => rfl

abbrev box (D : Chart y) : Chart (x.box y) where
  R := C.R.prod D.R
  atom i := (C.atom i.1).mul (D.atom i.2)
  J i := (C.J i.1).prod (D.J i.2)
  e i := (C.e i.1).box (D.e i.2)
  cover := C.cover.box D.cover

abbrev transport {e : Inc x y} (h : e.Onto) : Chart y where
  R := C.R
  atom := C.atom
  J := C.J
  e i := (C.e i).trans e
  cover := C.cover.trans h

abbrev sum (D : Chart y) : Chart (x.sum y) where
  R := .of (C.R ⊕ D.R)
  atom := Sum.elim C.atom D.atom
  J := Sum.elim C.J D.J
  e := Sum.rec (fun i => (C.e i).trans (.inl x y)) (fun i => (D.e i).trans (.inr x y))
  cover := Cover.sum _ C.cover D.cover (fun _ => rfl) (fun _ => rfl)

theorem exists_maximal (x : Shape F) : ∃ C : Chart x, C.Maximal := by
  classical
  let s : Setoid x.I := (Atom.connects F).comap x
  let R : Slots := @Slots.of (Quotient s) _ ⟨Quotient.mk s Classical.ofNonempty⟩
  let f : x.I → R := Quotient.mk s
  let g : R → x.I := Quotient.out
  have fg (i) : f (g i) = i := Quotient.out_eq _
  let J (i : R) : Slots := @Slots.of {j // f j = i} _ ⟨⟨g i,fg i⟩⟩
  let e (i : R) : Inc (array (J i) (x (g i))) x :=
    ⟨⟨Subtype.val,Subtype.val_injective⟩,
      fun j => Classical.choice (Quotient.exact ((fg i).trans j.2.symm))⟩
  have cover : Cover e :=
    ⟨fun i j ne k l p => ne (k.2.symm.trans ((congrArg f p).trans l.2)),
      fun k => ⟨f k,⟨k,rfl⟩,rfl⟩⟩
  exact ⟨⟨R,_,J,e,cover⟩,fun i j u =>
    (fg i).symm.trans ((Quotient.sound (s := s) ⟨u⟩).trans (fg j))⟩

def base (x : Shape F) := (exists_maximal x).choose

theorem base_maximal (x : Shape F) : (base x).Maximal := (exists_maximal x).choose_spec

/-- `Group C D` describes grouping the finer rows of `C` into those of `D`. -/
structure Group (C D : Chart x) where
  parts : D.R → Slots
  pick (i : D.R) : parts i ↪ C.R
  all (k : C.R) : ∃ i j, pick i j = k
  piece (i : D.R) (j : parts i) : Inc (C.row (pick i j)) (D.row i)
  square (i : D.R) (j : parts i) : (piece i j).trans (D.e i) = C.e (pick i j)

variable {C} {D : Chart x}

namespace Group

variable (G : Group C D)

theorem square_idx (i : D.R) (j : G.parts i) (k) :
    (D.e i).idx ((G.piece i j).idx k) = (C.e (G.pick i j)).idx k :=
  congrArg (fun f => f.idx k) (G.square i j)

theorem contain (i : D.R) (j : G.parts i) :
    Set.range (C.e (G.pick i j)).idx ⊆ Set.range (D.e i).idx := by
  rintro _ ⟨k,rfl⟩
  exact ⟨_,G.square_idx i j k⟩

def partition : Partition G.parts C.R where
  leg := G.pick
  disj i i' ne j j' h := by
    have hs := G.contain i' j'
    rw [← h] at hs
    obtain ⟨k,hk⟩ := Set.range_nonempty (C.e (G.pick i j)).idx
    obtain ⟨k₁,h₁⟩ := G.contain i j hk
    obtain ⟨k₂,h₂⟩ := hs hk
    exact D.cover.disj i i' ne k₁ k₂ (h₁.trans h₂.symm)
  cover := G.all

theorem cover (i : D.R) : Cover (G.piece i) where
  disj j j' ne k k' h := C.cover.disj _ _ (fun r => ne ((G.pick i).injective r)) k k' (by
    rw [← G.square_idx, ← G.square_idx, h])
  cover k := by
    obtain ⟨l,s,h⟩ := C.cover.cover ((D.e i).idx k)
    obtain ⟨i',j,rfl⟩ := G.all l
    rw [← G.square_idx] at h
    have p : i' = i := by_contra fun ne => D.cover.disj i' i ne _ _ h
    cases p
    exact ⟨j,s,(D.e _).idx.injective h⟩

def sub (i : D.R) : Partition (fun j => C.J (G.pick i j)) (D.J i) :=
  (G.cover i).partition

theorem sum {M : Type*} [AddCommMonoid M] (f : C.R → M) :
    ∑ i, ∑ j, f (G.pick i j) = ∑ i, f i := by
  rw [← Fintype.sum_sigma']
  exact G.partition.equiv.sum_comp f

theorem parts_subsingleton (hc : C.Maximal) (i : D.R) : Subsingleton (G.parts i) where
  allEq j j' := (G.pick i).injective (hc
    (((G.piece i j).mv Classical.ofNonempty).trans ((G.piece i j').mv Classical.ofNonempty).symm))

theorem piece_onto (hc : C.Maximal) (i : D.R) (j : G.parts i) :
    (G.piece i j).Onto :=
  letI := G.parts_subsingleton hc i
  (G.cover i).singleton_onto j

abbrev boxRight (Z : Chart y) : Group (C.box Z) (D.box Z) where
  parts i := G.parts i.1
  pick i := ⟨fun j => (G.pick i.1 j, i.2),fun _ _ h => (G.pick _).injective (congrArg Prod.fst h)⟩
  all := by
    rintro ⟨i,k⟩
    obtain ⟨l,j,rfl⟩ := G.all i
    exact ⟨(l,k),j,rfl⟩
  piece i j := (G.piece i.1 j).box (.id (Z.row i.2))
  square i j := by
    change ((G.piece _ j).box (.id _)).trans ((D.e i.1).box (Z.e i.2)) =
      (C.e _).box (Z.e i.2)
    rw [← Inc.box_trans, G.square, Inc.id_trans]

abbrev boxLeft (Z : Chart y) : Group (Z.box C) (Z.box D) where
  parts i := G.parts i.2
  pick i := ⟨fun j => (i.1, G.pick i.2 j),fun _ _ h => (G.pick _).injective (congrArg Prod.snd h)⟩
  all := by
    rintro ⟨k,i⟩
    obtain ⟨l,j,rfl⟩ := G.all i
    exact ⟨(k,l),j,rfl⟩
  piece i j := (Inc.id (Z.row i.1)).box (G.piece i.2 j)
  square i j := by
    change ((Inc.id _).box (G.piece _ j)).trans ((Z.e i.1).box (D.e i.2)) =
      (Z.e i.1).box (C.e _)
    rw [← Inc.box_trans, G.square, Inc.id_trans]

end Group

/-- A slot in a maximal chart lies in a row iff compatible with that row's atom. -/
theorem Maximal.slot (h : C.Maximal) (i : C.R) (k : x.I)
    (u : Move (C.atom i) (x k)) : ∃ j, (C.e i).idx j = k := by
  obtain ⟨i',j,rfl⟩ := C.cover.cover k
  cases h (u.trans ((C.e i').mv j).symm)
  exact ⟨j,rfl⟩

theorem has_compatible (C D : Chart x) (i : C.R) :
    ∃ j : D.R, Nonempty (Move (C.atom i) (D.atom j)) := by
  let k : C.J i := Classical.ofNonempty
  obtain ⟨j,l,h⟩ := D.cover.cover ((C.e i).idx k)
  exact ⟨j,⟨((C.e i).mv k).trans
    (show Move _ (x ((C.e i).idx k)) from h ▸ (D.e j).mv l).symm⟩⟩

theorem exists_group (C : Chart x) {D : Chart x} (hd : D.Maximal) : Nonempty (Group C D) := by
  classical
  let parts (i : D.R) : Slots := @Slots.of
    {j : C.R // Nonempty (Move (D.atom i) (C.atom j))} _
    (let ⟨j,h⟩ := D.has_compatible C i; ⟨⟨j,h⟩⟩)
  have piece (i : D.R) (j : parts i) :
      ∃ e, Inc.trans e (D.e i) = C.e j.val := by
    apply Inc.exists_factor
    intro k
    exact hd.slot i _ ((Classical.choice j.2).trans ((C.e j.val).mv k))
  choose f hf using piece
  exact ⟨⟨parts, fun _ => ⟨Subtype.val, Subtype.val_injective⟩, by
    intro k
    obtain ⟨i,⟨u⟩⟩ := C.has_compatible D k
    exact ⟨i,⟨k,⟨u.symm⟩⟩,rfl⟩, f, hf⟩⟩

def group (C : Chart x) : Group C (base x) :=
  Classical.choice (C.exists_group (base_maximal x))

set_option backward.isDefEq.respectTransparency false in
/-- Adapt a maximal chart to an elementary off-diagonal generator,
by changing just the gate at the destination slot. -/
theorem adapted (j k : x.I) (ne : j ≠ k) (u : Move (x j) (x k)) :
    ∃ C : Chart x, C.Maximal ∧ ∃ (i : C.R) (s t : C.J i), s ≠ t ∧
      elementary j k u =
        seq (seq (C.e i).pr
          (elementary s t (Move.refl (C.atom i)))) (C.e i).hom := by
  classical
  obtain ⟨C,h⟩ := exists_maximal x
  obtain ⟨i,s,rfl⟩ := C.cover.cover j
  obtain ⟨t,rfl⟩ := h.slot i k (((C.e i).mv s).trans u)
  let changeMove := ((C.e i).mv t).symm.trans (((C.e i).mv s).trans u)
  let d : Inc x x := ⟨.refl _, Function.update
    (fun j => Move.refl (x j)) ((C.e i).idx t) changeMove⟩
  refine ⟨C.transport (e:=d) (fun j => ⟨j,rfl⟩),h,i,s,t,
    (fun r => ne (congrArg _ r)), ?_⟩
  have aux (a : Atom F) (I : Slots) (e : Inc (array I a) x) (s t : I) :
      seq (seq e.pr (elementary s t (Move.refl a))) e.hom =
        elementary (e.idx s) (e.idx t) ((e.mv s).symm.trans (e.mv t)) := by
    rw [Inc.pr,recv_elementary,Inc.elementary_hom]
    simp
  rw [aux]
  congr 1
  simp [transport, Inc.trans, d, changeMove, ne]

end Chart

namespace Shape

/-- Shape rank in total units. -/
def mass (x : Shape F) : ℝ := ∑ i, (x i).wt

theorem mass_pos (x : Shape F) : 0 < x.mass :=
  Finset.sum_pos (fun i _ => (x i).pos) Finset.univ_nonempty

@[simp] theorem mass_array (I : Slots) (a : Atom F) :
    (array I a).mass = Fintype.card I * a.wt := by
  change ∑ _ : I, a.wt = _
  simp

@[simp] theorem mass_one (a : Atom F) : (one a).mass = a.wt := by
  change ∑ _ : Unit, a.wt = _
  simp

@[simp] theorem mass_unit : (unit F).mass = 1 := mass_one _

@[simp] theorem mass_sum (x y : Shape F) : (x.sum y).mass = x.mass + y.mass := by
  unfold mass
  erw [Fintype.sum_sum_type]
  rfl

@[simp] theorem mass_box (x y : Shape F) : (x.box y).mass = x.mass * y.mass := by
  change ∑ i : x.I × y.I, (x i.1).wt * (y i.2).wt = _
  simp only [Fintype.sum_prod_type, mass, ← Finset.mul_sum, ← Finset.sum_mul]

variable {x y : Shape F}

theorem Inc.Onto.mass {e : Inc x y} (he : e.Onto) : x.mass = y.mass :=
  Fintype.sum_equiv (Equiv.ofBijective e.idx ⟨e.idx.injective,he⟩) _ _ (fun i => (e.mv i).wt)

theorem Cover.mass {I : Slots} {a : I → Shape F} {d : ∀ i, Inc (a i) x}
    (hd : Cover d) : ∑ i, (a i).mass = x.mass := by
  unfold Shape.mass
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv hd.partition.equiv _ _ (fun p => ((d p.1).mv p.2).wt)

end Shape
end OAI.NumberTheory.BSD.C02.Mosaic

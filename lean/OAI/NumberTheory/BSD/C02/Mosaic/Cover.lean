module

public import OAI.NumberTheory.BSD.C02.Mosaic.Shape

/-!
# Partition diagrams on shapes

A shape can be presented as partitioned into pieces via a family of
incidences that cover without overlap. This gives the usual biproduct
calculations on arrows (`Cover.ext`, `columns`, `rows`, `diagonal`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

variable {F : Frame}
open Atom

namespace Atom.Move
variable {a b c d : Atom F}

@[simp] theorem refl_symm (a : Atom F) : (refl a).symm = refl _ := by ext; simp
@[simp] theorem trans_symm_eq (u : Move a b) (v : Move b c) :
    (u.trans v).symm = v.symm.trans u.symm := by ext; simp
@[simp] theorem symm_trans_trans (u : Move a b) (v : Move b c) :
    u.symm.trans (u.trans v) = v := by rw [← trans_assoc]; simp
@[simp] theorem trans_symm_trans (u : Move a b) (v : Move a c) :
    u.trans (u.symm.trans v) = v := by rw [← trans_assoc]; simp
@[simp] theorem trans_trans_symm (u : Move a b) (v : Move b c) :
    (u.trans v).trans v.symm = u := by rw [trans_assoc]; simp
@[simp] theorem trans_trans_symm' (u : Move a b) (v : Move c b) :
    (u.trans v.symm).trans v = u := by rw [trans_assoc]; simp
@[simp] theorem par_symm (u : Move a b) (v : Move c d) :
    (u.par v).symm = u.symm.par v.symm := by ext; simp

end Atom.Move

namespace Shape

variable {x y z w : Shape F}

namespace Inc

variable (e : Inc x y)


@[simp] theorem id_trans : (id x).trans e = e :=
  congr (fun _ => rfl) fun _ => Move.refl_trans _
@[simp] theorem trans_id : e.trans (id y) = e :=
  congr (fun _ => rfl) fun _ => Move.trans_refl _
theorem trans_assoc (f : Inc y z) (g : Inc z w) :
    (e.trans f).trans g = e.trans (f.trans g) :=
  congr (fun _ => rfl) fun _ => Move.trans_assoc ..
@[simp] theorem box_id (x y : Shape F) :
    (id x).box (id y) = id _ :=
  congr (fun _ => rfl) fun _ => Move.par_refl ..
theorem box_trans {x' y' z' : Shape F} (f : Inc y z)
    (e' : Inc x' y') (f' : Inc y' z') :
    (e.trans f).box (e'.trans f') = (e.box e').trans (f.box f') :=
  congr (fun _ => rfl) fun _ => Move.par_trans ..

@[simp] theorem pr_id (x : Shape F) : (id x).pr = identity x :=
  ((seq_id _).symm.trans ((id x).pr_hom (fun i => ⟨i,rfl⟩)))

@[simp] theorem pr_trans (f : Inc y z) : (e.trans f).pr = seq f.pr e.pr := by
  rw [pr, pr, pr]
  conv_rhs => arg 2; rw [recv]
  rw [map_sum, recv]
  apply Finset.sum_congr rfl
  intro i _
  rw [recv_elementary]
  simp [trans]

@[simp] theorem pr_box (f : Inc z w) : (e.box f).pr = cross e.pr f.pr := by
  unfold pr recv
  rw [map_sum cross, LinearMap.sum_apply]
  erw [Fintype.sum_prod_type]
  simp [box]

/-- Factor through an incidence containing the image. -/
theorem exists_factor (d : Inc z y) (h : ∀ i, ∃ j, d.idx j = e.idx i) :
    ∃ f : Inc x z, f.trans d = e := by
  have hex (i : x.I) :
      ∃ (j : z.I) (u : Move (x i) (z j)), ∃ p : d.idx j = e.idx i,
        p ▸ u.trans (d.mv j) = e.mv i := by
    obtain ⟨j,p⟩ := h i
    use j
    generalize e.mv i = v
    generalize e.idx i = k at v p ⊢
    subst k
    exact ⟨v.trans (d.mv j).symm, rfl, Move.trans_trans_symm' ..⟩
  choose f u hq using hex
  have hf : Function.Injective f := fun i j q =>
    e.idx.injective ((hq i).choose.symm.trans ((congrArg d.idx q).trans (hq j).choose))
  exact ⟨⟨⟨f,hf⟩,u⟩,congr (fun i => (hq i).choose) fun i => (hq i).choose_spec⟩

private theorem elementary_gen (g g' : Gen x y)
    (h : elementary g.src g.dst g.move = elementary g'.src g'.dst g'.move) :
    g = g' := by
  classical
  change Finsupp.single g (1:ℚ) = Finsupp.single g' 1 at h
  by_contra ne
  simpa [ne] using DFunLike.congr_fun h g'

theorem hom_injective : Function.Injective (hom (x:=x) (y:=y)) := by
  intro e d h
  have p (i : x.I) :
      (⟨i,e.idx i,e.mv i⟩ : Gen x y) = ⟨i,d.idx i,d.mv i⟩ := by
    apply elementary_gen
    simpa using congrArg (seq (elementary i i (Move.refl _))) h
  refine congr (fun i => congrArg Gen.dst (p i)) ?_
  intro i
  have aux {j j' : y.I} (u : Move (x i) (y j)) (v : Move (x i) (y j'))
      (q : (⟨i,j,u⟩ : Gen x y) = ⟨i,j',v⟩) : (show j = j' from congrArg Gen.dst q) ▸ u = v := by
    cases q
    rfl
  exact aux _ _ (p i)

theorem trans_left_injective :
    Function.Injective (fun d : Inc z x => d.trans e) := by
  intro d d' h
  apply hom_injective
  simpa [seq_assoc] using congrArg (fun f => seq f.hom e.pr) h

/-- Invertible incidence. -/
def Onto := Function.Surjective e.idx

theorem Onto.id (x : Shape F) : Onto (.id x) := fun i => ⟨i,rfl⟩
variable {e}
theorem Onto.trans {f : Inc y z} (he : e.Onto) (hf : f.Onto) :
    (e.trans f).Onto :=
  show Function.Surjective (f.idx ∘ e.idx) from Function.Surjective.comp hf he
theorem Onto.box {f : Inc z w} (he : e.Onto) (hf : f.Onto) :
    (e.box f).Onto := Function.Surjective.prodMap he hf

def inv (e : Inc x y) (he : e.Onto) : Inc y x :=
  ((id y).exists_factor e he).choose

@[simp] theorem inv_trans (he : e.Onto) : (e.inv he).trans e = id y :=
  ((id y).exists_factor e he).choose_spec

@[simp] theorem trans_inv (he : e.Onto) : e.trans (e.inv he) = id x := by
  apply e.trans_left_injective
  simp [trans_assoc]

theorem Onto.inv (he : e.Onto) : (e.inv he).Onto :=
  fun i => ⟨e.idx i, congrArg (fun d => d.idx i) (trans_inv he)⟩

@[simp] theorem hom_inv (he : e.Onto) : (e.inv he).hom = e.pr := by
  rw [← seq_id (e.inv he).hom, ← e.hom_pr, ← seq_assoc, ← hom_trans, inv_trans]
  simp

@[simp] theorem pr_inv (he : e.Onto) : (e.inv he).pr = e.hom := by
  rw [← id_seq (e.inv he).pr, ← e.hom_pr, seq_assoc, ← pr_trans, inv_trans]
  simp

end Inc

/-- Partition diagram. -/
structure Cover {ι : Type} {a : ι → Shape F} (d : ∀ i, Inc (a i) x) : Prop where
  disj (i j : ι) : i ≠ j → ∀ k l, (d i).idx k ≠ (d j).idx l
  cover (k : x.I) : ∃ i j, (d i).idx j = k

namespace Cover
variable {ι κ : Type} {a : ι → Shape F} {b : κ → Shape F} {d : ∀ i, Inc (a i) x}

theorem single [Nonempty ι] [Subsingleton ι] (h : ∀ i, (d i).Onto) : Cover d where
  disj i j ne := (ne (Subsingleton.elim i j)).elim
  cover k := ⟨Classical.ofNonempty,h _ k⟩

theorem singleton_onto [Subsingleton ι] (hd : Cover d) (i : ι) : (d i).Onto := by
  intro k
  obtain ⟨j,h⟩ := hd.cover k
  cases Subsingleton.elim i j
  exact h

theorem trans {e : Inc x y} (hd : Cover d) (he : e.Onto) : Cover (fun i => (d i).trans e) where
  disj i j ne k l h := hd.disj i j ne k l (e.idx.injective h)
  cover k := by obtain ⟨l,rfl⟩ := he k; obtain ⟨i,j,rfl⟩ := hd.cover l; exact ⟨i,j,rfl⟩

theorem box_right (hd : Cover d) (y : Shape F) :
    Cover (fun i => (d i).box (.id y)) where
  disj i j ne k l h := hd.disj i j ne k.1 l.1 (congrArg Prod.fst h)
  cover k := by
    obtain ⟨k₁,k₂⟩ := k
    obtain ⟨i,j,rfl⟩ := hd.cover k₁
    exact ⟨i,(j,k₂),rfl⟩

theorem box_left (hd : Cover d) (y : Shape F) :
    Cover (fun i => (Inc.id y).box (d i)) where
  disj i j ne k l h := hd.disj i j ne k.2 l.2 (congrArg Prod.snd h)
  cover k := by
    obtain ⟨k₁,k₂⟩ := k
    obtain ⟨i,j,rfl⟩ := hd.cover k₂
    exact ⟨i,(k₁,j),rfl⟩

theorem box {e : ∀ j, Inc (b j) y} (hd : Cover d) (he : Cover e) :
    Cover (fun i : ι × κ => (d i.1).box (e i.2)) where
  disj i j ne k l h := by
    by_cases h₁ : i.1 = j.1
    · exact he.disj _ _ (fun h₂ => ne (Prod.ext h₁ h₂)) k.2 l.2 (congrArg Prod.snd h)
    · exact hd.disj _ _ h₁ k.1 l.1 (congrArg Prod.fst h)
  cover k := by
    obtain ⟨k₁,k₂⟩ := k
    obtain ⟨i,j,rfl⟩ := hd.cover k₁
    obtain ⟨i',j',rfl⟩ := he.cover k₂
    exact ⟨(i,i'),(j,j'),rfl⟩

theorem sum {c : ι ⊕ κ → Shape F}
    {d : ∀ i, Inc (c (.inl i)) x} {e : ∀ j, Inc (c (.inr j)) y}
    (f : ∀ k, Inc (c k) (x.sum y))
    (hd : Cover d) (he : Cover e)
    (hl : ∀ i, f (.inl i) = (d i).trans (.inl x y))
    (hr : ∀ j, f (.inr j) = (e j).trans (.inr x y)) :
    Cover f where
  disj i j ne k l := by
    cases i <;> cases j <;> simp only [hl, hr] <;> intro h
    · exact hd.disj _ _ (fun e => ne (congrArg Sum.inl e)) k l ((Inc.inl x y).idx.injective h)
    · cases h
    · cases h
    · exact he.disj _ _ (fun e => ne (congrArg Sum.inr e)) k l ((Inc.inr x y).idx.injective h)
  cover k := by
    cases k with
    | inl k =>
      obtain ⟨i,j,rfl⟩ := hd.cover k
      exact ⟨.inl i,j,by rw [hl]; rfl⟩
    | inr k =>
      obtain ⟨i,j,rfl⟩ := he.cover k
      exact ⟨.inr i,j,by rw [hr]; rfl⟩

theorem disjoint (hd : Cover d) (i j : ι) (h : i ≠ j) :
    seq (d i).hom (d j).pr = 0 := (d i).disjoint (d j) (hd.disj i j h)

variable [Fintype ι]

theorem total (hd : Cover d) : ∑ i, seq (d i).pr (d i).hom = identity x :=
  Inc.sum_pr_hom d hd.disj hd.cover

theorem ext (hd : Cover d) {f g : Hom x y}
    (h : ∀ i, seq (d i).hom f = seq (d i).hom g) : f = g := by
  rw [← id_seq f, ← id_seq g, ← hd.total]
  simp [LinearMap.sum_apply, seq_assoc, h]

theorem ext' (hd : Cover d) {f g : Hom y x}
    (h : ∀ i, seq f (d i).pr = seq g (d i).pr) : f = g := by
  rw [← seq_id f, ← seq_id g, ← hd.total]
  simp [← seq_assoc, h]

end Cover

variable {ι : Type} [Fintype ι] {a b : ι → Shape F}

def columns (d : ∀ i, Inc (a i) x) (f : ∀ i, Hom (a i) y) : Hom x y :=
  ∑ i, seq (d i).pr (f i)

def rows (d : ∀ i, Inc (a i) x) (f : ∀ i, Hom y (a i)) : Hom y x :=
  ∑ i, seq (f i) (d i).hom

def diagonal (d : ∀ i, Inc (a i) x) (e : ∀ i, Inc (b i) y)
    (f : ∀ i, Hom (a i) (b i)) : Hom x y :=
  columns d (fun i => seq (f i) (e i).hom)

theorem diagonal_rows (d : ∀ i, Inc (a i) x) (e : ∀ i, Inc (b i) y)
    (f : ∀ i, Hom (a i) (b i)) :
    diagonal d e f = rows e (fun i => seq (d i).pr (f i)) := by
  simp [diagonal, columns, rows, seq_assoc]

namespace Cover
variable {d : ∀ i, Inc (a i) x}

theorem hom_columns (hd : Cover d) (f : ∀ i, Hom (a i) y) (i) :
    seq (d i).hom (columns d f) = f i := by
  rw [columns, map_sum, Finset.sum_eq_single i]
  · rw [← seq_assoc, Inc.hom_pr, id_seq]
  · intro j _ h
    rw [← seq_assoc, hd.disjoint _ _ (Ne.symm h)]
    simp
  · simp

theorem rows_pr (hd : Cover d) (f : ∀ i, Hom y (a i)) (i) :
    seq (rows d f) (d i).pr = f i := by
  rw [rows, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [seq_assoc, Inc.hom_pr, seq_id]
  · intro j _ h
    rw [seq_assoc, hd.disjoint _ _ h, map_zero]
  · simp

theorem hom_diagonal (hd : Cover d) (e : ∀ i, Inc (b i) y) (f : ∀ i, Hom (a i) (b i)) (i) :
    seq (d i).hom (diagonal d e f) = seq (f i) (e i).hom := hd.hom_columns _ _

theorem diagonal_pr {e : ∀ i, Inc (b i) y} (he : Cover e) (f : ∀ i, Hom (a i) (b i)) (i) :
    seq (diagonal d e f) (e i).pr = seq (d i).pr (f i) := by rw [diagonal_rows, he.rows_pr]

theorem diagonal_id (hd : Cover d) :
    diagonal d d (fun i => identity (a i)) = identity x := by
  apply hd.ext
  intro i
  rw [hd.hom_diagonal,id_seq,seq_id]

theorem diagonal_seq {c : ι → Shape F} {e : ∀ i, Inc (b i) y}
    (hd : Cover d) (he : Cover e)
    (f : ∀ i, Inc (c i) z) (s : ∀ i, Hom (a i) (b i)) (t : ∀ i, Hom (b i) (c i)) :
    seq (diagonal d e s) (diagonal e f t) = diagonal d f (fun i => seq (s i) (t i)) := by
  apply hd.ext
  intro i
  rw [← seq_assoc, hd.hom_diagonal, seq_assoc, he.hom_diagonal, hd.hom_diagonal, seq_assoc]

theorem diagonal_cross {κ : Type} [Fintype κ] {a' b' : κ → Shape F} {d' : ∀ j, Inc (a' j) z}
    (hd : Cover d) (hd' : Cover d')
    (e : ∀ i, Inc (b i) y) (e' : ∀ j, Inc (b' j) w)
    (f : ∀ i, Hom (a i) (b i)) (g : ∀ j, Hom (a' j) (b' j)) :
    cross (diagonal d e f) (diagonal d' e' g) =
      diagonal (fun i : ι × κ => (d i.1).box (d' i.2))
        (fun i => (e i.1).box (e' i.2)) (fun i => cross (f i.1) (g i.2)) := by
  apply (hd.box hd').ext
  intro i
  rw [(hd.box hd').hom_diagonal, Inc.hom_box, Inc.hom_box,
    ← cross_seq, hd.hom_diagonal, hd'.hom_diagonal, cross_seq]

end Cover

end Shape
end OAI.NumberTheory.BSD.C02.Mosaic

module
public import OAI.NumberTheory.BSD.C10.DSL.Squares
public import OAI.NumberTheory.BSD.C10.Sec.Composite

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C10
open Function

variable {P : Palette} {A B C A' B' C' : Config P} {p q r t : Pack P}
variable {i : p.Hom r} {j : q.Hom r}

namespace Pack

theorem Partitioned.symm (d : Partitioned i j) : Partitioned j i :=
  ⟨d.aux.symm, d.ord.symm⟩

theorem Partitioned.apart (d : Partitioned i j) : i.Apart j :=
  ⟨d.aux.disjoint, d.ord.disjoint⟩

theorem Partitioned.elim_bij (d : Partitioned i j) : (i.elim j d.apart).Bij :=
  ⟨d.aux.elim_surjective, d.ord.elim_surjective⟩

theorem Partitioned.hom_ext (d : Partitioned i j) {u v : r.Hom t}
    (hu : i.trans u = i.trans v) (hv : j.trans u = j.trans v) : u = v := by
  ext k
  · rcases d.aux.cover k with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact congrArg (fun z => z.aux.emb k) hu
    · exact congrArg (fun z => z.aux.emb k) hv
  · rcases d.ord.cover k with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact congrArg (fun z => z.ord.emb k) hu
    · exact congrArg (fun z => z.ord.emb k) hv

theorem partitioned_add (p q : Pack P) : Partitioned (p.inl q) (p.inr q) :=
  ⟨.inl_inr, .inl_inr⟩

theorem Hom.partitioned (i : p.Hom r) : Partitioned i i.incl :=
  ⟨i.aux.partition, i.ord.partition⟩

theorem Partitioned.factor (d : Partitioned i j)
    (k : t.Hom r) (hk : k.Apart j) :
    ∃ l : t.Hom p, l.trans i = k := by
  apply k.factor
  · intro a
    rcases d.aux.cover (k.aux.emb a) with h | ⟨b, h⟩
    · exact h
    · exact False.elim (hk.aux a b h.symm)
  · intro a
    rcases d.ord.cover (k.ord.emb a) with h | ⟨b, h⟩
    · exact h
    · exact False.elim (hk.ord a b h.symm)

namespace Hom.Bij

theorem of_section {k : p.Hom q} (l : q.Hom p) (h : l.trans k = q.id) :
    k.Bij where
  aux a := ⟨l.aux.emb a, congrArg (fun z => z.aux.emb a) h⟩
  ord a := ⟨l.ord.emb a, congrArg (fun z => z.ord.emb a) h⟩

theorem exists_inverse (hi : i.Bij) :
    ∃ l : r.Hom p, i.trans l = p.id ∧ l.trans i = r.id := by
  obtain ⟨l, w⟩ := r.id.factor i (fun _ => hi.aux _) (fun _ => hi.ord _)
  refine ⟨l, (Hom.cancel_trans i ..).mp ?_, w⟩
  rw [Hom.trans_assoc, w]; rfl

def inv (hi : i.Bij) : r.Hom p := hi.exists_inverse.choose

@[simp] theorem trans_inv (hi : i.Bij) : i.trans hi.inv = p.id :=
  hi.exists_inverse.choose_spec.1
@[simp] theorem inv_trans (hi : i.Bij) : hi.inv.trans i = r.id :=
  hi.exists_inverse.choose_spec.2

theorem inv_bij (hi : i.Bij) : hi.inv.Bij := of_section _ hi.trans_inv

theorem trans {k : r.Hom t} (hi : i.Bij) (hk : k.Bij) : (i.trans k).Bij :=
  ⟨hk.aux.comp hi.aux, hk.ord.comp hi.ord⟩

end Hom.Bij
end Pack

namespace Face

variable {f : Face A B p} {g : Face B C q} {h : Face A C r}

theorem composite_trans (f : Face A B p) (g : Face B C q) :
    f.Composite g (f.trans g) (p.inl q) (p.inr q) := ⟨rfl, rfl, rfl⟩

/-- Read off the same complementary groups with a new pack indexing. -/
@[implicit_reducible] def read (h : Face A C r) (i : p.Hom r) (hi : i.Bij) :
    Face A C p where
  toHom := h.toHom
  surj := h.surj
  rest := i.trans h.rest
  auxPartition := (h.auxPartition.symm.pre _ hi.aux).symm
  ordPartition := (h.ordPartition.symm.pre _ hi.ord).symm

@[implicit_reducible] def join (f : Face A B p) (g : Face B C q)
    (d : Pack.Partitioned i j) : Face A C r :=
  (f.trans g).read d.elim_bij.inv d.elim_bij.inv_bij

theorem composite_join (f : Face A B p) (g : Face B C q)
    (d : Pack.Partitioned i j) :
    f.Composite g (f.join g d) i j := by
  have w : (i.elim j d.apart).trans (f.join g d).rest = (f.trans g).rest := by
    change (i.elim j d.apart).trans (d.elim_bij.inv.trans _) = _
    rw [← Pack.Hom.trans_assoc, d.elim_bij.trans_inv]
    rfl
  exact {
    comm := rfl
    left := congrArg (p.inl q).trans w.symm
    right := congrArg (p.inr q).trans w.symm
  }

theorem ext' {h' : Face A C r} (h1 : h.toHom = h'.toHom) (h2 : h.rest = h'.rest) : h = h' := by
  cases h; cases h'; cases h1; cases h2; rfl

theorem Composite.unique (d : f.Composite g h i j) {h' : Face A C r}
    (d' : f.Composite g h' i j) : h = h' :=
  ext' (d.comm.symm.trans d'.comm)
    (d.partitioned.hom_ext (d.left.symm.trans d'.left) (d.right.symm.trans d'.right))

theorem Composite.eq_join (d : f.Composite g h i j) : h = f.join g d.partitioned :=
  d.unique (composite_join ..)

private theorem partition_left {α β γ ι κ σ : Type}
    {a : α ↪ β} {b : β ↪ γ} {u : ι ↪ β} {v : κ ↪ γ} {w : σ ↪ γ}
    {i : ι ↪ σ} {j : κ ↪ σ}
    (d : Partition i j)
    (q : Partition b v) (r : Partition (a.trans b) w)
    (hi : u.trans b = i.trans w)
    (hj : v = j.trans w) : Partition a u := by
  subst v
  have hu k : b (u k) = w (i k) := DFunLike.congr_fun hi k
  constructor
  · intro x k h
    exact r.disjoint _ _ ((congrArg b h).trans (hu k))
  · intro y
    rcases r.cover (b y) with ⟨x, hx⟩ | ⟨k, hk⟩
    · exact .inl ⟨x, b.injective hx⟩
    · rcases d.cover k with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact .inr ⟨k, b.injective ((hu k).trans hk)⟩
      · exact False.elim (q.disjoint y k hk.symm)

theorem decompose_with (h : Face A C r) (d : Pack.Partitioned i j)
    (g : Face B C q) (hg : g.rest = j.trans h.rest) :
    ∃ f : Face A B p, f.Composite g h i j := by
  obtain ⟨a, ha⟩ := g.factor h.toHom (by
    rw [hg]
    exact ⟨fun _ _ => h.auxPartition.disjoint _ _, fun _ _ => h.ordPartition.disjoint _ _⟩)
  obtain ⟨k, hk⟩ := g.partitioned.factor (i.trans h.rest) (by
    rw [hg]
    exact ⟨fun _ _ w => d.aux.disjoint _ _ (h.rest.aux.emb.injective w),
      fun _ _ w => d.ord.disjoint _ _ (h.rest.ord.emb.injective w)⟩)
  have hp := h.partitioned
  have surj := h.surj
  rw [← ha] at hp surj
  have sa : Surjective a.anc := by
    intro y
    obtain ⟨x, hx⟩ := surj (g.anc y)
    exact ⟨x, g.anc.injective hx⟩
  let f : Face A B p := {
    toHom := a
    surj := sa
    rest := k
    auxPartition := partition_left d.aux g.auxPartition hp.aux
      (congrArg (fun z => z.aux.emb) hk) (congrArg (fun z => z.aux.emb) hg)
    ordPartition := partition_left d.ord g.ordPartition hp.ord
      (congrArg (fun z => z.ord.emb) hk) (congrArg (fun z => z.ord.emb) hg)
  }
  exact ⟨f, ha, hk, hg⟩

theorem decompose (h : Face A C r) (d : Pack.Partitioned i j) :
    ∃ (B : Config P) (f : Face A B p) (g : Face B C q), f.Composite g h i j := by
  obtain ⟨f, hf⟩ := h.decompose_with d (C.removeFace (j.trans h.rest)) rfl
  exact ⟨_, _, _, hf⟩

variable {f' : Face A' B' p} {g' : Face B' C' q} {h' : Face A' C' r}
variable {x : A.Hom A'} {y : B.Hom B'} {z : C.Hom C'}

theorem Sq.decompose (s : h.Sq h' x z) (d : f.Composite g h i j)
    (d' : f'.Composite g' h' i j) :
    ∃ y, f.Sq f' x y ∧ g.Sq g' y z := by
  obtain ⟨y, sy⟩ := g.exists_sq_right g' z (by
    rw [d.right, d'.right, Pack.Hom.trans_assoc, s.rest])
  refine ⟨y, ⟨?_, ?_⟩, sy⟩
  · apply (Config.Hom.cancel_trans g'.toHom ..).mp
    rw [Config.Hom.trans_assoc, ← sy.comm, ← Config.Hom.trans_assoc, d.comm, s.comm,
      Config.Hom.trans_assoc, d'.comm]
  · apply (Pack.Hom.cancel_trans g'.pack ..).mp
    have u : g.pack.trans z.pack = y.pack.trans g'.pack := congrArg Config.Hom.pack sy.comm
    rw [Pack.Hom.trans_assoc, ← u, ← Pack.Hom.trans_assoc, d.left, d'.left,
      Pack.Hom.trans_assoc, s.rest]

theorem Sq.compose (s : f.Sq f' x y) (u : g.Sq g' y z)
    (d : f.Composite g h i j) (d' : f'.Composite g' h' i j) :
    h.Sq h' x z where
  comm := by
    rw [← d.comm, ← d'.comm, Config.Hom.trans_assoc, u.comm,
      ← Config.Hom.trans_assoc, s.comm, Config.Hom.trans_assoc]
  rest := by
    apply d.partitioned.hom_ext
    · have w : g.pack.trans z.pack = y.pack.trans g'.pack := congrArg Config.Hom.pack u.comm
      rw [← Pack.Hom.trans_assoc, ← d.left, Pack.Hom.trans_assoc, w,
        ← Pack.Hom.trans_assoc, s.rest, d'.left]
    · rw [← Pack.Hom.trans_assoc, ← d.right, u.rest, d'.right]

theorem Square.decompose {x : Face A A' t} {z : Face C C' t}
    (s : h.Square h' x z)
    (d : f.Composite g h i j) (d' : f'.Composite g' h' i j) :
    ∃ y : Face B B' t, f.Square f' x y ∧ g.Square g' y z := by
  obtain ⟨y, s₁, s₂⟩ := s.toSq.decompose d d'
  refine ⟨_, s₁.square_right, s₂, ?_⟩
  change (x.rest.trans f'.pack).trans g'.pack = z.rest
  rw [← s.cross, ← d'.comm]; rfl

theorem BlockSquare.decompose {E : Config P}
    {x : Block A A' E} {z : Block C C' E}
    (s : h.BlockSquare h' x z)
    (d : f.Composite g h i j) (d' : f'.Composite g' h' i j) :
    ∃ y : Block B B' E, f.BlockSquare f' x y ∧ g.BlockSquare g' y z := by
  obtain ⟨y, s₁, s₂⟩ := s.toSq.decompose d d'
  refine ⟨_, s₁.blockSquare_right, s₂, ?_⟩
  change (x.rest.trans f'.toHom).trans g'.toHom = z.rest
  rw [← s.cross, ← d'.comm]; rfl

variable {k : Face A B' q} {l : Face B' C p}

theorem Composite.square (d : f.Composite g h i j) (e : k.Composite l h j i) :
    f.Square l k g where
  comm := d.comm.trans e.comm.symm
  rest := d.left.trans e.right.symm
  cross := e.left.trans d.right.symm

theorem Square.composite (s : f.Square l k g) (d : f.Composite g h i j) :
    k.Composite l h j i where
  comm := s.comm.symm.trans d.comm
  left := s.cross.trans d.right
  right := s.rest.symm.trans d.left

theorem swap (f : Face A B p) (g : Face B C q) :
    ∃ (B' : Config P) (k : Face A B' q) (l : Face B' C p), f.Square l k g := by
  obtain ⟨_, _, _, d⟩ := (f.trans g).decompose (Pack.partitioned_add p q).symm
  exact ⟨_, _, _, (f.composite_trans g).square d⟩

end Face

/-! ## Common square constructors -/

namespace Face
variable (f : Face A B p)

@[implicit_reducible] def addAux (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ A.A) :
    Face (A.addAux s a) (B.addAux s (fun i => (a i).trans f.anc)) p :=
  (f.toHom.addAux_sq s a).rightFace

@[simp] theorem addAux_toHom (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ A.A) :
    (f.addAux s a).toHom = f.toHom.addAux s a := rfl

theorem square_addAux (s : Listd P.Aux)
    (a : ∀ i, P.auxSupp (s.g i) ↪ A.A) :
    f.Square (f.addAux s a) (A.addAuxFace s a) (B.addAuxFace s _) :=
  (f.toHom.addAux_sq s a).square_right.flip

@[implicit_reducible] def addOrd (s : Listd P.Ord)
    (a : ∀ i, P.ordSupp (s.g i) ↪ A.A) :
    Face (A.addOrd s a) (B.addOrd s (fun i => (a i).trans f.anc)) p :=
  (f.toHom.addOrd_sq s a).rightFace

@[simp] theorem addOrd_toHom (s : Listd P.Ord)
    (a : ∀ i, P.ordSupp (s.g i) ↪ A.A) :
    (f.addOrd s a).toHom = f.toHom.addOrd s a := rfl

theorem square_addOrd (s : Listd P.Ord)
    (a : ∀ i, P.ordSupp (s.g i) ↪ A.A) :
    f.Square (f.addOrd s a) (A.addOrdFace s a) (B.addOrdFace s _) :=
  (f.toHom.addOrd_sq s a).square_right.flip

theorem square_addAux_addOrd (A : Config P)
    (s : Listd P.Aux) (a : ∀ i, P.auxSupp (s.g i) ↪ A.A)
    (w : Listd P.Ord) (o : ∀ i, P.ordSupp (w.g i) ↪ A.A) :
    (A.addAuxFace s a).Square ((A.addOrd w o).addAuxFace s a)
      (A.addOrdFace w o) ((A.addAux s a).addOrdFace w o) where
  comm := rfl
  rest := by
    refine Pack.Hom.ext rfl ?_
    ext i; exact Empty.elim i
  cross := by
    refine Pack.Hom.ext ?_ rfl
    ext i; exact Empty.elim i

/-- Extend the face to the left side of a sum. -/
@[implicit_reducible] def sumLeft (C : Config P) :
    Face (A.sum C) (B.sum C) p where
  toHom := f.toHom.sum C.id
  rest := f.rest.trans (B.toPack.inl C.toPack)
  surj := by
    rintro (j | j)
    · obtain ⟨i, rfl⟩ := f.surj j
      exact ⟨.inl i, rfl⟩
    · exact ⟨.inr j, rfl⟩
  auxPartition := (f.auxPartition.symm.swap Partition.inl_inr).symm
  ordPartition := (f.ordPartition.symm.swap Partition.inl_inr).symm

theorem sumLeft_blockSquare (C : Config P) :
    f.BlockSquare (f.sumLeft C) (A.sumBlock C) (B.sumBlock C) :=
  ⟨⟨rfl, rfl⟩, rfl⟩

theorem sumRight_partition {α β γ δ : Type}
    {u : α ↪ γ} {v : β ↪ γ} (p : Partition u v) :
    Partition ((Embedding.refl δ).sumMap u) (v.trans .inr) where
  disjoint
  | .inl _, _ => Sum.inl_ne_inr
  | .inr i, j => fun w => p.disjoint i j (Sum.inr.inj w)
  cover
  | .inl i => .inl ⟨.inl i, rfl⟩
  | .inr k => by
    rcases p.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨.inr i, rfl⟩
    · exact .inr ⟨j, rfl⟩

/-- Extend the face to the right side of a sum. -/
@[implicit_reducible] def sumRight (C : Config P) :
    Face (C.sum A) (C.sum B) p where
  toHom := C.id.sum f.toHom
  rest := f.rest.trans (C.toPack.inr B.toPack)
  surj := by
    rintro (j | j)
    · exact ⟨.inl j, rfl⟩
    · obtain ⟨i, rfl⟩ := f.surj j
      exact ⟨.inr i, rfl⟩
  auxPartition := sumRight_partition f.auxPartition
  ordPartition := sumRight_partition f.ordPartition

theorem sumRight_blockSquare (C : Config P) :
    f.BlockSquare (f.sumRight C) (C.sumBlock A).flip (C.sumBlock B).flip :=
  ⟨⟨rfl, rfl⟩, rfl⟩

theorem partition_sumMap {α β γ α' β' γ' : Type}
    {u : α ↪ γ} {v : β ↪ γ} {u' : α' ↪ γ'} {v' : β' ↪ γ'}
    (p : Partition u v) (q : Partition u' v') :
    Partition (u.sumMap u') (v.sumMap v') where
  disjoint
  | .inl i, .inl j => fun w => p.disjoint i j (Sum.inl.inj w)
  | .inl _, .inr _ => Sum.inl_ne_inr
  | .inr _, .inl _ => Sum.inr_ne_inl
  | .inr i, .inr j => fun w => q.disjoint i j (Sum.inr.inj w)
  cover
  | .inl k => by
    rcases p.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨.inl i, rfl⟩
    · exact .inr ⟨.inl j, rfl⟩
  | .inr k => by
    rcases q.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨.inr i, rfl⟩
    · exact .inr ⟨.inr j, rfl⟩

variable (f' : Face A' B' q)

/-- Sum of two faces. -/
@[implicit_reducible] def sum : Face (A.sum A') (B.sum B') (p.add q) where
  toHom := f.toHom.sum f'.toHom
  rest := f.rest.add f'.rest
  surj := by
    rintro (j | j)
    · obtain ⟨i, rfl⟩ := f.surj j
      exact ⟨.inl i, rfl⟩
    · obtain ⟨i, rfl⟩ := f'.surj j
      exact ⟨.inr i, rfl⟩
  auxPartition := partition_sumMap f.auxPartition f'.auxPartition
  ordPartition := partition_sumMap f.ordPartition f'.ordPartition

theorem composite_sum :
    (f.sumLeft A').Composite (f'.sumRight B) (f.sum f') (p.inl q) (p.inr q) where
  comm := Config.Hom.sum_ext rfl rfl
  left := rfl
  right := rfl

theorem composite_sum' :
    (f'.sumRight A).Composite (f.sumLeft B') (f.sum f') (p.inr q) (p.inl q) where
  comm := Config.Hom.sum_ext rfl rfl
  left := rfl
  right := rfl

theorem square_sum :
    (f.sumLeft A').Square (f.sumLeft B') (f'.sumRight A) (f'.sumRight B) :=
  (f.composite_sum f').square (f.composite_sum' f')

end Face
end OAI.NumberTheory.BSD.C10

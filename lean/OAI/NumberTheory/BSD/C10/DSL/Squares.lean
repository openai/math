module
public import OAI.NumberTheory.BSD.C10.DSL.ConfigOps
public import Mathlib.Data.Fintype.Sets

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C10

open Function

variable {P : Palette} {C D E C' D' E' : Config P} {p q : Pack P}

private theorem exists_rest {α α' β γ : Type}
    (a : β ↪ γ) (ha : Surjective a)
    (e : α = α') (b : α' ↪ γ) :
    ∃ c : α ↪ β, HEq b (c.trans a) := by
  subst e
  obtain ⟨c, rfl⟩ := factorEmb b a (fun _ => ha _)
  exact ⟨c, HEq.rfl⟩

namespace Face

/-! ## Represent a face in add normal form -/

variable (f : Face C D p)

theorem exists_auxRest (i) :
    ∃ e : P.auxSupp (p.aux.g i) ↪ C.A, HEq (D.auxEmb (f.rest.aux.emb i)) (e.trans f.anc) :=
  exists_rest _ f.surj (by rw [f.rest.aux.g]) _

/-- Support of complementary auxiliary groups, on left anchors. -/
def auxRest (i) : P.auxSupp (p.aux.g i) ↪ C.A :=
  (f.exists_auxRest i).choose

theorem auxRest_heq (i) : HEq (D.auxEmb (f.rest.aux.emb i)) ((f.auxRest i).trans f.anc) :=
  (f.exists_auxRest i).choose_spec

theorem exists_ordRest (i) :
    ∃ e : P.ordSupp (p.ord.g i) ↪ C.A, HEq (D.ordEmb (f.rest.ord.emb i)) (e.trans f.anc) :=
  exists_rest _ f.surj (by rw [f.rest.ord.g]) _

/-- Support of complementary ordinary groups, on left anchors. -/
def ordRest (i) : P.ordSupp (p.ord.g i) ↪ C.A :=
  (f.exists_ordRest i).choose

theorem ordRest_heq (i) : HEq (D.ordEmb (f.rest.ord.emb i)) ((f.ordRest i).trans f.anc) :=
  (f.exists_ordRest i).choose_spec


theorem apart : f.pack.Apart f.rest where
  aux := f.auxPartition.disjoint
  ord := f.ordPartition.disjoint

def addIso : (C.add p f.auxRest f.ordRest).Iso D where
  pack := f.pack.elim _ f.apart
  anc := f.anc
  auxEmb
  | .inl i => f.auxEmb i
  | .inr i => f.auxRest_heq i
  ordEmb
  | .inl i => f.ordEmb i
  | .inr i => f.ordRest_heq i
  anc_surj := f.surj
  aux_surj := f.auxPartition.elim_surjective
  ord_surj := f.ordPartition.elim_surjective

theorem addIso_sq :
    (C.addFace p f.auxRest f.ordRest).Sq f C.id f.addIso.toHom :=
  ⟨rfl, rfl⟩

namespace Sq

variable {f} {f' : Face C' D' p} {g : C.Hom C'} {h : D.Hom D'}

theorem auxRest (s : f.Sq f' g h) (i) :
    f'.auxRest i = (f.auxRest i).trans g.anc := by
  have t := h.auxEmb (f.rest.aux.emb i)
  rw [s.aux_rest] at t
  have u := ((f'.auxRest_heq i).symm.trans t).trans
    (trans_heq_left (by rw [f.rest.aux.g]) (f.auxRest_heq i) _)
  apply eq_of_heq
  apply heq_of_trans_right rfl f'.anc
  have hw : g.anc.trans f'.anc = f.anc.trans h.anc := congrArg Config.Hom.anc s.comm.symm
  change HEq _ ((f.auxRest i).trans (g.anc.trans f'.anc))
  rw [hw]; exact u

theorem ordRest (s : f.Sq f' g h) (i) :
    f'.ordRest i = (f.ordRest i).trans g.anc := by
  have t := h.ordEmb (f.rest.ord.emb i)
  rw [s.ord_rest] at t
  have u := ((f'.ordRest_heq i).symm.trans t).trans
    (trans_heq_left (by rw [f.rest.ord.g]) (f.ordRest_heq i) _)
  apply eq_of_heq
  apply heq_of_trans_right rfl f'.anc
  have hw : g.anc.trans f'.anc = f.anc.trans h.anc := congrArg Config.Hom.anc s.comm.symm
  change HEq _ ((f.ordRest i).trans (g.anc.trans f'.anc))
  rw [hw]; exact u

/-- Cancel a square at the bottom. -/
theorem of_trans {f'' : Face E E' p} {g' : C'.Hom E} {h' : D'.Hom E'}
    (s : f.Sq f'' (g.trans g') (h.trans h'))
    (t : f'.Sq f'' g' h') : f.Sq f' g h where
  comm := by
    apply (Config.Hom.cancel_trans h' ..).mp
    rw [Config.Hom.trans_assoc, s.comm, Config.Hom.trans_assoc, Config.Hom.trans_assoc, t.comm]
  rest := by
    apply (Pack.Hom.cancel_trans h'.pack ..).mp
    rw [Pack.Hom.trans_assoc, t.rest]
    exact s.rest

theorem symm {g : C.Iso C'} {h : D.Iso D'} (s : f.Sq f' g.toHom h.toHom) :
    f'.Sq f g.symm.toHom h.symm.toHom := by
  refine of_trans ?_ s
  rw [Config.Iso.symm_trans_hom, Config.Iso.symm_trans_hom]
  exact .id _

theorem unique_left (s : f.Sq f' g h) {g' : C.Hom C'} (t : f.Sq f' g' h) :
    g = g' :=
  (Config.Hom.cancel_trans f'.toHom ..).mp (s.comm.symm.trans t.comm)

end Sq

theorem addIso_symm_sq :
    f.Sq (C.addFace p f.auxRest f.ordRest) C.id f.addIso.symm.toHom := by
  refine Sq.of_trans ?_ f.addIso_sq
  rw [Config.Iso.symm_trans_hom]
  exact .id _

/-! ## Push -/

@[implicit_reducible] def pushCfg (g : C.Hom C') : Config P :=
  C'.add p (fun i => (f.auxRest i).trans g.anc) (fun i => (f.ordRest i).trans g.anc)

@[implicit_reducible] def push (g : C.Hom C') : Face C' (f.pushCfg g) p :=
  C'.addFace p _ _

def pushHom (g : C.Hom C') : D.Hom (f.pushCfg g) :=
  f.addIso.symm.toHom.trans (g.add p _ _)

theorem push_sq (g : C.Hom C') : f.Sq (f.push g) g (f.pushHom g) :=
  f.addIso_symm_sq.trans (g.add_sq ..)

theorem exists_sq_left (f' : Face C' D' p) (g : C.Hom C')
    (ha : ∀ i, f'.auxRest i = (f.auxRest i).trans g.anc)
    (ho : ∀ i, f'.ordRest i = (f.ordRest i).trans g.anc) :
    ∃ h, f.Sq f' g h := by
  have h : ∃ k, f.Sq (C'.addFace p f'.auxRest f'.ordRest) g k := by
    rw [funext ha, funext ho]
    exact ⟨_, f.push_sq g⟩
  obtain ⟨k, hk⟩ := h
  exact ⟨_, hk.trans f'.addIso_sq⟩

/-- A hom avoiding the complementary groups factors through a Face. -/
theorem factor (k : E.Hom D) (hk : k.pack.Apart f.rest) :
    ∃ k' : E.Hom C, k'.trans f.toHom = k := by
  refine k.factor _ ?_ ?_ (fun i => f.surj _)
  · intro i
    rcases f.auxPartition.cover (k.aux.emb i) with h | ⟨j, h⟩
    · exact h
    · exact False.elim (hk.aux i j h.symm)
  · intro i
    rcases f.ordPartition.cover (k.ord.emb i) with h | ⟨j, h⟩
    · exact h
    · exact False.elim (hk.ord i j h.symm)

theorem exists_sq_right (f' : Face C' D' p) (h : D.Hom D')
    (hr : f.rest.trans h.pack = f'.rest) :
    ∃ g, f.Sq f' g h := by
  have apart : (f.toHom.trans h).pack.Apart f'.rest := by
    rw [← hr]
    exact {
      aux := fun i j w => f.auxPartition.disjoint i j (h.aux.emb.injective w)
      ord := fun i j w => f.ordPartition.disjoint i j (h.ord.emb.injective w)
    }
  obtain ⟨g, hg⟩ := f'.factor (f.toHom.trans h) apart
  exact ⟨g, hg.symm, hr⟩

end Face

/-! ## Removing groups -/

namespace Listd.Hom

variable {G : Type*} {S T : Listd G}

@[implicit_reducible] def compl (f : S.Hom T) : Listd G :=
  ⟨.of {i : T.ix // i ∉ Set.range f.emb}, fun i => T.g i⟩

@[implicit_reducible] def incl (f : S.Hom T) : f.compl.Hom T :=
  ⟨Embedding.subtype _, fun _ => rfl⟩

theorem partition (f : S.Hom T) : Partition f.emb f.incl.emb where
  disjoint i j h := j.property ⟨i, h⟩
  cover k := (em _).imp_right fun h => ⟨⟨k, h⟩, rfl⟩

end Listd.Hom

namespace Pack.Hom

@[implicit_reducible] def compl (f : p.Hom q) : Pack P := ⟨f.aux.compl, f.ord.compl⟩

@[implicit_reducible] def incl (f : p.Hom q) : f.compl.Hom q := ⟨f.aux.incl, f.ord.incl⟩

end Pack.Hom

namespace Config

/-- Omit groups indexed by i. -/
@[implicit_reducible] def remove (D : Config P) (i : p.Hom D.toPack) : Config P where
  toPack := i.compl
  A := D.A
  auxEmb k := D.auxEmb k.1
  ordEmb k := D.ordEmb k.1

@[implicit_reducible] def removeFace (D : Config P) (i : p.Hom D.toPack) :
    Face (D.remove i) D p where
  pack := i.incl
  anc := .refl _
  auxEmb _ := HEq.rfl
  ordEmb _ := HEq.rfl
  surj k := ⟨k, rfl⟩
  rest := i
  auxPartition := i.aux.partition.symm
  ordPartition := i.ord.partition.symm

end Config

namespace Face

/-! ## Pull -/

variable (f : Face C D p)

@[implicit_reducible] def pullCfg (h : D.Hom D') : Config P :=
  D'.remove (f.rest.trans h.pack)

@[implicit_reducible] def pullBack (h : D.Hom D') : Face (f.pullCfg h) D' p :=
  D'.removeFace _

def pullHom (h : D.Hom D') : C.Hom (f.pullCfg h) :=
  (f.exists_sq_right (f.pullBack h) h rfl).choose

theorem pull_sq (h : D.Hom D') : f.Sq (f.pullBack h) (f.pullHom h) h :=
  (f.exists_sq_right _ _ rfl).choose_spec

/-! ## Universal properties -/

namespace Sq

variable {f} {f' : Face C' D' p} {g : C.Hom C'} {h : D.Hom D'}

/-- Complete a triangle of squares by specifying the third left edge. -/
theorem triangle_left {f'' : Face E E' p} {g' : C'.Hom E} {h'' : D.Hom E'}
    (s : f.Sq f' g h) (t : f.Sq f'' (g.trans g') h'') :
    ∃ h', f'.Sq f'' g' h' ∧ h.trans h' = h'' := by
  obtain ⟨h', v⟩ := f'.exists_sq_left f'' g'
    (fun i => by rw [s.auxRest, t.auxRest]; rfl)
    (fun i => by rw [s.ordRest, t.ordRest]; rfl)
  exact ⟨_, v, (s.trans v).unique t⟩

theorem triangle_right {f'' : Face E E' p} {g'' : C.Hom E} {h' : D'.Hom E'}
    (s : f.Sq f' g h) (t : f.Sq f'' g'' (h.trans h')) :
    ∃ g', f'.Sq f'' g' h' ∧ g.trans g' = g'' := by
  obtain ⟨g', v⟩ := f'.exists_sq_right f'' h' (by
    rw [← s.rest, Pack.Hom.trans_assoc]; exact t.rest)
  exact ⟨_, v, (s.trans v).unique_left t⟩

/-! ## Correspondence of complementary indices -/

theorem anc_range (s : f.Sq f' g h) (j) :
    f'.anc j ∈ Set.range h.anc ↔ j ∈ Set.range g.anc := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, rfl⟩ := f.surj k
    exact ⟨i, f'.anc.injective ((s.anc i).symm.trans hk)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, s.anc i⟩

theorem aux_range (s : f.Sq f' g h) (j) :
    f'.aux.emb j ∈ Set.range h.aux.emb ↔ j ∈ Set.range g.aux.emb := by
  constructor
  · rintro ⟨k, hk⟩
    rcases f.auxPartition.cover k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, f'.aux.emb.injective ((s.aux i).symm.trans hk)⟩
    · rw [s.aux_rest] at hk
      exact False.elim (f'.auxPartition.disjoint _ _ hk.symm)
  · rintro ⟨i, rfl⟩; exact ⟨_, s.aux i⟩

theorem aux_cover (s : f.Sq f' g h) (k) :
    k ∈ Set.range f'.aux.emb ∨ k ∈ Set.range h.aux.emb := by
  rcases f'.auxPartition.cover k with hk | ⟨i, rfl⟩
  · exact .inl hk
  · exact .inr ⟨_, s.aux_rest i⟩

theorem ord_range (s : f.Sq f' g h) (j) :
    f'.ord.emb j ∈ Set.range h.ord.emb ↔ j ∈ Set.range g.ord.emb := by
  constructor
  · rintro ⟨k, hk⟩
    rcases f.ordPartition.cover k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, f'.ord.emb.injective ((s.ord i).symm.trans hk)⟩
    · rw [s.ord_rest] at hk
      exact False.elim (f'.ordPartition.disjoint _ _ hk.symm)
  · rintro ⟨i, rfl⟩; exact ⟨_, s.ord i⟩

theorem ord_cover (s : f.Sq f' g h) (k) :
    k ∈ Set.range f'.ord.emb ∨ k ∈ Set.range h.ord.emb := by
  rcases f'.ordPartition.cover k with hk | ⟨i, rfl⟩
  · exact .inl hk
  · exact .inr ⟨_, s.ord_rest i⟩

section
variable {α β γ δ : Type} {u : α ↪ β} {v : γ ↪ δ} {i : β ↪ δ}
variable (hi : ∀ j, i j ∈ Set.range v ↔ j ∈ Set.range u)
  (hc : ∀ k, k ∈ Set.range i ∨ k ∈ Set.range v)

include hi hc

private theorem surjective_iff : Surjective u ↔ Surjective v := by
  refine ⟨fun w k => ?_, fun w j => (hi j).mp (w _)⟩
  rcases hc k with ⟨j, rfl⟩ | h
  · exact (hi j).mpr (w _)
  · exact h

private theorem partition_iff {ε : Type} (l : ε ↪ β) :
    Partition u l ↔ Partition v (l.trans i) := by
  constructor
  · intro t
    constructor
    · intro k a w
      obtain ⟨j, hj⟩ := (hi (l a)).mp ⟨k, w⟩
      exact t.disjoint _ _ hj
    · intro k
      rcases hc k with ⟨j, rfl⟩ | h
      · rcases t.cover j with h | ⟨a, rfl⟩
        · exact .inl ((hi j).mpr h)
        · exact .inr ⟨a, rfl⟩
      · exact .inl h
  · intro t
    constructor
    · intro j a w
      obtain ⟨k, hk⟩ := (hi (l a)).mpr ⟨j, w⟩
      exact t.disjoint k a hk
    · intro j
      rcases t.cover (i j) with h | ⟨a, h⟩
      · exact .inl ((hi j).mp h)
      · exact .inr ⟨a, i.injective h⟩

end

variable {ι : Type}

theorem anc_surjective (s : f.Sq f' g h) :
    Surjective g.anc ↔ Surjective h.anc :=
  surjective_iff s.anc_range (fun k => .inl (f'.surj k))

theorem anc_partition (s : f.Sq f' g h) (l : ι ↪ C'.A) :
    Partition g.anc l ↔ Partition h.anc (l.trans f'.anc) :=
  partition_iff s.anc_range (fun k => .inl (f'.surj k)) l

theorem aux_surjective (s : f.Sq f' g h) :
    Surjective g.aux.emb ↔ Surjective h.aux.emb :=
  surjective_iff s.aux_range s.aux_cover

theorem aux_partition (s : f.Sq f' g h) (l : ι ↪ C'.aux.ix) :
    Partition g.aux.emb l ↔ Partition h.aux.emb (l.trans f'.aux.emb) :=
  partition_iff s.aux_range s.aux_cover l

theorem ord_surjective (s : f.Sq f' g h) :
    Surjective g.ord.emb ↔ Surjective h.ord.emb :=
  surjective_iff s.ord_range s.ord_cover

theorem ord_partition (s : f.Sq f' g h) (l : ι ↪ C'.ord.ix) :
    Partition g.ord.emb l ↔ Partition h.ord.emb (l.trans f'.ord.emb) :=
  partition_iff s.ord_range s.ord_cover l

/-! ## Uniqueness up to isomorphism -/

def rightIso {g : C.Iso C'} (s : f.Sq f' g.toHom h) : D.Iso D' where
  toHom := h
  anc_surj := s.anc_surjective.mp g.anc_surj
  aux_surj := s.aux_surjective.mp g.aux_surj
  ord_surj := s.ord_surjective.mp g.ord_surj

def leftIso {h : D.Iso D'} (s : f.Sq f' g h.toHom) : C.Iso C' where
  toHom := g
  anc_surj := s.anc_surjective.mpr h.anc_surj
  aux_surj := s.aux_surjective.mpr h.aux_surj
  ord_surj := s.ord_surjective.mpr h.ord_surj

theorem iso_right {f'' : Face C' E p} {k : D.Hom E}
    (s : f.Sq f' g h) (t : f.Sq f'' g k) :
    ∃ i : D'.Iso E, f'.Sq f'' C'.id i.toHom ∧ h.trans i.toHom = k := by
  obtain ⟨h', u, w⟩ := s.triangle_left (g' := (Config.Iso.refl C').toHom) t
  exact ⟨u.rightIso, u, w⟩

theorem iso_left {f'' : Face E D' p} {k : C.Hom E}
    (s : f.Sq f' g h) (t : f.Sq f'' k h) :
    ∃ i : C'.Iso E, f'.Sq f'' i.toHom D'.id ∧ g.trans i.toHom = k := by
  obtain ⟨g', u, w⟩ := s.triangle_right (h' := (Config.Iso.refl D').toHom) t
  exact ⟨u.leftIso, u, w⟩

/-! ## Uprighting -/

def rightFace {g : Face C C' q} (s : f.Sq f' g.toHom h) : Face D D' q where
  toHom := h
  rest := g.rest.trans f'.pack
  surj := s.anc_surjective.mp g.surj
  auxPartition := (s.aux_partition _).mp g.auxPartition
  ordPartition := (s.ord_partition _).mp g.ordPartition

theorem square_right {g : Face C C' q} (s : f.Sq f' g.toHom h) :
    f.Square f' g s.rightFace := ⟨s, rfl⟩

def rightBlock {g : Block C C' E} (s : f.Sq f' g.toHom h) : Block D D' E where
  toHom := h
  rest := g.rest.trans f'.toHom
  ancPartition := (s.anc_partition _).mp g.ancPartition
  auxPartition := (s.aux_partition _).mp g.auxPartition
  ordPartition := (s.ord_partition _).mp g.ordPartition

theorem blockSquare_right {g : Block C C' E} (s : f.Sq f' g.toHom h) :
    f.BlockSquare f' g s.rightBlock := ⟨s, rfl⟩

theorem square_left {h : Face D D' q} (s : f.Sq f' g h.toHom) :
    ∃ g' : Face C C' q, g'.toHom = g ∧ f.Square f' g' h := by
  obtain ⟨r, hr⟩ : ∃ r : q.Hom C'.toPack, r.trans f'.pack = h.rest := by
    apply Pack.Hom.factor
    · intro i
      rcases s.aux_cover (h.rest.aux.emb i) with w | ⟨k, w⟩
      · exact w
      · exact False.elim (h.auxPartition.disjoint k i w)
    · intro i
      rcases s.ord_cover (h.rest.ord.emb i) with w | ⟨k, w⟩
      · exact w
      · exact False.elim (h.ordPartition.disjoint k i w)
  have ha := h.auxPartition
  have ho := h.ordPartition
  rw [← hr] at ha ho
  let g' : Face C C' q :=
    ⟨g, s.anc_surjective.mpr h.surj, r, (s.aux_partition _).mpr ha,
      (s.ord_partition _).mpr ho⟩
  exact ⟨g', rfl, s, hr⟩

theorem blockSquare_left {h : Block D D' E} (s : f.Sq f' g h.toHom) :
    ∃ g' : Block C C' E, g'.toHom = g ∧ f.BlockSquare f' g' h := by
  obtain ⟨r, hr⟩ := f'.factor h.rest
    { aux := fun i j w => h.auxPartition.disjoint _ i ((s.aux_rest j).trans w.symm)
      ord := fun i j w => h.ordPartition.disjoint _ i ((s.ord_rest j).trans w.symm) }
  have ha := h.auxPartition
  have ho := h.ordPartition
  have hanc := h.ancPartition
  rw [← hr] at ha ho hanc
  let g' : Block C C' E :=
    ⟨g, r, (s.aux_partition _).mpr ha, (s.ord_partition _).mpr ho,
      (s.anc_partition _).mpr hanc⟩
  exact ⟨g', rfl, s, hr⟩

end Sq

/-- Existential form of push. -/
theorem exists_push (g : C.Hom C') :
    ∃ (D' : Config P) (f' : Face C' D' p) (h : D.Hom D'), f.Sq f' g h :=
  ⟨_, _, _, f.push_sq g⟩

/-- Existential form of pull. -/
theorem exists_pull (h : D.Hom D') :
    ∃ (C' : Config P) (f' : Face C' D' p) (g : C.Hom C'), f.Sq f' g h :=
  ⟨_, _, _, f.pull_sq h⟩

theorem exists_square_right (g : Face C C' q) :
    ∃ (D' : Config P) (f' : Face C' D' p) (h : Face D D' q), f.Square f' g h :=
  ⟨_, _, _, (f.push_sq g.toHom).square_right⟩

theorem exists_square_left (h : Face D D' q) :
    ∃ (C' : Config P) (f' : Face C' D' p) (g : Face C C' q), f.Square f' g h := by
  obtain ⟨_, _, s⟩ := (f.pull_sq h.toHom).square_left
  exact ⟨_, _, _, s⟩

theorem exists_blockSquare_right (g : Block C C' E) :
    ∃ (D' : Config P) (f' : Face C' D' p) (h : Block D D' E), f.BlockSquare f' g h :=
  ⟨_, _, _, (f.push_sq g.toHom).blockSquare_right⟩

theorem exists_blockSquare_left (h : Block D D' E) :
    ∃ (C' : Config P) (f' : Face C' D' p) (g : Block C C' E), f.BlockSquare f' g h := by
  obtain ⟨_, _, s⟩ := (f.pull_sq h.toHom).blockSquare_left
  exact ⟨_, _, _, s⟩

end Face

namespace Config.Hom.Separated

variable {g : C.Hom D}

/-- Complement of a separated embedding. -/
@[implicit_reducible] def compl (s : g.Separated) : Config P where
  toPack := g.pack.compl
  A := .of {i : D.A // i ∉ Set.range g.anc}
  auxEmb i := Embedding.codRestrict _ (D.auxEmb i.val) (by
    rintro k ⟨j, h⟩
    exact i.property (s.aux _ _ _ h.symm))
  ordEmb i := Embedding.codRestrict _ (D.ordEmb i.val) (by
    rintro k ⟨j, h⟩
    exact i.property (s.ord _ _ _ h.symm))

@[implicit_reducible] def block (s : g.Separated) : Block C D s.compl where
  toHom := g
  rest := {
    pack := g.pack.incl
    anc := .subtype _
    auxEmb _ := HEq.rfl
    ordEmb _ := HEq.rfl
  }
  auxPartition := g.aux.partition
  ordPartition := g.ord.partition
  ancPartition := {
    disjoint := fun i j h => j.property ⟨i, h⟩
    cover := fun k => (em _).imp_right fun h => ⟨⟨k, h⟩, rfl⟩
  }

theorem exists_block (s : g.Separated) :
    ∃ (E : Config P) (b : Block C D E), b.toHom = g :=
  ⟨_, s.block, rfl⟩

end Config.Hom.Separated

end OAI.NumberTheory.BSD.C10

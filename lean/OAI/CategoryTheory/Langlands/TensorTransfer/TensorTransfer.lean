module

public import OAI.CategoryTheory.Langlands.TensorBifunctor
public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.AF.Span
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Transfer of tensor coherence through subquotients

A `Draft` contains tensor data upstairs (on D) compatible with given tensor downstairs (on C),
*without* coherence laws. With subquotient density and biexactness upstairs it really gives an
instance of `Tensor D`. Likewise in right-exact case when C covers D. We
extend the span transfer technique (`OAI.NumberTheory.Langlands.AF.Span`) to handle both
simultaneously.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.TensorTransfer

open NumberTheory.Langlands

open scoped Ac

variable {α : Prop} {C D E : Ac}

/-- Compatibility data, apart from coherence. -/
structure Draft [Tensor C] {i : AF C D} {m : BiAF D D D}
    (a : BiAI (m.pre i i) ((tensorBi C).post i)) where
  assoc : AF.BiLink.Assoc m m
  braid : BiAI m m.flip
  one : D
  unit : IsoA one (i (tUnit C))
  lunit : AI (m.left one) (AF.id D)
  runit : AI (m.right one) (AF.id D)
  assoc_compat : ∀ x y z,
    m.map (a.app x y).hom (aid (i z)) ≫ₐ (a.app (x ⊗ₒ y) z).hom ≫ₐ
        i.map (tAssoc x y z).hom =
      (assoc.app (i x) (i y) (i z)).hom ≫ₐ m.map (aid (i x)) (a.app y z).hom ≫ₐ
        (a.app x (y ⊗ₒ z)).hom
  braid_compat : ∀ x y, (a.app x y).hom ≫ₐ i.map (tBraid x y).hom =
    (braid.app (i x) (i y)).hom ≫ₐ (a.app y x).hom
  lunit_compat : ∀ x, m.map unit.hom (aid (i x)) ≫ₐ (a.app _ x).hom ≫ₐ i.map (tLUnit x).hom =
    (lunit.app (i x)).hom
  runit_compat : ∀ x, m.map (aid (i x)) unit.hom ≫ₐ (a.app x _).hom ≫ₐ i.map (tRUnit x).hom =
    (runit.app (i x)).hom

@[instance_reducible] def mulBi [Tensor C] [Tensor D] (i : TFun C D) :
    BiAI ((tensorBi D).pre i i) ((tensorBi C).post i) :=
  ⟨i.mul, i.mul_nat⟩

@[instance_reducible] def draft [Tensor C] [Tensor D] (i : TFun C D) : Draft (mulBi i) where
  assoc := ⟨tAssoc, tAssoc_nat⟩
  braid := ⟨tBraid, tBraid_nat⟩
  one := tUnit D
  unit := i.unit
  lunit := ⟨tLUnit, tLUnit_nat⟩
  runit := ⟨tRUnit, tRUnit_nat⟩
  assoc_compat := i.assoc
  braid_compat := i.braid
  lunit_compat := i.lunit
  runit_compat := i.runit

section

variable [Abel D]

/-- Exact if `α`; right exact otherwise. -/
structure Strong (α : Prop) [Abel E] (G : AF D E) : Prop where
  right : G.RightExact
  exact : α → G.Exact

structure BiStrong (α : Prop) (m : BiAF D D D) : Prop where
  left : ∀ X, Strong α (m.left X)
  right : ∀ X, Strong α (m.right X)

theorem strong [Abel E] {G : AF D E} (h : G.Exact) : Strong True G :=
  ⟨h.rightExact, fun _ => h⟩

theorem strong' [Abel E] {G : AF D E} (h : G.RightExact) : Strong False G :=
  ⟨h, False.elim⟩

theorem tensor_strong [Tensor D] [TensorExact D] : BiStrong True (tensorBi D) :=
  ⟨fun _ => strong (tLeft_exact _), fun _ => strong (tRight_exact _)⟩

theorem tensor_strong' [Tensor D] [TensorRightExact D] : BiStrong False (tensorBi D) :=
  ⟨fun _ => strong' (tLeft_rightExact _), fun _ => strong' (tRight_rightExact _)⟩

end

structure Wire (i : AF C D) (x : C) (X : D) where
  src : D
  incl : Mor src (i x)
  proj : Mor src X

namespace Wire

variable {i : AF C D} {x y z : C} {X Y Z : D} {p : Wire i x X} {q : Wire i y Y}
  {r : Wire i z Z} {f : Mor x y} {g : Mor X Y}

structure Good [Abel D] (α : Prop) (p : Wire i x X) : Prop where
  monic : p.incl.Monic
  epic : p.proj.Epic
  strict : ¬α → p.incl.IsIso

def Rel (p : Wire i x X) (q : Wire i y Y) (f : Mor x y) (g : Mor X Y) : Prop :=
  f.IsIso ∧ ∃ k : IsoA p.src q.src,
    k.hom ≫ₐ q.incl = p.incl ≫ₐ i.map f ∧
    k.hom ≫ₐ q.proj = p.proj ≫ₐ g

theorem aidRel (p : Wire i x X) : p.Rel p (aid x) (aid X) :=
  ⟨(IsoA.refl _).hom_isIso, .refl _, by simp [IsoA.refl], by simp [IsoA.refl]⟩

theorem Rel.seq {f' g'} (h : p.Rel q f g) (k : q.Rel r f' g') :
    p.Rel r (f ≫ₐ f') (g ≫ₐ g') := by
  obtain ⟨u, s, l, r⟩ := h
  obtain ⟨u', s', l', r'⟩ := k
  refine ⟨u.seq u', s.trans s', ?_, ?_⟩ <;> dsimp only [IsoA.trans]
  · rw [Mor.seq_assoc, l', ← Mor.seq_assoc, l, Mor.seq_assoc, i.map_seq]
  · rw [Mor.seq_assoc, r', ← Mor.seq_assoc, r, Mor.seq_assoc]

/-- A wire transports identities between isomorphisms if it starts with
a mono and epi. We need not check the target wire. -/
theorem Rel.transfer [Abel D] {f' g'} (h : p.Rel q f g) (k : p.Rel q f' g')
    (e : f = f') (hp : p.Good α) : g = g' := by
  obtain ⟨u, s, l, r⟩ := h
  obtain ⟨_, s', l', r'⟩ := k
  have m : q.incl.Monic := by
    rw [← IsoA.inv_hom_seq s q.incl, l]
    exact s.inv_monic.seq (hp.monic.seq (i.map_isIso u).monic)
  have : s.hom = s'.hom := m.cancel.mp (by rw [l, e, l'])
  exact hp.epic.cancel.mp (by rw [← r, ← r', this])

end Wire

section

variable [Abel D]

def Dense (α : Prop) (i : AF C D) : Prop := ∀ X, ∃ x, ∃ p : Wire i x X, p.Good α

theorem dense {i : AF C D} (h : i.SubquotDense) : Dense True i := by
  intro X
  obtain ⟨x, z, f, g, m, e⟩ := h X
  exact ⟨x, ⟨z, f, g⟩, m, e, fun k => (k trivial).elim⟩

theorem dense' {i : AF C D} (h : ∀ X, ∃ x, ∃ f : Mor (i x) X, f.Epic) : Dense False i := by
  intro X
  obtain ⟨x, f, hf⟩ := h X
  exact ⟨x, ⟨_, aid _, f⟩, (IsoA.refl _).hom_monic, hf, fun _ => (IsoA.refl _).hom_isIso⟩

end

variable [Tensor C] {i : AF C D} {m : BiAF D D D} {x y z w : C} {X Y Z W : D}
  {a : BiAI (m.pre i i) ((tensorBi C).post i)}

namespace Draft

variable (d : Draft a)

@[instance_reducible] def oneWire : Wire i (tUnit C) d.one :=
  ⟨d.one, d.unit.hom, aid _⟩

@[instance_reducible] def pair (_d : Draft a)
    (p : Wire i x X) (q : Wire i y Y) :
    Wire i (x ⊗ₒ y) (m X Y) :=
  ⟨_, m.map p.incl q.incl ≫ₐ (a.app x y).hom, m.map p.proj q.proj⟩

theorem pair_rel {p : Wire i x X} {q : Wire i y Y} {r : Wire i z Z}
    {s : Wire i w W} {f g f' g'} (u : p.Rel q f f') (v : r.Rel s g g') :
    (d.pair p r).Rel (d.pair q s) (f ⊗ₐ g) (m.map f' g') := by
  obtain ⟨iso, k, l, r⟩ := u
  obtain ⟨iso', k', l', r'⟩ := v
  refine ⟨(iso.iso.tensor iso'.iso).hom_isIso, m.iso k k', ?_, ?_⟩ <;>
    dsimp only [pair, BiAF.iso]
  · rw [← Mor.seq_assoc, ← m.map_seq, l, l', m.map_seq, Mor.seq_assoc, Mor.seq_assoc]
    exact congrArg _ (a.natural f g)
  · rw [← m.map_seq, r, r', m.map_seq]

theorem assoc_rel (p : Wire i x X) (q : Wire i y Y) (r : Wire i z Z) :
    (d.pair (d.pair p q) r).Rel (d.pair p (d.pair q r))
      (tAssoc x y z).hom (d.assoc.app X Y Z).hom := by
  refine ⟨(tAssoc ..).hom_isIso, d.assoc.app p.src q.src r.src, ?_,
    (d.assoc.natural ..).symm⟩
  dsimp only [pair]
  have e := m.map_seq (m.map p.incl q.incl) (a.app _ _).hom r.incl (aid _)
  have e' := m.map_seq p.incl (aid _) (m.map q.incl r.incl) (a.app _ _).hom
  rw [Mor.seq_aid] at e e'
  simp only [e, e', Mor.seq_assoc, d.assoc_compat x y z]
  rw [← Mor.seq_assoc, ← d.assoc.natural, Mor.seq_assoc]

theorem braid_rel (p : Wire i x X) (q : Wire i y Y) :
    (d.pair p q).Rel (d.pair q p) (tBraid x y).hom (d.braid.app X Y).hom := by
  refine ⟨(tBraid ..).hom_isIso, d.braid.app p.src q.src, ?_,
    (d.braid.natural ..).symm⟩
  dsimp only [pair]
  rw [Mor.seq_assoc, d.braid_compat, ← Mor.seq_assoc, ← Mor.seq_assoc (m.map _ _)]
  exact congrArg (· ≫ₐ _) (d.braid.natural p.incl q.incl).symm

theorem lunit_rel (p : Wire i x X) :
    (d.pair d.oneWire p).Rel p (tLUnit x).hom (d.lunit.app X).hom := by
  refine ⟨(tLUnit ..).hom_isIso, d.lunit.app p.src, ?_,
    (d.lunit.natural p.proj).symm⟩
  dsimp only [pair, oneWire]
  have e := m.map_seq (aid _) d.unit.hom p.incl (aid _)
  rw [Mor.seq_aid, Mor.aid_seq] at e
  simp only [e, Mor.seq_assoc, d.lunit_compat x]
  exact (d.lunit.natural p.incl).symm

theorem runit_rel (p : Wire i x X) :
    (d.pair p d.oneWire).Rel p (tRUnit x).hom (d.runit.app X).hom := by
  refine ⟨(tRUnit ..).hom_isIso, d.runit.app p.src, ?_,
    (d.runit.natural p.proj).symm⟩
  dsimp only [pair, oneWire]
  have e := m.map_seq p.incl (aid _) (aid _) d.unit.hom
  rw [Mor.seq_aid, Mor.aid_seq] at e
  simp only [e, Mor.seq_assoc, d.runit_compat x]
  exact (d.runit.natural p.incl).symm

variable [Abel D] (h : BiStrong α m)

theorem good_one : d.oneWire.Good α :=
  ⟨d.unit.hom_monic, (IsoA.refl _).hom_epic, fun _ => d.unit.hom_isIso⟩

include h in
theorem good {p : Wire i x X} {q : Wire i y Y} (u : p.Good α) (v : q.Good α) :
    (d.pair p q).Good α := by
  have iso (ha : ¬α) : (m.map p.incl q.incl ≫ₐ (a.app x y).hom).IsIso := by
    rw [AF.BiLink.splitMap]
    exact (((m.right q.src).map_isIso (u.strict ha)).seq
      ((m.left _).map_isIso (v.strict ha))).seq (a.app x y).hom_isIso
  refine ⟨?_, ?_, iso⟩ <;> dsimp only [pair]
  · by_cases ha : α
    · rw [AF.BiLink.splitMap]
      exact (((h.right _).exact ha |>.map_monic u.monic).seq
        ((h.left _).exact ha |>.map_monic v.monic)).seq (a.app _ _).hom_monic
    · exact (iso ha).monic
  · rw [AF.BiLink.splitMap]
    exact ((h.right _).right.map_epic u.epic).seq ((h.left _).right.map_epic v.epic)

/-- Coherence is automatic under density. -/
@[instance_reducible] def tensor (d : Draft a) (h : BiStrong α m) (k : Dense α i) :
    Tensor D where
  tObj := m.obj
  tMap := m.map
  tMap_aid := m.map_aid
  tMap_seq := m.map_seq
  add_tMap := m.add_map
  tMap_add := m.map_add
  tAssoc := d.assoc.app
  tAssoc_nat := d.assoc.natural
  tBraid := d.braid.app
  tBraid_nat := d.braid.natural
  tUnit := d.one
  tLUnit := d.lunit.app
  tLUnit_nat := d.lunit.natural
  tRUnit := d.runit.app
  tRUnit_nat := d.runit.natural
  tPentagon W X Y Z := by
    obtain ⟨_, p, hp⟩ := k W
    obtain ⟨_, q, hq⟩ := k X
    obtain ⟨_, r, hr⟩ := k Y
    obtain ⟨_, s, hs⟩ := k Z
    exact ((d.pair_rel (d.assoc_rel p q r) s.aidRel).seq
      ((d.assoc_rel p _ s).seq (d.pair_rel p.aidRel (d.assoc_rel q r s)))).transfer
      ((d.assoc_rel _ r s).seq (d.assoc_rel p q _)) (tPentagon ..)
      (d.good h (d.good h (d.good h hp hq) hr) hs)
  tSymmetry X Y := by
    obtain ⟨_, p, hp⟩ := k X
    obtain ⟨_, q, hq⟩ := k Y
    exact ((d.braid_rel p q).seq (d.braid_rel q p)).transfer (Wire.aidRel _) (tSymmetry ..)
      (d.good h hp hq)
  tHexagon X Y Z := by
    obtain ⟨_, p, hp⟩ := k X
    obtain ⟨_, q, hq⟩ := k Y
    obtain ⟨_, r, hr⟩ := k Z
    exact ((d.assoc_rel p q r).seq ((d.braid_rel p _).seq
      (d.assoc_rel q r p))).transfer
      ((d.pair_rel (d.braid_rel p q) r.aidRel).seq ((d.assoc_rel q p r).seq
        (d.pair_rel q.aidRel (d.braid_rel p r)))) (tHexagon ..)
      (d.good h (d.good h hp hq) hr)
  tTriangle X Y := by
    obtain ⟨_, p, hp⟩ := k X
    obtain ⟨_, q, hq⟩ := k Y
    exact ((d.assoc_rel p d.oneWire q).seq
      (d.pair_rel p.aidRel (d.lunit_rel q))).transfer
      (d.pair_rel (d.runit_rel p) q.aidRel) (tTriangle ..)
      (d.good h (d.good h hp d.good_one) hq)

@[instance_reducible] def monoidal (k : Dense α i) :
    letI := d.tensor h k
    i.Monoidal :=
  letI := d.tensor h k
  {
    mul := a.app
    unit := d.unit
    mul_nat := a.natural
    assoc := d.assoc_compat
    braid := d.braid_compat
    lunit := d.lunit_compat
    runit := d.runit_compat
  }

end Draft

end OAI.CategoryTheory.Langlands.TensorTransfer

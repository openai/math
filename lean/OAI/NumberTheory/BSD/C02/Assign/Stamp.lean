module

public import OAI.NumberTheory.BSD.C02.Assign.Names
public import OAI.NumberTheory.BSD.C02.Assign.Palette

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign
open HeckeWeil G

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A B : palette C ρ}

local notation "F" => palette C ρ

/-- A row and a type-preserving assignment to names. -/
structure Tag (A : F) (N : Names L) (i : I) where
  base : A.row i
  send : A.rack.Iso N.rack

variable {N M P Q : Names L} {i : I}

namespace Tag

theorem ext {x y : Tag A N i} (b : x.base = y.base) (s : x.send = y.send) :
    x = y := by cases x; cases y; cases b; cases s; rfl

def rename (e : N.Iso M) (x : Tag A N i) : Tag A M i :=
  ⟨x.base, x.send.trans e.map⟩

theorem rename_refl (x : Tag A N i) : rename (.refl N) x = x := rfl

theorem rename_trans (e : N.Iso M) (f : M.Iso P) (x : Tag A N i) :
    rename (e.trans f) x = rename f (rename e x) := rfl

theorem rename_cancel (e : N.Iso M) (x : Tag A N i) :
    rename e.symm (rename e x) = x := by rw [← rename_trans, e.trans_symm, rename_refl]

theorem rename_cancel' (e : N.Iso M) (x : Tag A M i) :
    rename e (rename e.symm x) = x := rename_cancel e.symm x

theorem rename_bijective (e : N.Iso M) :
    Function.Bijective (rename e : Tag A N i → _) :=
  ⟨(Function.LeftInverse.injective (rename_cancel e)),
   fun x => ⟨_, rename_cancel' e x⟩⟩

theorem rename_free {e f : N.Iso M} {x : Tag A N i}
    (h : rename e x = rename f x) : e = f := by
  have h' : x.send.trans e.map = x.send.trans f.map := congrArg send h
  replace h' := congrArg x.send.symm.trans h'
  rw [← Rack.Iso.trans_assoc, ← Rack.Iso.trans_assoc,
    Rack.Iso.symm_trans, Rack.Iso.refl_trans, Rack.Iso.refl_trans] at h'
  exact Names.Iso.ext h'

theorem rename_transitive {x : Tag A N i} {y : Tag A M i} (h : x.base = y.base) :
    ∃ e : N.Iso M, rename e x = y :=
  ⟨.lift _ _ (x.send.symm.trans y.send), ext h (by
    change x.send.trans (x.send.symm.trans y.send) = y.send
    rw [← Rack.Iso.trans_assoc, Rack.Iso.trans_symm, Rack.Iso.refl_trans])⟩

def gate (g : A ⟶ᵍ B) (x : Tag A N i) : Tag B N i :=
  ⟨g.perm i x.base, (g.route i x.base).symm.trans x.send⟩

theorem gate_cancel (g : A ⟶ᵍ B) (x : Tag A N i) : gate g⁻¹ᵍ (gate g x) = x :=
  ext ((g.perm i).symm_apply_apply _) (by
    change (g.route i ((g.perm i).symm (g.perm i x.base))).trans
      ((g.route i x.base).symm.trans x.send) = _
    rw [Equiv.symm_apply_apply, ← Rack.Iso.trans_assoc, Rack.Iso.trans_symm, Rack.Iso.refl_trans])

theorem gate_cancel' (g : A ⟶ᵍ B) (x : Tag B N i) : gate g (gate g⁻¹ᵍ x) = x :=
  ext ((g.perm i).apply_symm_apply _) (by
    change (g.route i ((g.perm i).symm x.base)).symm.trans
      ((g.route i ((g.perm i).symm x.base)).trans x.send) = _
    rw [← Rack.Iso.trans_assoc, Rack.Iso.symm_trans, Rack.Iso.refl_trans])

theorem gate_bijective (g : A ⟶ᵍ B) :
    Function.Bijective (gate g : Tag A N i → _) :=
  ⟨Function.LeftInverse.injective (gate_cancel g), fun x => ⟨_, gate_cancel' g x⟩⟩

def prod (x : Tag A N i) (y : Tag B M i) : Tag (A ▣ B) (N*M) i :=
  ⟨(x.base, y.base), x.send.prod y.send⟩

theorem prod_inj {x z : Tag A N i} {y w : Tag B M i}
    (h : prod x y = prod z w) : x = z ∧ y = w := by
  have hb : (x.base, y.base) = (z.base, w.base) := congrArg base h
  have hs := DFunLike.congr_fun (congrArg Rack.Iso.pos (congrArg send h))
  exact ⟨ext (congrArg Prod.fst hb)
      (Rack.Iso.ext fun j => Sum.inl.inj (hs (Sum.inl j))),
    ext (congrArg Prod.snd hb)
      (Rack.Iso.ext fun j => Sum.inr.inj (hs (Sum.inr j)))⟩

theorem rename_prod (e : N.Iso P) (f : M.Iso Q) (x : Tag A N i) (y : Tag B M i) :
    rename (e.prod f) (prod x y) = prod (rename e x) (rename f y) :=
  ext rfl (Rack.Iso.ext (by rintro (_|_) <;> rfl))

theorem prod_overlap {x : Tag A N i} {y : Tag B M i} {z : Tag A P i} {w : Tag B Q i}
    (g : (N*M).Iso (P*Q)) (h : rename g (prod x y) = prod z w) :
    ∃ (e : N.Iso P) (f : M.Iso Q), g = e.prod f ∧ rename e x = z ∧ rename f y = w := by
  have hb : (x.base, y.base) = (z.base, w.base) := congrArg base h
  obtain ⟨e,he⟩ := rename_transitive (x := x) (y := z) (congrArg Prod.fst hb)
  obtain ⟨f,hf⟩ := rename_transitive (x := y) (y := w) (congrArg Prod.snd hb)
  exact ⟨e, f, rename_free (x := prod x y) (by rw [h, rename_prod, he, hf]), he, hf⟩

end Tag

abbrev arrayReg (K : Slot) (A : F) : F := (F).copy K.slots ▣ A

def Tag.array (K : Slot) :
    (K × Tag A N i) ≃ Tag (arrayReg K A) N i where
  toFun x := ⟨(x.1, x.2.base), (Rack.Iso.leftUnit _).trans x.2.send⟩
  invFun y := (y.base.1, ⟨y.base.2, (Rack.Iso.leftUnit _).symm.trans y.send⟩)
  left_inv x := Prod.ext rfl <| Tag.ext rfl (Rack.Iso.ext fun _ => rfl)
  right_inv y := Tag.ext rfl (Rack.Iso.ext (by rintro (j|j); exact Empty.elim j; rfl))

/-- A partial chart of assignments.

`bill` indexes the tags present. On the actual points we use `row`,
adding in also the spectator slot (explicit packing so we can order
rows as desired).
-/
structure Stamp (L : C.kind → Slot) (A : F) where
  n : Names L
  bill : Row I
  allow : ρ.allows bill
  row : Row I
  pack : Row.Iso (bill * n.slot.row) row
  tag (i : I) : bill i → Tag A n i
  inj (i : I) : Function.Injective (tag i)
  cover (i : I) : Function.Surjective (fun d => (tag i d).base)
  /-- If any overlap, the renaming respects the whole chart. -/
  overlap (i : I) (d d') (e : n.Iso n) (h : (tag i d).rename e = tag i d') :
    ∃ p : bill.Iso bill, ∀ j x, tag j (p j x) = (tag j x).rename e

namespace Stamp

variable {s t u : Stamp L A}

abbrev Raw (s : Stamp L A) (W : RowWeb I C) : Type 1 := W s.n.rack s.row

def Full (s : Stamp L A) : Prop := ∀ i, Function.Surjective (s.tag i)

def alignment (s t : Stamp L A) : s.n.Iso t.n :=
  let i : I := Classical.ofNonempty
  .lift _ _ ((s.tag i Classical.ofNonempty).send.symm.trans (t.tag i Classical.ofNonempty).send)

/-- Full stamp constructor. -/
def complete (A : F) (N : Names L) (seat : A.rack.Iso N.rack)
    (bill : Row I) (ha : ρ.allows bill) (row : Row I)
    (pack : Row.Iso (bill * N.slot.row) row) (tg : ∀ i, bill i ≃ Tag A N i) : Stamp L A where
  n := N
  bill := bill
  allow := ha
  row := row
  pack := pack
  tag i := tg i
  inj i := (tg i).injective
  cover i x := by
    obtain ⟨d,h⟩ := (tg i).surjective ⟨x, seat⟩
    exact ⟨d, congrArg Tag.base h⟩
  overlap _ _ _ e _ := by
    let p (i : I) := (tg i).trans
      ((Equiv.ofBijective _ (Tag.rename_bijective e)).trans (tg i).symm)
    exact ⟨p, fun j _ => (tg j).apply_symm_apply _⟩

theorem full_complete (A : F) (N : Names L) (seat bill ha row pack tg) :
    (complete A N seat bill ha row pack tg).Full := fun i => (tg i).surjective

theorem exists_full (L : C.kind → Slot) (A : F) : ∃ s : Stamp L A, s.Full := by
  let K : Slot := .of A.rack.Aut
  let N := Names.here L A.rack
  let tg (i : I) : (A.row i × A.rack.Aut) ≃ Tag A N i :=
    ⟨fun x => ⟨x.1,x.2⟩, fun y => (y.base,y.send), fun _ => rfl, fun _ => rfl⟩
  exact ⟨_, full_complete A N (.refl A.rack) (A.row * K.row)
    (ρ.mul A.allowed (ρ.slot K)) _ (.refl _) tg⟩

/-- Our choice of default chart. -/
def front (L : C.kind → Slot) (A : F) : Stamp L A := (exists_full L A).choose

theorem full_front (L : C.kind → Slot) (A : F) : (front L A).Full := (exists_full L A).choose_spec

@[implicit_reducible] def gate (s : Stamp L A) (g : A ⟶ᵍ B) : Stamp L B where
  n := s.n
  bill := s.bill
  allow := s.allow
  row := s.row
  pack := s.pack
  tag i d := (s.tag i d).gate g
  inj i := (Tag.gate_bijective g).injective.comp (s.inj i)
  cover i := (g.perm i).surjective.comp (s.cover i)
  overlap i d d' e h := by
    obtain ⟨p,hp⟩ := s.overlap i d d' e ((Tag.gate_bijective g).injective h)
    exact ⟨p, fun j x => congrArg (Tag.gate g) (hp j x)⟩

theorem Full.gate (h : s.Full) (g : A ⟶ᵍ B) : (s.gate g).Full :=
  fun i => (Tag.gate_bijective g).surjective.comp (h i)

omit [Nonempty I] in
def cross (R S T U : Row I) : Row.Iso ((R*S)*(T*U)) ((R*T)*(S*U)) :=
  fun _ => Equiv.prodProdProdComm _ _ _ _

/-- Product chart: only assignments respecting the two factors. -/
@[implicit_reducible] def prod (s : Stamp L A) (t : Stamp L B) : Stamp L (A ▣ B) where
  n := s.n * t.n
  bill := s.bill * t.bill
  allow := ρ.mul s.allow t.allow
  row := s.row * t.row
  pack := (cross s.bill t.bill s.n.slot.row t.n.slot.row).trans (s.pack.prod t.pack)
  tag i d := (s.tag i d.1).prod (t.tag i d.2)
  inj i x y h := Prod.ext (s.inj i (Tag.prod_inj h).1) (t.inj i (Tag.prod_inj h).2)
  cover i x := by
    obtain ⟨a,ha⟩ := s.cover i x.1
    obtain ⟨b,hb⟩ := t.cover i x.2
    exact ⟨(a,b), Prod.ext ha hb⟩
  overlap i d d' g h := by
    obtain ⟨e,f,rfl,he,hf⟩ := Tag.prod_overlap g h
    obtain ⟨p,hp⟩ := s.overlap i _ _ e he
    obtain ⟨q,hq⟩ := t.overlap i _ _ f hf
    refine ⟨p.prod q, fun j x => ?_⟩
    change (s.tag j (p j x.1)).prod (t.tag j (q j x.2)) = _
    rw [hp, hq]
    exact (Tag.rename_prod ..).symm

@[implicit_reducible] def array (s : Stamp L A) (K : Slot) : Stamp L (arrayReg K A) where
  n := s.n
  bill := K.row * s.bill
  allow := ρ.mul (ρ.slot K) s.allow
  row := K.row * s.row
  pack := (Row.prodAssoc K.row s.bill s.n.slot.row).trans (.prod (.refl _) s.pack)
  tag i d := Tag.array K (d.1, s.tag i d.2)
  inj i x y h := by
    have e := (Tag.array K).injective h
    exact Prod.ext (Prod.mk.inj e).1 (s.inj i (congrArg Prod.snd e))
  cover i x := by
    obtain ⟨a,ha⟩ := s.cover i x.2
    exact ⟨(x.1,a), Prod.ext rfl ha⟩
  overlap i d d' e h := by
    change Tag.array K (d.1, (s.tag i d.2).rename e) = _ at h
    obtain ⟨p,hp⟩ := s.overlap i _ _ e (congrArg Prod.snd ((Tag.array K).injective h))
    exact ⟨.prod (.refl _) p, fun j x =>
      congrArg (fun z => Tag.array K (x.1,z)) (hp j x.2)⟩

theorem Full.array (h : s.Full) (K : Slot) : (s.array K).Full := by
  intro i x
  obtain ⟨⟨k,y⟩,rfl⟩ := (Tag.array K).surjective x
  obtain ⟨d,rfl⟩ := h i y
  exact ⟨(k,d), rfl⟩

/-- Isomorphism of stamps by renaming.

A name isomorphism respecting tag support determines `out` on the bill
rows and `iso` on raw rows. We record those as fields to allow using
convenient formulas for them (e.g. a product on raw rows). -/
structure Link (s t : Stamp L A) where
  e : s.n.Iso t.n
  out : s.bill.Iso t.bill
  iso : s.row.Iso t.row
  tag (i : I) (d) : t.tag i (out i d) = (s.tag i d).rename e
  pack (i : I) (d y) : iso i (s.pack i (d,y)) = t.pack i (out i d, e.perm y)

namespace Link

theorem ext {a b : s.Link t} (h : a.e = b.e) : a = b := by
  have o : a.out = b.out := by
    funext i
    exact Equiv.ext fun d => t.inj i (by rw [tag, tag, h])
  have q : a.iso = b.iso := by
    funext i
    refine Equiv.ext fun x => ?_
    obtain ⟨⟨d,y⟩,rfl⟩ := (s.pack i).surjective x
    rw [pack, pack, o, h]
  cases a; cases b; cases h; cases o; cases q; rfl

def make (e : s.n.Iso t.n) (out : s.bill.Iso t.bill)
    (h : ∀ i d, t.tag i (out i d) = (s.tag i d).rename e) : s.Link t where
  e := e
  out := out
  iso := s.pack.symm.trans ((out.prod (fun _ => e.perm)).trans t.pack)
  tag := h
  pack i d y := by
    change t.pack i ((out i).prodCongr e.perm ((s.pack i).symm (s.pack i (d,y)))) = _
    rw [Equiv.symm_apply_apply]
    rfl

def full (hs : s.Full) (ht : t.Full) (e : s.n.Iso t.n) : s.Link t :=
  let f (r : Stamp L A) (h : r.Full) (i : I) := Equiv.ofBijective _ ⟨r.inj i, h i⟩
  make e (fun i => (f s hs i).trans
    ((Equiv.ofBijective _ (Tag.rename_bijective e)).trans (f t ht i).symm))
    (fun i _ => (f t ht i).apply_symm_apply _)

theorem of_overlap (s : Stamp L A) {d d' : s.bill i} (e : s.n.Iso s.n)
    (h : (s.tag i d).rename e = s.tag i d') : ∃ p : s.Link s, p.e = e := by
  obtain ⟨o,ho⟩ := s.overlap i d d' e h
  exact ⟨make e o ho, rfl⟩

def refl (s : Stamp L A) : s.Link s :=
  ⟨.refl _, .refl _, .refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩

def gate (p : s.Link t) (g : A ⟶ᵍ B) : (s.gate g).Link (t.gate g) :=
  ⟨p.e, p.out, p.iso, fun i d => congrArg (Tag.gate g) (p.tag i d), p.pack⟩

def ungate (g : A ⟶ᵍ B) (p : (s.gate g).Link (t.gate g)) : s.Link t :=
  ⟨p.e, p.out, p.iso, fun i d => (Tag.gate_bijective g).injective (p.tag i d), p.pack⟩

def prod {s' t' : Stamp L B} (p : s.Link t) (q : s'.Link t') :
    (s.prod s').Link (t.prod t') where
  e := p.e.prod q.e
  out := p.out.prod q.out
  iso := p.iso.prod q.iso
  tag i d := (congrArg₂ Tag.prod (p.tag i d.1) (q.tag i d.2)).trans (Tag.rename_prod ..).symm
  pack i d y := Prod.ext (p.pack i d.1 y.1) (q.pack i d.2 y.2)

theorem auto_prod {t : Stamp L B} (r : (s.prod t).Link (s.prod t)) :
    ∃ (p : s.Link s) (q : t.Link t), r = p.prod q := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨d⟩ : Nonempty ((s.prod t).bill i) := inferInstance
  have h : ((s.tag i d.1).prod (t.tag i d.2)).rename r.e =
      (s.tag i (r.out i d).1).prod (t.tag i (r.out i d).2) := (r.tag i d).symm
  obtain ⟨e,f,eq,he,hf⟩ := Tag.prod_overlap r.e h
  obtain ⟨p,rfl⟩ := of_overlap s e he
  obtain ⟨q,rfl⟩ := of_overlap t f hf
  exact ⟨p,q,ext eq⟩

def array (p : s.Link t) (K : Slot) : (s.array K).Link (t.array K) where
  e := p.e
  out := .prod (.refl _) p.out
  iso := .prod (.refl _) p.iso
  tag i d := congrArg (fun y => Tag.array K (d.1,y)) (p.tag i d.2)
  pack i d y := Prod.ext rfl (p.pack i d.2 y)

theorem auto_array (K : Slot) (r : (s.array K).Link (s.array K)) :
    ∃ p : s.Link s, r = p.array K := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨d⟩ : Nonempty ((s.array K).bill i) := inferInstance
  have h : Tag.array K (d.1, (s.tag i d.2).rename r.e) =
      Tag.array K ((r.out i d).1, s.tag i (r.out i d).2) := (r.tag i d).symm
  obtain ⟨p,hp⟩ := of_overlap s r.e (congrArg Prod.snd ((Tag.array K).injective h))
  exact ⟨p, ext hp.symm⟩

end Link

/-! ## Expansion plans -/

/-- A plan is a tiling of `t` by copies of `s`, relabeling names on each tile. -/
structure Plan (s t : Stamp L A) where
  K : Slot
  e : K → s.n.Iso t.n
  out : Row.Iso (K.row * s.bill) t.bill
  iso : Row.Iso (K.row * s.row) t.row
  tag (i : I) (k d) : t.tag i (out i (k,d)) = (s.tag i d).rename (e k)
  pack (i : I) (k d y) :
    iso i (k, s.pack i (d,y)) = t.pack i (out i (k,d), (e k).perm y)

namespace Plan

def single (p : s.Link t) : s.Plan t where
  K := 1
  e _ := p.e
  out := (Row.unitProd s.bill).trans p.out
  iso := (Row.unitProd s.row).trans p.iso
  tag i _ := p.tag i
  pack i _ := p.pack i

/-- Composition of plans. Slot indexed in stacking order (outer × inner). -/
def trans (p : s.Plan t) (q : t.Plan u) : s.Plan u where
  K := q.K * p.K
  e k := (p.e k.2).trans (q.e k.1)
  out := (Row.prodAssoc _ _ _).trans ((Row.Iso.prod (.refl _) p.out).trans q.out)
  iso := (Row.prodAssoc _ _ _).trans ((Row.Iso.prod (.refl _) p.iso).trans q.iso)
  tag i k d := (q.tag ..).trans (congrArg (Tag.rename _) (p.tag i k.2 d))
  pack i k d y := by
    change q.iso i (k.1, p.iso i (k.2, s.pack i (d,y))) = _
    rw [p.pack, q.pack]
    rfl

def gate (p : s.Plan t) (g : A ⟶ᵍ B) : (s.gate g).Plan (t.gate g) :=
  ⟨p.K, p.e, p.out, p.iso, fun i k d => congrArg (Tag.gate g) (p.tag i k d), p.pack⟩

def prod {s' t' : Stamp L B} (p : s.Plan t) (q : s'.Plan t') :
    (s.prod s').Plan (t.prod t') where
  K := p.K * q.K
  e k := (p.e k.1).prod (q.e k.2)
  out := (cross _ _ _ _).trans (p.out.prod q.out)
  iso := (cross _ _ _ _).trans (p.iso.prod q.iso)
  tag i k d := (congrArg₂ Tag.prod (p.tag i k.1 d.1) (q.tag i k.2 d.2)).trans
    (Tag.rename_prod ..).symm
  pack i k d y := Prod.ext (p.pack i k.1 d.1 y.1) (q.pack i k.2 d.2 y.2)

def array (p : s.Plan t) (D : Slot) : (s.array D).Plan (t.array D) where
  K := p.K
  e := p.e
  out := (Row.prodExch _ _ _).trans (.prod (.refl _) p.out)
  iso := (Row.prodExch _ _ _).trans (.prod (.refl _) p.iso)
  tag i k d := congrArg (fun y => Tag.array D (d.1,y)) (p.tag i k d.2)
  pack i k d y := Prod.ext rfl (p.pack i k d.2 y)

/-- Constructor from just the bill rows. -/
def make (K : Slot) (e : K → s.n.Iso t.n) (o : Row.Iso (K.row * s.bill) t.bill)
    (h : ∀ i k d, t.tag i (o i (k,d)) = (s.tag i d).rename (e k)) : s.Plan t where
  K := K
  e := e
  out := o
  iso :=
    ((Row.copyIso K K (.refl _) (fun k => s.pack.symm.trans
      ((Row.Iso.refl s.bill).prod (A := s.bill) (C := s.n.slot.row)
        (D := t.n.slot.row) (fun _ => (e k).perm)))).trans (Row.prodAssoc _ _ _).symm).trans
      ((o.prod (.refl _)).trans t.pack)
  tag := h
  pack i k d y := by
    change t.pack i (o i (k, ((s.pack i).symm (s.pack i (d,y))).1),
      (e k).perm ((s.pack i).symm (s.pack i (d,y))).2) = _
    rw [Equiv.symm_apply_apply]

private def patch (s : Stamp L A) (e : s.n.Iso N) (i : I) : Set (Tag A N i) :=
  Set.range fun d => (s.tag i d).rename e

private theorem patch_overlap {e f : s.n.Iso N} {d d' : s.bill i}
    (h : (s.tag i d).rename e = (s.tag i d').rename f) :
    patch s e = patch s f ∧ ∃ p : s.Link s, e = p.e.trans f := by
  obtain ⟨p,hp⟩ := Link.of_overlap s (d := d) (d' := d') (e.trans f.symm)
    (by rw [Tag.rename_trans, h, Tag.rename_cancel])
  have ke : e = p.e.trans f := by
    rw [hp]; change e = e.trans (f.symm.trans f); rw [f.symm_trans]; rfl
  refine ⟨?_, p, ke⟩
  funext j
  apply Set.ext
  intro x
  have comm (y : s.bill j) :
      (s.tag j (p.out j y)).rename f = (s.tag j y).rename e :=
    by rw [p.tag, ke]; rfl
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, comm y⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := (p.out j).surjective z
    exact ⟨y,(comm y).symm⟩

/-- Any stamp can be tiled into any full stamp. The possible patches of
renamed tags are disjoint or equal, so we just choose one renaming for
each patch. -/
theorem exists_full (s : Stamp L A) (ht : t.Full) : Nonempty (s.Plan t) := by
  classical
  let : Nonempty (s.n.Iso t.n) := ⟨alignment s t⟩
  let K := Slot.of (Set.range (patch s (N := t.n)))
  have (k : K) : ∃ e, patch s e = k.val := k.property
  choose e he using this
  have hb (j : I) : Function.Bijective (fun x : K × s.bill j =>
      (s.tag j x.2).rename (e x.1)) := by
    constructor
    · rintro ⟨k,d⟩ ⟨l,d'⟩ h
      have hk := (patch_overlap h).1
      rw [he k, he l] at hk
      obtain rfl : k = l := Subtype.ext hk
      exact Prod.ext rfl (s.inj _ ((Tag.rename_bijective _).injective h))
    · intro x
      obtain ⟨d,h⟩ := s.cover j x.base
      obtain ⟨f,hf⟩ := Tag.rename_transitive (y := x) h
      let k : K := ⟨patch s f, f, rfl⟩
      have : x ∈ patch s (e k) j := by rw [he k]; exact ⟨d,hf⟩
      obtain ⟨d',h'⟩ := this
      exact ⟨(k,d'), h'⟩
  let g (j : I) := Equiv.ofBijective _ ⟨t.inj j, ht j⟩
  exact ⟨make K e (fun j => (Equiv.ofBijective _ (hb j)).trans (g j).symm)
    (fun j _ _ => (g j).apply_symm_apply _)⟩

/-- Two plans differ just by corresponding renamings of each copy.
Here we state it in terms of the action on the raw coordinates. -/
theorem match_plans (p q : s.Plan t) :
    ∃ (f : p.K ≃ q.K) (a : p.K → s.Link s),
      (∀ k, p.e k = (a k).e.trans (q.e (f k))) ∧
      p.iso = (Row.copyIso p.K q.K f (fun k => (a k).iso)).trans q.iso := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  have (k : p.K) : ∃ l, ∃ r : s.Link s, p.e k = r.e.trans (q.e l) := by
    obtain ⟨d⟩ : Nonempty (s.bill i) := inferInstance
    obtain ⟨⟨l,d'⟩,h⟩ := (q.out i).surjective (p.out i (k,d))
    have h' := congrArg (t.tag i) h.symm
    rw [p.tag, q.tag] at h'
    exact ⟨l, (patch_overlap h').2⟩
  choose f a ha using this
  have out (j : I) (k : p.K) d :
      p.out j (k,d) = q.out j (f k, (a k).out j d) := by
    apply t.inj
    rw [p.tag, q.tag, (a k).tag, ha k]
    rfl
  obtain ⟨z⟩ : Nonempty (s.bill i) := inferInstance
  have at_z k : p.out i (k, ((a k).out i).symm z) = q.out i (f k,z) := by
    rw [out, Equiv.apply_symm_apply]
  have bij : Function.Bijective f := by
    constructor
    · intro k l h
      have w := at_z k
      rw [h, ← at_z] at w
      exact (Prod.mk.inj ((p.out i).injective w)).1
    · intro l
      obtain ⟨⟨k,d⟩,h⟩ := (p.out i).surjective (q.out i (l,z))
      rw [out] at h
      exact ⟨k,(Prod.mk.inj ((q.out i).injective h)).1⟩
  refine ⟨Equiv.ofBijective f bij, a, ha, ?_⟩
  funext j
  apply Equiv.ext
  rintro ⟨k,w⟩
  change p.iso j (k,w) = q.iso j (f k, (a k).iso j w)
  obtain ⟨⟨d,y⟩,rfl⟩ := (s.pack j).surjective w
  rw [p.pack, (a k).pack, q.pack, out, ha k]
  rfl

end Plan
end Stamp
end OAI.NumberTheory.BSD.C02.Assign

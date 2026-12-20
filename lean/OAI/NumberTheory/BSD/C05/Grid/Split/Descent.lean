module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Join
public import OAI.NumberTheory.BSD.C05.Grid.Sect.Basic
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Gluing the bare (empty-face) family

Given a tiny family, suppose we have:

* bare diagrams at each tier, with evaluations to the original at
  points,
* for each padding split, an iso of bare cells as required,
  commuting with evaluations at points.

Then this gives a bare family, provided there are enough points
where evaluation detects equality, for the bare diagrams and for
the padding object.

Proof: naturality and associativity proved by evaluating at
suitable points.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05.Bare

/-! ## Descent -/

set_option maxSynthPendingDepth 2

variable {C : Stage}

private theorem reflect {A B A' B' : C.Obj}
    {l : A ⟶ₒ A'} {r : B ⟶ₒ B'} {t t' : A ⟶ₒ B} {b b' : A' ⟶ₒ B'}
    (h : Sq l r t b) (h' : Sq l r t' b') (e : b = b')
    (i : Function.Injective r) : t = t' :=
  Obj.Hom.ext fun _ => i (by rw [h.w_apply, h'.w_apply, e])

variable {M : MarkAlg} [C.Tensor]
section
variable {ι : Bool → Type}

/-- Bare vertex. -/
abbrev V (ι : Bool → Type) := FVtx ι (fun f => f = ⊥)

@[implicit_reducible]
def complete (x : V ι) {p : DFace ι} (hp : p.Point) :
    FVtx ι DFace.Tiny := ⟨⟨p,hp.tiny⟩,x.width⟩

variable [∀ c, Finite (ι c)]

theorem has {x x' : V ι} {a} (h : (FShape M _ _).Has x a x')
    {p : DFace ι} (hp : p.Point) :
    (FShape M _ _).Has (complete x hp) a (complete x' hp) :=
  ⟨le_refl p, h.2⟩

/-- Bare candidate over a single tier. -/
structure Data (d : GDiag M ι C) where
  diag : Diagram M ι (fun f => f = ⊥) C
  ev (x : V ι) {p : DFace ι} (hp : p.Point) : diag.obj x ⟶ₒ d.obj (complete x hp)
  naturality {x x'} (a) (h : (FShape M _ _).Has x a x') {p : DFace ι} (hp : p.Point) :
    Sq (ev x hp) (ev x' hp) (diag.map a h) (d.map a (has h hp))
  detect (x) : ∃ p : DFace ι, ∃ hp : p.Point, Function.Injective (ev x hp)

variable {α : Type} {κ : Bool → Type} [∀ c, Finite (κ c)]
variable [Finite α] (g : PadEdge ι α κ) {x : V ι} {y : PVtx α} {z : V κ}

theorem empty (s : g.VSplit x y z) : y.face = ⊥ := by
  have h := QEmb.card_joinFace (g.iso false).toQEmb (x.face.val false) y.face
  change (g.joinFace x.face.val y.face false).support.card = _ at h
  rw [← s.1, z.face.property] at h
  have : (((⊥ : DFace κ) false).support.card) = 0 := by
    change (⊥ : Face (κ false) ℝ).support.card = 0
    simp
  exact Face.eq_bottom (Finset.card_eq_zero.mp (by omega))

theorem point {p : DFace ι} {q : Face α ℝ} (hp : p.Point) (hq : q.dim = 0) :
    (g.joinFace p q).Point := by
  unfold DFace.Point at *
  rw [PadEdge.dim_joinFace, hp, hq, Nat.add_zero]

@[implicit_reducible]
def pad (y : PVtx α) (q : Face α ℝ) : PVtx α :=
  ⟨q,y.width⟩

omit [Finite α] in
theorem phas {y y' : PVtx α} {a} (h : (pShape α).Has y a y') (q : Face α ℝ) :
    (pShape α).Has (pad y q) a (pad y' q) := ⟨le_refl q, h.2⟩

omit [Finite α] in
theorem to_pad {y : PVtx α} (hy : y.face = ⊥) (q : Face α ℝ) :
    (pShape α).Has y 1 (pad y q) :=
  ⟨hy ▸ bot_le, show y.width + _ = y.width by simp⟩

theorem consistent (s : g.VSplit x y z)
    {p : DFace ι} {q : Face α ℝ} {r : DFace κ}
    (hp : p.Point) (hr : r.Point) (e : r = g.joinFace p q) :
    g.VSplit (complete x hp) (pad y q) (complete z hr) := ⟨e, s.2⟩

end

section
variable {b : Type} [Finite b] (Y : Pad b C) (l : Layer)

def peval {y : PVtx (l.axes b)} (hy : y.face = ⊥) (q) :
    (Y.layer l).obj y ⟶ₒ (Y.layer l).obj (pad y q) :=
  (Y.layer l).map 1 (to_pad hy q)

theorem detect (hY : Y.OK) {y : PVtx (l.axes b)} (hy : y.face = ⊥) :
    ∃ q : Face (l.axes b) ℝ, q.dim = 0 ∧ Function.Injective (peval Y l hy q) := by
  obtain ⟨f,V⟩ := y
  change f = ⊥ at hy
  subst f
  exact hY.detect l V

theorem peval_nat {y y' : PVtx (l.axes b)} {a} (h : (pShape _).Has y a y')
    (hy : y.face = ⊥) (hy' : y'.face = ⊥) (q) :
    Sq (peval Y l hy q) (peval Y l hy' q)
      ((Y.layer l).map a h) ((Y.layer l).map a (phas h q)) := by
  constructor
  rw [peval, peval, ← Rep.map_mul, ← Rep.map_mul]
  exact Rep.map_eq _ (mul_comm a 1)

end

variable {b α β : Type} [Finite b] [Finite α] [Finite β] {Y : Pad b C}

local notation "E" => famShape M b α β (fun _ f => f = ⊥)
local notation "G" => famShape M b α β (fun _ => DFace.Tiny)

variable (D : GFam M α β Y) (d : ∀ t, Data (D.tier t))

/-- Local condition for a padding split: iso compatible with evaluations. -/
def Local (e : Edge) {x y z} (s : (E).VSplit e x y z) : Prop :=
  ∃ i : ((d e.dst).diag.obj z) ≅ₒ
      (((d e.src).diag.obj x) ⊗ₒ ((Y.layer e.layer).obj y)),
    ∀ {p q r} (hp : DFace.Point p) (_ : Face.dim q = 0) (hr : DFace.Point r)
      (h : (G).VSplit e (complete x hp) (pad y q) (complete z hr)),
      Sq ((d _).ev z hr) ((d _).ev x hp ⊗ₕ peval Y _ (empty _ s) q)
        i.hom (D.pads.split e h).hom

/-- Local conditions suffice for existence of the padded family. -/
def pads [C.TensorFlat] (hY : Y.OK)
    (H : ∀ e {x y z} (s : (E).VSplit e x y z), Local D d e s) :
    Pads E Y (fun t => (d t).diag) where
  split e _ _ _ s := (H e s).choose
  naturality e {x y z x' y' z' a b₁ c} s s' g ha hb hc := by
    obtain ⟨p,hp,ip⟩ := (d _).detect x'
    obtain ⟨q,hq,iq⟩ := detect Y _ hY (empty _ s')
    have hr := point (e.pad b α β) hp hq
    have t := consistent (e.pad b α β) s hp hr rfl
    have t' := consistent (e.pad b α β) s' hp hr rfl
    exact reflect
      (((d _).naturality c hc hr).horiz ((H e s').choose_spec hp hq hr t'))
      (((H e s).choose_spec hp hq hr t).horiz
        (((d _).naturality a ha hp).tens
          (peval_nat Y _ hb (empty _ s) (empty _ s') q)))
      (D.pads.naturality e t t' g _ _ _)
      (Obj.Hom.tens_injective ip iq)
  assoc {x y z xy yz xyz} s₁ s₂ s₃ s₄ := by
    obtain ⟨p,hp,ip⟩ := (d .lo).detect x
    obtain ⟨q,hq,iq⟩ := detect Y .single hY (empty _ s₁)
    obtain ⟨r,hr,ir⟩ := detect Y .single hY (empty _ s₂)
    have hpq := point (Edge.loMid.pad b α β) hp hq
    have hpqr := point (Edge.midHi.pad b α β) hpq hr
    have hqr : (q.block r).dim = 0 := by rw [Face.dim_block, hq, hr, Nat.add_zero]
    have t₁ := consistent (Edge.loMid.pad b α β) s₁ hp hpq rfl
    have t₂ := consistent (Edge.midHi.pad b α β) s₂ hpq hpqr rfl
    have t₃ := consistent (Edge.loHi.pad b α β) s₃ hp hpqr (Edge.joinFace_assoc p q r)
    have t₄ : (padShape b).VSplit (pad y q) (pad z r) (pad yz (q.block r)) := ⟨rfl,s₄.2⟩
    have a := (H .loMid s₁).choose_spec hp hq hpq t₁
    have b₁ := (H .midHi s₂).choose_spec hpq hr hpqr t₂
    have c := (H .loHi s₃).choose_spec hp hqr hpqr t₃
    have w : Sq (peval Y .double (empty _ s₃) (q.block r))
        (peval Y .single (empty _ s₁) q ⊗ₕ peval Y .single (empty _ s₂) r)
        (Y.split s₄).hom (Y.split t₄).hom :=
      ⟨(Y.naturality s₄ t₄ PLbl.block_one.symm
        (to_pad (empty _ s₁) q) (to_pad (empty _ s₂) r)
        (to_pad (empty _ s₃) _)).symm⟩
    exact reflect
      ((b₁.horiz (a.tens (Sq.hid _))).horiz (Obj.assoc_sq _ _ _).flip)
      (c.horiz ((Sq.hid _).tens w))
      (D.pads.assoc t₁ t₂ t₃ t₄)
      (Obj.Hom.tens_injective ip (Obj.Hom.tens_injective iq ir))

end OAI.NumberTheory.BSD.C05.Bare

namespace OAI.NumberTheory.BSD.C05.Bare

/-! ## For compatible sections -/

set_option maxSynthPendingDepth 2

variable {C : Stage} {M : MarkAlg} {ι : Bool → Type} [∀ c, Finite (ι c)]
variable {k : C.Scalars Kalg}

/-- Section prerequisites for bare diagram. -/
structure Ready (d : GDiag M ι C) (k : C.Scalars Kalg) : Prop where
  rels : d.sections.Rels k
  pencil : d.sections.Pencils
  detect (W) : ∃ p : DFace ι, ∃ hp : p.Point,
    Function.Injective (d.seval ⟨p,hp.tiny⟩ bot_le W)

variable {d : GDiag M ι C}

@[implicit_reducible] def Ready.data (h : Ready d k) : Data d where
  diag := d.sections.bare
  ev x _ hp := d.seval ⟨_,hp.tiny⟩ (x.face.property.le.trans bot_le) _
  naturality {x x'} a h {p} hp := by
    let i := FShape.incl M (ι := ι) (ok := fun f => f = ⊥) (ok' := fun _ => True)
      (fun _ _ => trivial)
    have e := d.eval_map a (i.has h) ⟨p,hp.tiny⟩ (x'.face.property.le.trans bot_le)
    rw [d.op_run _ a (i.has h).2] at e
    exact ⟨e⟩
  detect := by
    rintro ⟨⟨_,rfl⟩,W⟩
    exact h.detect W

theorem Ready.reg (h : Ready d k) : h.data.diag.Reg k where
  rels := h.rels.restrictFaces _
  pencil := h.pencil.restrictFaces _
  cut := by
    rintro ⟨_,rfl⟩ ⟨_,rfl⟩ w t h
    exact (Nat.succ_ne_self _ h.dim).elim

variable {b α β : Type} [Finite b] [Finite α] [Finite β] [C.Tensor] {Y : Pad b C}
variable (D : GFam M α β Y)

/-- Existence of the required padding iso on compatible sections
at one edge on fixed widths, compatible with point evaluations. -/
def AtEdge (e : Edge) (U : DWidth (e.src.axes b α β))
    (V : Herm (e.layer.axes b) ℝ) : Prop :=
  ∃ i : (D.tier e.dst).sect ⊥ ((e.pad b α β).joinWidth U V) ≅ₒ
    ((D.tier e.src).sect ⊥ U ⊗ₒ Y.cell e.layer ⊥ V),
  ∀ {p q} (hp : DFace.Point p) (hq : Face.dim q = 0),
    Sq ((D.tier e.dst).seval ⟨_,(point (e.pad b α β) hp hq).tiny⟩ bot_le _)
      ((D.tier e.src).seval ⟨_,hp.tiny⟩ bot_le U ⊗ₕ Y.res e.layer (bot_le (a := q)) V)
      i.hom
      (D.pads.split e
        (x := ⟨⟨p,hp.tiny⟩,U⟩) (y := ⟨q,V⟩)
        (z := ⟨⟨_,(point (e.pad b α β) hp hq).tiny⟩,(e.pad b α β).joinWidth U V⟩)
        ⟨rfl,rfl⟩).hom

variable (h : ∀ t, Ready (D.tier t) k)

theorem atEdge_local (e : Edge) {x y z}
    (s : (famShape M b α β (fun _ f => f = ⊥)).VSplit e x y z)
    (H : AtEdge D e x.width y.width) :
    Local D (fun t => (h t).data) e s := by
  obtain ⟨⟨_,rfl⟩,U⟩ := x
  obtain ⟨⟨_,rfl⟩,W⟩ := z
  obtain ⟨f,V⟩ := y
  have hf : f = ⊥ := empty _ s
  have hW : W = (e.pad b α β).joinWidth U V := s.2
  subst f W
  obtain ⟨i,hi⟩ := H
  refine ⟨i, ?_⟩
  intro p q r hp hq hr s'
  have hr' : r = (e.pad b α β).joinFace p q := s'.1
  subst r
  exact hi hp hq

include h in
/-- The bare family follows from the one-edge condition on sections. -/
theorem exists_family [C.TensorFlat] (hY : Y.OK) (H : ∀ e U V, AtEdge D e U V) :
    ∃ B : EFam M α β Y,
      (∀ t, (B.tier t).Reg k) ∧
      ∀ t W, ((B.tier t).cell ⟨⊥,rfl⟩ W).vol = (D.tier t).vol ⊥ W := by
  let p := pads D (fun t => (h t).data) hY
    (fun e _ _ _ s => atEdge_local D h e s (H e _ _))
  exact ⟨⟨_,p⟩, fun t => (h t).reg, fun _ _ => rfl⟩

end OAI.NumberTheory.BSD.C05.Bare

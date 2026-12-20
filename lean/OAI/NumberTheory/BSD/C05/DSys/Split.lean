module

public import OAI.NumberTheory.BSD.C04.Stab.Choose
public import OAI.NumberTheory.BSD.C04.Stab.Mark
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.TensorWall.MarkBasic
public import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C04.Face.Split
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Descending a roof

We need to construct splitting isomorphisms, at each width,
by descending through entry maps. We phrase this abstractly:

* A family of roofs X ← P → Y.
* At sufficiently high indices, P → X is epi and there is an
  isomorphism X → Y under P.
* Some maps of roofs are called lifts. They are isos on X and Y.
  Every index can lift to a high one.
* We want naturality for any pair of arrows a (on X and Y) satisfying:
  given a lift at the source of a, we can lift the target too and
  complete the square (on X and Y) by a map of roofs.
  In particular assume this condition on lifts.

Proof: at high index g:X → Y under P is unique; construct g at
lower indices by conjugation along a lift to high. Naturality at
high source for any map of roofs is clear (P → X epi). For arbitrary
a as above, use squares to reduce to high source.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function

namespace OAI.NumberTheory.BSD.C05

structure SplitRoof (C : Stage) where
  P : C.Obj
  X : C.Obj
  Y : C.Obj
  r : P ⟶ₒ X
  f : P ⟶ₒ Y

namespace SplitRoof

variable {C : Stage}

/-- Arrow between roofs, on X and Y only. -/
@[ext] structure Pair (R S : SplitRoof C) where
  x : R.X ⟶ₒ S.X
  y : R.Y ⟶ₒ S.Y

variable {R S T U : SplitRoof C}

namespace Pair

/-- Arrow comes from a map of roofs. -/
def Under (a : Pair R S) : Prop :=
  ∃ p, a.x ∘ₒ R.r = S.r ∘ₒ p ∧ a.y ∘ₒ R.f = S.f ∘ₒ p

def comp (b : Pair S T) (a : Pair R S) : Pair R T :=
  ⟨b.x ∘ₒ a.x, b.y ∘ₒ a.y⟩

theorem assoc (c : Pair T U) (b : Pair S T) (a : Pair R S) :
    (c.comp b).comp a = c.comp (b.comp a) := rfl

theorem Under.comp {b : Pair S T} {a : Pair R S}
    (hb : b.Under) (ha : a.Under) : (b.comp a).Under := by
  obtain ⟨q,x,y⟩ := hb
  obtain ⟨p,x',y'⟩ := ha
  exact ⟨q ∘ₒ p,
    by dsimp only [Pair.comp]; rw [Hom.assoc, x', ← Hom.assoc, x, Hom.assoc],
    by dsimp only [Pair.comp]; rw [Hom.assoc, y', ← Hom.assoc, y, Hom.assoc]⟩

end Pair

def Good (R : SplitRoof C) : Prop :=
  Surjective R.r ∧ ∃ g : R.X ≅ₒ R.Y, g.hom ∘ₒ R.r = R.f

variable {I : Type*} {V : I → SplitRoof C}
  (lift : ∀ {i j}, Pair (V i) (V j) → Prop)

/-- Naturality test condition. -/
def Slides {i j} (a : Pair (V i) (V j)) : Prop :=
  ∀ {i'} {s : Pair (V i) (V i')}, lift s →
    ∃ (j' : I) (t : Pair (V j) (V j')) (a' : Pair (V i') (V j')),
      lift t ∧ a'.Under ∧ t.comp a = a'.comp s

theorem Slides.comp {i j k} {a : Pair (V i) (V j)} {b : Pair (V j) (V k)}
    (hb : Slides (@lift) b) (ha : Slides (@lift) a) : Slides (@lift) (b.comp a) := by
  intro i' s hs
  obtain ⟨j',t,a',ht,ha',ea⟩ := ha hs
  obtain ⟨k',u,b',hu,hb',eb⟩ := hb ht
  exact ⟨k',u,b'.comp a',hu,hb'.comp ha',
    by rw [← Pair.assoc, eb, Pair.assoc, ea, Pair.assoc]⟩

variable (g : ∀ i, (V i).X ≅ₒ (V i).Y)

def Natural {i j} (a : Pair (V i) (V j)) : Prop :=
  (g j).hom ∘ₒ a.x = a.y ∘ₒ (g i).hom

section

variable {g} {i j k} {a : Pair (V i) (V j)} {b : Pair (V j) (V k)}

theorem Natural.comp (hb : Natural g b) (ha : Natural g a) : Natural g (b.comp a) := by
  dsimp only [Natural, Pair.comp] at *
  rw [← Hom.assoc, hb, Hom.assoc, ha, Hom.assoc]

theorem Natural.cancel (hb : Natural g b) (hb' : Injective b.y)
    (h : Natural g (b.comp a)) : Natural g a := by
  dsimp only [Natural, Pair.comp] at *
  exact (Hom.cancel_left hb').mp
    (by rw [← Hom.assoc, ← hb, Hom.assoc, h, Hom.assoc])

end

structure OK : Prop where
  under {i j} {a : Pair (V i) (V j)} : lift a → a.Under
  bij {i j} {a : Pair (V i) (V j)} : lift a → Bijective a.x ∧ Bijective a.y
  slides {i j} {a : Pair (V i) (V j)} : lift a → Slides (@lift) a
  reaches (i) : ∃ j, ∃ a : Pair (V i) (V j), lift a ∧ (V j).Good

variable {lift}

private theorem OK.exists_one (h : OK (@lift)) (i) :
    ∃ g : (V i).X ≅ₒ (V i).Y, g.hom ∘ₒ (V i).r = (V i).f ∧
      ∃ j, ∃ a : Pair (V i) (V j), lift a ∧ Surjective (V j).r ∧
        ∀ g' : (V j).X ≅ₒ (V j).Y, g'.hom ∘ₒ (V j).r = (V j).f →
          g'.hom ∘ₒ a.x = a.y ∘ₒ g.hom := by
  obtain ⟨j,a,ha,he,k,hk⟩ := h.reaches i
  obtain ⟨hx,hy⟩ := h.bij ha
  let x : (V i).X ≅ₒ (V j).X := ⟨_,hx⟩
  let y : (V i).Y ≅ₒ (V j).Y := ⟨_,hy⟩
  let g := x.trans (k.trans y.symm)
  have e : a.y ∘ₒ g.hom = k.hom ∘ₒ a.x := by
    change y.hom ∘ₒ y.symm.hom ∘ₒ k.hom ∘ₒ a.x = _
    rw [← Hom.assoc, y.hom_symm_comp, Hom.id_comp]
  refine ⟨g, ?_, j, a, ha, he, ?_⟩
  · obtain ⟨p,px,py⟩ := h.under ha
    exact (Hom.cancel_left hy.1).mp (by
      rw [← Hom.assoc, e, Hom.assoc, px, ← Hom.assoc, hk, py])
  · intro g' hk'
    rw [(Hom.cancel_right he).mp (hk'.trans hk.symm), e]

theorem OK.desc (h : OK (@lift)) :
    ∃ g : ∀ i, (V i).X ≅ₒ (V i).Y,
      (∀ i, (g i).hom ∘ₒ (V i).r = (V i).f) ∧
      (∀ ⦃i j⦄ (a : Pair (V i) (V j)), Slides (@lift) a → Natural g a) := by
  choose g e ha using h.exists_one
  refine ⟨g,e,?_⟩
  have high {i j} {a : Pair (V i) (V j)}
      (hi : Surjective (V i).r) (ha : a.Under) : Natural g a := by
    obtain ⟨p,x,y⟩ := ha
    exact (Hom.cancel_right hi).mp (by
      rw [Hom.assoc, x, ← Hom.assoc, e, Hom.assoc, e, y])
  have toHigh {i j} {a : Pair (V i) (V j)}
      (hj : Surjective (V j).r) (hsl : Slides (@lift) a) : Natural g a := by
    obtain ⟨i',s,hs,hi',ns⟩ := ha i
    obtain ⟨j',t,a',ht,ha',he⟩ := hsl hs
    exact (high hj (h.under ht)).cancel (h.bij ht).2.1
      (he.symm ▸ (high hi' ha').comp (ns _ (e i')))
  intro i j a hsl
  obtain ⟨j',t,ht,hj',nt⟩ := ha j
  exact Natural.cancel (b := t) (nt _ (e j')) (h.bij ht).2.1
    (toHigh hj' (Slides.comp (@lift) (h.slides ht) hsl))

end SplitRoof
end OAI.NumberTheory.BSD.C05

end

/-!
# One-color stabilized system

* Slots, steps, splitting of indices; jump shifts.
* High-degree calculation for split.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function Filter
open OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.TensorWall

open WallSys WallSys.Desk

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]
variable {C : Stage} [C.Tensor] [C.Strict] (W : TensorWall ℝ C)

abbrev desk (F : Face α ℝ) := (W.sys α).stab F
abbrev slot (x : PVtx α) := (W.desk x.face).obj x.width
abbrev ent (x : PVtx α) : W.obj x.width ⟶ₒ W.slot x := (W.desk x.face).enter _

theorem vol_slot (x : PVtx α) : (W.slot x).vol = x.face.cap x.width := by
  rw [slot, (W.desk x.face).vol, one_mul]
  rfl

def up (x : PVtx α) (p : WallPos α ℝ) : PVtx α := ⟨x.face, x.width + p.weight⟩

abbrev shiftMap (x : PVtx α) (p : WallPos α ℝ) :
    W.slot x ⟶ₒ W.slot (up x p) :=
  ((W.desk x.face).D p).run _ _

theorem bij_shift (x : PVtx α) {p} (hp : Jump x.face p) : Bijective (W.shiftMap x p) :=
  ((W.desk _).iso hp).bijective (by rw [WallAct.deg]; rfl)

def ready (x : PVtx α) : Prop :=
  x.face.PD x.width → (x.width - x.face.cost).PD

theorem high (x : PVtx α) (h : ready x) :
    Surjective (W.ent x) ∧ (W.ent x).ker = (W.sys _).faceCut x.face x.width :=
  (W.desk _).ready _ h

/-- Jump of prescribed cost. -/
def jumper (x : PVtx α) (n : ℕ) : WallPos α ℝ := n • (jump_cost x.face).choose

omit [Finite α] in
theorem jumper_jump (x : PVtx α) (n : ℕ) : Jump x.face (jumper x n) :=
  (jump_cost x.face).choose_spec.1.nsmul n

def Costs (x : PVtx α) (p : WallPos α ℝ) (n : ℕ) : Prop :=
  p.weight = n • x.face.cost

omit [Finite α] in
theorem jumper_costs (x : PVtx α) (n : ℕ) : Costs x (jumper x n) n := by
  unfold Costs jumper
  rw [map_nsmul, (jump_cost x.face).choose_spec.2]

theorem oftenReady (x : PVtx α) :
    ∀ᶠ n in atTop, ∀ p, Costs x p n → ready (up x p) := by
  filter_upwards [Desk.eventually_ready (F := x.face) x.width] with n hn p hp
  dsimp only [ready, up]
  rw [hp]
  exact hn

omit [Finite α] [Finite β] in
theorem jump_pad {F : Face α ℝ} {G : Face β ℝ} (i : α ↪ β)
    (h : ∀ a ∈ F.support, a.pad i ∈ G.support)
    {p} (hp : Jump F p) : Jump G (p.pad i) := by
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | single ha halt s =>
    rw [WallPos.pad_single]
    exact .single (h _ ha) ((Wall.pad_alt_pad ..).mpr halt) _
  | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂

/-! ### Splitting indices -/

variable (e : α ⊕ β ≃ γ)

abbrev lo := Embedding.inl.trans e.toEmbedding
abbrev hi := Embedding.inr.trans e.toEmbedding

def mix (p : WallPos α ℝ) (q : WallPos β ℝ) : WallPos γ ℝ :=
  p.pad (lo e) + q.pad (hi e)

omit [Finite α] [Finite β] [Finite γ] in
theorem weight_mix (p q) :
    (mix e p q).weight = (p.weight.block q.weight).reindex e := by
  rw [mix, map_add, WallPos.weight_pad, WallPos.weight_pad, Herm.reindex_block_pad]

structure Fits (x : PVtx α) (y : PVtx β) (z : PVtx γ) : Prop where
  face : z.face = (QIso.reindex e).joinFace x.face y.face
  width : (x.width.block y.width).reindex e = z.width

structure Trip where
  x : PVtx α
  y : PVtx β
  z : PVtx γ
  fit : Fits e x y z

omit [Finite γ] in
theorem left_eq : (QIso.reindex e).left = QEmb.pad (lo e) := QEmb.pad_trans _ _
omit [Finite γ] in
theorem right_eq : (QIso.reindex e).right = QEmb.pad (hi e) := QEmb.pad_trans _ _

variable {e} {x : PVtx α} {y : PVtx β} {z : PVtx γ}

namespace Fits

variable (h : Fits e x y z)
include h

theorem move {p q r} (hr : mix e p q = r) : Fits e (up x p) (up y q) (up z r) where
  face := h.face
  width := by
    dsimp only [up]
    rw [← hr, weight_mix, ← h.width, ← Herm.block_add_block]
    rfl

theorem cap :
    z.face.cap z.width = x.face.cap x.width * y.face.cap y.width := by
  rw [h.face, ← h.width, ← Herm.lift_reindex, ← QIso.join_eq, Face.cap_join,
    QIso.reindex_scale, Rat.cast_one, one_mul]

theorem costs {p q n} (hp : Costs x p n) (hq : Costs y q n) :
    Costs z (mix e p q) n := by
  rw [Costs, h.face, Face.cost_join, QIso.join_eq, Herm.lift_reindex, weight_mix, hp, hq]
  generalize x.face.cost = A
  generalize y.face.cost = B
  clear hp hq
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, zero_nsmul, Herm.block_zero]; rfl
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, succ_nsmul, ← ih, ← Herm.block_add_block]; rfl

theorem jump {p q} (hp : Jump x.face p) (hq : Jump y.face q) :
    Jump z.face (mix e p q) := by
  rw [h.face]
  refine .add (jump_pad _ (fun a ha => ?_) hp) (jump_pad _ (fun a ha => ?_) hq)
  · rw [← Wall.push_pad, ← left_eq]
    exact (QEmb.push_mem_support_joinFace_left ..).mpr ha
  · rw [← Wall.push_pad, ← right_eq]
    exact (QEmb.push_mem_support_joinFace_right ..).mpr ha

theorem list {a} (ha : a ∈ z.face.support) :
    (∃ b ∈ x.face.support, WallPos.single a (z.face.thickness a) =
      mix e (WallPos.single b (x.face.thickness b)) 0) ∨
    (∃ b ∈ y.face.support, WallPos.single a (z.face.thickness a) =
      mix e 0 (WallPos.single b (y.face.thickness b))) := by
  rw [h.face] at ha ⊢
  rcases (QEmb.mem_support_joinFace ..).mp ha with ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩
  · left
    refine ⟨b,hb,?_⟩
    rw [mix, map_zero, add_zero, WallPos.pad_single, ← Wall.push_pad, ← left_eq]
    apply congrArg
    apply Subtype.ext
    dsimp only [Face.thickness]
    rw [QEmb.joinFace_apply_left, left_eq]
    simp
  · right
    refine ⟨b,hb,?_⟩
    rw [mix, map_zero, zero_add, WallPos.pad_single, ← Wall.push_pad, ← right_eq]
    apply congrArg
    apply Subtype.ext
    dsimp only [Face.thickness]
    rw [QEmb.joinFace_apply_right, right_eq]
    simp

end Fits

/-! ### High-degree split via the roof -/

abbrev twoEnt (h : Fits e x y z) : W.obj z.width ⟶ₒ W.slot x ⊗ₒ W.slot y :=
  W.ent x ⊗ₕ W.ent y ∘ₒ (W.splitEquiv e h.width).hom

def roof (i : Trip e) : SplitRoof C where
  P := W.obj i.z.width
  X := W.slot i.z
  Y := W.slot i.x ⊗ₒ W.slot i.y
  r := W.ent i.z
  f := W.twoEnt i.fit

private def Kills (x : PVtx α) (p : WallPos α ℝ) : Prop :=
  ∀ A, W.ent x ∘ₒ (W.D p).run A x.width = 0

private theorem kills_list (x : PVtx α) {b} (hb : b ∈ x.face.support) :
    W.Kills x (WallPos.single b (x.face.thickness b)) := by
  intro A
  rw [ent, (W.desk _).natural]
  rw [show ((W.desk x.face).D _).run A x.width = 0 from (W.desk _).zero hb _ _, Hom.zero_comp]

private theorem twoEnt_kills (h : Fits e x y z)
    (p q) (hk : W.Kills x p ∨ W.Kills y q) :
    (W.D (mix e p q)).range z.width ≤ (W.twoEnt h).ker := by
  let A := x.width - p.weight
  let B := y.width - q.weight
  have hd : (A.block B).reindex e + (W.D (mix e p q)).deg = z.width := by
    rw [WallAct.deg, weight_mix]
    change ((A.block B) + p.weight.block q.weight).reindex e = _
    rw [Herm.block_add_block, sub_add_cancel, sub_add_cancel, h.width]
  rw [GOp.range_eq _ hd, Hom.range_le_ker, twoEnt, Hom.assoc, mix,
      W.splitEquiv_nat (A := A) (B := B) e p q rfl h.width,
      Hom.tens_comp_tens_assoc]
  rcases hk with hp|hq
  · rw [hp, Hom.zero_tens, Hom.zero_comp]
  · rw [hq, Hom.tens_zero, Hom.zero_comp]

theorem twoEnt_ker (h : Fits e x y z) :
    (W.sys _).faceCut z.face z.width ≤ (W.twoEnt h).ker := by
  refine Finset.sup_le fun a ha => ?_
  dsimp only [WallAct.single]
  rcases h.list ha with ⟨b,hb,he⟩|⟨b,hb,he⟩
  · rw [he]
    exact W.twoEnt_kills _ _ _ (.inl (W.kills_list _ hb))
  · rw [he]
    exact W.twoEnt_kills _ _ _ (.inr (W.kills_list _ hb))

theorem good [C.TensorVol] (i : Trip e)
    (hx : ready i.x) (hy : ready i.y) (hz : ready i.z) :
    (W.roof i).Good := by
  obtain ⟨hz,hk⟩ := W.high _ hz
  obtain ⟨g,hg⟩ := GOp.factor_epi hz (W.twoEnt i.fit) (hk.le.trans (W.twoEnt_ker i.fit))
  have epi : Surjective (g ∘ₒ W.ent i.z) := by
    rw [hg]
    exact (Hom.tens_surjective (W.high _ hx).1 (W.high _ hy).1).comp
      (W.splitEquiv e i.fit.width).surjective
  have bij : Bijective g := bijective_of_vol (Surjective.of_comp epi) (by
    rw [TensorVol.vol_tens, W.vol_slot, W.vol_slot, W.vol_slot, i.fit.cap])
  exact ⟨hz,⟨g,bij⟩,hg⟩

end OAI.NumberTheory.BSD.TensorWall

end

/-!
# One-color splitting

Apply roof descent. Lift arrows are jumps (so are isomorphisms).
Raw arrows are graded operators on the original system paired with
compatible operators on desks. A triple of raw arrows compatible
on the original system automatically satisfies the sliding condition.

Obtain `cut` (splitting iso for slots) respecting entries and
compatible with all such triples, in particular wall/marker operators
and restrictions.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function
open OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.TensorWall

open scoped BSD.GOp
open WallSys WallSys.Desk

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]
variable {C : Stage} [C.Tensor] [C.Strict] (W : TensorWall ℝ C)
variable {F F' F'' : Face α ℝ} {G G' G'' : Face β ℝ} {H H' H'' : Face γ ℝ}
variable {M : MarkAlg} {k : C.Scalars Kalg}

/-- A compatible operator. -/
structure Row (F F' : Face α ℝ) where
  le : F ≤ F'
  raw : GOp (W.sys α).obj (W.sys α).obj
  op : GOp (W.desk F).obj (W.desk F').obj
  ent : op ∘g (W.desk F).r = (W.desk F').r ∘g raw
  comm : (W.desk F).D.Intertwine (W.desk F').D op

variable {W}

def Row.comp (b : W.Row F' F'') (a : W.Row F F') : W.Row F F'' where
  le := a.le.trans b.le
  raw := b.raw ∘g a.raw
  op := b.op ∘g a.op
  ent := by rw [GOp.assoc, a.ent, ← GOp.assoc, b.ent, GOp.assoc]
  comm := b.comm.comp a.comm

abbrev Row.atSlots (x x' : PVtx α) (a : W.Row x.face x'.face) :
    W.slot x ⟶ₒ W.slot x' := a.op.run _ _

theorem Row.square (x x' : PVtx α) (a : W.Row x.face x'.face) :
    a.atSlots x x' ∘ₒ W.ent x = W.ent x' ∘ₒ a.raw.run x.width x'.width := by
  rw [atSlots, TensorWall.ent, TensorWall.ent, ← GOp.run_comp_lift, a.ent, GOp.run_lift_comp]

theorem Row.slide (x x' : PVtx α) (a : W.Row x.face x'.face) (p) :
    W.shiftMap x' p ∘ₒ a.atSlots x x' =
    a.atSlots (up x p) (up x' p) ∘ₒ W.shiftMap x p :=
  (GOp.Carries.sq (a.comm p) (by rw [WallAct.deg]; rfl) (by rw [WallAct.deg]; rfl)).symm

variable (W) in
def wallRow (F : Face α ℝ) (p : WallPos α ℝ) : W.Row F F where
  le := le_rfl
  raw := W.D p
  op := (W.desk F).D p
  ent := ((W.desk F).nat p).symm
  comm := (W.desk F).D.intertwine _

variable (W) in
def downRow (h : F ≤ F') : W.Row F F' where
  le := h
  raw := 1
  op := (W.desk F).down (W.desk F') h
  ent := by rw [Desk.down_r, GOp.comp_one]
  comm := Desk.down_nat _ _ _

abbrev Mark.onDesk (μ : W.Mark M k) (F : Face α ℝ) :=
  (W.desk F).mark (μ.commutes α)

def Mark.row (μ : W.Mark M k) (F : Face α ℝ) (a : M.Lbl α) : W.Row F F where
  le := le_rfl
  raw := μ.act a
  op := μ.onDesk F a
  ent := ((W.desk F).mark_nat (μ.commutes α) a).symm
  comm := (W.desk F).mark_comm (μ.commutes α) a

variable (e : α ⊕ β ≃ γ)

/-- Triple of compatible operators. -/
structure Aligned (a : W.Row F F') (b : W.Row G G') (c : W.Row H H') : Prop where
  deg : (a.raw.deg.block b.raw.deg).reindex e = c.raw.deg
  square {A B S A' B' S'} (s : (Herm.block A B).reindex e = S)
    (s' : (Herm.block A' B').reindex e = S') :
    (W.splitEquiv e s').hom ∘ₒ c.raw.run S S' =
      a.raw.run A A' ⊗ₕ b.raw.run B B' ∘ₒ (W.splitEquiv e s).hom

variable (W) in
theorem wall_aligned (F G H p q) :
    Aligned e (W.wallRow F p) (W.wallRow G q) (W.wallRow H (mix e p q)) where
  deg := by simp only [wallRow, WallAct.deg, weight_mix]
  square := W.splitEquiv_nat e p q

variable (W) in
theorem down_aligned (f : F ≤ F') (g : G ≤ G') (h : H ≤ H') :
    Aligned e (W.downRow f) (W.downRow g) (W.downRow h) where
  deg := by dsimp only [downRow]; rw [GOp.deg_one, GOp.deg_one, GOp.deg_one, Herm.block_zero]; rfl
  square s s' := by
    dsimp only [downRow]
    simpa only [map_zero, add_zero, WallAct.zero] using W.splitEquiv_nat e 0 0 s s'

def markMix (a : M.Lbl α) (b : M.Lbl β) : M.Lbl γ :=
  a.pad (lo e) * b.pad (hi e)

theorem Mark.aligned (μ : W.Mark M k) (F G H a b) :
    Aligned e (μ.row F a) (μ.row G b) (μ.row H (markMix e a b)) where
  deg := by
    simp only [Mark.row, MarkerAct.deg, markMix, MarkAlg.Lbl.wt_mul, MarkAlg.Lbl.wt_pad,
      map_add, Herm.castAdd_apply, Herm.cast_pad, Herm.reindex_block_pad, lo, hi]
  square := μ.splitEquiv_nat e a b

variable {e}

theorem Aligned.comp {a : W.Row F F'} {b : W.Row G G'} {c : W.Row H H'}
    {a' : W.Row F' F''} {b' : W.Row G' G''} {c' : W.Row H' H''}
    (h' : Aligned e a' b' c') (h : Aligned e a b c) :
    Aligned e (a'.comp a) (b'.comp b) (c'.comp c) where
  deg := by
    dsimp only [Row.comp]
    simp only [GOp.deg_comp]
    rw [← h.deg, ← h'.deg, ← Herm.block_add_block]; rfl
  square {A B S _ _ _} s s' := by
    dsimp only [Row.comp]
    have t : ((A + a.raw.deg).block (B + b.raw.deg)).reindex e = S + c.raw.deg := by
      rw [← s, ← h.deg, ← Herm.block_add_block]; rfl
    rw [GOp.run_comp_right _ _ rfl, GOp.run_comp_right _ _ rfl,
        GOp.run_comp_right _ _ rfl, ← Hom.assoc, h'.square t s', Hom.assoc,
        h.square s t, Hom.tens_comp_tens_assoc]

/-! ### Roof lifts -/

open SplitRoof

def Trip.move (i : Trip e) (p : WallPos α ℝ) (q : WallPos β ℝ) : Trip e :=
  ⟨up i.x p, up i.y q, up i.z (mix e p q), i.fit.move rfl⟩

def rowPair (i j : Trip e)
    (a : W.Row i.x.face j.x.face) (b : W.Row i.y.face j.y.face) (c : W.Row i.z.face j.z.face) :
    Pair (W.roof i) (W.roof j) where
  x := c.atSlots _ _
  y := a.atSlots _ _ ⊗ₕ b.atSlots _ _

variable (W) in
def shiftPair (i : Trip e) (p : WallPos α ℝ) (q : WallPos β ℝ) :
    Pair (W.roof i) (W.roof (i.move p q)) where
  x := W.shiftMap i.z (mix e p q)
  y := W.shiftMap i.x p ⊗ₕ W.shiftMap i.y q

variable (W e) in
inductive Lifts : ∀ (i j : Trip e), Pair (W.roof i) (W.roof j) → Prop where
  | mk (i : Trip e) {p q} (hp : Jump i.x.face p) (hq : Jump i.y.face q) :
      Lifts i _ (W.shiftPair i p q)

section

variable (i j : Trip e)
  {a : W.Row i.x.face j.x.face} {b : W.Row i.y.face j.y.face} {c : W.Row i.z.face j.z.face}

theorem Aligned.under (h : Aligned e a b c) : (rowPair i j a b c).Under := by
  refine ⟨_,c.square i.z j.z,?_⟩
  dsimp only [roof, rowPair, twoEnt]
  rw [Hom.tens_comp_tens_assoc, a.square, b.square, Hom.assoc, h.square i.fit.width j.fit.width,
    Hom.tens_comp_tens_assoc]

theorem Aligned.slides (h : Aligned e a b c) :
    Slides (fun {u v} => W.Lifts e u v) (rowPair i j a b c) := by
  intro i' s hs
  cases hs with
  | @mk p q hp hq =>
    refine ⟨j.move p q, W.shiftPair j p q, rowPair _ _ a b c,
      .mk j (hp.mono a.le) (hq.mono b.le), h.under (i.move p q) (j.move p q), ?_⟩
    apply Pair.ext
    · exact c.slide i.z j.z (mix e p q)
    · dsimp only [roof, Trip.move, Pair.comp, shiftPair, rowPair]
      rw [Hom.tens_comp_tens, a.slide, b.slide, Hom.tens_comp_tens]

end

omit [C.Strict] in
theorem tens_bij {X Y X' Y' : C.Obj} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hf : Bijective f) (hg : Bijective g) : Bijective (f ⊗ₕ g) :=
  (Iso.tens ⟨_,hf⟩ ⟨_,hg⟩).bijective

variable (W) [C.TensorVol]

theorem liftsOK (e : α ⊕ β ≃ γ) : OK (fun {u v} => W.Lifts e u v) where
  under {i _ _} h := by
    cases h with
    | @mk p q _ _ =>
      exact (W.wall_aligned e _ _ _ p q).under i (i.move p q)
  bij {i _ _} h := by
    cases h with
    | mk hp hq =>
      exact ⟨W.bij_shift i.z (i.fit.jump hp hq),
        tens_bij (W.bij_shift i.x hp) (W.bij_shift i.y hq)⟩
  slides {i _ _} h := by
    cases h with
    | @mk p q _ _ =>
      exact (W.wall_aligned e _ _ _ p q).slides i (i.move p q)
  reaches i := by
    obtain ⟨n,hx,hy,hz⟩ := ((oftenReady i.x).and ((oftenReady i.y).and (oftenReady i.z))).exists
    have hp := jumper_costs i.x n
    have hq := jumper_costs i.y n
    exact ⟨_,_, .mk i (jumper_jump _ n) (jumper_jump _ n),
      W.good _ (hx _ hp) (hy _ hq) (hz _ (i.fit.costs hp hq))⟩

/-! ### Splitting isomorphism -/

variable {x x' : PVtx α} {y y' : PVtx β} {z z' : PVtx γ}

def cut (s : Fits e x y z) : W.slot z ≅ₒ W.slot x ⊗ₒ W.slot y :=
  (W.liftsOK e).desc.choose ⟨_,_,_,s⟩

theorem cut_ent (s : Fits e x y z) :
    (W.cut s).hom ∘ₒ W.ent z = W.ent x ⊗ₕ W.ent y ∘ₒ (W.splitEquiv e s.width).hom :=
  (W.liftsOK e).desc.choose_spec.1 ⟨_,_,_,s⟩

theorem cut_nat (s : Fits e x y z) (s' : Fits e x' y' z')
    {a : W.Row x.face x'.face} {b : W.Row y.face y'.face} {c : W.Row z.face z'.face}
    (h : Aligned e a b c) :
    (W.cut s').hom ∘ₒ c.atSlots z z' =
      a.atSlots x x' ⊗ₕ b.atSlots y y' ∘ₒ (W.cut s).hom :=
  (W.liftsOK e).desc.choose_spec.2 _ (h.slides ⟨_,_,_,s⟩ ⟨_,_,_,s'⟩)

theorem cut_shift (s : Fits e x y z) {p q r} (hr : mix e p q = r) :
    (W.cut (s.move hr)).hom ∘ₒ W.shiftMap z r =
    W.shiftMap x p ⊗ₕ W.shiftMap y q ∘ₒ (W.cut s).hom := by
  subst r
  exact W.cut_nat s (s.move (p := p) (q := q) rfl) (W.wall_aligned e _ _ _ p q)

end OAI.NumberTheory.BSD.TensorWall

end

module

public import OAI.NumberTheory.BSD.C05.Initial.Kit
import OAI.NumberTheory.BSD.C05.Var.Action
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.Grid.NCut
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C04.Herm.Reindex

/-!
# Splitting geometric spans over a partition of axes

Uses the system's (not necessarily coherent) split isomorphisms.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Stage.Obj

namespace OAI.NumberTheory.BSD.MRP.SpanFil

variable {C : Stage} {R P : Type} {X Y : C.Obj}

@[implicit_reducible]
def along (f : P → R) (s : SpanFil X R) : SpanFil X P where
  pre r := s.pre (f r)
  layer r := s.layer (f r)
  incl r := s.incl (f r)
  proj r := s.proj (f r)

@[implicit_reducible]
def Change.along {s : SpanFil X R} {t : SpanFil Y R} (f : P → R) (c : Change s t) :
    Change (s.along f) (t.along f) where
  ambient := c.ambient
  source r := c.source (f r)
  target r := c.target (f r)
  incl r := c.incl (f r)
  proj r := c.proj (f r)

@[implicit_reducible]
def blankSpan (R : Type) (X : C.Obj) : SpanFil X R where
  pre _ := X
  layer _ := X
  incl _ := X.id
  proj _ := X.id

@[implicit_reducible]
def Change.blank (R : Type) (e : X ≅ₒ Y) : Change (blankSpan R X) (blankSpan R Y) where
  ambient := e
  source _ := e
  target _ := e
  incl _ := Sq.vid _
  proj _ := Sq.vid _

variable [C.Tensor] {Z : C.Obj}
@[implicit_reducible]
def both (s : SpanFil X R) (t : SpanFil Y R) : SpanFil (X ⊗ₒ Y) R where
  pre r := s.pre r ⊗ₒ t.pre r
  layer r := s.layer r ⊗ₒ t.layer r
  incl r := s.incl r ⊗ₕ t.incl r
  proj r := s.proj r ⊗ₕ t.proj r

@[implicit_reducible]
def Change.withLeft {t : SpanFil Y R} {u : SpanFil Z R} (c : Change t u)
    (s : SpanFil X R) : Change (s.both t) (s.both u) where
  ambient := (Iso.refl _).tens c.ambient
  source r := (Iso.refl _).tens (c.source r)
  target r := (Iso.refl _).tens (c.target r)
  incl r := by exact (Sq.hid (s.incl r)).tens (c.incl r)
  proj r := by exact (Sq.hid (s.proj r)).tens (c.proj r)

variable {I : Type} [Finite I] {A : I → C.Obj}
variable (s : ∀ i, SpanFil (A i) R)

@[implicit_reducible]
def stripProduct : SpanFil (tensor A) R :=
  bySlot s (fun r _ => r)

@[implicit_reducible]
def peel (i : I) :
    Change (stripProduct s) ((s i).both (stripProduct fun j : {j // j ≠ i} => s j.val)) where
  ambient := tensorSplit i A
  source r := tensorSplit i (fun j => (s j).pre r)
  target r := tensorSplit i (fun j => (s j).layer r)
  incl r := by exact (tensorSplit_sq i (fun j => (s j).incl r)).flip
  proj r := by exact (tensorSplit_sq i (fun j => (s j).proj r)).flip
@[implicit_reducible]
def emptyProduct [IsEmpty I] :
    Change (stripProduct s) (blankSpan R C.unit) where
  ambient := tensorEmpty A
  source r := tensorEmpty (fun j => (s j).pre r)
  target r := tensorEmpty (fun j => (s j).layer r)
  incl r := by exact (tensorEmpty_sq (fun j => (s j).incl r)).flip
  proj r := by exact (tensorEmpty_sq (fun j => (s j).proj r)).flip

end OAI.NumberTheory.BSD.MRP.SpanFil

namespace OAI.NumberTheory.BSD.C05.Initial

open MRP Term

variable {M : MarkAlg} {C : Stage} [C.Tensor] {k : C.Scalars Kalg}
variable (W : DSys M C k) {R : Type}

def Shard.wall {ι : Bool → Type} (p : DWallPos ι) : Shard ι := ⟨p, ⊥⟩

section

variable {ι κ σ : Bool → Type}
variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

variable (ι) in
@[implicit_reducible]
def base (t : ℝ) := vx ⊥ (backdrop ι t)

variable (ι) in
@[implicit_reducible]
def exposure (t : ℝ) := (W.d ι).obj (base ι t)

@[implicit_reducible]
def strip (t : ℝ) (p : R → Shard ι) : SpanFil (exposure W ι t) R :=
  chipSpan W.d (base ι t) fun r => (p r).chip (backdrop _ t)

variable (t : ℝ)

def image (p : DWallPos ι) : (exposure W ι t).Cut :=
  (groundAct W.d (vx ⊥ (backdrop ι t - p.weight)) (base ι t) (.ofWalls p)).range

theorem range_incl (p : R → Shard ι) (r : R) :
    ((strip W t p).incl r).range = image W t (p r).neg := rfl
theorem strip_blank : strip W t (fun _ : R => Shard.wall (ι := ι) 0) =
    SpanFil.blankSpan _ _ := by
  unfold strip Shard.wall Shard.chip chipSpan SpanFil.blankSpan base
  dsimp only
  rw [DWallPos.weight_zero, sub_zero, FLbl.ofWalls_zero, groundAct_one]
  rfl

theorem image_zero : image W t (0 : DWallPos ι) = ⊤ := by
  rw [← show (Shard.wall (ι := ι) 0).neg = 0 from rfl,
    ← range_incl W t (fun _ => Shard.wall 0) (), strip_blank]
  exact Hom.range_id

/-! ## Binary fusion -/

variable (e : DEquiv (DSum ι κ) σ)

omit [∀ b, Finite (σ b)] in
theorem join_backdrop :
    e.toIso.joinWidth (backdrop _ t) (backdrop _ t) = backdrop _ t := by
  rw [backdrop, backdrop, backdrop, DIso.joinWidth_smul, DIso.joinWidth_eq]
  congr 1
  funext b
  simp [Herm.lift_reindex, Herm.block_one, Herm.reindex_one]

private theorem face0 : e.toIso.joinFace ⊥ ⊥ = ⊥ := by
  rw [DIso.joinFace_bot, DFace.lift_bot]
theorem base_split : e.VSplit (base _ t) (base _ t) (base _ t) :=
  ⟨(face0 e).symm, (join_backdrop t e).symm⟩

/-- Tensor the exposures, then fuse. -/
@[implicit_reducible]
def merge : exposure W ι t ⊗ₒ exposure W κ t ≅ₒ exposure W σ t :=
  (W.split e (base_split t e)).symm

def Shard.fuse (a : Shard ι) (b : Shard κ) : Shard σ where
  neg := e.toIso.joinPos a.neg b.neg
  face := e.toIso.joinFace a.face b.face

section
variable (a : Shard ι) (b : Shard κ)

private theorem weight_split :
    e.toIso.joinWidth (backdrop _ t - a.neg.weight) (backdrop _ t - b.neg.weight) =
    backdrop _ t - (Shard.fuse e a b).neg.weight := by
  rw [DIso.joinWidth_sub, join_backdrop, ← DIso.weight_joinPos]
  rfl

theorem src_split :
    e.VSplit (a.chip (backdrop _ t)).src (b.chip (backdrop _ t)).src
      ((Shard.fuse e a b).chip (backdrop _ t)).src :=
  ⟨(face0 e).symm, (weight_split t e a b).symm⟩

theorem tgt_split :
    e.VSplit (a.chip (backdrop _ t)).tgt (b.chip (backdrop _ t)).tgt
      ((Shard.fuse e a b).chip (backdrop _ t)).tgt :=
  ⟨rfl, (weight_split t e a b).symm⟩

end

private theorem split_sq {x y z} (h : e.VSplit x y z) {x' y' z'} (h' : e.VSplit x' y' z')
    {a b c} (ha : Edge x a x') (hb : Edge y b y') (hc : Edge z c z')
    (hj : c = e.toIso.joinLbl a b) :
    Sq (groundAct W.d x x' a ⊗ₕ groundAct W.d y y' b) (groundAct W.d z z' c)
      (W.split e h).symm.hom (W.split e h').symm.hom := by
  rw [groundAct_of_edge _ ha, groundAct_of_edge _ hb, groundAct_of_edge _ hc]
  exact Sq.hinv ⟨(W.split_nat e h h' hj ha hb hc).symm⟩

@[implicit_reducible]
def fuseChange (a : R → Shard ι) (b : R → Shard κ) :
    SpanFil.Change ((strip W t a).both (strip W t b))
      (strip W t fun r => Shard.fuse e (a r) (b r)) where
  ambient := merge W t e
  source r := (W.split e (src_split t e (a r) (b r))).symm
  target r := (W.split e (tgt_split t e (a r) (b r))).symm
  incl r := by
    refine split_sq W e (src_split t e (a r) (b r)) (base_split t e)
      (Shard.incl_edge ..) (Shard.incl_edge ..) (Shard.incl_edge ..) ?_
    rw [DIso.joinLbl, FLbl.lift_ofWalls, FLbl.lift_ofWalls, ← FLbl.ofWalls_add]
    rfl
  proj r := by
    refine split_sq W e (src_split t e (a r) (b r)) (tgt_split t e _ _)
      (Shard.proj_edge ..) (Shard.proj_edge ..) (Shard.proj_edge ..) ?_
    exact (e.toIso.joinLbl_one).symm

theorem merge_image (p : DWallPos ι) (q : DWallPos κ) :
    (merge W t e).hom.map (image W t p ⊗ₛ image W t q) =
    image W t (e.toIso.joinPos p q) := by
  let a : Unit → Shard ι := fun _ => .wall p
  let b : Unit → Shard κ := fun _ => .wall q
  change (merge W t e).hom.map (((strip W t a).incl ()).range ⊗ₛ ((strip W t b).incl ()).range) = _
  rw [← Hom.range_tens]
  exact (fuseChange W t e a b).map_incl ()

end

/-! ## Partitions -/

variable {I : Type} {ι : I → Bool → Type} {σ : Bool → Type}

abbrev Total (ι : I → Bool → Type) : Bool → Type := fun b => Σ i, ι i b

structure Slots (ι : I → Bool → Type) (σ : Bool → Type) where
  total : DEquiv (Total ι) σ

namespace Slots

def standard (ι : I → Bool → Type) : Slots ι (Total ι) := ⟨.refl _⟩

variable (s : Slots ι σ) (i : I)

def inc : DInc (ι i) σ :=
  fun b => ⟨fun x => s.total b ⟨i, x⟩, fun _ _ h =>
    eq_of_heq (Sigma.mk.inj ((s.total b).injective h)).2⟩

include s in
theorem isEmpty [IsEmpty I] (b : Bool) : IsEmpty (σ b) :=
  ⟨fun x => isEmptyElim ((s.total b).symm x).1⟩

abbrev Rest (ι : I → Bool → Type) (i : I) := fun j : {j // j ≠ i} => ι j.val

def uncons (D : I → Type) :
    D i ⊕ (Σ j : {j // j ≠ i}, D j.val) ≃ (Σ i, D i) := by
  refine Equiv.ofBijective (Sum.elim (fun x => ⟨i, x⟩) (fun y => ⟨y.1.val, y.2⟩)) ⟨?_, ?_⟩
  · rintro (x|⟨⟨j,hj⟩,x⟩) (y|⟨⟨k,hk⟩,y⟩) h
    · cases h; rfl
    · exact (hk (congrArg Sigma.fst h.symm)).elim
    · exact (hj (congrArg Sigma.fst h)).elim
    · cases h; rfl
  · rintro ⟨j,x⟩
    by_cases h : j = i
    · subst j; exact ⟨.inl x, rfl⟩
    · exact ⟨.inr ⟨⟨j,h⟩, x⟩, rfl⟩

def split : DEquiv (DSum (ι i) (Total (Rest ι i))) σ :=
  fun b => (uncons i (fun j => ι j b)).trans (s.total b)

variable [∀ i b, Finite (ι i b)]

def emb := (s.inc i).toEmb

variable [Fintype I]

theorem split_left : (s.split i).toIso.left = s.emb i :=
  (s.split i).toIso_left_eq

theorem split_right (j) :
    (s.split i).toIso.right.comp ((standard (Rest ι i)).emb j) = s.emb j.val := by
  unfold emb
  rw [(s.split i).toIso_right_eq, ← DInc.trans_toEmb]
  rfl
variable [∀ b, Finite (σ b)]

structure Fuses (x : ∀ i, Shard (ι i)) (z : Shard σ) : Prop where
  neg : z.neg = ∑ j, (x j).neg.lift (s.emb j)
  face (v) : v ∈ z.face.support ↔
    ∃ j, ∃ w ∈ (x j).face.support, w.push (s.emb j) = v

theorem fuses_empty [IsEmpty I] (x) :
    s.Fuses x (.wall 0) where
  neg := by simp [Shard.wall]
  face _ := by simp [Shard.wall]

private theorem lift_sum {α β : Bool → Type}
    [∀ b, Finite (α b)] [∀ b, Finite (β b)]
    (x : I → DWallPos α) (e : DEmb α β) :
    (∑ j, x j).lift e = ∑ j, (x j).lift e :=
  map_sum (⟨⟨(·.lift e), DWallPos.lift_zero _⟩, fun _ _ => DWallPos.lift_add ..⟩ :
    DWallPos α →+ DWallPos β) x Finset.univ
theorem fuses_step [DecidableEq I] (x : ∀ i, Shard (ι i)) {z}
    (h : (standard (Rest ι i)).Fuses (fun j => x j.val) z) :
    s.Fuses x (Shard.fuse (s.split i) (x i) z) where
  neg := by
    dsimp only [Shard.fuse]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, DIso.joinPos,
      s.split_left, h.neg, lift_sum]
    simp only [DWallPos.lift_lift, s.split_right]
  face v := by
    dsimp only [Shard.fuse]
    rw [DIso.mem_support_joinFace, s.split_left]
    constructor
    · rintro (l | ⟨w,hw,rfl⟩)
      · exact ⟨i,l⟩
      · obtain ⟨j,y,hy,rfl⟩ := (h.face _).mp hw
        exact ⟨j.val,y,hy,by rw [DWall.push_push, s.split_right]⟩
    · rintro ⟨j,y,hy,rfl⟩
      by_cases e : j = i
      · subst j; exact .inl ⟨y,hy,rfl⟩
      · exact .inr ⟨_, (h.face _).mpr ⟨⟨j,e⟩,y,hy,rfl⟩,
          by rw [DWall.push_push, s.split_right]⟩

/-! ## N-ary fusion -/

variable (x : ∀ i, R → Shard (ι i))

structure Fusion where
  out : R → Shard σ
  shape (r) : s.Fuses (fun j => x j r) (out r)
  combine (t) :
    SpanFil.Change (SpanFil.stripProduct (fun j => strip W t (x j))) (strip W t out)

private theorem fusion_empty [IsEmpty I] : Nonempty (s.Fusion W x) := by
  let := s.isEmpty
  refine ⟨fun _ => .wall 0, fun _ => s.fuses_empty _, fun t => ?_⟩
  rw [strip_blank]
  exact (SpanFil.emptyProduct _).trans (.blank _ (W.unit (base σ t)).symm)

private theorem fusion_step [DecidableEq I]
    (h : (standard (Rest ι i)).Fusion W (fun j => x j.val)) :
    Nonempty (s.Fusion W x) :=
  ⟨fun r => Shard.fuse (s.split i) (x i r) (h.out r),
    fun r => s.fuses_step i _ (h.shape r),
    fun t => (SpanFil.peel _ i).trans
      (((h.combine t).withLeft _).trans (fuseChange W t (s.split i) (x i) h.out))⟩

private theorem fusion_exists : Nonempty (s.Fusion W x) := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I σ with
  | h n ih =>
    rcases isEmpty_or_nonempty I with h|⟨⟨i⟩⟩
    · exact s.fusion_empty W x
    · have lt : Fintype.card {j // j ≠ i} < n := hn ▸ Fintype.card_subtype_lt (x := i) (by simp)
      obtain ⟨f⟩ := ih _ lt (standard (Rest ι i)) (fun j => x j.val) rfl
      exact s.fusion_step W i x f

abbrev Universal := s.Fusion W (R := ∀ i, Shard (ι i)) (fun i v => v i)

theorem universal : Nonempty (s.Universal W) :=
  s.fusion_exists W _

variable {s W} (u : s.Universal W)

@[implicit_reducible]
def Universal.select (t : ℝ) :
    SpanFil.Change (SpanFil.stripProduct (fun j => strip W t (x j)))
      (strip W t fun r => u.out (fun j => x j r)) :=
  (u.combine t).along (fun r j => x j r)

theorem Universal.image (t : ℝ) (p : ∀ i, DWallPos (ι i)) :
    (u.combine t).ambient.hom.map (Cut.tensor (fun i => image W t (p i))) =
      image W t (∑ i, (p i).lift (s.emb i)) := by
  let q i := Shard.wall (p i)
  let a (i) := strip W t (fun r : (∀ j, Shard (ι j)) => r i)
  have h := (u.combine t).map_incl q
  rw [range_incl, (u.shape q).neg] at h
  change (u.combine t).ambient.hom.map (Cut.tensor (fun i => ((a i).incl q).range)) = _
  rw [← Hom.range_tensor]
  exact h

end Slots
end OAI.NumberTheory.BSD.C05.Initial

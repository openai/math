module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ProductReduction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.FiniteTransfers
public import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm

/-!
# Bridges via specials on products
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG QuotientComponent

attribute [local instance 100] LieRing.ofAssociativeRing

variable {S Y Z : Type} [Var S] [Var Y] [Var Z] {s : System}

/-- Compatible open embedding into the reduction target,
with affine coordinates in a tile. -/
structure ProductReduction (q : QuotientComponent s Z) (T : Tile) where
  M : Type
  [varInst : Var M]
  nonempty : Nonempty M
  spec : T.Spec
  j : M → T.Pow 1
  e : M → Z
  closed : ClosedImm j
  emb : OpenImm e
  mem (x) : j x ∈ T.base 1
  cm (x) : q.Special {e x} → QPt (j x)
  amp {W} : ZI W → T.a (j '' W) = q.amp (e '' W)

attribute [instance] ProductReduction.varInst

variable {special : Set S → Prop} {cm : Set S}
    {p : QuotientComponent s Y} {q : QuotientComponent s Z} {i : Y → S} {T : Tile}

/-- Special witness for making a bridge, zero width over reduction target. -/
structure ThinCorrespondence (special : Set S → Prop) (cm : Set S)
    (p : QuotientComponent s Y) (q : QuotientComponent s Z) (T : Tile) where
  house : ComponentCover s special cm
  i : Y → S
  pane : ClopenPiece special p i
  portal : ProductReduction q T
  W : Set (Y × Z)
  specialW : (p.pair q).Special W
  thin : width Prod.snd W = 0

namespace ThinCorrespondence
variable (l : ThinCorrespondence special cm p q T)

abbrev M := l.portal.M

abbrev reach := l.i '' (Prod.fst '' (l.W ∩ Prod.snd ⁻¹' range l.portal.e))
abbrev up : Y × l.M → Y × Z := Prod.map id l.portal.e
abbrev out : Y × l.M → S × T.Pow 1 := Prod.map l.i l.portal.j

abbrev Q := l.out '' (l.up ⁻¹' l.W)

lemma op : OpenImm l.up := OpenImm.prodMap MorphWith.id l.portal.emb
lemma cl : ClosedImm l.out := ClosedImm.prodMap l.pane.closed l.portal.closed
lemma range_up : range l.up = Prod.snd ⁻¹' range l.portal.e := by
  ext ⟨y,z⟩
  constructor
  · rintro ⟨⟨b,m⟩,e⟩; exact ⟨m,congrArg Prod.snd e⟩
  · rintro ⟨m,rfl⟩; exact ⟨(y,m),rfl⟩

lemma zc : ZC l.Q := (l.specialW.zc.preimage l.op.morph).image l.cl

lemma dense : zcl {x ∈ l.Q | special {x.1} ∧ QPt x.2} = l.Q := by
  refine subset_antisymm (zcl_minimal (fun _ h => h.1) l.zc) (image_subset_iff.mpr ?_)
  apply (preimage_mono l.specialW.cm_dense.ge).trans
  rw [l.op.preimage_zcl]
  refine zcl_minimal ?_ (zc_zcl.preimage l.cl.morph)
  rintro ⟨y,m⟩ ⟨w,c⟩
  have a := (p.left q).image_special c
  have b := (p.right q).image_special c
  rw [image_singleton] at a b
  exact subset_zcl ⟨⟨_,w,rfl⟩, by simpa using (l.pane.sp {y}).mpr a, l.portal.cm m b⟩

lemma fst (V) :
    Prod.fst '' (l.out '' V) = l.i '' (Prod.fst '' (l.up '' V)) := by
  rw [image_image,image_image,image_image]; rfl

lemma diff {V} (v : ZI V) (s : V ⊆ l.up ⁻¹' l.W) :
    (T.a (Prod.snd '' (l.out '' V)) : ℤ) - dimZ (l.out '' V) =
      defect (p.pair q).Special (l.up '' V) := by
  have a := (p.right q).amp_eq_of_zero (v.image l.op.morph) l.specialW
    (image_subset_iff.mpr s) l.thin
  have e : Prod.snd '' (l.out '' V) = l.portal.j '' (Prod.snd '' V) := by
    rw [image_image,image_image]; rfl
  rw [e,l.portal.amp (v.image morph_snd),defect_cast,l.cl.imm.dimZ_image,l.op.imm.dimZ_image,
    show amplitude _ _ = _ from a,image_image,image_image]
  rfl

def bridge : Bridge special where
  T := T
  spec := l.portal.spec
  Q := l.Q
  lc := l.zc.zlc
  sub := by rintro _ ⟨⟨_,m⟩,_,rfl⟩; exact l.portal.mem m
  le {B} b r := by
    obtain ⟨V,s,rfl⟩ := subset_image_iff.mp r
    have v := l.cl.imm.zi_image_iff.mp b
    have u := v.image l.op.morph
    rw [l.diff v s,l.fst,l.house.defect_image l.pane (u.image morph_fst)]
    exact_mod_cast (p.left q).defect_le u

lemma timber : FiniteTransfers l.bridge l.reach where
  dense := l.dense
  lift {A} a r := by
    obtain ⟨B,s,rfl⟩ := subset_image_iff.mp r
    rw [← l.range_up] at s
    have b := l.pane.closed.imm.zi_image_iff.mp a
    obtain ⟨L,w,h,e,d⟩ := (p.left q).lift_eq l.specialW l.op.zo_range b s
    rw [← image_preimage_eq_inter_range] at h
    obtain ⟨V,v,rfl⟩ := subset_image_iff.mp h
    have iv := l.op.imm.zi_image_iff.mp w
    refine ⟨_,iv.image l.cl.morph,image_mono v,?_,(l.diff iv v).le.trans ?_⟩
    · change zcl (Prod.fst '' (l.out '' V)) = _
      rw [l.fst, ← l.pane.closed.image_zcl,e,l.pane.closed.image_zcl]
    · rw [d,l.house.defect_image l.pane b]

lemma reach_zk : ZK l.reach :=
  ((l.specialW.zc.zk.inter (l.portal.emb.zo_range.preimage morph_snd).zk).image morph_fst).image
    l.pane.closed.morph

end ThinCorrespondence

def Ships (s : System) (P : Tile → Prop) (n : PointedDomain) :=
  ∃ (Z : Type) (_ : Var Z) (q : QuotientComponent s Z), q.m = n ∧ ∃ T, P T ∧ Nonempty (ProductReduction q T)

private lemma in_sch {α : Type} [Countable α] {A : Set S} (a : ZK A) {B : α → Set S}
    (b : ∀ j, ZK (B j)) (c : ∀ x ∈ A, ∃ j, x ∈ B j)
    {x} (hx : x ∈ sch A) : ∃ j, x ∈ sch (B j) := by
  by_cases e : Nonempty α
  · by_contra! h
    obtain ⟨y,w⟩ := exists_mem_of_mem_sch x (fun j => a.sdiff (b j)) (fun j => by
      rw [sch_sdiff a (b j)]; exact ⟨hx,h j⟩)
    obtain ⟨j,k⟩ := c y (w e.some).1
    exact (w j).2 k
  obtain ⟨y,w⟩ := exists_mem_of_mem_sch x (fun _ : Unit => a) (fun _ => hx)
  obtain ⟨j,_⟩ := c y (w ())
  exact (e ⟨j⟩).elim

theorem ComponentCover.network (h : ComponentCover s special cm) {P} (t : Test (Ships s P)) :
    Network special P := by
  intro x
  obtain ⟨V,_,v,rfl⟩ := exists_closed_eta x
  obtain ⟨Y,_,p,i,u,r⟩ := h.pane v
  obtain ⟨a,e⟩ := p.special_full.dot
  obtain ⟨_,⟨Z,_,q,rfl,T,g,⟨d⟩⟩,b,k⟩ := t p.m a
  let F := {W | (p.pair q).Special W ∧ width Prod.snd W = 0}
  have : Countable F := ((p.pair q).countable_special.mono (fun _ h => h.1)).to_subtype
  let l (j : F) : ThinCorrespondence special cm p q T := ⟨h,i,u,d,j.val,j.prop.1,j.prop.2⟩
  have c (y) (hy : y ∈ range i) : ∃ j, y ∈ (l j).reach := by
    obtain ⟨z,rfl⟩ := hy
    have := d.nonempty
    obtain ⟨W,m,n,f⟩ := weft e k d.emb.zo_range (range_nonempty _) z
    exact ⟨⟨W,m,n⟩,z,f,rfl⟩
  obtain ⟨j,w⟩ := in_sch u.zo.zk (fun j => (l j).reach_zk) c
    ((v.eta_mem_sch_closed u.closed.zc_range).mpr r)
  exact ⟨_,(l j).reach_zk,w,(l j).bridge,g,(l j).timber⟩

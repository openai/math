module
public import OAI.NumberTheory.BSD.C05.TensorWall.Realize
import OAI.NumberTheory.BSD.C05.TensorWall.Basic
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Realizing an approximate tensor wall system

Every family of frames satisfying the Approach laws is realized in
an ultraproduct extension. We lift the structure maps, transport the
laws and use strict ranks to check invertibility of monoidal structure
maps. The same method realizes marker data.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.TensorWall
open C05

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ]
  {I : Type} {u : Ultrafilter I} {C D : Env}

variable (e : C.Ext D u) {Y : I → Frame R C.C}

@[expose] public section

variable (Y) in
/-- Identifications of the structure maps for a realization. -/
structure Lift (W : TensorWall R D.C) where
  app {ι : Type} [Finite ι] (A : Herm ι R) : e.P.Link (fun i => (Y i).obj A) (W.obj A)
  rel_wall {ι : Type} [Finite ι] (p : WallPos ι R) {A B : Herm ι R}
      (h : A + p.weight = B) :
    (app A).relHom (app B) (fun i => (Y i).wall p A B) ((W.D p).run A B)
  rel_reindex {ι κ : Type} [Finite ι] [Finite κ]
      (f : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex f = B) :
    (app A).relHom (app B) (fun i => (Y i).reindex f h) (W.reindex f h).hom
  rel_join {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R} (h : A.block B = S) :
    ((app A).tens (app B)).relHom (app S) (fun i => (Y i).join h) (W.join h).hom
  rel_one : e.P.unitLink.relHom (app 0) (fun i => (Y i).one) W.unit.symm.hom

end

-- Construction. Bundle hypotheses.
variable (C D u Y) in
structure LimData where
  ext : C.Ext D u
  laws : Approach u Y

namespace LimData

variable (d : LimData u C D Y)
variable {ι κ : Type} [Finite ι] [Finite κ]

theorem adm (A : Herm ι R) : d.ext.P.adm (fun i => (Y i).obj A) := by
  apply d.ext.ultra.adm
  simp only [Pi.one_apply, one_mul]
  obtain ⟨r, hr⟩ := exists_gt (algebraMap R ℝ A.delta)
  exact ⟨r, (d.laws.tendsto_vol A).eventually (ge_mem_nhds hr)⟩

def obj (A : Herm ι R) : D.C.Obj := d.ext.P.obj (d.adm A)

def app (A : Herm ι R) : d.ext.P.Link (fun i => (Y i).obj A) (d.obj A) :=
  d.ext.P.root (d.adm A)

theorem vol (A : Herm ι R) : (d.obj A).vol = algebraMap R ℝ A.delta :=
  tendsto_nhds_unique (d.ext.tendsto_vol (d.app A)) (d.laws.tendsto_vol A)

-- Transport of equations, used frequently below.
theorem pass {S T : I → C.C.Obj} {s t : D.C.Obj}
    {a b : ∀ i, S i ⟶ₒ T i} {a' b' : s ⟶ₒ t}
    (h : ∀ᶠ i in (u : Filter I), a i = b i)
    {l : d.ext.P.Link S s} {r : d.ext.P.Link T t}
    (ha : l.relHom r a a') (hb : l.relHom r b b') : a' = b' :=
  d.ext.ultra.hom_eq ha hb h

section

/-! ## Lift homogeneous operators of a given degree (for wall and marker actions) -/

abbrev Raw (Y : I → Frame R C.C) (ι : Type) [Finite ι] :=
  ∀ i (A B : Herm ι R), (Y i).obj A ⟶ₒ (Y i).obj B

def op (w : Herm ι R) (f : Raw Y ι) : GOp (d.obj (ι := ι)) d.obj :=
  .create w fun A B _ => (d.app A).map (d.app B) (fun i => f i A B)

theorem rel {w : Herm ι R} (f : Raw Y ι) {A B : Herm ι R} (h : A + w = B) :
    (d.app A).relHom (d.app B) (fun i => f i A B) ((d.op w f).run A B) := by
  rw [op, GOp.run_create _ _ h]
  rfl

theorem rel_image (w : Herm ι R) (f : Raw Y ι) (A : Herm ι R) :
    (d.app A).relCut (fun i => (f i (A - w) A).range) ((d.op w f).range A) :=
  (d.rel f (sub_add_cancel A w)).range

theorem op_one {w : Herm ι R} {f : Raw Y ι} (hw : w = 0)
    (h : ∀ A, ∀ᶠ i in (u : Filter I), f i A A = ((Y i).obj A).id) :
    d.op w f = 1 := by
  subst w
  refine GOp.ext_on rfl ?_
  intro A B e
  change A + 0 = B at e
  rw [add_zero] at e
  subst B
  rw [GOp.run_one]
  exact d.pass (h _) (d.rel f (add_zero A)) (d.app A).rel_id

theorem op_mul {x y z : Herm ι R} {f g k : Raw Y ι}
    (hz : z = x + y)
    (h : ∀ {A B E}, A + y = B → B + x = E →
      ∀ᶠ i in (u : Filter I), k i A E = f i B E ∘ₒ g i A B) :
    d.op z k = d.op x f * d.op y g := by
  rw [add_comm] at hz
  refine GOp.ext_on hz ?_
  intro A E hAE
  have hm : A + y + x = E := by rw [add_assoc, ← hz]; exact hAE
  exact d.pass (h rfl hm) (d.rel k hAE) ((d.rel f hm).comp (d.rel g rfl))

theorem op_cover {x y : Herm ι R} {f g : Raw Y ι} {A : Herm ι R}
    (h : ∀ᶠ i in (u : Filter I), (f i (A - x) A).range ⊔ (g i (A - y) A).range = ⊤) :
    (d.op x f).Cover (d.op y g) A :=
  d.ext.ultra.eq ((d.rel_image x f A).sup (d.rel_image y g A)) (d.app A).rel_top h

end

/-! ## The symmetric system

Law proofs mostly come down to applying `pass` for the equation with the
appropriate link arguments constructed in parallel to its left and right
sides. All required auxiliary width identities must be established.
-/

def sys (ι : Type) [Finite ι] : WallSys ι R D.C 1 where
  obj := d.obj
  D := {
    op p := d.op p.weight (fun i => (Y i).wall p)
    deg _ := rfl
    zero := d.op_one (map_zero _) (d.laws.zero)
    add p q := d.op_mul (map_add ..) (fun h k => d.laws.add p q h k)
  }
  vol A := by rw [one_mul]; exact d.vol A
  cover := fun _ _ h A s t hA => d.op_cover (d.laws.cover h s t A hA)

variable {A : Herm ι R} {B : Herm κ R}

theorem rel_wall (p : WallPos ι R) {A' : Herm ι R} (h : A + p.weight = A') :
    (d.app A).relHom (d.app A') (fun i => (Y i).wall p A A')
      (((d.sys ι).D p).run A A') :=
  d.rel (fun i => (Y i).wall p) h

theorem rel_single (A : Herm ι R) (a : Wall ι) (s : Thick R) :
    (d.app A).relCut (fun i => (Y i).single a s A) (((d.sys ι).D.single a s).range A) :=
  d.rel_image (WallPos.single a s).weight (fun i => (Y i).wall (WallPos.single a s)) A

def reindex (f : ι ≃ κ) (h : A.reindex f = B) : d.obj A ⟶ₒ d.obj B :=
  (d.app _).map (d.app _) (fun i => (Y i).reindex f h)

theorem rr (f : ι ≃ κ) (h : A.reindex f = B) :
    (d.app A).relHom (d.app B) (fun i => (Y i).reindex f h) (d.reindex f h) := rfl

theorem ri_id (A : Herm ι R) (h : A.reindex (.refl _) = A) :
    d.reindex (.refl _) h = (d.obj A).id :=
  d.pass (d.laws.reindex_id A h) (d.rr _ h) (d.app _).rel_id

theorem ri_trans {μ : Type} [Finite μ] {E : Herm μ R}
    (f : ι ≃ κ) (g : κ ≃ μ)
    (hf : A.reindex f = B) (hg : B.reindex g = E) (h : A.reindex (f.trans g) = E) :
    d.reindex (f.trans g) h = d.reindex g hg ∘ₒ d.reindex f hf :=
  d.pass (d.laws.reindex_trans f g hf hg h) (d.rr _ h) ((d.rr _ hg).comp (d.rr _ hf))

theorem ri_inv (f : ι ≃ κ) (h : A.reindex f = B) (h' : B.reindex f.symm = A) :
    d.reindex f.symm h' ∘ₒ d.reindex f h = (d.obj A).id := by
  have aux (g : ι ≃ ι) (hg : g = .refl _) (hh : A.reindex g = A) :
      d.reindex g hh = (d.obj A).id := by subst g; exact d.ri_id ..
  rw [← d.ri_trans f f.symm h h' (by rw [f.self_trans_symm]; rfl)]
  exact aux _ f.self_trans_symm _

theorem ri_bijective (f : ι ≃ κ) (h : A.reindex f = B) :
    Function.Bijective (d.reindex f h) := by
  have h' : B.reindex f.symm = A := by
    rw [← h]
    change A.reindex (f.trans f.symm) = A
    rw [f.self_trans_symm]
    rfl
  exact Function.bijective_iff_has_inverse.mpr
    ⟨d.reindex f.symm h',
      fun x => DFunLike.congr_fun (d.ri_inv f h h') x,
      fun x => DFunLike.congr_fun (d.ri_inv f.symm h' h) x⟩

def sym : SymWall R D.C 1 where
  sys := d.sys
  reindex f := fun h => ⟨d.reindex f h, d.ri_bijective f h⟩
  reindex_id := d.ri_id
  reindex_trans f g := fun hf hg h => d.ri_trans f g hf hg h
  reindex_nat f p _ _ B B' h h' ha := by
    have hb : B + (p.pad f.toEmbedding).weight = B' := by
      rw [WallPos.weight_pad, ← h, ← h', ← Herm.pad_equiv, ← Herm.pad_add, ha,
        Herm.pad_equiv]
    exact d.pass (d.laws.reindex_nat f p h h' ha)
      ((d.rr f h').comp (d.rel_wall p ha)) ((d.rel_wall _ hb).comp (d.rr f h))

/-! ## Producing the tensor isomorphisms

The lifted structure arrow is bijective provided source and target at
the limit have the same volume, and the arrow is eventually surjective
if this volume is nonzero. Thus we have splitting isomorphisms (inverted
direction; we have a lift relation for their inverses, i.e., joins).
-/

section

variable {S T : I → C.C.Obj} {s t : D.C.Obj}
variable (l : d.ext.P.Link S s) (r : d.ext.P.Link T t)
variable (f : ∀ i, S i ⟶ₒ T i)

structure Match (s t : D.C.Obj) : Prop where
  vol : s.vol = t.vol
  surjective : t.vol ≠ 0 → ∀ᶠ i in (u : Filter I), Function.Surjective (f i)

variable (h : Match (u := u) f s t)

include h in
theorem bijective : Function.Bijective (l.map r f) := by
  suffices (l.map r f).rk = t.vol from
    ⟨Hom.rk_eq_src.mp (this.trans h.vol.symm), Hom.rk_eq_tgt.mp this⟩
  by_cases ht : t.vol = 0
  · exact le_antisymm (Hom.rk_le_tgt _) (ht.trans_le (Hom.rk_nonneg _))
  · exact Hom.rk_of_surjective (d.ext.ultra.surjective (l.rel_map r f) (h.surjective ht))

def splitOf : t ≅ₒ s :=
  (⟨_, d.bijective l r f h⟩ : s ≅ₒ t).symm

theorem rel_splitOf :
    l.relHom r f (d.splitOf l r f h).symm.hom := by
  rw [splitOf, Iso.symm_symm]
  rfl

end

variable {S : Herm (ι ⊕ κ) R}

theorem join_match (h : A.block B = S) :
    Match (u := u) (fun i => (Y i).join h) (d.obj A ⊗ₒ d.obj B) (d.obj S) where
  vol := by rw [TensorVol.vol_tens, d.vol, d.vol, d.vol, ← h, Herm.delta_block, map_mul]
  surjective hv := by
    have pd : S.PD := by
      by_contra hn
      exact hv (by rw [d.vol, Herm.delta_of_not hn, map_zero])
    rw [← h, Herm.pd_block_iff] at pd
    exact d.laws.join_surjective h pd.1 pd.2

def split (h : A.block B = S) : d.obj S ≅ₒ d.obj A ⊗ₒ d.obj B :=
  d.splitOf ((d.app A).tens (d.app B)) (d.app S) _ (d.join_match h)

theorem rj (h : A.block B = S) :
    ((d.app A).tens (d.app B)).relHom (d.app S) (fun i => (Y i).join h) (d.split h).symm.hom :=
  d.rel_splitOf ..

theorem one_match :
    Match (u := u) (fun i => (Y i).one) D.C.unit (d.obj (0 : Herm Empty R)) where
  vol := by
    have h : (0 : Herm Empty R).PD := Herm.pd_iff_quad.mpr fun _ hv =>
      (hv (Subsingleton.elim ..)).elim
    rw [TensorVol.vol_unit, d.vol, h.delta, Herm.det_eq, Matrix.det_isEmpty, map_one]
  surjective _ := d.laws.one_surjective

def unit : d.obj (0 : Herm Empty R) ≅ₒ D.C.unit :=
  d.splitOf d.ext.P.unitLink (d.app _) _ d.one_match

theorem ru : d.ext.P.unitLink.relHom (d.app _) (fun i => (Y i).one) d.unit.symm.hom :=
  d.rel_splitOf ..

/-! ## The tensor system, inverting transported join laws -/

def wall : TensorWall R D.C where
  toSymWall := d.sym
  unit := d.unit
  split := d.split
  split_nat p q _ _ _ _ S S' h h' ha hb := by
    have hs : S + (p.pad .inl + q.pad .inr).weight = S' := by
      rw [map_add, WallPos.weight_pad, WallPos.weight_pad, ← Herm.block_eq_pad_add_pad,
        ← h, Herm.block_add_block, ha, hb, h']
    exact (invertSquare ..).mpr (d.pass (d.laws.join_nat p q h h' ha hb)
      ((d.rel_wall _ hs).comp (d.rj h))
      ((d.rj h').comp ((d.rel_wall p ha).tens (d.rel_wall q hb))))
  split_reindex f g := fun h h' ha hb hs =>
    (invertSquare ..).mpr (d.pass (d.laws.join_reindex f g h h' ha hb hs)
      ((d.rr _ hs).comp (d.rj h))
      ((d.rj h').comp ((d.rr f ha).tens (d.rr g hb))))
  assoc h₁ h₂ hl ht he :=
    (invertAssoc ..).mpr (d.pass (d.laws.assoc h₁ h₂ hl ht he)
      ((d.rr _ he).comp ((d.rj hl).comp ((d.rj h₁).tens (d.app _).rel_id)))
      ((d.rj ht).comp (((d.app _).rel_id.tens (d.rj h₂)).comp
        ((d.app _).rel_assoc (d.app _) (d.app _)).hom)))
  braid h h' he :=
    (invertSquare ..).mpr (d.pass (d.laws.braid h h' he)
      ((d.rr _ he).comp (d.rj h))
      ((d.rj h').comp ((d.app _).rel_braid (d.app _)).hom))
  unitLeft h he :=
    (invertUnitLeft ..).mpr (d.pass (d.laws.unitLeft h he)
      ((d.rr _ he).comp ((d.rj h).comp (d.ru.tens (d.app _).rel_id)))
      (d.app _).rel_unitLeft.hom)
  unitRight h he :=
    (invertUnitRight ..).mpr (d.pass (d.laws.unitRight h he)
      ((d.rr _ he).comp ((d.rj h).comp ((d.app _).rel_id.tens d.ru)))
      (d.app _).rel_unitRight.hom)

def lift : Lift d.ext Y d.wall where
  app := d.app
  rel_wall p := fun h => d.rel_wall p h
  rel_reindex f := fun h => d.rr f h
  rel_join h := d.rj h
  rel_one := d.ru

theorem triangle (ht : ApproxTriangle u Y) : d.wall.Triangle := by
  intro j s t h₁ h₂ h₃ h₄
  have h := ht j s t h₁ h₂ h₃ h₄
  constructor
  · exact d.ext.ultra.le (d.rel_single ..) ((d.rel_single ..).sup (d.rel_single ..))
      (h.mono fun _ p => p.1)
  · exact d.ext.ultra.le (d.rel_single ..) ((d.rel_single ..).sup (d.rel_single ..))
      (h.mono fun _ p => p.2)

/-! ## Realizing marker data -/

variable {M : MarkAlg} (m : ∀ i, (Y i).Mark M)

def markOp (a : M.Lbl ι) : GOp (d.obj (ι := ι)) d.obj :=
  d.op (a.wt.cast R) (fun i => (m i).act a)

theorem rm (a : M.Lbl ι) {B : Herm ι R} (h : A + a.wt.cast R = B) :
    (d.app A).relHom (d.app B) (fun i => (m i).act a A B) ((d.markOp m a).run A B) :=
  d.rel _ h

theorem markOff (a : M.Lbl ι) {B : Herm ι R} (h : A + a.wt.cast R ≠ B) :
    (d.markOp m a).run A B = 0 :=
  GOp.off _ h

variable {m} (hm : MarkApproach u Y C.scalars m)

include hm in
theorem markCommutes (a : M.Lbl ι) (p : WallPos ι R) :
    Commute (d.markOp m a) ((d.sys ι).D p) := by
  refine GOp.ext_on (add_comm ..) ?_
  intro A B' hp
  change A + (p.weight + a.wt.cast R) = B' at hp
  rw [← add_assoc] at hp
  have hq : A + a.wt.cast R + p.weight = B' := by rwa [add_right_comm]
  exact d.pass (hm.commutes a p rfl hp rfl)
    ((d.rm m a hp).comp (d.rel_wall p rfl)) ((d.rel_wall p hq).comp (d.rm m a rfl))

def markAct : MarkerAct M (Herm.castAdd R) (d.obj (ι := ι)) where
  op := d.markOp m
  deg _ := rfl
  one := d.op_one (by rw [MarkAlg.Lbl.wt_one, Herm.cast_zero]) hm.one
  mul a b := d.op_mul (by rw [MarkAlg.Lbl.wt_mul, Herm.cast_add]) (fun h k => hm.mul a b h k)
  add {a b c} h A B := by
    by_cases ha : A + a.wt.cast R = B
    · exact d.pass (hm.add h ha) (d.rm m c (h.2.1 ▸ ha))
        ((d.rm m a ha).add (d.rm m b (h.1 ▸ ha)))
    · rw [d.markOff m a ha, d.markOff m b (h.1 ▸ ha), d.markOff m c (h.2.1 ▸ ha), add_zero]

def mark : d.wall.Mark M D.scalars where
  act := d.markAct hm
  linear _ := fun r A => d.pass (hm.linear r A)
    (d.rm m (M.scalar _ r) (by rw [MarkAlg.Lbl.wt_scalar, Herm.cast_zero, add_zero]))
    (d.ext.rel_scalar _ r)
  commutes _ := d.markCommutes hm
  cover _ := fun h A hA => d.op_cover (hm.cover h A hA)
  reindex_nat f a _ _ B B' h h' ha := by
    have hb : B + (a.pad f.toEmbedding).wt.cast R = B' := by
      rw [MarkAlg.Lbl.wt_pad, Herm.cast_pad, ← h, ← h', ← Herm.pad_equiv, ← Herm.pad_add,
        ha, Herm.pad_equiv]
    exact d.pass (hm.reindex_nat f a h h' ha)
      ((d.rr f h').comp (d.rm m a ha)) ((d.rm m _ hb).comp (d.rr f h))
  split_nat a b _ _ _ _ S S' h h' ha hb := by
    have hs : S + (a.pad .inl * b.pad .inr).wt.cast R = S' := by
      rw [MarkAlg.Lbl.wt_mul, MarkAlg.Lbl.wt_pad, MarkAlg.Lbl.wt_pad,
        ← Herm.block_eq_pad_add_pad, Herm.cast_block, ← h, Herm.block_add_block, ha, hb, h']
    exact (invertSquare ..).mpr (d.pass (hm.join_nat a b h h' ha hb)
      ((d.rm m _ hs).comp (d.rj h))
      ((d.rj h').comp ((d.rm m a ha).tens (d.rm m b hb))))

end LimData

/-- Realize an approximate tensor wall system in an ultraproduct extension. -/
public theorem realize (h : Approach u Y) :
    ∃ W : TensorWall R D.C, Nonempty (Lift e Y W) ∧
      (ApproxTriangle u Y → W.Triangle) ∧
      ∀ {M : MarkAlg} {m : ∀ i, (Y i).Mark M},
        MarkApproach u Y C.scalars m → Nonempty (W.Mark M D.scalars) := by
  let d : LimData u C D Y := ⟨e, h⟩
  exact ⟨d.wall, ⟨d.lift⟩, d.triangle, fun hm => ⟨d.mark hm⟩⟩

public theorem realizeFill : RealizeGap where
  realize e := fun h ht => fun hm => by
    obtain ⟨W, _, t, m⟩ := realize e h
    exact ⟨W, t ht, m hm⟩

end OAI.NumberTheory.BSD.TensorWall

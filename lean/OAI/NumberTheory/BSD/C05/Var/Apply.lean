module

public import OAI.NumberTheory.BSD.C05.DSys.Defs
public import OAI.NumberTheory.BSD.C05.Var.Monomial
public import OAI.NumberTheory.BSD.C05.Var.Variation
import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.C04.Face.Basis
import OAI.NumberTheory.BSD.C04.Herm.RankOne

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

private theorem hinge_aux {ι : Type} [Finite ι] (F : Face ι ℝ)
    (A : Herm ι ℝ) (v : ι → ℝ) (r : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ a b : ℝ, ∀ t : ℝ, m * F.cap (A + t • (r • Herm.outer v)) =
      max (a + t*b) 0 := by
  let := Fintype.ofFinite ι
  let m' := m * (F.b / Face.gramDet (F.tangent ℝ))
  have hm' : 0 ≤ m' := mul_nonneg hm F.coeff_pos.le
  simp only [Face.cap, ← mul_assoc, ← mul_smul, Face.eff_add,
    Face.eff_smul, Face.eff_outer]
  by_cases hz : (F.tangent ℝ).mulVec v = 0
  · refine ⟨m' * (F.eff A).delta, 0, fun t => ?_⟩
    rw [hz, Herm.outer_zero, smul_zero, add_zero, mul_zero, add_zero,
      max_eq_left (mul_nonneg hm' (Herm.delta_nonneg _))]
  obtain ⟨a,c,hc,h⟩ := (F.eff A).exists_delta_add_outer hz
  refine ⟨m'*c*a, m'*c*r, fun t => ?_⟩
  rw [h, ← mul_assoc, mul_max_of_nonneg _ _ (mul_nonneg hm' hc),
    mul_zero, mul_add, mul_left_comm (m'*c) t r]

variable {ι : Bool → Type} [∀ b, Finite (ι b)]

theorem DFace.width_hinge_cap (f : DFace ι) : DWidth.Hinge f.cap := by
  rintro A _ ⟨b,v,r,_,rfl⟩
  obtain ⟨a,z,h⟩ := hinge_aux (f b) (A b) v r ((f (!b)).cap_nonneg (A (!b)))
  have e (W) : f.cap W = (f (!b)).cap (W (!b)) * (f b).cap (W b) := by
    cases b
    · exact mul_comm _ _
    · rfl
  refine ⟨a,z, fun t => ?_⟩
  rw [e, Pi.add_apply, Pi.smul_apply,
    DWidth.single_ne (by cases b <;> decide), smul_zero, _root_.add_zero,
    Pi.add_apply, Pi.smul_apply, DWidth.single_same, h]

open Term

variable {M : MarkAlg} {C : Stage} [C.Tensor]
theorem DSys.hinge {k : C.Scalars Kalg} (W : DSys M C k) (f : DFace ι) :
    DWidth.Hinge (fun A => ((W.d _).obj (vx f A)).vol) := by
  convert f.width_hinge_cap using 1
  exact funext (W.vol _ ⟨f,trivial⟩)

namespace Term

variable [C.TensorFlat] {k : C.KLin Kalg} {W : DSys M C k.toScalars}
variable {X Y : Bundle W.d} {s : Scope} {σ : Site} {f : DFace σ.ax}

theorem Bundle.Good.reg (hX : X.Good s) (σ) : (hX.diag σ).Reg k.toScalars :=
  hX.reg_at (W.reg _)

theorem Arrow.reg_ker {a : X.Map Y} (h : Arrow s a) (σ) :
    (h.diag σ).ker.sub.Reg k.toScalars :=
  h.reg_ker_at (W.reg _)

namespace PP

variable {U : X.Cut} (hu : PP s U) (hf : σ.OK s f)
include hu hf

theorem continuous_len : Continuous (fun A => len (U ⟨σ,vx f A⟩)) :=
  hu.continuous_len_at (W.reg _) hf

theorem monotone_len : Monotone (fun A => len (U ⟨σ,vx f A⟩)) :=
  hu.monotone_len_at (W.reg _) hf

theorem diff_len (A) :
    DifferentiableWithinAt ℝ (fun D => len (U ⟨σ,vx f D⟩)) (Set.Iic A) A :=
  hu.diff_Iic_at (W.reg _) hf A

end PP

/-- Realize length formula from monomial image on an arrow kernel. -/
theorem Arrow.exists_ker_mono {a : X.Map Y} (h : Arrow s a)
    (w : DWall (idx s)) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ V : X.Cut, PP s V ∧ V ≤ a.ker ∧ ∀ z : World, z.Valid s →
      len (V z) =
        ((n:ℝ)+1) * len (a.ker ((shiftWidth ((-((n:ℝ)*t)) • w.cost)).world z)) -
        n * len (a.ker ((shiftWidth ((-(((n:ℝ)+1)*t)) • w.cost)).world z)) :=
  h.ker.exists_mono (fun σ => (h.reg_ker σ).pencil) w ht n

section Inj

variable [C.Strict] {w w' : DWall σ.ax} {t : ℝ} {A B : DWidth σ.ax} {n : ℕ}

theorem Bundle.Good.monoRow_injective (hX : X.Good s)
    (hf : σ.OK s f)
    (hv : DWidth.Hinge (fun A => (X.obj ⟨σ,vx f A⟩).vol))
    (h : w.Alt w') (ht : 0 < t) (he : A + ((n:ℝ)*t) • w.cost = B)
    (hg : ((n:ℝ)+1) * (X.obj ⟨σ,vx f A⟩).vol ≤ (X.obj ⟨σ,vx f B⟩).vol) :
    Function.Injective (X.monoRow σ (vx f A) (vx f B) w w' t n) := by
  rw [hX.monoRow_diag hf h ht.le he]
  have hp := (hX.reg σ).pencil
  have hr : (t • w.cost).Ray := by
    apply DWidth.Ray.smul _ ht.le
    exact ⟨w.1, w.2.col.vec ℝ, 1, zero_le_one, by rw [one_smul, ← Col.sq_eq, Wall.sq_col]; rfl⟩
  apply hp.monoRow_injective _ h ht (sub_add_cancel _ _) he
  rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with e|hn
  · rw [← e, zero_mul]
  apply mul_eq_zero_of_right
  rcases lt_or_ge 0 (X.obj ⟨σ,vx f A⟩).vol with h₀|h₀
  · apply hv.pred_zero hr hn h₀
    rwa [← mul_smul, he]
  · exact le_antisymm (((hp.profile ⟨f,hf⟩).mono (sub_le_self A hr.nonneg)).trans h₀)
      (Obj.vol_nonneg _)

theorem Lane.monoRow_injective [C.TensorVol] (L : Lane C s)
    (hf : σ.OK s f)
    (h : w.Alt w') (ht : 0 < t) (he : A + ((n:ℝ)*t) • w.cost = B)
    (hg : ((n:ℝ)+1) * ((L.bundle W.d).obj ⟨σ,vx f A⟩).vol ≤
      ((L.bundle W.d).obj ⟨σ,vx f B⟩).vol) :
    Function.Injective ((L.bundle W.d).monoRow σ (vx f A) (vx f B) w w' t n) :=
  (L.good W.d).monoRow_injective hf
    (Bundle.atom_hinge W.hinge hf L.coeff (offset_shift L.offset)) h ht he hg

end Inj

end Term

end OAI.NumberTheory.BSD.C05

/-! ## Coordinate splits -/

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR Term

variable {ι κ ν : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]

namespace DEquiv

variable (e : DEquiv (DSum ι κ) ν)

variable [∀ b, Finite (ν b)]

theorem extension_eq {x : Vtx ι} {y : Vtx κ} {z : Vtx ν} :
    (Extension.split e.toInc y).vtx x = z ↔ e.VSplit x y z := by
  rw [Extension.split_vtx]
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · intro k
    exact FVtx.ext (Subtype.ext k.1.symm) k.2.symm

end DEquiv

variable {M : MarkAlg} {C : Stage} [C.Tensor] {k : C.Scalars Kalg}

namespace DSys

variable [∀ b, Finite (ν b)]
variable (W : DSys M C k) (e : DEquiv (DSum ι κ) ν)

open Classical in
def splitPush (x y z) : (W.d ι).obj x ⊗ₒ (W.d κ).obj y ⟶ₒ (W.d ν).obj z :=
  if h : e.VSplit x y z then (W.split e h).symm.hom else 0

theorem splitPush_eq {x y z} (h : e.VSplit x y z) :
    W.splitPush e x y z = (W.split e h).symm.hom := dite_eq_left h

private theorem splitPush_nat {x y z x' y' z'}
    (h : (Extension.split e.toInc y).vtx x = z) (h' : (Extension.split e.toInc y').vtx x' = z')
    {a b c} (hj : c = e.toIso.joinLbl a b) (ha hb hc) :
    W.splitPush e x' y' z' ∘ₒ (W.d ι).map a ha ⊗ₕ (W.d κ).map b hb =
      (W.d ν).map c hc ∘ₒ W.splitPush e x y z := by
  rw [splitPush_eq W e (e.extension_eq.mp h'), splitPush_eq W e (e.extension_eq.mp h)]
  exact Sq.vinv (Sq.mk (W.split_nat e _ _ hj ha hb hc)) |>.w

/-- Split a bundle by the right factor at `y`. -/
@[implicit_reducible] def splitJoin (y : Vtx κ) : Join W.d ι ν where
  toExtension := Extension.split e.toInc y
  right := (W.d κ).obj y
  push x z := W.splitPush e x y z
  bij h := by rw [W.splitPush_eq e (e.extension_eq.mp h)]; exact Iso.bijective _
  nat h h' p ha hc := by
    rw [← (W.d κ).map_one y]
    refine W.splitPush_nat e h h' ?_ ha _ hc
    rw [DIso.joinLbl_one_right, FLbl.lift_ofWalls, e.toIso_left_eq]
    rfl

theorem split_compatible {y y'} {a b c}
    (hj : c = e.toIso.joinLbl a b) (hb : Edge y b y') :
    (W.splitJoin e y).Compatible (W.splitJoin e y') ((W.d κ).map b hb) a c := by
  intro _ _ _ _ h h' ha hc
  rw [groundAct_of_edge W.d ha, groundAct_of_edge W.d hc]
  exact W.splitPush_nat e h h' hj ha hb hc

end DSys

namespace Term

structure Split (s : Scope) (σ τ : Site) (e : DEquiv (DSum σ.ax κ) τ.ax)
    (x : Vtx σ.ax) (y : Vtx κ) (z : Vtx τ.ax) : Prop where
  ok : σ.OK s x.face.val
  align : Align s σ τ e.toInc.left
  v : e.VSplit x y z

variable {W : DSys M C k}
variable {s : Scope} {σ τ : Site} {e : DEquiv (DSum σ.ax κ) τ.ax}
variable {x x' : Vtx σ.ax} {y y' : Vtx κ} {z z' : Vtx τ.ax}

theorem Split.runs (h : Split s σ τ e x y z) (W : DSys M C k) :
    Runs s σ τ (W.splitJoin e y) x z :=
  ⟨h.ok,h.align,e.extension_eq.mpr h.v⟩

theorem Split.ok' (h : Split s σ τ e x y z) : τ.OK s z.face.val := by
  rw [← e.extension_eq.mpr h.v]
  exact h.align.ok h.ok

variable {X Y : Bundle W.d}

namespace Bundle.Good
variable (hX : X.Good s)

/-- Split isomorphism (towards the larger site). -/
def split (h : Split s σ τ e x y z) :
    (X.obj ⟨σ,x⟩ ⊗ₒ (W.d κ).obj y) ≅ₒ X.obj ⟨τ,z⟩ :=
  hX.joinIso (h.runs W)

theorem split_nat (h : Split s σ τ e x y z) (h' : Split s σ τ e x' y' z')
    {a b c} (hj : c = e.toIso.joinLbl a b)
    (ha : Edge x a x') (hb : Edge y b y') :
    (hX.split h').hom ∘ₒ X.act σ x x' a ⊗ₕ (W.d κ).map b hb =
      X.act τ z z' c ∘ₒ (hX.split h).hom := by
  refine hX.compat (W.split_compatible e hj hb) (h.runs W) (h'.runs W) ha ?_
  constructor
  · change z.face.val ≤ z'.face.val
    rw [h.v.1, h'.v.1]
    exact e.toIso.joinFace_mono ha.1 hb.1
  · rw [hj, h.v.2, h'.v.2, DIso.deg_joinLbl, ← DIso.joinWidth_add, ha.2, hb.2]

theorem split_left (h : Split s σ τ e x y z) (h' : Split s σ τ e x' y z')
    {a} (ha : Edge x a x') :
    (hX.split h').hom ∘ₒ X.act σ x x' a ⊗ₕ ((W.d κ).obj y).id =
      X.act τ z z' (a.lift e.toInc.left.toEmb) ∘ₒ (hX.split h).hom := by
  rw [← (W.d κ).map_one y]
  exact hX.split_nat h h' (by rw [DIso.joinLbl_one_right, e.toIso_left_eq]) ha _

theorem split_right (h : Split s σ τ e x y z) (h' : Split s σ τ e x y' z')
    {b} (hb : Edge y b y') :
    (hX.split h').hom ∘ₒ (X.obj ⟨σ,x⟩).id ⊗ₕ (W.d κ).map b hb =
      X.act τ z z' (b.lift e.toInc.right.toEmb) ∘ₒ (hX.split h).hom := by
  rw [← hX.act_one]
  exact hX.split_nat h h' (by rw [DIso.joinLbl_one_left, e.toIso_right_eq]) (Edge.one x) hb

include hX in
@[elab_without_expected_type]
theorem vol_split [C.TensorVol] (h : Split s σ τ e x y z) :
    (X.obj ⟨τ,z⟩).vol = (X.obj ⟨σ,x⟩).vol * y.face.val.cap y.width := by
  rw [← (hX.split h).vol_eq, TensorVol.vol_tens, ← W.vol κ y.face]
  rfl

end Bundle.Good

theorem Arrow.split {a : X.Map Y} (ha : Arrow s a) (h : Split s σ τ e x y z) :
    a ⟨τ,z⟩ ∘ₒ (ha.src.split h).hom =
      (ha.tgt.split h).hom ∘ₒ a ⟨σ,x⟩ ⊗ₕ Obj.id _ :=
  ha.join (h.runs W)

namespace PP

variable [C.TensorFlat] {U : X.Cut} (hu : PP s U)

theorem split (h : Split s σ τ e x y z) :
    (hu.good.split h).hom.map (((W.d κ).obj y).tensRight.cut (U ⟨σ,x⟩)) = U ⟨τ,z⟩ :=
  hu.join (h.runs W)

include hu in
@[elab_without_expected_type]
theorem len_split [C.TensorVol] (h : Split s σ τ e x y z) :
    len (U ⟨τ,z⟩) = len (U ⟨σ,x⟩) * y.face.val.cap y.width := by
  rw [hu.len_join (h.runs W), ← W.vol κ y.face]
  rfl

end PP

section Sum

variable {p : ∀ b, Ax b → Option (DSum σ.ax κ b)}
variable (ha : Align s σ (Site.mk (DSum σ.ax κ) p) DInc.inl)
variable {f : DFace σ.ax} (hf : σ.OK s f) (g : DFace κ)

include ha hf

theorem split_block (A : DWidth σ.ax) (B : DWidth κ) :
    Split s σ (Site.mk (DSum σ.ax κ) p) (.refl _) (vx f A) (vx g B) (vx (f.block g) (A.block B)) :=
  ⟨hf,ha,rfl,(DIso.id_joinWidth A B).symm⟩

theorem Align.ok_block : (Site.mk (DSum σ.ax κ) p).OK s (f.block g) :=
  (split_block ha hf g 0 0).ok'

end Sum

private theorem equiv_join (W : DSys M C k)
    [C.TensorVol] (d : DEquiv σ.ax τ.ax) (ha : Align s σ τ d.toInc)
    (hx : σ.OK s x.face.val) (hz : z = x.carry d.toInc) :
    ∃ J : Join W.d σ.ax τ.ax, Runs s σ τ J x z ∧ J.right.vol = 1 := by
  subst z
  let ν := DPure Empty
  let y : Vtx ν := vx ⊥ 0
  let i : DEquiv (DSum σ.ax ν) τ.ax :=
    fun b => (Equiv.sumEmpty _ Empty).trans (d b)
  have h : Split s σ τ i x y (x.carry d.toInc) := by
    refine ⟨hx,ha,?_,?_⟩
    · rw [show y.face.val = ⊥ from rfl, DIso.joinFace_bot, i.toIso_left_eq]
      rfl
    · rw [show y.width = 0 from rfl, DIso.joinWidth_zero, i.toIso_left_eq]
      rfl
  exact ⟨_,h.runs W,(W.unit y).vol_eq.trans TensorVol.vol_unit⟩

theorem PP.len_equiv [C.TensorFlat] [C.TensorVol] {U : X.Cut} (hu : PP s U)
    (d : DEquiv σ.ax τ.ax) (ha : Align s σ τ d.toInc)
    (hx : σ.OK s x.face.val) (hz : z = x.carry d.toInc) :
    len (U ⟨τ,z⟩) = len (U ⟨σ,x⟩) := by
  obtain ⟨_,h,hv⟩ := equiv_join W d ha hx hz
  rw [hu.len_join h, hv, mul_one]

end Term
end OAI.NumberTheory.BSD.C05

/-! ## Extension formula (capacity input on the right-hand factor) -/

namespace OAI.NumberTheory.BSD.C05.Term.PP

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped Matrix

variable {M : MarkAlg} {C : Stage} [C.Tensor] [C.TensorVol] [C.TensorFlat]
variable {k : C.KLin Kalg} {W : DSys M C k.toScalars}
variable {s : Scope} {σ : Site} {κ : Bool → Type} [∀ b, Finite (κ b)]
variable {X : Bundle W.d} {U : X.Cut} (hu : PP s U)
variable {p : ∀ b, Ax b → Option (DSum σ.ax κ b)}
variable (ha : Align s σ (Site.mk (DSum σ.ax κ) p) .inl)
variable {f : DFace σ.ax} (hf : σ.OK s f) {g : DFace κ}

include hu ha hf

theorem switch :
    DWidth.Switch
      (fun T => len (U ⟨Site.mk (DSum σ.ax κ) p,vx (f.block g) T⟩))
      (fun A => len (U ⟨σ,vx f A⟩))
      g.cap where
  nonneg _ := Cut.len_nonneg _
  mono := hu.monotone_len (ha.ok_block hf g)
  split A B := hu.len_split (split_block ha hf g A B)
  switch h _ hs := hu.switch_at (W.reg _) W.hinge (ha.ok_block hf g) h
    fun Y hy => hs _ (fun A => (Y.obj ⟨σ,vx f A⟩).vol)
      (fun A B => hy.vol_split (split_block ha hf g A B))

theorem len_point {m : ℝ} (hg : ∀ B, g.cap B = m)
    (A : DWidth σ.ax) (P : DCols σ.ax κ) (B : DWidth κ) :
    len (U ⟨Site.mk (DSum σ.ax κ) p,vx (f.block g) (A.fromBlocks P B)⟩) =
      m * len (U ⟨σ,vx f A⟩) :=
  (hu.switch ha hf (g := g)).point (hu.continuous_len hf) hg A P B

theorem len_direction {m : ℝ} {b : Bool} {u : κ b → ℝ} [Fintype (κ b)]
    (hunit : u ⬝ᵥ u = 1)
    (hg : ∀ B, g.cap B = m * max ((B b).quad u) 0)
    (A : DWidth σ.ax) (P : DCols σ.ax κ) (B : DWidth κ)
    {t} (hb : (B b).quad u = t) :
    len (U ⟨Site.mk (DSum σ.ax κ) p,vx (f.block g) (A.fromBlocks P B)⟩) =
      m * (if 0 < t then t * len (U ⟨σ,vx f
        (A - DWidth.single b (t⁻¹ • Herm.outer (P b *ᵥ u)))⟩) else 0) :=
  (hu.switch ha hf (g := g)).curve hunit hg (hu.continuous_len hf) A P B hb

end OAI.NumberTheory.BSD.C05.Term.PP

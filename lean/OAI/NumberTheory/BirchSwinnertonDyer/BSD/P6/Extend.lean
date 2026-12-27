module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Extension by a spectator idempotent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C} {I : Type*}

namespace PBase

/-- The support can be extended, multiplying by a spectator idempotent. -/
structure CanExtend (b c : PBase W I) (p : I → End W) : Prop where
  can : b.CanReindex c id
  comm : ∀ i, ∀ x ∈ b.S i, Commute x (p i)
  supp : ∀ i, p i ∈ c.S i
  weight : Weight c.u (fun _ => 0) p
  idem : ∀ i, p i * p i = p i

variable {b c d : PBase W I} {p q : I → End W}

theorem CanExtend.one (h : b.CanReindex c id) : b.CanExtend c 1 where
  can := h
  comm _ x _ := Commute.one_right x
  supp _ := one_mem _
  weight := ScaledWeight.id
  idem _ := one_mul _

theorem CanExtend.trans (h : b.CanExtend c p) (k : c.CanExtend d q) :
    b.CanExtend d (fun i => p i * q i) where
  can := h.can.trans k.can
  comm i x hx := (h.comm i x hx).mul_right (k.comm _ _ (h.can.supp i hx))
  supp i := mul_mem (k.can.supp i (h.supp i)) (k.supp i)
  weight := ((h.weight.mono k.can.param).mul k.weight).of_le (fun _ => (zero_add _).le)
  idem i := by
    have he := k.comm i _ (h.supp i)
    rw [mul_assoc, he.symm.left_comm, k.idem, ← mul_assoc, h.idem]

end PBase

namespace PMatrix

variable {x y z : I → RList}

/-- Multiply entries on the right. -/
def right {R : Type*} [Mul R] (F : PMatrix R y x) (p : I → R) : PMatrix R y x :=
  of fun i r c => F i r c * p i

@[simp] theorem right_apply {R : Type*} [Mul R] (F : PMatrix R y x) (p : I → R) (i r c) :
    F.right p i r c = F i r c * p i := rfl

section
variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  {F : PMatrix R y x} {G : PMatrix R z y} {p : I → R}

theorem CanMul.right (h : G.CanMul F) (p : I → R) :
    G * F.right p = (G * F).right p := by
  ext i r c
  simp only [mul_apply, right_apply, ← mul_assoc]
  exact ((h.hasSum i r c).mul_right _).tsum_eq

theorem CanMul.right_mul (h : G.CanMul F)
    (hc : ∀ i r c, Commute (F i r c) (p i)) :
    G.right p * F = (G * F).right p := by
  rw [← h.right]; ext i r c
  simp [mul_apply, mul_assoc, (hc i _ c).eq]

theorem CanMul.mul_right (h : G.CanMul F)
    (hc : ∀ i r c, Commute (F i r c) (p i)) (hp : ∀ i, p i * p i = p i) :
    G.right p * F.right p = (G * F).right p := by
  rw [← h.right]; ext i r c
  simp [mul_apply, mul_assoc, fun r => (hc i r c).symm.left_comm (p i), hp]

end

/-- Multiply entries on the right by static coefficients. -/
abbrev rightConst (F : PMatrix (End (Formal.of W)) y x) (p : I → End W) :=
  F.right fun i => Formal.constRingHom W (p i)

omit [CostCat C] [Linear ℝ C] in
theorem right_const (F : PMatrix (End W) y x) (p : I → End W) :
    (F.right p).const = F.const.rightConst p :=
  ext fun _ _ _ => map_mul _ _ _

variable {F : PMatrix (End (Formal.of W)) y x} {b c : PBase W I} {p : I → End W}

theorem Supported.comm_right (hf : F.Supported b) (hp : b.CanExtend c p)
    (i r j) :
    Commute (F i r j) (Formal.constRingHom W (p i)) := by
  apply Formal.commute_of_coeff
  rintro n (_ | m)
  · exact hp.comm _ _ (hf i r j n)
  · exact Commute.zero_right _

theorem Supported.extend (hf : F.Supported b) (hp : b.CanExtend c p) :
    (F.rightConst p).Supported c :=
  fun i r j => mul_mem
    (Formal.support_mono (hp.can.supp i) (hf i r j))
    ((Formal.const_mem_support _).2 (hp.supp _))

variable {a : ℝ} {d : PCoord y x → ℝ}

/-- Tame static right multiplier. -/
theorem Bound.rightConst {K : ℝ} (hf : F.Bound b a d K)
    (hp : Weight b.u (fun _ => 0) p) :
    (F.rightConst p).Bound b a d K := by
  apply PMWeight.of_test
  intro J u r hr q hq hn
  have H := ((hf.pm.reindex r).mono hr).test hq hn
  have P := (hp.reindex (fun j => (r j).i)).mono (((PCoord.poly_i b.u).comp r).mono hr)
  exact ((P.comp H).of_le (fun _ => (zero_add _).le)).congr
    (fun _ => (moment_const_comp ..).symm)

theorem Decay.extend (hf : F.Decay b a d) (hd : ∀ e, 0 ≤ d e)
    (hp : b.CanExtend c p) :
    (F.rightConst p).Decay c a d := by
  have h : F.Decay c a d := hf.reindex hd hp.can
  obtain ⟨K,hK,ha,h⟩ := h
  exact ⟨K,hK,ha,h.rightConst hp.weight⟩

theorem Delay.extend (hf : F.Delay b a) (hp : b.CanExtend c p) :
    (F.rightConst p).Delay c a :=
  hf.decay.extend (drop_nonneg _) hp

theorem Good.extend (hf : F.Good b) (hp : b.CanExtend c p) :
    (F.rightConst p).Good c := by
  obtain ⟨a,ha⟩ := hf.bounded
  exact ⟨(hf.reindex hp.can).source, (hf.reindex hp.can).target,
    hf.supported.extend hp, a, ha.extend hp⟩

theorem Good.extend_mul [CostLinear ℝ C] {G : PMatrix (End (Formal.of W)) z y}
    (hg : G.Good b) (hf : F.Good b) (hp : b.CanExtend c p) :
    G.rightConst p * F.rightConst p = (G * F).rightConst p :=
  (hg.canMul hf).mul_right (hf.supported.comm_right hp) (fun i => by rw [← map_mul, hp.idem])

omit [CostCat C] [Linear ℝ C] in
theorem const_injective :
    Function.Injective (fun F : PMatrix (End W) y x => F.const) :=
  fun _ _ h => ext fun i r c => congrArg (fun M => M i r c 0) h

end PMatrix

namespace PCat

variable {b c : PBase W I} {p : I → End W} (hp : b.CanExtend c p)

theorem extend_weight (hp : b.CanExtend c p) (X : PCat b) :
    Weight (PCoord.param c.u) (fun _ => 0) (X.e.right p).entry :=
  ((PMatrix.weight_reindex X.weight hp.can).mul
    ((hp.weight.reindex PCoord.i).mono (PCoord.poly_i c.u))).of_le
      (fun _ => (zero_add _).le)

variable [CostLinear ℝ C]

@[instance_reducible] def extendObj (X : PCat b) : PCat c where
  l := X.l
  e := X.e.right p
  format := ((reindex hp.can).obj X).format
  depth i r j h := by simp [X.depth _ _ _ h]
  supported i r j := mul_mem (hp.can.supp i (X.supported i r j)) (hp.supp i)
  weight := extend_weight hp X
  idem := by
    apply PMatrix.const_injective
    beta_reduce
    rw [PMatrix.const_mul, PMatrix.right_const, X.good_const.extend_mul X.good_const hp,
      X.idem_const]

theorem extendObj_const (X : PCat b) :
    (extendObj hp X).e.const = X.e.const.rightConst p :=
  PMatrix.right_const ..

def extendMap {X Y : PCat b} (f : X ⟶ Y) :
    extendObj hp X ⟶ extendObj hp Y :=
  Hom.of (f.mat.rightConst p) (f.good.extend hp)
    (by rw [extendObj_const, f.good.extend_mul X.good_const hp, f.mat_e])
    (by rw [extendObj_const, Y.good_const.extend_mul f.good hp, f.e_mat])

/-- Extend by multiplying by a spectator idempotent. -/
@[instance_reducible] def extend : PCat b ⥤ PCat c where
  obj := extendObj hp
  map := extendMap hp
  map_id X := Hom.ext (extendObj_const hp X).symm
  map_comp f g := Hom.ext (g.good.extend_mul f.good hp).symm

instance : (extend hp).Additive where
  map_add := Hom.ext (PMatrix.ext fun _ _ _ => add_mul ..)

instance : (extend hp).Linear ℝ where
  map_smul f r := Hom.ext (PMatrix.ext fun i a j =>
    smul_mul_assoc r (f.mat i a j) _)

instance : PreservesDel (extend hp) where
  map_del h := (del_def.mp h).extend hp

instance : PreservesForward (extend hp) where
  map_forward h := h.decay.extend PMatrix.dropF_nonneg hp

@[simp] theorem extend_l (X : PCat b) : ((extend hp).obj X).l = X.l := rfl

@[simp] theorem extend_e (X : PCat b) (i r j) :
    ((extend hp).obj X).e i r j = X.e i r j * p i := rfl

@[simp] theorem extend_mat {X Y : PCat b} (f : X ⟶ Y) (i r j) :
    ((extend hp).map f).mat i r j =
      f.mat i r j * Formal.constRingHom W (p i) := rfl

omit [CostLinear ℝ C] in
theorem obj_ext {X Y : PCat b}
    (hl : X.l = Y.l) (he : HEq X.e Y.e) : X = Y := by
  cases X; cases Y; cases hl; cases he; rfl

theorem Hom.hext {X X' Y Y' : PCat b} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hx : X = X') (hy : Y = Y') (hm : HEq f.mat g.mat) : HEq f g := by
  subst hx hy
  exact heq_of_eq (Hom.ext (eq_of_heq hm))

theorem functor_ext {D : Type*} [Category* D] {F G : D ⥤ PCat b}
    (hl : ∀ X, (F.obj X).l = (G.obj X).l)
    (he : ∀ X, HEq (F.obj X).e (G.obj X).e)
    (hm : ∀ X Y (f : X ⟶ Y), HEq (F.map f).mat (G.map f).mat) :
    F = G :=
  have ho X := obj_ext (hl X) (he X)
  Functor.hext ho (fun X Y f => Hom.hext (ho X) (ho Y) (hm X Y f))

theorem extend_congr {q : I → End W} (hq : b.CanExtend c q) (h : ∀ i, p i = q i) :
    extend hp = extend hq := by
  have := funext h
  subst q
  rfl

theorem extend_comp {d : PBase W I} {q : I → End W} (hq : c.CanExtend d q) :
    extend hp ⋙ extend hq = extend (hp.trans hq) := by
  refine functor_ext (fun _ => rfl) (fun X => heq_of_eq ?_) (fun X Y f => heq_of_eq ?_)
  · apply PMatrix.ext; intro i r j
    exact mul_assoc (X.e i r j) (p i) (q i)
  · apply PMatrix.ext; intro i r j
    simp only [Functor.comp_map, extend_mat, map_mul, mul_assoc]

theorem extend_one (h : b.CanReindex c id) :
    extend (.one h) = reindex h := by
  refine functor_ext (fun _ => rfl) (fun X => heq_of_eq ?_) (fun X Y f => heq_of_eq ?_)
  · apply PMatrix.ext; intro i r j; exact mul_one _
  · apply PMatrix.ext; intro i r j; exact mul_one _

theorem extend_reindex {J : Type*} {b' c' : PBase W J} {r : J → I}
    (hb : b.CanReindex b' r) (hc : c.CanReindex c' r)
    (hp' : b'.CanExtend c' (fun j => p (r j))) :
    extend hp ⋙ reindex hc = reindex hb ⋙ extend hp' :=
  rfl

end PCat
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer

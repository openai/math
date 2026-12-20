module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Rows
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.DetFive

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul.QProof

open scoped Quaternion RealInnerProductSpace
open Finset
open QMat (unitRow)

@[expose] public section

/-- Two sets of four mutually fresh test edges with orthonormal labels. -/
structure Frame (s : Finset ℕ) (c d : Color) (q : Fin 4 → ℍ) where
  fam : Bool × Fin 4 → Edge
  fresh : FreshFamily s fam
  tail k : color (fam k).a = c
  head k : color (fam k).b = d
  label k : (fam k).q = q k.2
  orth : Orthonormal ℝ q

end

variable {s t : Finset ℕ} {c d : Color} {q : Fin 4 → ℍ}

public lemma exists_frame (s : Finset ℕ) (c d : Color) (ho : Orthonormal ℝ q) :
    Nonempty (Frame s c d q) := by
  obtain ⟨fam,hf,ha,hb,hq⟩ := exists_edges s (fun _ => c) (fun _ => d)
    (q := fun k : Bool × Fin 4 => q k.2) (fun k => ho.1 _)
  exact ⟨fam,hf,ha,hb,hq,ho⟩

namespace Frame
variable (F : Frame s c d q)

@[expose] public section

def e (i) := F.fam (false,i)
def f (i) := F.fam (true,i)

lemma de (i) : Disjoint s (F.e i).supp := F.fresh.disjoint _
lemma df (i) : Disjoint s (F.f i).supp := F.fresh.disjoint _
lemma cross (i j) : Disjoint (F.e i).supp (F.f j).supp :=
  F.fresh.pair (by simp : (false,i) ≠ (true,j))

lemma ea (i) : color (F.e i).a = c := F.tail _
lemma eb (i) : color (F.e i).b = d := F.head _
lemma fa (i) : color (F.f i).a = c := F.tail _
lemma fb (i) : color (F.f i).b = d := F.head _
lemma eq (i) : (F.e i).q = q i := F.label _
lemma fq (i) : (F.f i).q = q i := F.label _

def mono (h : t ⊆ s) : Frame t c d q where
  fam := F.fam
  fresh := F.fresh.mono h
  tail := F.tail
  head := F.head
  label := F.label
  orth := F.orth

@[simp] lemma mono_e (h : t ⊆ s) : (F.mono h).e = F.e := rfl
@[simp] lemma mono_f (h : t ⊆ s) : (F.mono h).f = F.f := rfl

end
end Frame

local notation "Op" => DiffOp (HMat ℕ)

@[expose] public def arc (x y : QRow ℕ) (e : Edge) : Op :=
  bra x (unitRow e.a) * bra y (unitRow e.b)

public lemma arc_on {x y : QRow ℕ} (hx : x.Cols s) (hy : y.Cols s)
    (e : Edge) : (arc x y e).On (s ∪ e.supp) :=
  .mul (bra_on (hx.mono subset_union_left) (QMat.cols_unitRow (mem_union_right _ e.a_mem)))
    (bra_on (hy.mono subset_union_left) (QMat.cols_unitRow (mem_union_right _ e.b_mem)))

variable {J P : PSys} {W : HMat ℕ}

public lemma moment_two (hj : Test J) {e f g : Edge} (hd : Disjoint e.supp f.supp)
    (hr : e.Reads g) (ha : color g.a = color f.a) (hb : color g.b = color f.b) :
    (arc (unitRow g.a) (unitRow g.b) f • J {e,f}) 0 = -2 * ⟪f.q,g.q⟫ := by
  rw [real_inner_quat_def', ← Edge.rev_q,
    ← hj.two hd hr f.reads_rev hb ha.symm, Edge.rev_a, Edge.rev_b,
    br_comm f.a, mul_comm (br g.b _)]
  rfl

namespace Frame

local notation "Idx" => Bool × Fin 4

variable (F : Frame s c d q)

private def base (u : Finset Idx) := s ∪ footprint (u.image F.fam)

private def pair (i j : Fin 4) : Finset Idx := {(false,i),(true,j)}

private lemma image_pair (i j) :
    (pair i j).image F.fam = {F.e i, F.f j} := by simp [pair, e, f]

private lemma base_pair (i j) :
    F.base (pair i j) = s ∪ ((F.e i).supp ∪ (F.f j).supp) := by
  simp [base, image_pair]

private lemma subset_base {k u} (hk : k ∈ u) : (F.fam k).supp ⊆ F.base u :=
  (supp_subset (mem_image_of_mem F.fam hk)).trans subset_union_right

private lemma base_mono {u v} (h : u ⊆ v) : F.base u ⊆ F.base v :=
  union_subset_union Subset.rfl (footprint_mono (image_subset_image h))

private def crossOp (i j : Fin 4) : Op :=
  arc (unitRow (F.e i).a) (unitRow (F.e i).b) (F.f j)

private lemma cross_on (i j) :
    (F.crossOp i j).On (footprint ((pair i j).image F.fam)) := by
  rw [image_pair, footprint_insert, footprint_singleton]
  exact arc_on (QMat.cols_unitRow (F.e i).a_mem) (QMat.cols_unitRow (F.e i).b_mem) _

private lemma cross_eval (hj : Test J) (i j) :
    (F.crossOp i j • J ((pair i j).image F.fam)) 0 =
      -2 * (if i = j then 1 else 0) := by
  rw [image_pair, crossOp,
    moment_two hj (F.cross i j) (F.e i).reads_self ((F.ea i).trans (F.fa j).symm)
      ((F.eb i).trans (F.fb j).symm), F.eq, F.fq, orthonormal_iff_ite.mp F.orth]
  simp only [eq_comm]

private def watch (P : PSys) (W : HMat ℕ) (u : Finset Idx) : Op →+ ℝ where
  toFun A := (A • P (u.image F.fam)) W
  map_add' _ _ := by simp [add_smul]
  map_zero' := by simp

section Peel
variable (ht : Tensorial J s P) (hj : Test J) (hw : W.On s)
include ht hj hw

private lemma peel (i j) {u} (hd : Disjoint u (pair i j)) {A : Op} (ha : A.On (F.base u)) :
    F.watch P W (u ∪ pair i j) (A * F.crossOp i j) =
      F.watch P W u A * (-2 * (if i = j then 1 else 0)) := by
  simp only [watch, AddMonoidHom.coe_mk, ZeroHom.coe_mk, image_union]
  rw [← F.cross_eval hj,
    ← ht.split_op (F.fresh.image u) ?_ ha (F.cross_on i j)
      (hw.mono subset_union_left) (HMat.on_zero _), add_zero]
  exact Fresh.old_union.mpr ⟨F.fresh.image _, (F.fresh.image _).batch, F.fresh.sep hd⟩

private def leave (v : Finset (Fin 4)) : Finset Idx := univ ×ˢ vᶜ

private lemma peel_prod (v : Finset (Fin 4)) {A : Op} (ha : A.On (F.base (leave v))) :
    F.watch P W univ (A * ∏ i ∈ v, F.crossOp i i) =
      F.watch P W (leave v) A * (-2)^v.card := by
  induction v using Finset.induction_on generalizing A with
  | empty =>
    have h : leave ∅ = univ := by ext; simp [leave]
    simp [h]
  | @insert i v hi ih =>
    have hu : leave v = leave (insert i v) ∪ pair i i := by
      ext ⟨b,j⟩
      by_cases hj : j = i <;> cases b <;> simp [leave, pair, hj, hi]
    have hd : Disjoint (leave (insert i v)) (pair i i) := by simp [leave, pair]
    have ha' : (A * F.crossOp i i).On (F.base (leave v)) := by
      rw [hu]
      exact .mul (ha.mono (F.base_mono subset_union_left))
        ((F.cross_on i i).mono (subset_union_right.trans (F.base_mono subset_union_right)))
    rw [prod_insert hi, ← mul_assoc, ih ha', hu,
      F.peel ht hj hw i i hd ha, ite_eq_left rfl, mul_one,
      mul_assoc, card_insert_of_notMem hi, pow_succ']

end Peel

local notation "Five" => Option (Fin 4)

private def a (b : Bool) (x : QRow ℕ) (k : Five) : QRow ℕ :=
  k.elim x fun i => unitRow (F.fam (b,i)).a

private def z (b : Bool) (y : QRow ℕ) (k : Five) : QRow ℕ :=
  k.elim y fun i => unitRow (F.fam (b,i)).b

private def m (x x' y y' : QRow ℕ) : Matrix Five Five Op :=
  Matrix.of fun k l =>
    bra (F.a false x' k) (F.a true x l) *
    bra (F.z false y' k) (F.z true y l)

variable {x x' y y' : QRow ℕ}

private lemma atint (b k) (hx : x.TintRay c) : (F.a b x k).TintRay c := by
  cases k with
  | none => exact hx
  | some i => exact (QMat.RealRay.unit' (Edge.a_mem _) (F.tail (b,i))).tint

private lemma ztint (b k) (hy : y.TintRay d) : (F.z b y k).TintRay d := by
  cases k with
  | none => exact hy
  | some i => exact (QMat.RealRay.unit' (Edge.b_mem _) (F.head (b,i))).tint

private lemma cols (hx : x.Cols s) (hy : y.Cols s) {b k u}
    (hk : ∀ i, k = some i → (b,i) ∈ u) :
    (F.a b x k).Cols (F.base u) ∧ (F.z b y k).Cols (F.base u) := by
  cases k with
  | none => exact ⟨hx.mono subset_union_left, hy.mono subset_union_left⟩
  | some i =>
    have h := F.subset_base (hk i rfl)
    exact ⟨QMat.cols_unitRow (h (Edge.a_mem _)), QMat.cols_unitRow (h (Edge.b_mem _))⟩

variable (ht : Tensorial J s P) (hj : Test J) (hw : W.On s)
variable (hx : x.RealRay c s) (hx' : x'.RealRay c s)
variable (hy : y.RealRay d s) (hy' : y'.RealRay d s)

include ht hx hx' hy hy'

private lemma det_zero (W) :
    F.watch P W univ (F.m x x' y y').det = 0 := by
  let p := P (univ.image F.fam)
  have hp := ht.shell (F.fresh.image univ)
  have pl (c : Color) :
      PluckerAt p (fun x y : {x : QRow ℕ // x.TintRay c} => bra x y) :=
    fun x y z w => hp.plucker x.2 y.2 z.2 w.2
  let : IsAddTorsionFree (Poly (HMat ℕ)) := .of_isTorsionFree ℝ _
  have hz : (F.m x x' y y').det • p = 0 :=
    (pl c).det_five (pl d)
      (fun k => ⟨_, F.atint false k hx'.tint⟩)
      (fun k => ⟨_, F.atint true k hx.tint⟩)
      (fun k => ⟨_, F.ztint false k hy'.tint⟩)
      (fun k => ⟨_, F.ztint true k hy.tint⟩)
      (by simp)
  change ((F.m x x' y y').det • p) W = 0
  rw [hz, Poly.zero_apply]

include hj hw

private lemma sparse (σ : Equiv.Perm Five) (i j : Fin 4)
    (hne : j ≠ i) (hji : σ (some j) = some i) :
    F.watch P W univ (∏ k, F.m x x' y y' (σ k) k) = 0 := by
  let u := (pair i j)ᶜ
  let A := ∏ k ∈ univ.erase (some j), F.m x x' y y' (σ k) k
  have ha : A.On (F.base u) := by
    refine DiffOp.On.prod ?_
    intro k hk
    have hj' : k ≠ some j := (mem_erase.mp hk).1
    have hi' : σ k ≠ some i := hji ▸ σ.injective.ne hj'
    obtain ⟨h₁,h₂⟩ := F.cols hx.cols hy.cols (b := true) (k := k) (u := u)
      (fun l hl => by rw [hl] at hj'; simpa [u, pair] using hj')
    obtain ⟨h₃,h₄⟩ := F.cols hx'.cols hy'.cols (b := false) (k := σ k) (u := u)
      (fun l hl => by rw [hl] at hi'; simpa [u, pair] using hi')
    exact .mul (bra_on h₃ h₁) (bra_on h₄ h₂)
  have h := F.peel ht hj hw i j (show Disjoint u _ from disjoint_compl_left) ha
  rw [show u ∪ pair i j = univ by ext; simp [u]; tauto, ite_eq_right hne.symm, mul_zero, mul_zero] at h
  rw [← univ.prod_erase_mul _ (mem_univ (some j)), hji]
  exact h

private lemma diag :
    F.watch P W univ (F.m x x' y y' none none *
        ∏ k, F.m x x' y y' (some k) (some k)) =
      ((bra x x' * bra y y') • P ∅) W * (-2)^4 := by
  rw [bra_comm x x', bra_comm y y']
  have ha := (bra_on hx'.cols hx.cols).mul (bra_on hy'.cols hy.cols)
  have h := F.peel_prod ht hj hw univ (ha.mono subset_union_left)
  simpa [watch, leave] using! h

private lemma swap (i) :
    F.watch P W univ ((F.m x x' y y' (some i) none * F.m x x' y y' none (some i)) *
        ∏ k ∈ univ.erase i, F.m x x' y y' (some k) (some k)) =
      ((arc x y (F.e i) * arc x' y' (F.f i)) • P {F.e i,F.f i}) W * (-2)^3 := by
  have hl : leave (univ.erase i) = pair i i := by
    ext ⟨b,j⟩; cases b <;> simp [leave, pair]
  have ha : (arc x y (F.e i) * arc x' y' (F.f i)).On (F.base (leave (univ.erase i))) := by
    rw [hl, base_pair]
    exact .mul
      ((arc_on hx.cols hy.cols _).mono (union_subset_union Subset.rfl subset_union_left))
      ((arc_on hx'.cols hy'.cols _).mono (union_subset_union Subset.rfl subset_union_right))
  have hm : F.m x x' y y' (some i) none = arc x y (F.e i) := by
    rw [arc, bra_comm x, bra_comm y]; rfl
  rw [hm]
  simpa [watch,hl,image_pair] using! F.peel_prod ht hj hw (univ.erase i) ha

/-- Casimir with all edges disjoint. -/
public lemma casimir :
    -2 * ((bra x x' * bra y y') • P ∅) W =
      ∑ i, ((arc x y (F.e i) * arc x' y' (F.f i)) • P {F.e i,F.f i}) W := by
  have h := diag_eq_sum_of_det _ _ (F.det_zero ht hx hx' hy hy' W)
    (fun σ i j => F.sparse ht hj hw hx hx' hy hy' σ j i)
  simp only [F.diag ht hj hw hx hx' hy hy', F.swap ht hj hw hx hx' hy hy', ← sum_mul] at h
  apply mul_right_cancel₀ (show (-2:ℝ)^3 ≠ 0 by norm_num)
  rw [← h]
  ring

end Frame
end OAI.NumberTheory.BSD.RADCOM.Eul.QProof

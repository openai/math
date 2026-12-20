module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Frame
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tools

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul.QProof

open scoped Quaternion RealInnerProductSpace
open Finset
open QMat (unitRow)

local notation "Op" => DiffOp (HMat ℕ)

/-- Path through tests: can close into a cycle with expected trace. -/
private structure Path (J : PSys) (s : Finset ℕ) (T : Finset Edge) (a b : ℕ)
    (A : Op) (q : ℍ) : Prop where
  fresh : Fresh s T
  tail : a ∈ footprint T
  head : b ∈ footprint T
  op : A.On (footprint T)
  cycle (g : Edge) : Disjoint (footprint T) g.supp →
    color a = color g.a → color b = color g.b →
    ((arc (unitRow a) (unitRow b) g * A) • J (T ∪ {g})) 0 = -2 * ⟪g.q, q⟫

variable {J P : PSys} {s : Finset ℕ} {W : HMat ℕ} {T : Finset Edge}
variable {a b : ℕ} {A : Op} {q : ℍ} {x y : QRow ℕ} {e f : Edge}

private lemma path_single (hj : Test J) (he : Disjoint s e.supp) (hr : e.Reads f) :
    Path J s {e} f.a f.b 1 f.q where
  fresh := Fresh.singleton.mpr he
  tail := by rw [footprint_singleton, ← hr.supp]; exact f.a_mem
  head := by rw [footprint_singleton, ← hr.supp]; exact f.b_mem
  op := .one
  cycle g hd ha hb := by simpa using moment_two hj (by simpa using hd) hr ha hb

private lemma path_pair (hj : Test J)
    (he : Disjoint s e.supp) (hf : Disjoint s f.supp) (hd : Disjoint e.supp f.supp)
    (hc : color e.b = color f.a) :
    Path J s {e,f} e.a f.b (br e.b f.a) (f.q * e.q) where
  fresh := (Fresh.singleton.mpr hf).insert (by simpa [he] using hd.symm)
  tail := by simp
  head := by simp
  op := br_on (by simp) (by simp)
  cycle g hg ha hb := by
    simp only [footprint_insert, footprint_singleton, disjoint_union_left] at hg
    rw [real_inner_quat_def', ← Edge.rev_q, ← mul_assoc,
      ← hj.three hd hg.1 hg.2 e.reads_self f.reads_self g.reads_rev hc hb ha.symm,
      Edge.rev_a, Edge.rev_b, br_comm g.a, mul_comm (arc ..),
      insert_union, singleton_union, mul_assoc (br e.b _), mul_comm (br f.b _)]
    rfl

private lemma path_point (hj : Test J) (he : Disjoint s e.supp) :
    Path J s {e} e.a e.a 1 1 where
  fresh := Fresh.singleton.mpr he
  tail := by simp
  head := by simp
  op := .one
  cycle g hg ha hb := by
    -- Plücker through a repeated endpoint turns this into a one-cycle.
    rw [footprint_singleton] at hg
    have h₁ := Batch.fresh (Batch.singleton e)
    have h₂ : Fresh (∅ ∪ footprint {e}) {g} := by simpa using hg
    have ta := (QMat.RealRay.unit' g.a_mem ha.symm).tint
    have tb := (QMat.RealRay.unit' g.b_mem hb.symm).tint
    rw [mul_one, arc, bra_comm (unitRow e.a) (unitRow g.a),
      (hj.shell (h₁.append h₂)).contract ta (.unitRow e.a) tb]
    rw [← br, br_comm, ← add_zero (0 : HMat ℕ),
      hj.tensorial.split_op h₁ h₂
        (ux_on (QMat.cols_unitRow (by simp))) (br_on (by simp) (by simp))
        (HMat.on_zero _) (HMat.on_zero _),
      hj.u_a, hj.one g.reads_self (hb.symm.trans ha), one_mul, qRe_inner]

variable (ht : Tensorial J s P) (hj : Test J) (hw : W.On s)
include ht hj hw

private lemma Path.expand (h : Path J s T a b A q)
    (hx : x.RealRay (color a) s) (hy : y.RealRay (color b) s)
    (F : Frame (s ∪ footprint T) (color a) (color b) qb) :
    ((bra x (unitRow a) * bra y (unitRow b) * A) • P T) W =
      ∑ i, (arc x y (F.e i) • P {F.e i}) W * ⟪qb i, q⟫ := by
  apply mul_left_cancel₀ (show (-2:ℝ) ≠ 0 by norm_num)
  rw [mul_smul, show A • P T = (A • P.bind T) ∅ by simp,
    F.casimir ((ht.bind h.fresh).op (h.op.mono subset_union_right)) hj
      (hw.mono subset_union_left)
      (hx.mono subset_union_left) (.unit (mem_union_right _ h.tail))
      (hy.mono subset_union_left) (.unit (mem_union_right _ h.head)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨he,het⟩ := disjoint_union_left.mp (F.de i)
  obtain ⟨hf,hft⟩ := disjoint_union_left.mp (F.df i)
  have fr : Fresh (s ∪ footprint {F.e i}) (T ∪ {F.f i}) := by
    refine (Fresh.old_union.mpr ⟨h.fresh,h.fresh.batch, by simpa using het.symm⟩).append ?_
    rw [Fresh.singleton, footprint_singleton, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨hf,F.cross i i⟩,hft⟩
  have ao := (arc_on (QMat.cols_unitRow h.tail) (QMat.cols_unitRow h.head) (F.f i)).mul
    (h.op.mono subset_union_left)
  rw [Pi.smul_apply, PSys.bind_apply, ← singleton_union, union_left_comm,
    ← mul_smul, mul_assoc, mul_left_comm (-2:ℝ),
    ← F.fq, ← h.cycle (F.f i) hft (F.fa i).symm (F.fb i).symm,
    ← ht.split_op (Fresh.singleton.mpr he) fr
      (by rw [footprint_singleton]; exact arc_on hx.cols hy.cols _)
      (by rw [footprint_union, footprint_singleton]; exact ao)
      (hw.mono subset_union_left) (HMat.on_zero _), add_zero]

private lemma arc_expand (he : Disjoint s e.supp)
    {c d : Color} (ha : color e.a = c) (hb : color e.b = d)
    (hx : x.RealRay c s) (hy : y.RealRay d s)
    {t} (F : Frame t c d qb) (hst : s ∪ e.supp ⊆ t) :
    (arc x y e • P {e}) W =
      ∑ i, (arc x y (F.e i) • P {F.e i}) W * ⟪qb i,e.q⟫ := by
  subst c d
  simpa only [mul_one] using!
    (path_single hj he e.reads_self).expand ht hj hw hx hy (F.mono (by simpa))

/-- Independence within same label, by common fresh frame. -/
private lemma arc_ind (he : Disjoint s e.supp) (hf : Disjoint s f.supp)
    {c d : Color} (hx : x.RealRay c s) (hy : y.RealRay d s)
    (hea : color e.a = c) (heb : color e.b = d)
    (hfa : color f.a = c) (hfb : color f.b = d)
    (heq : e.q = f.q) :
    (arc x y e • P {e}) W = (arc x y f • P {f}) W := by
  obtain ⟨F⟩ := exists_frame (s ∪ (e.supp ∪ f.supp)) c d qb.orthonormal
  rw [arc_expand ht hj hw he hea heb hx hy F
      (union_subset_union Subset.rfl subset_union_left),
    arc_expand ht hj hw hf hfa hfb hx hy F
      (union_subset_union Subset.rfl subset_union_right), heq]

open GramAux
variable {i j : ℕ}

omit ht hj hw in
private lemma re_sum (r : Fin 4 → ℝ) :
    -2 * (q * ((-(1/2 : ℝ)) • ∑ k, r k • star (qb k))).re =
      ∑ k, r k * ⟪qb k,q⟫ := by
  conv_lhs => arg 2; arg 1; arg 1; rw [← star_star q]
  rw [← real_inner_quat_def', real_inner_smul_right, ← mul_assoc,
    show (-2:ℝ) * -(1/2) = 1 by norm_num, one_mul, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, real_inner_quat_def', star_star,
    real_inner_comm, Quaternion.inner_def]

private lemma Path.raw_read (h : Path J s T a b A q)
    (hi : i ∈ s) (hj' : j ∈ s) (ha : color i = color a) (hb : color j = color b) :
    ((br i a * br j b * A) • P T) W = -2 * (q * raw s P W i j).re := by
  obtain ⟨F⟩ := exists_frame (s ∪ footprint T) (color a) (color b) qb.orthonormal
  unfold br
  rw [h.expand ht hj hw (.unit' hi ha) (.unit' hj' hb) F, raw_apply P W hi hj', re_sum]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨he,hea,heb,heq⟩ := edge_spec s (color i) (color j) k
  congr 1
  exact arc_ind ht hj hw ((F.de k).mono_left subset_union_left) he
    (.unit' hi ha) (.unit' hj' hb) (F.ea k) (F.eb k) (hea.trans ha) (heb.trans hb)
    ((F.eq k).trans heq.symm)

private lemma raw_eq (hi : i ∈ s) (hj' : j ∈ s) :
    raw s P W i j = gram s P W i j := by
  have hh : raw s P W i j = star (raw s P W j i) := by
    apply edge_probe s (color i) (color j)
    intro e he ha hb
    have h := (path_single hj he e.reads_rev).raw_read ht hj hw hj' hi hb ha
    rw [Edge.rev_a, Edge.rev_b, Edge.rev_q, ← real_inner_quat_def'] at h
    rw [← (path_single hj he e.reads_self).raw_read ht hj hw hi hj' ha hb,
      mul_comm (br i _), h, Quaternion.inner_def]
  rw [gram, HMat.mat_herm, QMat.smul_apply, QMat.add_apply, QMat.adj_apply, ← hh,
    ← two_smul ℝ, smul_smul]
  norm_num

private lemma Path.read (h : Path J s T a b A q)
    (hx : x.RealRay (color a) s) (hy : y.RealRay (color b) s) :
    ((bra x (unitRow a) * bra y (unitRow b) * A) • P T) W =
      -2 * (q * (gram s P W).rowPair x y).re := by
  rw [show q = star (star q) by simp, ← real_inner_quat_def']
  refine hx.inductionOn ?_ (fun i hi ha => ?_) (fun _ _ _ _ h₁ h₂ => ?_)
    (fun r _ _ ih => ?_)
  · simp
  · refine hy.inductionOn ?_ (fun j hj' hb => ?_) (fun _ _ _ _ h₁ h₂ => ?_)
      (fun r _ _ ih => ?_)
    · simp
    · rw [HMat.rowPair_unitRow, real_inner_quat_def', star_star, ← raw_eq ht hj hw hi hj']
      exact h.raw_read ht hj hw hi hj' ha hb
    · rw [bra_add_left, mul_add, add_mul, add_smul, Poly.add_apply, h₁, h₂,
        HMat.rowPair_add_right, inner_add_right, mul_add]
    · rw [bra_smul_left, mul_smul_comm, smul_mul_assoc, smul_assoc, Poly.smul_apply, ih,
        HMat.rowPair_smul_right, real_inner_smul_right, mul_left_comm r]
  · rw [bra_add_left, add_mul, add_mul, add_smul, Poly.add_apply, h₁, h₂,
      HMat.rowPair_add_left, inner_add_right, mul_add]
  · rw [bra_smul_left, smul_mul_assoc, smul_mul_assoc, smul_assoc, Poly.smul_apply, ih,
      HMat.rowPair_smul_left, real_inner_smul_right, mul_left_comm r]

public lemma single (he : Disjoint s e.supp)
    (hx : x.RealRay (color e.a) s) (hy : y.RealRay (color e.b) s) :
    (arc x y e • P {e}) W = -2 * (e.q * (gram s P W).rowPair x y).re := by
  simpa only [arc,mul_one] using (path_single hj he e.reads_self).read ht hj hw hx hy

public lemma pair (he : Disjoint s e.supp) (hf : Disjoint s f.supp)
    (hd : Disjoint e.supp f.supp) (hc : color e.b = color f.a)
    (hx : x.RealRay (color e.a) s) (hy : y.RealRay (color f.b) s) :
    ((bra x (unitRow e.a) * br e.b f.a * bra y (unitRow f.b)) • P {e,f}) W =
      -2 * (f.q * e.q * (gram s P W).rowPair x y).re := by
  rw [mul_right_comm]
  exact (path_pair hj he hf hd hc).read ht hj hw hx hy

public lemma empty_path {c} (hx : x.RealRay c s) (hy : y.RealRay c s) :
    (bra x y • P ∅) W = -2 * ((gram s P W).rowPair x y).re := by
  obtain ⟨e,he,ha,_⟩ := exists_edge s c c (q := 1) (by simp)
  subst c
  have h := (path_point hj he).read ht hj hw hx hy
  rw [mul_one, one_mul, bra_comm y, (ht.shell_single he).contract hx.tint (.unitRow _) hy.tint,
    mul_comm] at h
  rw [← h, ← add_zero W]
  rw [ht.split_single_op he (bra_on hx.cols hy.cols) (ux_on (QMat.cols_unitRow e.a_mem))
    hw (HMat.on_zero _), add_zero, hj.u_a, mul_one]

public lemma square {c} (hx : x.RealRay c s) :
    (ux x • P ∅) W = (gram s P W).quad x.adj := by
  have hh := empty_path ht hj hw hx hx
  rw [bra_self, two_mul, neg_smul, add_smul, Poly.neg_apply, Poly.add_apply,
    HMat.rowPair_self_re] at hh
  linarith

/-! ## Casimir with fewer disjointness hypotheses -/

variable {c d : Color} {x' y' : QRow ℕ}
variable (hx : x.RealRay c s) (hx' : x'.RealRay c s)
variable (hy : y.RealRay d s) (hy' : y'.RealRay d s)
include hx hx' hy hy'

private lemma pair_replace {g : Edge}
    (he : Disjoint s e.supp) (hf : Disjoint s f.supp) (hg : Disjoint s g.supp)
    (hef : Disjoint e.supp f.supp) (heg : Disjoint e.supp g.supp)
    (hfa : color f.a = c) (hfb : color f.b = d)
    (hga : color g.a = c) (hgb : color g.b = d)
    (hq : f.q = g.q) :
    ((arc x y e * arc x' y' f) • P {e,f}) W =
      ((arc x y e * arc x' y' g) • P {e,g}) W := by
  have h := arc_ind ((ht.bind_single he).op (arc_on hx.cols hy.cols e)) hj
    (hw.mono subset_union_left)
    (disjoint_union_left.mpr ⟨hf,hef⟩) (disjoint_union_left.mpr ⟨hg,heg⟩)
    (hx'.mono subset_union_left) (hy'.mono subset_union_left)
    hfa hfb hga hgb hq
  rw [mul_comm, mul_comm (arc _ _ e)]
  simpa only [Pi.smul_apply, PSys.bind_apply, singleton_union, mul_smul] using h

public lemma casimir {e f : Fin 4 → Edge}
    (he : ∀ i, Disjoint s (e i).supp) (hf : ∀ i, Disjoint s (f i).supp)
    (hef : ∀ i, Disjoint (e i).supp (f i).supp)
    (hea : ∀ i, color (e i).a = c) (heb : ∀ i, color (e i).b = d)
    (hfa : ∀ i, color (f i).a = c) (hfb : ∀ i, color (f i).b = d)
    (ho : Orthonormal ℝ (fun i => (e i).q)) (hq : ∀ i, (e i).q = (f i).q) :
    -2 * ((bra x x' * bra y y') • P ∅) W =
      ∑ i, ((arc x y (e i) * arc x' y' (f i)) • P {e i,f i}) W := by
  obtain ⟨G⟩ := exists_frame (s ∪ footprint (univ.image f)) c d ho
  let F := G.mono subset_union_left
  rw [F.casimir ht hj hw hx hx' hy hy']
  refine sum_congr rfl fun i hi => ?_
  have hd : Disjoint (F.e i).supp (f i).supp :=
    (G.de i).symm.mono_right
      ((supp_subset (mem_image_of_mem f hi)).trans subset_union_right)
  rw [pair_replace ht hj hw hx hx' hy hy' (F.de i) (F.df i) (hf i)
      (F.cross i i) hd (F.fa i) (F.fb i) (hfa i) (hfb i) ((F.fq i).trans (hq i)),
    mul_comm, pair_comm,
    pair_replace ht hj hw hx' hx hy' hy (hf i) (F.de i) (he i) hd.symm (hef i).symm
      (F.ea i) (F.eb i) (hea i) (heb i) (F.eq i),
    mul_comm, pair_comm]

end OAI.NumberTheory.BSD.RADCOM.Eul.QProof

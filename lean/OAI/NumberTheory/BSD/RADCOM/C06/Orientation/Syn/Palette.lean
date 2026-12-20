module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Limit
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Subst
import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# M → M palette

Write an arbitrary unit quaternion as a real linear combination of the
four pins of the B anchor, and thus substitute for its second mark a
combination of rows. This yields a tile by rational approximation and
the single-tile diagonal calculation. Using the two-tile page against
another B, the label is identified by cross-brackets.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori.Syn

open Sheet Eul Loop Loop.Moves Shapes Filter Topology
open scoped Quaternion RealInnerProductSpace

section
open QMat

private def mat (e : Face) (r : Pick → ℝ) : QMat ℕ ℕ :=
  unitCol e.a * unitRow e.a + unitCol e.b * ∑ i, r i • i.row e

private lemma all_m (j : Pick) : j.col ⟨.M,.M⟩ = .M := by cases j <;> rfl

private lemma allowed {e : Face} (he : e.shape = ⟨.M,.M⟩) (r : Pick → ℚ) :
    (mat e (fun i => r i)).Allowed := by
  refine Graded.add ((Graded.unitCol _).mul (.unitRow _))
    ((Graded.unitCol _).mul (Graded.sum fun i _ => ?_))
  rw [Rat.cast_smul_eq_qsmul]
  have h : color e.b = i.col e.shape := by rw [← e.shape_tgt,he,all_m]
  rw [h]
  exact (i.ray e).rat_smul _

variable (e : Face) (r : Pick → ℝ)

private lemma rows : (mat e r).Rows e.supp :=
  ((rows_unitCol e.a_mem).mul _).add ((rows_unitCol e.b_mem).mul _)

private lemma cols : (mat e r).Cols e.supp :=
  let c : (∑ i, r i • i.row e).Cols e.supp :=
    Finset.sum_induction (fun i => r i • i.row e) (fun x => x.Cols e.supp)
      (fun _ _ => Cols.add) (cols_zero _)
      (fun i _ => (i.cols e).smul _)
  ((cols_unitRow e.a_mem).mul _).add (c.mul _)

private lemma mat_a : Pick.a.row e * mat e r = Pick.a.row e := by
  simp [mat,QMat.mul_add,← QMat.mul_assoc,unitRow_mul_unitCol,e.ne]

private lemma mat_b : Pick.b.row e * mat e r = ∑ i, r i • i.row e := by
  simp [mat,QMat.mul_add,← QMat.mul_assoc,unitRow_mul_unitCol,e.ne.symm]

private lemma diag (s t : ℝ) :
    (e.diag s t).pull (mat e r) =
      s • (Pick.a.row e).sq + t • (∑ i, r i • i.row e).sq := by
  rw [Face.diag, ← sq_unitRow, ← sq_unitRow, ← Pick.row_a, ← Pick.row_b,
    HMat.add_pull,HMat.smul_pull,HMat.smul_pull,← sq_mul,← sq_mul,mat_a,mat_b]

private lemma mat_left {f : Face} (d : Disjoint e.supp f.supp) (i : Pick) :
    i.row e * (mat e r + diagId f.supp) = i.row e * mat e r := by
  rw [QMat.mul_add, mul_eq_zero_of_disjoint_support (i.cols _) (rows_diagId _) d,add_zero]

private lemma mat_right {f : Face} (d : Disjoint e.supp f.supp) (i : Pick) :
    i.row f * (mat e r + diagId f.supp) = i.row f := by
  rw [QMat.mul_add, mul_eq_zero_of_disjoint_support (i.cols _) (rows _ _) d.symm,
      zero_add,(i.cols _).mul_diagId]

private lemma approx (he : e.shape = ⟨.M,.M⟩) :
    ∃ P : ℕ → QMat ℕ ℕ,
      (∀ n, (P n).Allowed ∧ (P n).Rows e.supp ∧ (P n).Cols e.supp) ∧
      Tendsto P atTop (𝓝 (mat e r)) := by
  choose a _ _ ha using fun i =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_mono (r i)
  refine ⟨fun n => mat e (fun i => a i n),
    fun n => ⟨allowed he _, rows _ _, cols _ _⟩, ?_⟩
  exact tendsto_const_nhds.add (tendsto_const_nhds.qmat_mul
    (tendsto_finsetSum _ (fun i _ => (ha i).smul_const _)))

private lemma tends {P : ℕ → QMat ℕ ℕ} {R} (h : Tendsto P atTop (𝓝 R))
    (p : Poly (HMat ℕ)) (W I : HMat ℕ) :
    Tendsto (fun n => 1 * p (W.pull (P n) + eps n • I)) atTop (𝓝 (p (W.pull R))) := by
  simp only [_root_.one_mul]
  have pair : Tendsto (fun n => (W,P n)) atTop (𝓝 (W,R)) :=
    tendsto_const_nhds.prodMk_nhds h
  have t := (HMat.continuous_pull.tendsto (W,R)).comp pair
  have t' : Tendsto (fun n => W.pull (P n) + eps n • I) atTop (𝓝 (W.pull R)) := by
    simpa only [Function.comp_def, add_zero] using t.add (eps_smul_zero I)
  exact (p.continuous.tendsto _).comp t'

end

private lemma identify {κ : Type*} [Deck κ] {P : Page κ} {a : Compass κ}
    (h : LivePage P a) {x y z : Tile κ} (hx : x.kind = a.pick .M) (hy : y.kind = a.pick .M)
    (d : Disjoint x.face.supp y.face.supp) (hz : z.face = x.face) (r : Pick → ℝ)
    (eq : ∀ W, W.On (x.face.supp ∪ y.face.supp) → P [z,y] W =
      P [x,y] (W.pull (mat x.face r + QMat.diagId y.face.supp))) :
    a.val P (fwd z.kind) = ∑ i, r i • a.vector P i := by
  have s : shape z.kind = ⟨.M,.M⟩ := by rw [← z.shape_face,hz,x.shape_face,hx]; simp
  have dz : Disjoint z.face.supp y.face.supp := by rwa [hz]
  apply h.inner_ext
  intro j
  have cross := h.cross (x:=fwd z) (y:=⟨y,.a,j⟩) dz
    (by simp [fwd,s,hy]) (by simp [fwd,s,hy,all_m,-Pick.col])
  simp only [fwd, Move.inRow_mk, Move.outRow_mk, Move.blue_mk, hz, hy] at cross
  have supp (i j : Pick) := bra_on ((i.cols x.face).mono Finset.subset_union_left)
    ((j.cols y.face).mono Finset.subset_union_right)
  have eval := Poly.op_eq_pull_on (p:=P [z,y]) (q:=P [x,y])
    (mat x.face r + QMat.diagId y.face.supp) 0 (by simpa)
    ((supp .a .a).mul (supp .b j)) (HMat.on_zero _)
  rw [cross,HMat.zero_pull,zero_add,map_mul,DiffOp.via_bra,DiffOp.via_bra,
      mat_left _ _ d,mat_left _ _ d,mat_right _ _ d,mat_right _ _ d,mat_a,mat_b,
      h.cross_vector_sum d hx hy] at eval
  exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) eval

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]
local notation "K" => Kind T C
variable [T.Laws] [Pen.Laws] [UPTheory] [PDClosure] [C.Ab] [C.Tensor]
  [C.Rectangle] [C.Compatible KB] [C.Biexact] [C.ProductLength] [C.FullScale] [C.Sat]

lemma has_mm {a : Compass K} (h : LivePage page a) {q : ℍ} (hq : ‖q‖ = 1) :
    Has a .M .M q := by
  obtain ⟨r,rfl⟩ := h.span q
  obtain ⟨x,hx,_⟩ := Tile.fresh (a.pick .M) ∅
  obtain ⟨y,hy,dy⟩ := Tile.fresh (a.pick .M) x.supp
  have sx : x.face.shape = ⟨.M,.M⟩ := by rw [x.shape_face,hx]; simp
  obtain ⟨P,hp,t⟩ := approx x.face r sx
  obtain ⟨z,hz,eq⟩ := realize x.face [x] [y] (by simp [dy.symm])
    (s:=x.supp) (t:=y.supp) (by simp) (by simp) dy.symm
    P (fun n => eps n • HMat.diagId x.supp) (fun _ => 1)
    (fun W => page [x] (W.pull (mat x.face r)))
    (fun W => page [x,y] (W.pull (mat x.face r + QMat.diagId y.supp)))
    (fun n => ⟨(hp n).1,(hp n).2.1,(hp n).2.2,
      (HMat.PD.diagId _).rat_smul (eps_pos _),zero_le_one⟩)
    (fun _ _ => tends t _ _ _)
    (fun _ _ => tends (t.add_const _) _ _ _)
    (fun _ _ => by rw [diag]; exact h.diag_vector_sum hx hq _ _)
  exact ⟨z.kind, by rw [← z.shape_face,hz,sx], identify h hx hy dy.symm hz r eq⟩

end OAI.NumberTheory.BSD.RADCOM.Ori.Syn

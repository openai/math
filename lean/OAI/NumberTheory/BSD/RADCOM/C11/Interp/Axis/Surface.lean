module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Curve
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Sites
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-!
# Tuple model for surfaces

Finite detection between large grids, hence coherence.
Primitive lines then detect with determinant-many sites.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable {gr : GrAssign X W}
variable [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → BMat}
variable {ops : (ω : Ω) → GaugeOp (X ω) (Fin 2)}

open scoped Classical

structure Sharp (gr : GrAssign X W) (ops : (ω : Ω) → GaugeOp (X ω) (Fin 2))
    (sel : Selector W.End Λ) (T : Λ → BMat) : Prop extends Test gr ops sel T where
  moment_det : ∑ t, len (sel.cut {t}) * ((T t).det : ℝ) = 0

lemma Sharp.sum_det (h : Sharp gr ops sel T) (B : BMat) :
    ∑ t, ((B + T t).det : ℝ) * len (sel.cut {t}) = B.det * W.rk := by
  let r (t) := len (sel.cut {t})
  let m (i j t) := r t * (T t i j : ℝ)
  have hz (i j) : ∑ t, m i j t = 0 := h.moment i j
  have e (t) : ((B + T t).det : ℝ) * len (sel.cut {t}) =
      B.det * len (sel.cut {t}) + len (sel.cut {t}) * (T t).det +
      B 0 0 * m 1 1 t + B 1 1 * m 0 0 t - B 1 0 * m 0 1 t - B 0 1 * m 1 0 t := by
    simp only [m, r, Matrix.det_fin_two, Matrix.add_apply]
    push_cast
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hz, sel.sum_len_cut, h.moment_det, mul_zero, add_zero, sub_zero]

section Shape

structure Well (T : Λ → BMat) (L : Line surf) (B : BMat) : Prop where
  mat : IsMat L B
  dom : Dom B
  dom' (t : Λ) : Dom (B + T t)

def surfBig (T : Λ → BMat) (B : BMat) (S : Finset Tor2) : Prop :=
  ∃ X, S = boxSites X X ∧ ∀ i, Large T (dir i) (qval B (dir i)) X

variable {L : Line surf} {B : BMat}

omit [Fintype Λ] in
lemma Well.positive (ha : Well T L B) {w : BVec} (hw : IsCoprime (w 0) (w 1)) :
    Positive T w (qval B w) where
  pos := ha.dom.pos.qval_pos ha.dom.symm (ne_zero_of_primitive hw)
  pos_add t := by
    rw [← add_qval]
    exact (ha.dom' t).pos.qval_pos (ha.dom' t).symm (ne_zero_of_primitive hw)

open Filter in
lemma Well.cofinal (ha : Well T L B) (S : Finset Tor2) :
    ∃ U, S ⊆ U ∧ surfBig T B U := by
  have he : ∀ᶠ X in atTop, ∀ i, Large T (dir i) (qval B (dir i)) X :=
    eventually_all.mpr fun i => (ha.positive (dir_prim i)).eventually
  obtain ⟨X,hx,hX⟩ := ((eventually_ge_atTop
    (S.image (fun z => z 0) ∪ S.image (fun z => z 1))).and he).exists
  refine ⟨_,fun z hz => mem_boxSites.mpr ⟨hx ?_,hx ?_⟩,_,rfl,hX⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)

end Shape

namespace Test
variable [GaugeOp.SecService]
variable (h : Test gr ops sel T)
variable {L : Line surf} {B : BMat} {t : Λ} {f : Tor2 → D.El}
include h

lemma surf_here_path (ha : Well T L B) {S}
    (hf : Here sel (gr.grSurfSec ops L B) t S f)
    (a) {w : BVec} (hw : IsCoprime (w 0) (w 1)) (R)
    (hi : ∀ x ∈ R, pathT a w x ∈ S) :
    Here sel (gr.grSec ops a w (L.pull (path a w)) (qval B w)) t R
      (fun x => f (pathT a w x)) where
  fixed _ := hf.fixed _
  mem := by
    rw [← sel_pack W f (pathT a w) hi]
    apply h.valid.picks (fun ω => (ops ω).surfSec_le_full L B S)
      (fun ω => (ops ω).sec_le_full ..)
      (fun x : R => (⟨_, hi x x.prop⟩ : S))
    · intro ω
      exact ((GaugeOp.SecService.surf (ops ω)).surf_path ha.mat ha.dom.pos a w hw _
        (fun _ => rfl)).1
    · exact Arr.mem_map.mpr ⟨_, hf.mem, rfl⟩

lemma surf_tuple_path (ha : Well T L B)
    (hf : Tuple sel (gr.grSurfSec ops L B) t f)
    (a) {w : BVec} (hw : IsCoprime (w 0) (w 1)) :
    Tuple sel (gr.grSec ops a w (L.pull (path a w)) (qval B w)) t
      (fun x => f (pathT a w x)) :=
  fun R => h.surf_here_path ha (hf (R.image (pathT a w))) a hw R
    (fun _ => Finset.mem_image_of_mem _)

lemma surf_spreads (ha : Well T L B)
    (hf : Tuple sel (gr.grSurfSec ops L B) t f) :
    Spreads (B + T t) (fun z => f z = 0) := by
  intro a w hw R hc
  rw [add_qval] at hc
  exact h.curve_sep a hw (ha.mat.pull_path ..) (ha.positive hw) t hc
    (h.surf_tuple_path ha hf a hw)

lemma surf_finSep (ha : Well T L B) (t) {R S}
    (hR : surfBig T B R) (hS : surfBig T B S) (hi : R ⊆ S) :
    FinSep sel (gr.grSurfSec ops L B) t R S := by
  obtain ⟨Y,rfl,hY⟩ := hR
  obtain ⟨Z,rfl,hZ⟩ := hS
  have j : Y ⊆ Z := fun _ hy => (mem_boxSites.mp (hi (pair_box hy hy))).1
  intro f hf hz
  have axis (i b)
      (inBox : ∀ x ∈ Z, pathT (anchor i b) (dir i) x ∈ boxSites Z Z) :
      (∀ x ∈ Y, f (pathT (anchor i b) (dir i) x) = 0) →
      ∀ x ∈ Z, f (pathT (anchor i b) (dir i) x) = 0 :=
    h.curve_finSep _ (dir_prim i) (ha.mat.pull_path ..) t (hZ i) j
      ((hY i).lt_add t).le (h.surf_here_path ha hf _ (dir_prim i) Z inBox)
  have rows (y) (hy : y ∈ Y) : ∀ x ∈ Z, f ![x,y] = 0 := by
    have e := axis 0 y
    simp only [hor] at e
    exact e (fun x hx => pair_box hx (j hy)) (fun x hx => hz _ (pair_box hx hy))
  intro z hz'
  obtain ⟨hx,hy⟩ := mem_boxSites.mp hz'
  have e := axis 1 (z 0)
  simp only [vert] at e
  rw [← pair_form z]
  exact e (fun y hy => pair_box hx hy) (fun y hy => rows y hy _ hx) _ hy

end Test

namespace Sharp

variable [GaugeOp.SecService] {L : Line surf} {B : BMat}

lemma surf_perfect (h : Sharp gr ops sel T) (ha : Well T L B) :
    Perfect sel (gr.grSurfSec ops L B) (surfBig T B) (fun t => (B + T t).det) where
  cofinal := ha.cofinal
  stable S := h.stable fun ω => (ops ω).surfSec_le_full ..
  res i := h.valid.picks (fun ω => (ops ω).surfSec_le_full ..)
    (fun ω => (ops ω).surfSec_le_full ..) _ (fun ω => ((ops ω).res_surfSec L B i).le)
  detect := h.surf_finSep ha
  total hS := by
    obtain ⟨Y,rfl,hY⟩ := hS
    have lt (i) : B i i < Y.card := (qval_single B i).symm.trans_lt (hY i).lt
    rw [h.sum_det]
    exact h.valid.rank (fun ω => (ops ω).surfSec_le_full ..) _
      (fun ω => (ops ω).len_surfSec ha.mat ha.dom.pos (lt 0) (lt 1)
        (fun _ hx _ hy => pair_box hx hy))
  bound t := by
    obtain ⟨S,e,hS⟩ := sites (ha.dom' t)
    exact ⟨S,fun _ hf => hS _ (h.surf_spreads ha hf),e⟩

end Sharp
end OAI.NumberTheory.BSD.RADCOM.C11.XY

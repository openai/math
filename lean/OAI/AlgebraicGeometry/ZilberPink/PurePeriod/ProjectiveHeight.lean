module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.AlgebraicGeometry.ZilberPink.AG.CPRep
public import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics
public import OAI.NumberTheory.Transcendence.Exponential.Heights.Web

/-!
# Altitude of projective tuples

A small wrapper for absolute projective height. Tensor rule follows
`OAI.NumberTheory.Transcendence.Exponential.Heights.ConvolutionCriterion`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Arith
open AG Set _root_.AlgebraicGeometry.PSpace

variable {ι κ : Type}

def Discerns (v : ι → ℂ) (w : ι → qbar) :=
  ∃ a : ℂ, a ≠ 0 ∧ ∀ i, (w i : ℂ) = a * v i

def Seen (v : ι → ℂ) := ∃ w, Discerns v w

def alt (v : ι → ℂ) :=
  projectiveHeight (Classical.epsilon (Discerns v))

variable {v : ι → ℂ} {w : ι → qbar}

lemma Discerns.smul (h : Discerns v w) {a : ℂ} (n : a ≠ 0) : Discerns (a • v) w := by
  obtain ⟨c,nc,r⟩ := h
  refine ⟨_,div_ne_zero nc n,fun i => ?_⟩
  rw [r, Pi.smul_apply,smul_eq_mul, ← mul_assoc,div_mul_cancel₀ _ n]

lemma Seen.smul (h : Seen v) {a : ℂ} (n : a ≠ 0) : Seen (a • v) :=
  ⟨_,h.choose_spec.smul n⟩

lemma Discerns.proj (h : Discerns v w) (f : κ → ι) : Discerns (v ∘ f) (w ∘ f) :=
  ⟨_,h.choose_spec.1,fun _ => h.choose_spec.2 _⟩

lemma Discerns.ne (h : Discerns v w) (n : v ≠ 0) : w ≠ 0 := by
  obtain ⟨a,ha,r⟩ := h
  rintro rfl
  exact n (funext fun i => (mul_eq_zero.mp (r i).symm).resolve_left ha)

lemma Discerns.eq [Finite ι] (h : Discerns v w) :
    alt v = projectiveHeight w := by
  suffices ∀ z, Discerns v z → projectiveHeight z = projectiveHeight w from
    this _ (Classical.epsilon_spec (show Seen v from ⟨_,h⟩))
  rintro z ⟨b,nb,s⟩
  obtain ⟨a,na,r⟩ := h
  by_cases n : v = 0
  · have : z = w := funext fun i => Subtype.ext (by simp [r,s,n])
    rw [this]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp n
  have e : ((z i / w i : qbar) : ℂ) = b / a := by
    change _ / _ = _
    rw [s,r,mul_div_mul_right _ _ hi]
  have : z = fun j => z i / w i * w j := funext fun j => Subtype.ext (by
    change (z j : ℂ) = _ * _
    rw [s,e,r,← mul_assoc,div_mul_cancel₀ _ na])
  have hn : z i / w i ≠ 0 := by
    have := e.symm ▸ div_ne_zero nb na
    intro t
    rw [t] at this
    exact this rfl
  rw [this,projectiveHeight_mul (finite_range w) hn]

variable [Finite ι]

lemma seen_qpt {a : ℂ} (n : a ≠ 0) (p : QPt (a • v)) : Seen v :=
  ⟨fun i => ⟨_,qpt_complex.mp (qpt_pi_iff.mp p i)⟩,a,n,fun _ => rfl⟩

lemma alt_smul (h : Seen v) {a : ℂ} (n : a ≠ 0) : alt (a • v) = alt v := by
  obtain ⟨_,h⟩ := h
  rw [h.eq,(h.smul n).eq]

lemma alt_proj [Finite κ] (h : Seen v) (f : κ → ι) : alt (v ∘ f) ≤ alt v := by
  obtain ⟨w,h⟩ := h
  rw [h.eq,(h.proj f).eq]
  exact projectiveHeight_mono (finite_range w) (range_comp_subset_range f w)

def tie {K : Type} [Mul K] (x : ι → K) (y : κ → K) (k : ι × κ) := x k.1 * y k.2

open OAI.NumberTheory.Transcendence.Exponential.Heights

omit [Finite ι] in
lemma logs_eq (e : Emb qbar) (x : ι → qbar) :
    e.logs x = Real.log (maxNorm (fun i => e.hom (x i))) := by
  simp [Emb.logs,maxNorm]

lemma max_pos (e : Emb qbar) {x : ι → qbar} (n : x ≠ 0) :
    0 < maxNorm (fun i => e.hom (x i)) :=
  maxNorm_pos (fun t => n (funext fun i => (map_eq_zero _).mp (congrFun t i)))

omit [Finite ι] in
lemma has_coord {K : Type} [Zero K] {x : ι → K} (n : x ≠ 0) : Nonempty ι :=
  ⟨(Function.ne_iff.mp n).choose⟩

omit [Finite ι] in
lemma tie_ne {x : ι → ℂ} {y : κ → ℂ} (nx : x ≠ 0) (ny : y ≠ 0) :
    tie x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ny
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

lemma logs_tie [Finite κ] (e : Emb qbar) {x : ι → qbar} {y : κ → qbar}
    (nx : x ≠ 0) (ny : y ≠ 0) : e.logs (tie x y) = e.logs x + e.logs y := by
  have := has_coord nx
  have := has_coord ny
  rw [logs_eq,logs_eq,logs_eq]
  simp only [tie,map_mul]
  rw [maxNorm_outer (fun i => e.hom (x i)) (fun i => e.hom (y i)),Real.log_mul (max_pos e nx).ne' (max_pos e ny).ne']

lemma alt_tie [Finite κ] {x : ι → ℂ} {y : κ → ℂ}
    (hx : Seen x) (hy : Seen y) (nx : x ≠ 0) (ny : y ≠ 0) :
    alt (tie x y) = alt x + alt y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,hw⟩ := hy
  have h : Discerns (tie x y) (tie u w) := by
    obtain ⟨_,na,r⟩ := hu
    obtain ⟨_,nb,s⟩ := hw
    refine ⟨_,mul_ne_zero na nb,fun i => ?_⟩
    unfold tie
    change _ * _ = _
    rw [r,s]
    exact mul_mul_mul_comm ..
  simp only [h.eq,hu.eq,hw.eq, ← Emb.mean_logs (finite_range _),
    logs_tie _ (hu.ne nx) (hw.ne ny), Emb.mean_add]

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

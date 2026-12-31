module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import Mathlib.Analysis.Analytic.Uniqueness
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Lie-reading at a sequence of high-derivative samples

For the forward marker obstruction [V] J5 and the scaling detector.

* In `Burst` the rescaled order k derivatives tend to a tensor
  times the k-th power of the vertical covector. If we have a Lie
  identity near the samples, reading the identity this high means
  we must also treat the high derivatives of the Lie field.
* `Moment.sym_step`: product-rule asymptotics. Simultaneously
  for the prolongation steps (order < k) and the final step
  (at k, spatial derivatives only to ensure the clean condition
  applies). `tri_zero` does the cyclic inversion, also used to
  extract the angular block at k by targeting slots containing at
  least one non-vertical derivative. `Moment.angular` is the result.
* To detect that the spatial Lie field relative to the dilation
  cannot have any active Taylor term, we will test dilation-normalized
  values on certain finite sets. Here `determining`, `sample`, `decode`
  are the abstract mechanism: these values fit polynomials modulo
  vanishing errors by counting derivatives. Normalizing their tapes
  if necessary, an obstruction to any nonzero sampled limit tells us
  exactly which derivatives at the pole vanish.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker

open scoped Accelerate

noncomputable section
open scoped Est

set_option autoImplicit false

section

open Set Filter Topology Cyl

@[expose] public section

abbrev Pt := X 4
abbrev I := Fin 4
abbrev J := Fin 3
abbrev F := Pt → ℝ
abbrev Vec := Pt → Pt
abbrev Tensor := Pt → Mat 4

def comp (X : Vec) (i : I) : F := fun x => X x i
def row (g : Tensor) (a b : I) : F := fun x => g x a b

/-- Comoving time derivative. -/
def adv (v : Rates) (f : F) (x : Pt) : ℝ :=
  pd 0 f x + ∑ j : J, Source.dilator v (StableAttractors.X.tail x) j * pd j.succ f x

/-- Spatial field relative to the comoving chart. -/
def slip (v : Rates) (X : Vec) (j : J) (x : Pt) : ℝ :=
  X x j.succ - X x 0 * Source.dilator v (StableAttractors.X.tail x) j

/-- Scalar zeroth order coefficient. -/
def amp (c : ℝ) (X : Vec) : F := fun x => 2 * (c - X x 0)

/-- One side of the symmetrized matrix derivative term. -/
def drag (g : Tensor) (X : Vec) (a b : I) : F :=
  fun x => ∑ i, g x i b * pd a (comp X i) x

/-- Lie plus physical conformal coefficient. -/
def Lie (g : Tensor) (X : Vec) (c : ℝ) : Tensor :=
  fun x a b => amp c X x * g x a b +
    (∑ i, X x i * pd i (row g a b) x) + (drag g X a b x + drag g X b a x)

/-- Vertical spatial index. -/
def vu : I := Fin.succ 0

def tag (k : ℕ) (w : List I) : ℝ := if w = List.replicate k vu then 1 else 0

/-- Leading high derivative sample on a sequence approaching x. After scaling by e→0
all order-k derivatives of the tensor and its variation vanish in the limit,
except possibly the pure vertical word (`tag` = 1) — those read out matrices
M, N respectively. Also read spatial shifts (each ∂j multiplied by the
small scale d j) and comoving shifts of the tensor itself. Through order k−1,
tensor derivatives (including comoving shifts) stay bounded unscaled,
i.e. have some limit along our ultrafilter. -/
structure Burst (v : Rates) (x : Pt) (k : ℕ) (y : ℋ Pt) (e : ℋ ℝ)
    (d : ℋ (X 3)) (g h : Tensor) (M N Q : Mat 4) (P : J → Mat 4) : Prop where
  high : 2 ≤ k
  toward : Cv y x
  tiny : Cv e 0
  frame : Cv (g y) (g x)
  det : (g x).det ≠ 0
  regG : Ev (CAt ⊤ g y)
  low (a b : I) (w : List I) : w.length < k → ∃ z, Cv (pds w (row g a b) y) z
  lowAdv (a b : I) (w : List I) : w.length < k → ∃ z, Cv (pds w (adv v (row g a b)) y) z
  rise (a b : I) (w : List I) : w.length ≤ k →
    Cv (e * pds w (row g a b) y) (tag k w * M a b)
  vary (a b : I) (w : List I) : w.length ≤ k →
    Cv (e * pds w (row h a b) y) (tag k w * N a b)
  flow (a b : I) (w : List I) : w.length ≤ k →
    Cv (e * pds w (adv v (row g a b)) y) (tag k w * Q a b)
  drift (a b : I) (w : List I) (j : J) : w.length ≤ k →
    Cv (e * d j * pds w (pd j.succ (row g a b)) y) (tag k w * P j a b)

section

variable {x : Pt} {v : Rates} {G : Tensor} {Z : Vec} {c : ℝ}

lemma row_reg (h : CAt ⊤ G x) (a b : I) : CAt ⊤ (row G a b) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp h a) b

lemma comp_reg {k : ℕ∞} (h : CAt k Z x) (i : I) : CAt k (comp Z i) x :=
  contDiffAt_pi.mp h i

lemma adv_reg {f : F} (h : CAt ⊤ f x) : CAt ⊤ (adv v f) x := by
  unfold adv Source.dilator
  est

lemma slip_reg {k : ℕ∞} (h : CAt k Z x) (j : J) : CAt k (slip v Z j) x := by
  unfold slip Source.dilator
  est

lemma amp_reg {k : ℕ∞} (h : CAt k Z x) : CAt k (amp c Z) x := by
  unfold amp
  est

end
end

/-! ## Product rule bookkeeping

Everything is at a single word w and sequence of sample points y;
we want `σ * pds w f` in the limit, but sometimes have to subtract a
known residue before taking the limit. -/

structure Hears (y : ℋ Pt) (σ : ℋ ℝ) (d : ℝ) (w : List I) (f : F)
    (r : ℋ ℝ) (m : ℝ) : Prop where
  reg : Ev (CAt ⊤ f y)
  cv : Cv (σ * (pds w f y - r)) (d * m)

lemma splits_inner {w : List I} (hw : w ≠ []) :
    ∃ s, splits w = (w, []) :: s ++ [([], w)] ∧ ∀ p ∈ s, p.1 ≠ [] ∧ p.2 ≠ [] := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w i ih =>
    rw [splits_snoc]
    by_cases he : w = []
    · subst w; exact ⟨[], by simp [splits_nil], by simp⟩
    obtain ⟨s, h, hs⟩ := ih he
    refine ⟨s.map (fun p => (p.1 ++ [i], p.2)) ++ [([i], w), (w, [i])] ++
      s.map (fun p => (p.1, p.2 ++ [i])), by simp [h], fun p hp => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((⟨p, hp, rfl⟩ | rfl | rfl) | ⟨p, hp, rfl⟩)
    · exact ⟨by simp, (hs p hp).2⟩
    · exact ⟨by simp, he⟩
    · exact ⟨he, by simp⟩
    · exact ⟨(hs p hp).1, by simp⟩

variable {y : ℋ Pt} {σ : ℋ ℝ} {f g : F} {w : List I}

lemma cheap_list {α : Type} (l : List α) (F : ℋ (α → ℝ))
    (h : ∀ i ∈ l, Cv (σ * F i) 0) :
    Cv (σ * (l.map F).sum) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa [mul_add] using (h a (by simp)).add (ih (fun i hi => h i (.tail _ hi)))

namespace Hears

variable {r s : ℋ ℝ} {d m n : ℝ}

lemma add (a : Hears y σ d w f r m) (b : Hears y σ d w g s n) :
    Hears y σ d w (f+g) (r+s) (m+n) := by
  refine ⟨(a.reg.and b.reg).mono fun h => h.1.add h.2, ?_⟩
  rw [mul_add]
  refine Cv.congr_ev (a.cv.add b.cv) ?_
  evt [a.reg, b.reg] with hf hg
  rw [← mul_add, sub_add_sub_comm, ← pds_add w (hf.lower le_top) (hg.lower le_top)]
  rfl

lemma sum {ι : Type} [Fintype ι] {f : ι → F} {r : ℋ (ι → ℝ)} {m : ι → ℝ}
    (h : ∀ i, Hears y σ d w (f i) (r i) (m i)) :
    Hears y σ d w (fun x => ∑ i, f i x) (∑ i, r i) (∑ i, m i) := by
  have a : Ev (∀ i, CAt ⊤ (f i) y) := eventually_all.mpr fun i => (h i).reg
  refine ⟨a.mono fun h => ContDiffAt.sum fun i _ => h i, ?_⟩
  rw [Finset.mul_sum]
  refine Cv.congr_ev (tendsto_finsetSum Finset.univ (fun i _ => (h i).cv)) ?_
  evt [a]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, pds_sum w (fun i _ => (a i).lower le_top)]

/-- Both endpoints matter. -/
lemma bilinear (hf : Ev (CAt ⊤ f y)) (hg : Ev (CAt ⊤ g y)) (hw : w ≠ [])
    (hm : ∀ p q : List I, (p ++ q).Perm w → p ≠ [] → q ≠ [] →
      Cv (σ * (pds p f y * pds q g y)) 0)
    (hr : Cv (σ * (pds w f y * g y)) (d*m)) :
    Hears y σ d w (f*g) (f y * pds w g y) m := by
  refine ⟨(hf.and hg).mono fun h => h.1.mul h.2, ?_⟩
  rw [← add_zero (d*m)]
  obtain ⟨s, h, hs⟩ := splits_inner hw
  refine Cv.congr_ev (hr.add (cheap_list s (fun p => pds p.1 f y * pds p.2 g y)
    (fun p hp => hm _ _ (splits_perm (by simp [h, hp])) (hs _ hp).1 (hs _ hp).2))) ?_
  evt [hf, hg]
  rw [show pds w (f*g) y = _ from pds_mul w (hf.lower le_top) (hg.lower le_top), h]
  rw [← mul_add]
  simp [← add_assoc]

/-- Only one endpoint matters. -/
lemma trail (hf : Ev (CAt ⊤ f y)) (hg : Ev (CAt ⊤ g y))
    (hm : ∀ p q : List I, (p ++ q).Perm w → q ≠ [] →
      Cv (σ * (pds p f y * pds q g y)) 0)
    (hr : Cv (σ * (pds w f y * g y)) (d*m)) :
    Hears y σ d w (g*f) 0 m := by
  rw [mul_comm g]
  by_cases hw : w = []
  · subst w
    exact ⟨(hf.and hg).mono fun h => h.1.mul h.2, by simp only [sub_zero]; exact hr⟩
  have b := bilinear hf hg hw (fun p q he _ => hm p q he) hr
  refine ⟨b.reg, ?_⟩
  rw [← add_zero (d*m)]
  simpa only [← mul_add, pds_nil, sub_add_cancel, sub_zero] using
    b.cv.add (hm [] w .rfl hw)

end Hears

lemma cheap_right {u v : ℋ ℝ} (hu : ∃ z, Cv u z) (hv : Cv (σ * v) 0) :
    Cv (σ * (u * v)) 0 := by
  obtain ⟨_, hu⟩ := hu
  have h := hu.mul hv
  rw [mul_zero] at h
  exact Cv.congr_ev h (.all (mul_left_comm ..))

/-! ## Splitting Lie -/

/-- Slip advection term. -/
def spin (v : Rates) (Z : Vec) (f : F) : F :=
  fun x => ∑ j : J, slip v Z j x * pd j.succ f x

/-- Like `drag` with frozen matrix argument. -/
@[expose] public def stress (M : Mat 4) (Z : Vec) (x : Pt) (a b : I) : ℝ :=
  ∑ i, M i b * pd a (comp Z i) x

/-- Residue: vector-field derivative, with index lowered. -/
def slot (G : Tensor) (Z : Vec) (x : Pt) (w : List I) (b : I) : ℝ :=
  ∑ i, G x i b * pds w (comp Z i) x

lemma Lie_row (G : Tensor) (Z : Vec) (c : ℝ) (a b : I) (v : Rates) :
    row (Lie G Z c) a b =
      (amp c Z * row G a b +
        (comp Z 0 * adv v (row G a b) + spin v Z (row G a b))) +
        (drag G Z a b + drag G Z b a) := by
  funext x
  simp only [row, Lie, spin, slip, comp, adv, Pi.add_apply, Pi.mul_apply]
  rw [Fin.sum_univ_succ, mul_add (Z x 0)]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  unfold row
  ring

/-! ## Lie-reading via Leibniz -/

variable {x : Pt} {k : ℕ} {v : Rates} {G H : Tensor} {Z : Vec} {c : ℝ}
variable {M N Q : Mat 4} {P : J → Mat 4} {e h : ℋ ℝ} {d : ℋ (X 3)} {L : ℝ} {q : X 3}

/-- Auxiliary hypotheses for reading the Lie relation.

In addition to the scale e in `Burst`, we may have to multiply by some
further bounded h→L to see a limit q of dilation-normalized `slip`. To
prevent leakage through the derivatives of slip into the vertical component,
we require a dim point (M=0) or prior vanishing of the relevant derivatives
at the limit point — only spatial derivatives are relevant here. -/
public structure Moment (v : Rates) (x : Pt) (k : ℕ) (y : ℋ Pt) (e : ℋ ℝ) (d : ℋ (X 3))
    (G H : Tensor) (M N Q : Mat 4) (P : J → Mat 4)
    (Z : Vec) (c : ℝ) (h : ℋ ℝ) (L : ℝ) (q : X 3) : Prop
    extends Burst v x k y e d G H M N Q P where
  lie : Ev (H =ᶠ[𝓝 y] Lie G Z c)
  reg : Ev (CAt ⊤ Z y)
  base : CAt 1 Z x
  scale : Cv h L
  nonzero : Ev (∀ j, d j ≠ 0)
  slip_lim (j) : Cv (h * slip v Z j y / d j) (q j)
  clean : M = 0 ∨ ∀ i : J, pd i.succ (slip v Z 0) x = 0

namespace Moment
variable (H₀ : Moment v x k y e d G H M N Q P Z c h L q)
include H₀

lemma reg_row (a b : I) : Ev (CAt ⊤ (row G a b) y) :=
  H₀.regG.mono fun h => row_reg h a b

lemma reg_comp (i : I) : Ev (CAt ⊤ (comp Z i) y) :=
  H₀.reg.mono fun h => comp_reg h i

lemma faint (w : List I) (hf : CAt w.length f x) :
    Cv (h * e * pds w f y) 0 := by
  simpa using (H₀.scale.mul H₀.tiny).mul
    (H₀.toward.post (hf.pds (l := 0) w (by simp)).continuousAt)

/-- Through degree n, the tested vector field derivatives vanish
upon scaling by he. -/
def Quiet (_ : Moment v x k y e d G H M N Q P Z c h L q) (n : ℕ) :=
  ∀ (p : List I), p.length ≤ n → ∀ i, Cv (h * e * pds p (comp Z i) y) 0

variable {n : ℕ}

lemma slip_quiet (hn : H₀.Quiet n) (p : List I) (hp : p.length ≤ n) (j : J) :
    Cv (h * e * pds p (slip v Z j) y) 0 := by
  let f : F := fun z => Source.dilator v (X.tail z) j
  have hf (z) : CAt ⊤ f z := by unfold f Source.dilator; est
  have cost (u : List I) : ∃ t, Cv (pds u f y) t :=
    ⟨_, H₀.toward.post (((hf x).pds (l := ⊤) u le_top).continuousAt)⟩
  have hs : Hears y (h*e) 1 p (comp Z 0 * f) 0 0 := by
    refine .trail (.all (hf y)) (H₀.reg_comp 0)
      (fun u w he _ => cheap_right (cost u) (hn w (by
        have := he.length_eq; rw [List.length_append] at this; omega) _)) ?_
    rw [mul_zero]
    exact cheap_right (cost p) (hn [] (by simp) _)
  have hh := hs.cv
  simp only [sub_zero, mul_zero] at hh
  have hz := (hn p hp j.succ).sub hh
  rw [sub_self] at hz
  refine Cv.congr_ev hz ?_
  evt [H₀.reg] with hr
  rw [← mul_sub]
  exact congrArg (h * e * ·) (pds_sub p ((comp_reg hr j.succ).lower le_top)
    (CAt.lower ((comp_reg hr 0).mul (hf y)) le_top)).symm

lemma amp_quiet (hn : H₀.Quiet n) (p : List I) (hp : p.length ≤ n) :
    Cv (h * e * pds p (amp c Z) y) 0 := by
  have hz := ((H₀.faint p (CAt.const c)).sub (hn p hp 0)).const_mul 2
  rw [sub_self, mul_zero] at hz
  refine Cv.congr_ev hz ?_
  evt [H₀.reg_comp 0] with hr
  rw [← mul_sub, ← pds_sub p (CAt.const c) (hr.lower le_top), mul_left_comm]
  exact congrArg (h * e * ·) (pds_clm ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    p ((CAt.const c).sub (hr.lower le_top))).symm

section

variable (wk : w.length ≤ k)
include wk

abbrev Read (_ : Moment v x k y e d G H M N Q P Z c h L q)
    (w : List I) := Hears y (h*e) (tag k w) w

omit wk in
lemma edge (hf₁ : ContinuousAt f x) {m : ℝ}
    (high : Cv (e * pds w g y) (tag k w * m)) :
    Cv (h * e * (pds w g y * f y)) (tag k w * (L * f x * m)) := by
  have hz := (H₀.scale.mul high).mul (H₀.toward.post hf₁)
  rw [show L * (tag k w * m) * f x = tag k w * (L * f x * m) by ring] at hz
  simpa only [mul_assoc] using hz

lemma multiply_step (hf : Ev (CAt ⊤ f y)) (hg : Ev (CAt ⊤ g y)) (hf₁ : ContinuousAt f x)
    (cheap : ∀ p : List I, p.length ≤ w.length → Cv (h * e * pds p f y) 0)
    (low : ∀ p : List I, p.length < k → ∃ t, Cv (pds p g y) t)
    {m : ℝ} (high : Cv (e * pds w g y) (tag k w * m)) :
    H₀.Read w (f*g) 0 (L * f x * m) := by
  refine .trail hg hf ?_ (H₀.edge hf₁ high)
  intro p q he hq
  have := he.length_eq; rw [List.length_append] at this
  have := List.length_pos_iff.mpr hq
  exact cheap_right (low p (by omega)) (cheap q (by omega))

variable (hw : w ≠ []) (hn : H₀.Quiet w.length)
include hn

lemma amp_step (a b : I) :
    H₀.Read w (amp c Z * row G a b) 0 (L * amp c Z x * M a b) :=
  H₀.multiply_step wk (H₀.reg.mono fun h => amp_reg h) (H₀.reg_row a b)
    (amp_reg H₀.base).continuousAt
    (H₀.amp_quiet hn) (H₀.low a b) (H₀.rise a b w wk)

lemma adv_step (a b : I) :
    H₀.Read w (comp Z 0 * adv v (row G a b)) 0 (L * Z x 0 * Q a b) :=
  H₀.multiply_step wk (H₀.reg_comp 0)
    ((H₀.reg_row a b).mono fun hr => adv_reg hr)
    (comp_reg H₀.base 0).continuousAt (fun p hp => hn p hp 0)
    (H₀.lowAdv a b) (H₀.flow a b w wk)

variable (wsp : w.length = k → (0 : I) ∉ w)
include wsp

/-- In the spin term, at least one derivative falls on slip. Quiet
vector derivatives suffice to kill this except if order k *still*
falls on the tensor; then we are in the top spatial test (by `wsp`),
and use `clean`. -/
lemma leak_zero (a b : I) (j : J) (p r : List I) (he : (p++r).Perm w)
    (hr : r ≠ []) :
    Cv (h * e * (pds p (pd j.succ (row G a b)) y * pds r (slip v Z j) y)) 0 := by
  have le := he.length_eq; rw [List.length_append] at le
  have pos := List.length_pos_iff.mpr hr
  simp only [← pds_snoc]
  by_cases low : (p ++ [j.succ]).length < k
  · exact cheap_right (H₀.low a b _ low) (H₀.slip_quiet hn r (by omega) j)
  rw [List.length_append, List.length_singleton] at low
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  have hi : i ≠ 0 := fun hi => wsp (by omega) (he.mem_iff.mp (by simp [hi]))
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hp : tag k (p ++ [j.succ]) * (L * pd i.succ (slip v Z j) x * M a b) = 0 := by
    rcases H₀.clean with hm | hd
    · simp [hm]
    unfold tag
    split
    · next e =>
        have : j.succ ∈ List.replicate k vu := e ▸ (by simp)
        have hj : j = 0 := Fin.succ_inj.mp (List.mem_replicate.mp this).2
        subst j
        simp [hd]
    · simp
  rw [← hp]
  exact H₀.edge ((slip_reg H₀.base j).pd (l := 0) i.succ (by simp)).continuousAt
    (H₀.rise a b (p ++ [j.succ]) (by rw [List.length_append, List.length_singleton]; omega))

lemma slip_step (a b : I) (j : J) :
    H₀.Read w (slip v Z j * pd j.succ (row G a b)) 0 (q j * P j a b) := by
  refine .trail ((H₀.reg_row a b).mono fun hr => hr.pd _ le_top)
    (H₀.reg.mono fun hr => slip_reg hr j)
    (H₀.leak_zero wk hn wsp a b j) ?_
  rw [mul_left_comm]
  refine Cv.congr_ev ((H₀.slip_lim j).mul (H₀.drift a b w j wk)) ?_
  evt [H₀.nonzero] with hd
  rw [mul_comm e, mul_assoc (d j), ← mul_assoc, div_mul_cancel₀ _ (hd j)]
  ring

omit wsp
include hw

/-- In drag, the pure word on the Lie field derivative must be
subtracted; all mixed words die by quiet. -/
lemma strain_step (a b i : I) :
    H₀.Read w (row G i b * pd a (comp Z i))
      (G y i b * pds (w ++ [a]) (comp Z i) y) (L * (M i b * pd a (comp Z i) x)) := by
  simp only [pds_snoc]
  rw [mul_comm (M i b), ← mul_assoc]
  refine .bilinear (H₀.reg_row i b) ((H₀.reg_comp i).mono fun hr => hr.pd a le_top) hw ?_
    (H₀.edge ((comp_reg H₀.base i).pd (l := 0) a (by simp)).continuousAt (H₀.rise i b w wk))
  intro p q he hp hq
  have := he.length_eq; rw [List.length_append] at this
  have := List.length_pos_iff.mpr hp
  have := List.length_pos_iff.mpr hq
  simp only [← pds_snoc]
  exact cheap_right (H₀.low i b p (by omega)) (hn _ (by
    rw [List.length_append, List.length_singleton]; omega) i)

lemma drag_step (a b : I) :
    H₀.Read w (drag G Z a b) (slot G Z y (w ++ [a]) b) (L * stress M Z x a b) := by
  rw [stress, Finset.mul_sum]
  exact Hears.sum fun i => H₀.strain_step wk hw hn a b i

include wsp

omit hw in
lemma spin_step (a b : I) :
    H₀.Read w (spin v Z (row G a b)) 0 (∑ j, q j * P j a b) := by
  simpa only [Finset.sum_const_zero] using!
    (Hears.sum fun j => H₀.slip_step wk hn wsp a b j)

def diff (_ : Moment v x k y e d G H M N Q P Z c h L q) (a b : I) :=
  L * N a b - (L * amp c Z x * M a b +
    (L * Z x 0 * Q a b + ∑ j, q j * P j a b) +
    (L * stress M Z x a b + L * stress M Z x b a))

/-- Read the Lie identity, assuming `Quiet` through word length (≥1)
and testing only spatial derivatives if length = k. The slot symmetric part
(both drag residues) remains; thus after scaling must tend to the defect
between left and right readouts — `tag` times some matrix `diff`. -/
lemma sym_step (a b : I) :
    Cv (h * e * (slot G Z y (w ++ [a]) b + slot G Z y (w ++ [b]) a))
      (tag k w * H₀.diff a b) := by
  have u := (((H₀.amp_step wk hn a b).add
    ((H₀.adv_step wk hn a b).add (H₀.spin_step wk hn wsp a b))).add
    ((H₀.drag_step wk hw hn a b).add (H₀.drag_step wk hw hn b a))).cv
  rw [diff, mul_sub, mul_left_comm (tag k w) L]
  refine Cv.congr_ev ((H₀.scale.mul (H₀.vary a b w wk)).sub u) ?_
  evt [H₀.lie] with he
  have hl : row H a b =ᶠ[𝓝 y] row (Lie G Z c) a b :=
    he.mono fun _ e => congrFun₂ e a b
  rw [pds_congr w hl, Lie_row G Z c a b v, ← mul_assoc, ← mul_sub, sub_sub_cancel]
  simp only [zero_add]

end

omit H₀ in
lemma slot_perm {p w : List I} (he : p.Perm w) (hz : CAt ⊤ Z x) (b : I) :
    slot G Z x p b = slot G Z x w b :=
  Finset.sum_congr rfl fun i _ =>
    congrArg (_ * ·) (pds_perm he ((comp_reg hz i).lower le_top))

/-- Cyclic inversion: fix a (k−1)-word (or shorter) p that can't
produce `tag`. The slot with two extra derivatives vanishes after
scaling: it's symmetric in these two, yet asymptotically antisymmetric
between the last one and the index-lowering partner. At top order
we need all indices (even the partner) to be spatial. -/
lemma tri_zero (p : List I) (wk : p.length+1 ≤ k)
    (hp : ∀ i, tag k (p ++ [i]) = 0)
    (hn : H₀.Quiet (p.length+1)) (i a b : I)
    (hs : p.length+1 = k → 0 ∉ p ∧ 0 ≠ i ∧ 0 ≠ a ∧ 0 ≠ b) :
    Cv (h * e * slot G Z y (p ++ [i] ++ [a]) b) 0 := by
  have S (u v t : I) (hu : p.length+1 = k → 0 ∉ p ∧ 0 ≠ u) :
      Cv (h * e * (slot G Z y (p ++ [u] ++ [v]) t +
        slot G Z y (p ++ [u] ++ [t]) v)) 0 := by
    rw [← zero_mul (H₀.diff v t), ← hp u]
    apply H₀.sym_step (by simpa using wk) (by simp) (by simpa using hn)
    simpa using hu
  have S₁ := S i a b (fun e => ⟨(hs e).1, (hs e).2.1⟩)
  have S₂ := S a i b (fun e => ⟨(hs e).1, (hs e).2.2.1⟩)
  have S₃ := S b i a (fun e => ⟨(hs e).1, (hs e).2.2.2⟩)
  have hz := ((S₁.add S₂).sub S₃).div_const 2
  rw [add_zero, sub_zero, zero_div] at hz
  refine Cv.congr_ev hz ?_
  evt [H₀.reg] with hZ
  have swap (a b) : List.Perm (p ++ [a] ++ [b]) (p ++ [b] ++ [a]) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ (.swap ..)
  rewrite [slot_perm (swap a i) hZ, slot_perm (swap b i) hZ, slot_perm (swap b a) hZ]
  ring

/-- Raise index back. -/
lemma release (w : List I) (hw : ∀ b, Cv (h * e * slot G Z y w b) 0)
    (i : I) :
    Cv (h * e * pds w (comp Z i) y) 0 := by
  have hi := H₀.frame.post (Mat.continuousAt_inv H₀.det)
  have hz := tendsto_finsetSum Finset.univ (fun b (_ : b ∈ Finset.univ) =>
    (hw b).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi b) i))
  simp only [zero_mul, Finset.sum_const_zero] at hz
  refine Cv.congr_ev hz ?_
  have hd : Ev ((G y).det ≠ 0) := H₀.frame.eventually (Mat.isOpen_det.mem_nhds H₀.det)
  evt [hd]
  simp only [mul_assoc (h * e), slot, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm (G y _ _) _ ((G y).inv _ _), ← Finset.sum_mul]
  simp_rw [← Mat.mm_apply, Mat.mm_inv hd, Mat.one_apply]
  simp

/-- Prolongation: C¹ gives the base, then proceed by `tri_zero` up to length k. -/
lemma quiet (n : ℕ) (hk : n ≤ k) : H₀.Quiet n := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro p hp i
  by_cases hs : p.length ≤ 1
  · exact H₀.faint p ((comp_reg H₀.base i).lower (by exact_mod_cast hs))
  refine H₀.release p (fun b => ?_) i
  have split (p : List I) (h : 0 < p.length) : ∃ l a, p = l ++ [a] :=
    ⟨_, _, (List.dropLast_append_getLast (List.length_pos_iff.mp h)).symm⟩
  obtain ⟨s, a, rfl⟩ := split p (by omega)
  obtain ⟨r, j, rfl⟩ := split s (by rw [List.length_append, List.length_singleton] at hs; omega)
  simp only [List.length_append, List.length_singleton] at hp
  refine H₀.tri_zero _ (by omega) (fun i => ite_eq_right ?_)
    (ih _ (by omega) (by omega)) _ _ _ (by omega)
  intro he
  replace he := congrArg List.length he
  simp only [List.length_append, List.length_singleton, List.length_replicate] at he
  omega

/-- Length k+1 with one angular derivative. Use `tri_zero` one last time,
keeping the angular index fixed and cycling two vertical indices and
the partner index. -/
lemma angular_slot (a b : I) (ha : 0 ≠ a) (hb : 0 ≠ b) (hv : a ≠ vu) :
    Cv (h * e * slot G Z y (List.replicate k vu ++ [a]) b) 0 := by
  have hk := H₀.high
  let w := List.replicate (k-2) vu
  have len : (w ++ [a]).length + 1 = k := by
    simp only [w, List.length_replicate, List.length_append, List.length_singleton]
    omega
  refine Cv.congr_ev (H₀.tri_zero _ len.le ?_ (H₀.quiet _ len.le) vu vu b ?_) ?_
  · intro i
    refine ite_eq_right fun he => ?_
    have hm : a ∈ List.replicate k vu := he ▸ by simp
    exact hv (List.mem_replicate.mp hm).2
  · have : 0 ≠ vu := by decide
    simp [w, this, ha, hb]
  · evt [H₀.reg] with hZ
    congr 1
    apply slot_perm _ hZ
    have he : List.replicate k vu = w ++ [vu, vu] := by
      conv_lhs => rw [show k = (k-2)+2 by omega, List.replicate_add]
      rfl
    simp only [he, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- Read the Lie relation in the angular block. -/
public theorem angular (a b : I) (ha : 0 ≠ a) (hb : 0 ≠ b)
    (hv : a ≠ vu) (hv' : b ≠ vu) :
    L * N a b = L * amp c Z x * M a b +
      (L * Z x 0 * Q a b + ∑ j, q j * P j a b) +
      (L * stress M Z x a b + L * stress M Z x b a) := by
  have hk := H₀.high
  have hs := H₀.sym_step (w := List.replicate k vu)
    (by simp) (by simp [show k ≠ 0 by omega]) (H₀.quiet _ (by simp))
    (fun _ h => (by decide : 0 ≠ vu) (List.mem_replicate.mp h).2) a b
  simp only [tag, ite_true, one_mul, mul_add] at hs
  have he := tendsto_nhds_unique hs ((H₀.angular_slot a b ha hb hv).add
    (H₀.angular_slot b a hb ha hv'))
  rw [add_zero] at he
  exact sub_eq_zero.mp he

end Moment
end

open scoped PD

open Filter Topology Set

/-! ## Sampling -/

section

variable {k : ℕ}
variable {a : X 3} {f : ℋ (X 3 → ℝ)}

abbrev Foot (k : ℕ) := Tape J ℝ k

lemma closed_symm : IsClosed {t : Foot k | t.Symm} := by
  unfold Tape.Symm
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) (continuous_apply _)

lemma continuous_eval (x : X 3) : Continuous (fun t : Foot k => t.eval x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (Tape.cAt_eval_joint (k := ⊤) (t, x)).continuousAt.comp (f := fun t => (t, x))
      (continuousAt_id.prodMk_nhds tendsto_const_nhds)

lemma on_patch {t : Foot k} (ht : t.Symm) (he : t.eval =ᶠ[𝓝 a] 0) : t = 0 := by
  have ha : AnalyticOnNhd ℝ t.eval univ := by
    intro x _
    unfold Tape.eval HTape.eval
    refine Finset.analyticAt_fun_sum _ fun _ _ =>
      AnalyticAt.fun_smul analyticAt_const (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    refine (Finset.analyticAt_fun_prod _ fun j _ => ?_).fun_smul analyticAt_const
    exact (Axes.coord (i j)).analyticAt _
  have g : t.eval = fun _ => 0 := ha.eq_of_eventuallyEq analyticOnNhd_const he
  rw [← Tape.tape_eval ht, g, tape_zero]

lemma eval_smul (t : Foot k) (z : ℝ) (x : X 3) :
    Tape.eval (z • t) x = z * t.eval x := by
  unfold Tape.eval HTape.eval
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Tape.part, Pi.smul_apply, smul_eq_mul]
  ring

/-- Determines scalar polynomials up to degree k (symmetric tapes). -/
@[expose] public def Determines (k : ℕ) (s : Set (X 3)) : Prop :=
  ∀ t : Tape J ℝ k, t.Symm → (∀ x ∈ s, t.eval x = 0) → t = 0

/-- Any neighborhood contains a finite determining set. -/
public theorem determining (k : ℕ) {s : Set (X 3)} (hs : s ∈ 𝓝 a) :
    ∃ d : Set (X 3), d.Finite ∧ d ⊆ s ∧ Determines k d := by
  let U (x : s) := {t : Foot k | t.eval x ≠ 0}
  have hu (x) : IsOpen (U x) := isOpen_ne_fun (continuous_eval _) continuous_const
  obtain ⟨w, hw⟩ := ((isCompact_sphere (0 : Foot k) 1).inter_right closed_symm).elim_finite_subcover U hu
    (fun t ht => by
      by_contra! h
      have hx (x : s) : t.eval x = 0 := by_contra fun hx => h (mem_iUnion.mpr ⟨x, hx⟩)
      have he := on_patch ht.2 (eventually_of_mem hs (fun x hx' => hx ⟨x, hx'⟩))
      simpa [he] using ht.1)
  refine ⟨Subtype.val '' (w : Set s), w.finite_toSet.image _,
    image_subset_iff.mpr (fun x _ => x.property), fun t ht he => ?_⟩
  by_contra h
  have hv : ‖t‖⁻¹ • t ∈ ⋃ x ∈ w, U x :=
    hw ⟨by simp [norm_smul, h], fun _ _ h => congrArg (‖t‖⁻¹ * ·) (ht h)⟩
  obtain ⟨x, hx, hv⟩ := mem_iUnion₂.mp hv
  exact hv (by rw [eval_smul, he x ⟨x, hx, rfl⟩, mul_zero])

/-- Up to vanishing errors our function is a symmetric Taylor polynomial. -/
structure Reduced (k : ℕ) (f : ℋ (X 3 → ℝ)) : Prop where
  symm : Ev (tape k f 0).Symm
  approx (x : X 3) : Cv (f x - (tape k f 0).eval x) 0

lemma Reduced.read (hf : Reduced k f) {h : ℋ ℝ} {L : ℝ} (hh : Cv h L)
    {t : Foot k} (ht : Cv (h • tape k f 0) t) :
    t.Symm ∧ ∀ x, Cv (h * f x) (t.eval x) := by
  refine ⟨ht.mem_closed closed_symm (hf.symm.mono fun hf _ _ he => congrArg (h * ·) (hf he)), fun x => ?_⟩
  simpa only [eval_smul, mul_sub, sub_add_cancel, mul_zero, zero_add] using
    (hh.mul (hf.approx x)).add (ht.post (continuous_eval x).continuousAt)

/-- Taylor remainder: if derivatives of order k+1 are vanishing, reduce to tapes of order k. -/
lemma reduce
    (hf : ∀ x : X 3, ∀ y : ℋ (X 3), Cv y x →
      Ev (CAt (k+1 : ℕ) f y) ∧ ∀ w : List J, w.length = k+1 → Cv (pds w f y) 0) :
    Reduced k f := by
  have reg := (hf _ _ (cv_const (a := 0))).1.mono fun h => h.lower (Nat.cast_le.mpr k.le_succ)
  refine ⟨reg.mono fun h => tape_symm h, fun x => ?_⟩
  have seg : Ev (∀ t ∈ Icc (0 : ℝ) 1, CAt (k+1 : ℕ) f (0 + t • x)) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    obtain ⟨_, _, ht⟩ := exists_cv_mem isCompact_Icc ht
    exact (hf _ _ (cv_const.add (ht.smul cv_const))).1
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp (seg.mono fun h => taylor_norm h)
  obtain ⟨_, _, ht₀⟩ := exists_cv_mem isCompact_Icc (ht.mono fun h => h.1)
  obtain ⟨ht', hp⟩ := hf _ _ ((cv_const (a := 0)).add (ht₀.smul (cv_const (a := x))))
  have hit : Cv (iteratedFDeriv ℝ (k+1) f (0 + t • x) (fun _ => x)) 0 := by
    refine Cv.congr_ev ?_ (ht'.mono fun h => (iter_expansion h (fun _ => x)).symm)
    simpa only [smul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i (_ : (i : Fin (k+1) → J) ∈ Finset.univ) => (cv_const (a := ∏ j, Axes.coord (i j) x)).smul
        (hp (List.ofFn i) List.length_ofFn))
  have hc := hit.norm.const_mul 2
  rw [norm_zero, mul_zero] at hc
  refine squeeze_zero_norm' ((ht.and reg).mono fun h => ?_) hc
  have e := evalAt_radPoly h.2 x
  rw [sub_zero, Tape.evalAt, sub_zero] at e
  change (tape k f 0).eval x = _ at e
  simpa only [e, zero_add] using h.1.2

lemma test_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {z : ℋ E}
    (test : ∀ {h : ℋ ℝ} {L : ℝ}, Cv h L → ∀ {t}, Cv (h • z) t → t = 0) :
    Cv z 0 := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change Ev (dist z 0 < ε)
  simp only [dist_zero_right]
  by_contra bad
  have b := (Ev.not_iff.mpr bad).mono fun h => not_lt.mp h
  obtain ⟨_, _, hh⟩ := exists_cv_mem isCompact_Icc (b.mono fun h =>
    show ‖z‖⁻¹ ∈ Icc 0 ε⁻¹ from ⟨by positivity, inv_anti₀ hε h⟩)
  obtain ⟨t, ht, ht'⟩ := exists_cv_mem (isCompact_sphere (0 : E) 1)
    (x := ‖z‖⁻¹ • z) (b.mono fun h => by simp [norm_smul, (hε.trans_le h).ne'])
  simp [test hh ht'] at ht

/-- Three families, polynomial up to vanishing errors. Test their values
on determining sets, with any common bounded rescaling that gives finite
limits. -/
lemma sample {s : J → Set (X 3)} (hs : ∀ j, Determines k (s j))
    {F : ℋ (J → X 3 → ℝ)} (hf : ∀ j, Reduced k (F j))
    (test : ∀ (h : ℋ ℝ) (L : ℝ), Cv h L →
      ∀ (i : J) (x : X 3), x ∈ s i → ∀ q : X 3,
        (∀ j, Cv (h * F j x) (q j)) → q i = 0) :
    ∀ j, Cv (tape k (F j) 0) 0 ∧ ∀ x, Cv (F j x) 0 := by
  let T : ℋ (J → Foot k) := fun j => tape k (F j) 0
  have ht : Cv T 0 := test_zero fun hh _ ht =>
    let read j := (hf j).read hh (tendsto_pi_nhds.mp ht j)
    funext fun i => hs i _ (read i).1 fun x hx =>
      test _ _ hh i x hx _ (fun j => (read j).2 x)
  intro j
  have hj : Cv (tape k (F j) 0) 0 := tendsto_pi_nhds.mp ht j
  refine ⟨hj, fun x => ?_⟩
  have e : Tape.eval (0 : Foot k) x = 0 := by
    simpa using eval_smul (0 : Foot k) 0 x
  rw [← e]
  simpa only [one_mul] using
    ((hf j).read (t := 0) (cv_const (a := 1)) (by simpa only [one_smul])).2 x

end

variable {k : ℕ}

open Cyl

/-- Accumulation point. -/
@[expose] public def pole (t : ℝ) : Pt := X.cons t focus

/-- Translated and anisotropically scaled spatial slice. Lives in aligned coordinates. -/
@[expose] public def spot (t : ℝ) (d : X 3) (x : X 3) : Pt :=
  X.cons t (focus + d * x)

public theorem spot_cv (t : ℝ) {d y : ℋ (X 3)} (hd : Cv d 0)
    {x : X 3} (hy : Cv y x) :
    Cv (spot t d y) (pole t) := by
  have hc : Continuous (X.cons (d := 3) t) := by fun_prop
  have h : Cv (focus + d * y) focus := by simpa using
    (show Cv focus focus from tendsto_const_nhds).add (hd.mul hy)
  exact h.post hc.continuousAt

public theorem spot_reg (t : ℝ) (d x : X 3) : CAt ⊤ (spot t d) x := by
  unfold spot; est

public theorem spot_pd (t : ℝ) (d x : X 3) (i : J) :
    pd i (spot t d) x = d i • axis Pt i.succ := by
  unfold spot
  pdiff
  funext j
  cases j using Fin.cases with
  | zero => simp [i.succ_ne_zero.symm]
  | succ j => by_cases h : j = i <;> simp [h]

section
variable {d : ℋ (X 3)} {t : ℝ}

lemma scale_id (d y : X 3) {f : F}
    (w : List J) (hf : CAt w.length f (spot t d y)) (r : ℝ) :
    pds w (fun x => f (spot t d x) / r) y =
      ((w.map d).prod / r) * pds (w.map Fin.succ) f (spot t d y) := by
  simp only [div_eq_inv_mul]
  refine (pds_steps_clm (r⁻¹ • ContinuousLinearMap.id ℝ ℝ) Fin.succ d
    (fun z => (spot_reg t d z).diff le_top) (spot_pd t d) w hf).trans ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, smul_eq_mul, mul_comm _ r⁻¹]

/-- Field is vanishing after dilation-normalization at all spot parameters;
jet at the pole vanishes in those entries that have input rate ≤ output rate
(as detected by the inequality on dilation factors). -/
public structure Decoded (d : ℋ (X 3)) (t : ℝ) (k : ℕ) (Y : J → F) : Prop where
  value (j : J) (x : X 3) : Cv (Y j (spot t d x) / d j) 0
  kill (j : J) (w : List J) (hw : w.length ≤ k) (he : Ev (d j ≤ (w.map d).prod)) :
    pds (w.map Fin.succ) (Y j) (pole t) = 0

/-- Dilation-normalized sampling test on the spatial field. Assume
high-enough order has input rate strictly larger than any output rate;
the high derivatives after normalization vanish, so `reduce` and `sample` apply. -/
public theorem decode {s : J → Set (X 3)} (hs : ∀ j, Determines k (s j))
    (hd : Cv d 0) (hp : Ev (∀ j, 0 < d j))
    (hg : ∀ (w : List J), w.length = k+1 → ∀ j, Cv ((w.map d).prod / d j) 0)
    {Y : J → F} (hY : ∀ j, CAt (k+1 : ℕ) (Y j) (pole t))
    (test : ∀ (h : ℋ ℝ) (L : ℝ), Cv h L →
      ∀ (i : J) (x : X 3), x ∈ s i → ∀ q : X 3,
        (∀ j, Cv (h * Y j (spot t d x) / d j) (q j)) → q i = 0) :
    Decoded d t k Y := by
  let F : ℋ (J → X 3 → ℝ) := fun j x => Y j (spot t d x) / d j
  have hf (j) : Reduced k (F j) := by
    refine reduce fun x y hy => ?_
    have hz := spot_cv t hd hy
    have hr : Ev (CAt (k+1 : ℕ) (Y j) (spot t d y)) := hz.eventually (hY j).ev_nat
    constructor
    · evt [hr, hp]
      exact (hr.comp y ((spot_reg t d y).lower le_top)).div contDiffAt_const (hp j).ne'
    · intro w hw
      have hh := (hg w hw j).mul
        (hz.post ((hY j).pds (l := 0) (w.map Fin.succ) (by simp [hw])).continuousAt)
      rw [zero_mul] at hh
      exact Cv.congr_ev hh (hr.mono fun hr => (scale_id d y w
        (hr.lower (Nat.cast_le.mpr hw.le)) (d j)).symm)
  have h := sample hs hf
    (fun h L hh i x hx q hq => test h L hh i x hx q
      (fun j => by simp only [mul_div_assoc]; exact hq j))
  refine ⟨fun j => (h j).2, fun j w hw he => ?_⟩
  have hz : Cv (pds w (F j) 0) 0 := tendsto_pi_nhds.mp (h j).1 ⟨w, hw⟩
  refine norm_le_zero_iff.mp ((ge_of_tendsto hz.norm ?_).trans norm_zero.le)
  suffices Ev (‖pds (w.map Fin.succ) (Y j) (pole t)‖ ≤ ‖pds w (F j) 0‖) from this
  evt [hp, he]
  have ep : spot t d 0 = pole t := by simp [spot, pole]
  have hr : CAt w.length (Y j) (spot t d 0) :=
    ep.symm ▸ (hY j).lower (Nat.cast_le.mpr (Nat.le_succ_of_le hw))
  unfold F
  rw [scale_id d 0 w hr, ep, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (((one_le_div (hp j)).mpr he).trans (le_abs_self _))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker

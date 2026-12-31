module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.PoseKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.PoseStackLimit

/-!
# Level-sector spectral tests

In the first harmonic the minority velocity and energy columns are
detuned to high frequencies. To preclude bad growth there, it suffices
to know a **semidefinite** correction after subtracting real speeds,
provided the limiting coupling of signatures has the right sign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Vane

set_option autoImplicit false

@[expose] public section
noncomputable section

open WGeo Mem ZoomCalc Ultra Fan Keel Pins TrackBand Matrix Dome
open Sum (inl inr)
open Complex (I)
open scoped ComplexConjugate

variable {M N : Type} [Fintype M] [Fintype N]

/-- Leading test at bounded frequencies. -/
structure Margin (a g : Matrix M M ℂ) (b : ℝ) : Prop where
  inj : ∀ x, g *ᵥ x = 0 → x = 0
  test : ∀ (z : ℂ), b ≤ |z.im| → ∀ x, a *ᵥ x = z • (g *ᵥ x) → x = 0

section
variable [Zoom]
variable [DecidableEq N]

/-- Detuning scale is `t²`. We only use the actual speeds to subtract
row multiples of the signature inside the second block and in the
isotropy identity; these speeds are constant on limiting clusters. -/
structure Vibe (M N : Type) where
  a : Matrix M M ℂ
  g : Matrix M M ℂ
  coupling : Matrix M N ℂ
  t : KC
  speed : N → KC
  rate : N → ℂ
  dial : N → KC
  sign : N → ℂ

namespace Vibe

variable (v : Vibe M N)

structure Good (b : ℝ) : Prop where
  margin : Margin v.a v.g b
  ne : v.t ≠ 0
  real : conj v.t = v.t
  scale : Shadows v.t⁻¹ 0
  drift (i) : Shadows (v.t⁻¹^2 * v.speed i) (v.rate i)
  cluster (i j) : v.rate i = v.rate j → v.speed i = v.speed j
  rate (i) : v.rate i ≠ 0
  level (i) : Shadows (v.dial i) (v.sign i)
  sign (i) : v.sign i ≠ 0
  /-- Leading energy correction from detuning the two signature
  blocks against one another, strictly positive on potential bad modes. -/
  current (y : N → ℂ) (ny : y ≠ 0) (q : ℂ) (far : ∀ i, q ≠ v.rate i → y i = 0)
    (iso : ∑ i, conj (y i) * (v.sign i * y i) = 0)
    (x : M → ℂ) (eq : v.g *ᵥ x + v.coupling *ᵥ y = 0) :
    0 < (∑ i, conj (y i) * (-(v.rate i * (v.couplingᴴ *ᵥ x) i))).re

structure Shape (A G : Matrix (M ⊕ N) (M ⊕ N) KC) (R : Matrix N N KC) : Prop where
  a (i j) : Shadows (A (inl i) (inl j)) (v.a i j)
  g (i j) : Shadows (G (inl i) (inl j)) (v.g i j)
  faint (i j) : Shadows (A (inl i) (inr j)) 0
  pulse (i j) : Shadows (v.t * G (inl i) (inr j)) (v.coupling i j)
  diag (i j) : Shadows (v.t * (G (inr i) (inr j) - diagonal v.dial i j)) 0
  offset (i j) : Shadows (A (inr i) (inr j) - v.speed i * G (inr i) (inr j) - R i j) 0
  psd (y) : 0 ≤ (star y ⬝ᵥ R *ᵥ y).re
  slow (i j) : Shadows (v.t⁻¹ * R i j) 0

variable {A G : Matrix (M ⊕ N) (M ⊕ N) KC} {R : Matrix N N KC}

structure Storm (A G : Matrix (M ⊕ N) (M ⊕ N) KC) (R : Matrix N N KC)
    (z : KC) (y : M ⊕ N → KC) (n : N → ℂ) (b : ℝ) : Prop where
  ok : v.Good b
  shape : v.Shape A G R
  herm : Aᴴ = A
  gram : Gᴴ = G
  ghost : Ghost A G z y
  quiet : Shadows (y ∘ inl) 0
  loud : Shadows (y ∘ inr) n
  sound : n ≠ 0

variable {v} {b : ℝ} {z : KC} {y : M ⊕ N → KC} {m : M → ℂ} {n : N → ℂ}

local notation "l" => y ∘ inl
local notation "r" => y ∘ inr

omit [DecidableEq N] in section

theorem first (G : Matrix (M ⊕ N) (M ⊕ N) KC) :
    (G *ᵥ y) ∘ inl = G.toBlocks₁₁ *ᵥ l + G.toBlocks₁₂ *ᵥ r := by
  nth_rw 1 [← fromBlocks_toBlocks G]
  rw [fromBlocks_mulVec]
  rfl

theorem second (G : Matrix (M ⊕ N) (M ⊕ N) KC) (i) :
    (G *ᵥ y) (inr i) = (G.toBlocks₂₁ *ᵥ l) i + (G.toBlocks₂₂ *ᵥ r) i := by
  nth_rw 1 [← fromBlocks_toBlocks G]
  rw [fromBlocks_mulVec]
  rfl

theorem first_shadow {g : Matrix M M ℂ} (h : Shadows G.toBlocks₁₁ g)
    (cross : Shadows G.toBlocks₁₂ 0) (L : Shadows l m) (T : Shadows r n) :
    Shadows ((G *ᵥ y) ∘ inl) (g *ᵥ m) := by
  rw [first]
  simpa only [zero_mulVec,add_zero] using (mv h L).add (mv cross T)

theorem Good.down (g : v.Good b) {x : KC} {x₀} (h : Shadows (v.t * x) x₀) :
    Shadows x 0 := by
  simpa only [inv_mul_cancel_left₀ g.ne, zero_mul] using g.scale.mul h

end

theorem Shape.firstA (s : v.Shape A G R) (L : Shadows l m) (T : Shadows r n) :
    Shadows ((A *ᵥ y) ∘ inl) (v.a *ᵥ m) :=
  first_shadow (shadows_matrix_iff.mpr s.a) (shadows_matrix_iff.mpr s.faint) L T

theorem Shape.firstG (s : v.Shape A G R) (g : v.Good b)
    (L : Shadows l m) (T : Shadows r n) :
    Shadows ((G *ᵥ y) ∘ inl) (v.g *ᵥ m) :=
  first_shadow (shadows_matrix_iff.mpr s.g)
    (shadows_matrix_iff.mpr (fun i j => g.down (s.pulse i j))) L T

theorem rise (g : v.Good b) (s : v.Shape A G R)
    (ha : Aᴴ = A) (hg : Gᴴ = G)
    (gh : Ghost A G z y) (bad : ∀ z₀, Shadows z z₀ → b ≤ |z₀.im|) :
    ∃ y' n', v.Storm A G R z y' n' b := by
  obtain ⟨x,c,h,sx,ne⟩ := gh.normalized
  have L : Shadows (x ∘ inl) (c ∘ inl) := .pi fun _ => sx.apply _
  have T : Shadows (x ∘ inr) (c ∘ inr) := .pi fun _ => sx.apply _
  have quiet : c ∘ inl = 0 := by
    by_contra nz
    obtain ⟨_,sz,eq⟩ :=
      frequency (s.firstA L T) (s.firstG g L T)
        (fun k => nz (g.margin.inj _ k)) (by rw [h.eig]; rfl)
    exact nz (g.margin.test _ (bad _ sz) _ eq)
  refine ⟨_, _, g, s, ha, hg, h, quiet ▸ L, T, fun hz => ne (funext ?_)⟩
  rintro (i|i)
  · exact congrFun quiet i
  · exact congrFun hz i

namespace Storm

variable (s : v.Storm A G R z y n b)
include s

local notation "t" => v.t
local notation "aV" => A *ᵥ y
local notation "gV" => G *ᵥ y
local notation "gv" => (gV) ∘ inr

theorem quietA : Shadows ((aV) ∘ inl) 0 := by
  simpa only [mulVec_zero] using s.shape.firstA s.quiet s.loud

theorem quietG : Shadows ((gV) ∘ inl) 0 := by
  simpa only [mulVec_zero] using s.shape.firstG s.ok s.quiet s.loud

theorem leak : Shadows A.toBlocks₂₁ 0 := by
  rw [← s.herm]
  exact shadows_matrix_iff.mpr fun i j => by
    simpa only [map_zero] using! (s.shape.faint j i).conj

theorem scan : Shadows (t • G.toBlocks₂₁) v.couplingᴴ := by
  rw [← s.gram]
  refine shadows_matrix_iff.mpr (fun i j => ?_)
  have h := (s.shape.pulse j i).conj
  rw [map_mul,s.ok.real] at h
  exact h

theorem wave (i) : Shadows (t * ((gv) i - v.dial i * (r) i)) 0 := by
  have d : Shadows (t • (G.toBlocks₂₂ - diagonal v.dial)) 0 :=
    shadows_matrix_iff.mpr s.shape.diag
  have h := ((mv s.scan s.quiet).apply i).add ((mv d s.loud).apply i)
  rw [Function.comp_apply,second,add_sub_assoc,mul_add]
  simpa only [smul_mulVec,sub_mulVec,Pi.smul_apply,Pi.sub_apply,mulVec_diagonal,
    mulVec_zero,zero_mulVec,Pi.zero_apply,add_zero] using! h

theorem loudG (i) : Shadows ((gv) i) (v.sign i * n i) := by
  simpa only [sub_add_cancel,zero_add] using
    (s.ok.down (s.wave i)).add ((s.ok.level i).mul (s.loud.apply i))

theorem null : ∑ i, conj (n i) * (v.sign i * n i) = 0 := by
  have h := (dot (vs s.quiet) s.quietG).add
    (dot (vs s.loud) (Shadows.pi s.loudG))
  rw [dotProduct_zero, zero_add] at h
  have e := s.ghost.iso
  rw [dotProduct,Fintype.sum_sum_type] at e
  exact h.uniq (show Shadows _ 0 from e.symm ▸ Shadows.zero)

local notation "w" => v.speed

theorem reading (i) :
    Shadows ((z-w i)*(gv) i - (R *ᵥ r) i + w i * (G.toBlocks₂₁ *ᵥ l) i) 0 := by
  have d : Shadows (A.toBlocks₂₂ - diagonal w * G.toBlocks₂₂ - R) 0 := by
    refine shadows_matrix_iff.mpr fun j k => ?_
    rw [Matrix.sub_apply,Matrix.sub_apply,diagonal_mul]
    exact s.shape.offset j k
  have h := ((mv s.leak s.quiet).apply i).add ((mv d s.loud).apply i)
  have eq : z * (gv) i = (aV) (inr i) := by rw [s.ghost.eig]; rfl
  rw [sub_mul,eq,second,Function.comp_apply,second,mul_add]
  rw [sub_mulVec,sub_mulVec,← mulVec_mulVec,Pi.sub_apply,Pi.sub_apply,mulVec_diagonal,
    zero_mulVec,zero_mulVec,Pi.zero_apply,add_zero] at h
  convert h using 1
  abel

theorem whisper (i) : Shadows (t⁻¹ * ((z-w i)*(gv) i)) 0 := by
  have slow : Shadows (t⁻¹ • R) 0 := shadows_matrix_iff.mpr s.shape.slow
  have h := ((s.ok.scale.mul (s.reading i)).sub
    ((s.ok.drift i).mul ((mv s.scan s.quiet).apply i))).add ((mv slow s.loud).apply i)
  simp only [smul_mulVec,Pi.smul_apply,smul_eq_mul,mulVec_zero,zero_mulVec,Pi.zero_apply,
    mul_zero,sub_zero,add_zero] at h
  convert h using 1
  have ne := s.ok.ne
  field_simp
  abel

theorem tune : ∃ i, Shadows (t⁻¹^2*z) (v.rate i) := by
  obtain ⟨i,ni⟩ := Function.ne_iff.mp s.sound
  have vi := mul_ne_zero (s.ok.sign i) ni
  have h := ((s.ok.scale.mul (s.whisper i)).div (s.loudG i) vi).add (s.ok.drift i)
  rw [← mul_assoc _ _ ((gv) i), ← mul_assoc _ _ ((gv) i),
    mul_div_cancel_right₀ _ ((s.loudG i).ne_zero vi),
    ← mul_assoc, ← pow_two, mul_sub, sub_add_cancel, mul_zero, zero_div, zero_add] at h
  exact ⟨i,h⟩

variable {q : ℂ} (sq : Shadows (v.t⁻¹^2*z) q)
include sq

theorem far (i) (ne : q ≠ v.rate i) :
    Shadows (t * (gv) i) 0 := by
  have d := sq.sub (s.ok.drift i)
  rw [← mul_sub] at d
  have h := (s.whisper i).div d (sub_ne_zero.mpr ne)
  rw [zero_div] at h
  convert h using 1
  rw [eq_div_iff (d.ne_zero (sub_ne_zero.mpr ne))]
  have := s.ok.ne
  field_simp

theorem far' (i) (ne : q ≠ v.rate i) : Shadows (t * (r) i) 0 := by
  have h := ((s.far sq i ne).sub (s.wave i)).div (s.ok.level i) (s.ok.sign i)
  rwa [mul_sub,sub_sub_cancel, mul_left_comm, mul_div_cancel_left₀ _ ((s.ok.level i).ne_zero (s.ok.sign i)),
    sub_zero,zero_div] at h

theorem silent (nq : q ≠ 0) (i) :
    Shadows (t^2 * (gV) (inl i)) 0 := by
  have h := (s.quietA.apply i).div sq nq
  rw [Pi.zero_apply,zero_div,s.ghost.eig,Function.comp_apply,Pi.smul_apply,smul_eq_mul] at h
  convert h using 1
  rw [eq_div_iff (sq.ne_zero nq)]
  have := s.ok.ne
  field_simp

theorem answer (nq : q ≠ 0) :
    ∃ x, Shadows (t • l) x ∧ v.g *ᵥ x + v.coupling *ᵥ n = 0 := by
  classical
  have h : Shadows (t • ((gV) ∘ inl)) 0 := by
    refine Shadows.pi fun i => ?_
    have hi := s.silent sq nq i
    rw [pow_two,mul_assoc] at hi
    exact s.ok.down hi
  rw [first,smul_add, ← mulVec_smul, ← smul_mulVec] at h
  have pulse : Shadows (t • G.toBlocks₁₂) v.coupling := shadows_matrix_iff.mpr s.shape.pulse
  have sub := h.sub (mv pulse s.loud)
  rw [add_sub_cancel_right,zero_sub] at sub
  have ne := det_ne s.ok.margin.inj
  obtain ⟨nu,inv⟩ := regular (show Shadows G.toBlocks₁₁ v.g from
    shadows_matrix_iff.mpr s.shape.g) ne
  have x := mv inv sub
  rw [mulVec_mulVec,nonsing_inv_mul _ nu.isUnit,one_mulVec] at x
  exact ⟨_,x,by rw [mulVec_mulVec,mul_nonsing_inv _ ne.isUnit,one_mulVec,neg_add_cancel]⟩

theorem major_energy (nq : q ≠ 0) (j : N) :
    Shadows (∑ i, conj ((l) i) * ((z-w j) * (gV) (inl i))) 0 := by
  rw [← Finset.sum_const_zero (s := Finset.univ (α := M))]
  refine Shadows.sum fun i _ => ?_
  have h := (s.quiet.apply i).conj.mul ((sq.sub (s.ok.drift j)).mul (s.silent sq nq i))
  rw [mul_zero,mul_zero,← mul_sub,mul_right_comm _ (z-w j)] at h
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ s.ok.ne),
    mul_comm _ (z-w j)] at h
  exact h

theorem minor_off (j : N) (eq : q = v.rate j) (i) :
    Shadows (conj ((r) i) * ((w i-w j) * (gv) i)) 0 := by
  by_cases ne : q = v.rate i
  · rw [s.ok.cluster _ _ (ne.symm.trans eq), sub_self,zero_mul,mul_zero]
    exact Shadows.zero
  have h := (s.far' sq i ne).conj.mul
    (((s.ok.drift i).sub (s.ok.drift j)).mul (s.far sq i ne))
  rw [mul_zero,mul_zero,← mul_sub,map_mul,s.ok.real] at h
  convert h using 1
  have := s.ok.ne
  field_simp

theorem minor_energy (j : N) (eq : q = v.rate j) {x} (sx : Shadows (t • l) x) :
    Shadows (∑ i, conj ((r) i) * ((z-w j)*(gv) i - (R *ᵥ r) i))
      (∑ i, conj (n i) * (-(v.rate i * (v.couplingᴴ *ᵥ x) i))) := by
  refine Shadows.sum fun i _ => ?_
  have drift : Shadows (w i * (G.toBlocks₂₁ *ᵥ l) i) (v.rate i * (v.couplingᴴ *ᵥ x) i) := by
    have h := (s.ok.drift i).mul ((mv s.scan sx).apply i)
    rw [smul_mulVec,mulVec_smul,← mul_smul,Pi.smul_apply,smul_eq_mul,← pow_two] at h
    convert h using 1
    have := s.ok.ne
    field_simp
  have h := (s.reading i).sub drift
  rw [add_sub_cancel_right,zero_sub] at h
  have hs := ((s.loud.apply i).conj.mul h).add (s.minor_off sq j eq i)
  rwa [← mul_add, sub_add_eq_add_sub _ ((R *ᵥ r) i), ← add_mul,
    sub_add_sub_cancel, add_zero] at hs

omit sq in
theorem calm : False := by
  obtain ⟨j,tune⟩ := s.tune
  obtain ⟨x,sx,eq⟩ := s.answer tune (s.ok.rate j)
  have drift := s.ok.current n s.sound (v.rate j)
    (fun i h => (s.loud.apply i).uniq (s.ok.down (s.far' tune i h))) s.null x eq
  have both := (s.major_energy tune (s.ok.rate j) j).add (s.minor_energy tune j rfl sx)
  simp only [mul_sub,Finset.sum_sub_distrib] at both
  have null : ∑ i, conj (y i) * ((z-w j) * (gV) i) = 0 := by
    change star y ⬝ᵥ (z-w j) • (gV) = 0
    rw [dotProduct_smul,s.ghost.iso,smul_zero]
  rw [Fintype.sum_sum_type] at null
  simp only [Function.comp_apply] at both
  rw [← add_sub_assoc,null,zero_sub,zero_add] at both
  have pos := both.re.pos drift
  rw [KC.neg_re, neg_pos] at pos
  exact (s.shape.psd (r)).not_gt pos

end Storm

theorem Shape.test (s : v.Shape A G R) (g : v.Good b)
    (ha : Aᴴ = A) (hg : Gᴴ = G)
    (gh : Ghost A G z y) (bad : ∀ z₀, Shadows z z₀ → b ≤ |z₀.im|) : False :=
  let ⟨_,_,s⟩ := rise g s ha hg gh bad
  s.calm

theorem Shape.signature (s : v.Shape A G R) (g : v.Good b)
    (hg : Gᴴ = G) :
    ∃ G₀, Shadows G G₀ ∧ ∀ x, G₀ *ᵥ x = 0 → x = 0 := by
  classical
  refine ⟨fromBlocks v.g 0 0 (diagonal v.sign), shadows_matrix_iff.mpr (fun i j => ?_),
    fun x hx => ?_⟩
  · rcases i with i|i <;> rcases j with j|j
    · exact s.g i j
    · exact g.down (s.pulse i j)
    · rw [← hg,conjTranspose_apply]
      simpa only [map_zero] using! (g.down (s.pulse j i)).conj
    · have h : Shadows (diagonal v.dial i j) (diagonal v.sign i j) := by
        rw [diagonal_apply,diagonal_apply]
        split
        · exact g.level i
        · exact Shadows.zero
      simpa only [sub_add_cancel,zero_add] using! (g.down (s.diag i j)).add h
  · by_contra ne
    have e := exists_mulVec_eq_zero_iff.mp ⟨x,ne,hx⟩
    rw [det_fromBlocks_zero₁₂,det_diagonal] at e
    exact (mul_ne_zero (det_ne g.margin.inj)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => g.sign _)) e

omit [DecidableEq N] in
theorem Good.speed (g : v.Good b) (p : ExactPrice 0 v.t) (i) : Price 0 (v.speed i) := by
  zprice [(g.drift i).price,p]

theorem Shape.price (s : v.Shape A G R) (g : v.Good b) (p : ExactPrice 0 v.t)
    (ha : Aᴴ = A) (hg : Gᴴ = G) : Price 0 A := by
  rintro (i|i) (j|j)
  · exact (s.a i j).price
  · exact (s.faint i j).price
  · rw [← ha]
    exact (s.faint j i).price.conj
  · obtain ⟨_,h,_⟩ := s.signature g hg
    zprice [(s.offset i j).price,(s.slow i j).price,
      h.price.entry (inr i) (inr j),g.speed p i,p]

end Vibe
end

variable [Request] [Design] [Book]

def limit := book.factor * 0.45

theorem limit_pos : 0 < limit := mul_pos factor_pos (by norm_num)

section
variable [Block]

abbrev zoom : KC := (plank : KC)⁻¹

omit [Book] in theorem zoom_price : ExactPrice (-(2 * rise)) zoom := plank_price.ofK.inv

omit [Book] in theorem real_zoom : conj zoom = zoom := by rw [zoom,map_inv₀,KC.conj_ofK]

theorem poor {z : KC} (bad : 0.898 < |(KC.I * cursor * z).re|)
    (z₀) (sz : Shadows (zoom * z) z₀) : limit ≤ |z₀.im| := by
  have p := mul_pos factor_pos target_pos
  have q := (Shadows.real _).pos p
  have id : K.real (book.factor * target) * (KC.I * cursor * z).re = (zoom * z).im := by
    simp only [KC.mul_re, KC.mul_im, KC.I_re, KC.I_im, KC.ofK_im, KC.ofK_re, zero_mul,
      one_mul, zero_add, sub_zero, zero_sub, zoom, ← KC.ofK_inv, add_zero]
    rw [cursor, ← map_mul, mul_inv, neg_mul, neg_neg, ← mul_assoc,
      mul_inv_cancel_left₀ q.ne']
  have lo : book.factor * 0.45 ≤ book.factor * target * 0.898 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by unfold target; norm_num) factor_pos.le
  refine lo.trans ((Shadows.real _).le sz.im.abs ?_)
  rw [← id, abs_mul, abs_of_pos q, map_mul, show K.real 0.898 = 0.898 by norm_num [map_ofNat]]
  exact mul_le_mul_of_nonneg_left bad.le q.le

variable [Loom] [WGeo.Prime] [Rotor] [Through]

abbrev B (L k : K) := band L cursor k true
abbrev h (k : K) := H 0 k true

variable [DecidableEq M] [DecidableEq N]

abbrev Graph (L k : K) (C U : M → pins.V) (t : ℝ) :=
  Course (B L k) (h k) C U (2*rise) t (2*rise)

/-- Normalized energy matrix and signature. -/
def energy (k : K) (C : M → pins.V) := zoom • pairing (h k) C
def signature (C : M → pins.V) := pairing Fan.J C

structure Control (L k : K) (C U : M → pins.V) (t : ℝ) : Prop where
  good : (B L k).Good
  herm : Herm (h k)
  ballast : ∃ u c, Ballast (B L k) (h k) C (2*rise) u c
  narrow (i) : Thin (C i)
  scale (i) : Price (-10) (C i)
  gate (i) : Thin (U i)
  test (v) (hv : pins.row U v = 0) (hn : Thin v) (hp : Price 0 v) :
    (Low 0 v → Negative (h k) v) ∧
    (∀ i, Price 0 ((C i).ip (Fan.J v))) ∧
    (∀ i, Price t ((C i).ip (h k v)))

variable {L k : K} [TrackTheory] [GenericTheory] [SmallBook]

section
variable {C U : M → pins.V} {t : ℝ}

omit [GenericTheory] [SmallBook] in
theorem Control.graph (co : Control L k C U t)
    (scale : rise ≤ t ∧ t ≤ 2*rise) (p : Price 0 (energy k C))
    (g : ∃ G, Shadows (signature C) G ∧ ∀ x, G *ᵥ x = 0 → x = 0) :
    Nonempty (Graph L k C U t) := by
  refine Hull.course ⟨co.good,co.herm,co.ballast,co.narrow,co.scale,g,co.gate,
    ⟨(by linarith only [scale.1,range.1]),scale.2,(by linarith only [scale.1]),le_rfl⟩,
    fun i j => ?_,co.test⟩
  have h : Price 0 (zoom * (C i).ip (h k (C j))) := p.entry i j
  zprice [h,zoom_price]

/-- Bounded regime (zero harmonic), with some power room on excitation tests. -/
theorem Control.gentle (co : Control L k C U 1.1)
    {a g} (mg : Margin a g limit)
    (p : Shadows (energy k C) a)
    (s : Shadows (signature C) g)
    (size : Fintype.card M ≤ 100 * book.n) :
    (B L k).Stable (c 19) := by
  obtain ⟨d⟩ := co.graph ⟨by linarith only [range.2],by linarith only [range.1]⟩
    p.price ⟨_,s,mg.inj⟩
  have err : Price (1.1+1.1) (d.A - pairing (h k) C) := d.A_error₀
  have e := ((zoom_price.price.smul err).high
    (show 0 < _ from by linarith only [range.2])).shadows
  rw [smul_sub, ← energy] at e
  have leading := e.add p
  rw [sub_add_cancel,zero_add] at leading
  refine d.stable cursor_price.ne_zero (fun z x ghost bad => ?_) (room size)
  obtain ⟨_,_,gh,sy,ne⟩ := (ghost.scale zoom).normalized
  obtain ⟨_,sz,g₀⟩ := gh.shadow sy ne leading (d.shadow s) mg.inj
  exact ne (mg.test _ (poor bad _ sz) _ g₀.eig)
end

variable {C U : M ⊕ N → pins.V} {v : Vibe M N} {R : Matrix N N KC}

/-- Required extra control on the excitation correction. -/
structure Soft (d : Graph L k C U rise) (t : KC) : Prop where
  quiet (i j) : Shadows (zoom * d.kick (inl i) j) 0
  slow (i j) : Shadows (t⁻¹ * (zoom * d.rescue (inr i) (inr j))) 0

omit [SmallBook] [TrackTheory] in section

theorem rescueMinor (d : Graph L k C U rise) (y) :
    0 ≤ (star y ⬝ᵥ (zoom • d.rescue.toBlocks₂₂) *ᵥ y).re := by
  let pad : M ⊕ N → KC := Sum.elim 0 y
  have p := d.rescue_pos pad
  rw [dotProduct,Fintype.sum_sum_type] at p
  have eq (i) : (d.rescue *ᵥ pad) (inr i) = (d.rescue.toBlocks₂₂ *ᵥ y) i := by
    unfold pad
    rw [Vibe.second,Sum.elim_comp_inl,mulVec_zero,Pi.zero_apply,zero_add,Sum.elim_comp_inr]
  simp only [eq] at p
  simp only [Pi.star_apply,pad,Sum.elim_inl,Pi.zero_apply,star_zero,zero_mul,
    Finset.sum_const_zero,zero_add,Sum.elim_inr] at p
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,zoom,← KC.ofK_inv,KC.mul_re,
    KC.ofK_re,KC.ofK_im,zero_mul,sub_zero]
  exact mul_nonneg (inv_nonneg.mpr plank_pos.le) p

variable (d : Graph L k C U rise)

theorem Soft.a {t} (s : Soft d t) {i j a} (p : Shadows (energy k C (inl i) j) a) :
    Shadows (zoom * d.A (inl i) j) a := by
  have h := zoom_price.price.mul (d.A_error (inl i) j)
  rw [mul_sub zoom,mul_add] at h
  change Shadows (zoom * (C (inl i)).ip _) _ at p
  have z := ((h.high (by linarith only [range.1])).shadows).add (p.add (s.quiet i j))
  rwa [sub_add_cancel,zero_add,add_zero] at z

theorem leak {x} (px : Price 0 x) (i j) :
    Shadows (x * (d.G i j - signature C i j)) 0 :=
  ((px.mul (d.G_error i j)).high (by linarith only [range.1])).shadows

theorem carry (s : Soft d v.t) (g : v.Good limit) (p : ExactPrice 0 v.t)
    (u : v.Shape (energy k C) (signature C) R) :
    v.Shape (zoom • d.A) d.G (R + zoom • d.rescue.toBlocks₂₂) where
  a _ _ := s.a d (u.a ..)
  faint _ _ := s.a d (u.faint ..)
  g i j := by
    simpa only [one_mul,sub_add_cancel,zero_add] using
      (leak d Price.one (inl i) (inl j)).add (u.g i j)
  pulse i j := by
    simpa only [mul_sub,sub_add_cancel,zero_add] using
      (leak d p.price (inl i) (inr j)).add (u.pulse i j)
  diag i j := by
    have h := (leak d p.price (inr i) (inr j)).add (u.diag i j)
    rwa [← mul_add,sub_add_sub_cancel,zero_add] at h
  offset i j := by
    have h := zoom_price.price.mul (d.rescued (inr i) (inr j))
    rw [mul_sub zoom,mul_add] at h
    change Price _ (_ - (energy k C _ _ + zoom * d.rescue.toBlocks₂₂ i j)) at h
    have e := (((h.high (by linarith only [range.1])).shadows).sub
      (leak d (g.speed p i) (inr i) (inr j))).add (u.offset i j)
    rw [sub_zero,add_zero,mul_sub (v.speed i)] at e
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    convert e using 1
    abel
  psd y := by rw [add_mulVec,dotProduct_add,KC.add_re]; exact add_nonneg (u.psd y) (rescueMinor d y)
  slow i j := by
    simpa only [Matrix.add_apply, mul_add, zero_add] using! (u.slow i j).add (s.slow i j)

end

theorem Control.stable (co : Control L k C U rise)
    (g : v.Good limit) (p : ExactPrice 0 v.t)
    (s : v.Shape (energy k C) (signature C) R)
    (soft : ∀ d : Graph L k C U rise, Soft d v.t)
    (size : Fintype.card (M ⊕ N) ≤ 100 * book.n) :
    (B L k).Stable (c 19) := by
  have eg : (energy k C)ᴴ = energy k C := by
    rw [energy,conjTranspose_smul,← starRingEnd_apply, real_zoom,co.herm.pairing]
  have sg : (signature C)ᴴ = signature C := co.good.J.pairing C
  obtain ⟨d⟩ := co.graph ⟨le_rfl, by linarith only [range.1]⟩
    (s.price g p eg sg) (s.signature g sg)
  have ed : (zoom • d.A)ᴴ = zoom • d.A := by
    rw [conjTranspose_smul,← starRingEnd_apply, real_zoom,d.herm]
  refine d.stable cursor_price.ne_zero (fun z y gh bad => ?_) (room size)
  exact (carry d (soft d) g p s).test g ed d.herm_G (gh.scale zoom) (poor bad)

end

/-! ## Bounded standard pencils -/

section
omit [Request] [Design] [Book]

theorem Margin.join {a g : Matrix M M ℂ} {a' g' : Matrix N N ℂ} {b}
    (h : Margin a g b) (k : Margin a' g' b) :
    Margin (fromBlocks a 0 0 a') (fromBlocks g 0 0 g') b where
  inj x e := by
    rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add] at e
    have L := h.inj (x ∘ inl) (funext fun i => congrFun e (inl i))
    have T := k.inj (x ∘ inr) (funext fun i => congrFun e (inr i))
    funext i; rcases i with i|i
    · exact congrFun L i
    · exact congrFun T i
  test z bad x e := by
    simp only [fromBlocks_mulVec,zero_mulVec,add_zero,zero_add] at e
    have L := h.test z bad (x ∘ inl) (funext fun i => congrFun e (inl i))
    have T := k.test z bad (x ∘ inr) (funext fun i => congrFun e (inr i))
    funext i; rcases i with i|i
    · exact congrFun L i
    · exact congrFun T i

theorem Margin.zero {b : ℝ} (hb : 0 < b) {g : Matrix M M ℂ} (hg : ∀ x, g *ᵥ x = 0 → x = 0) :
    Margin 0 g b where
  inj := hg
  test z bad x e := by
    have nz : z ≠ 0 := by rintro rfl; rw [Complex.zero_im,abs_zero] at bad; exact hb.not_ge bad
    rw [zero_mulVec] at e
    exact hg x ((smul_eq_zero.mp e.symm).resolve_left nz)

theorem Margin.diag [DecidableEq M] {b : ℝ} (hb : 0 < b)
    (u s : M → ℝ) (hs : ∀ i, s i ≠ 0) :
    Margin (diagonal (fun i => (u i : ℂ))) (diagonal (fun i => (s i : ℂ))) b where
  inj x e := by
    funext i
    have eq := congrFun e i
    rw [mulVec_diagonal] at eq
    exact (mul_eq_zero.mp eq).resolve_left (Complex.ofReal_ne_zero.mpr (hs i))
  test z bad x e := by
    funext i
    by_contra ne
    have eq := congrFun e i
    rw [mulVec_diagonal,Pi.smul_apply,mulVec_diagonal,smul_eq_mul,← mul_assoc] at eq
    have t := congrArg Complex.im (mul_right_cancel₀ ne eq)
    rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add] at t
    exact mul_ne_zero (abs_pos.mp (hb.trans_le bad)) (hs i) t.symm

theorem Margin.neg {a g : Matrix M M ℂ} {b} (h : Margin a g b) : Margin a (-g) b where
  inj x e := by rw [neg_mulVec,neg_eq_zero] at e; exact h.inj x e
  test z bad x e := h.test (-z) (by rwa [Complex.neg_im,abs_neg]) x
    (by rw [e,neg_mulVec,smul_neg,neg_smul])

end

section
variable (p : Sway.Bow book.n)

/-- Motion block limits. -/
def cut : Matrix Strut Strut ℂ :=
  (book.factor : ℂ)^2 • fromBlocks (of p.zz) (of p.zp) (of p.zp)ᴴ (of p.pp)

def cardan : Matrix Strut Strut ℂ :=
  (book.factor : ℂ) • fromBlocks 0 (diagonal fun _ => I) (diagonal fun _ => -I) (diagonal p.twist)

theorem post (x) (i) :
    (cardan p *ᵥ x) (inl i) = book.factor * (I * x (inr i)) := by
  rw [cardan,smul_mulVec,fromBlocks_mulVec,Pi.smul_apply,Sum.elim_inl,
    zero_mulVec,zero_add,mulVec_diagonal]
  rfl

theorem turn (x) (i) :
    (cardan p *ᵥ x) (inr i) = book.factor * (-I * x (inl i) + p.twist i * x (inr i)) := by
  rw [cardan,smul_mulVec,fromBlocks_mulVec,Pi.smul_apply,Sum.elim_inr,
    Pi.add_apply,mulVec_diagonal,mulVec_diagonal]
  rfl

theorem bow_margin (h : Sway.Clear p) : Margin (cut p) (cardan p) limit := by
  have nz := Complex.ofReal_ne_zero.mpr factor_pos.ne'
  constructor
  · intro x e
    have y (i) : x (inr i) = 0 := by
      have eq := congrFun e (inl i)
      rw [post,← mul_assoc] at eq
      exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero nz Complex.I_ne_zero)
    funext i
    rcases i with i|i
    · have eq := congrFun e (inr i)
      rw [turn,y,mul_zero,add_zero,← mul_assoc] at eq
      exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero nz (neg_ne_zero.mpr Complex.I_ne_zero))
    · exact y i
  intro z bad x e
  have strip (u v : ℂ)
      (h : (book.factor : ℂ)^2 * u = z * (book.factor * v)) :
      u = z / book.factor * v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    rw [h]
    field_simp
  rw [cut,smul_mulVec,fromBlocks_mulVec] at e
  have null : x ∘ inl = 0 ∧ x ∘ inr = 0 := by
    refine h (z / book.factor) ?_ _ _ (fun i => ?_) (fun i => ?_)
    · rwa [Complex.div_ofReal_im,abs_div,abs_of_pos factor_pos,le_div_iff₀ factor_pos,mul_comm]
    · have k := congrFun e (inl i)
      rw [Pi.smul_apply,Pi.smul_apply,post] at k
      rw [Finset.sum_add_distrib]
      exact strip _ _ k
    · have k := congrFun e (inr i)
      rw [Pi.smul_apply,Pi.smul_apply,turn] at k
      rw [Finset.sum_add_distrib]
      exact strip _ _ k
  funext i
  rcases i with i|i
  · exact congrFun null.1 i
  · exact congrFun null.2 i

end

/-! ## The horizontal pencils in book units

The minor indices are velocity and energy variables in that order,
one each per chamber. Their signature is `(-R,R)`. Only velocity
couples to motion (to leading order), with weight `c` after scaling.
The induced correction in the energy test has sign determined
by the limiting rate; it sees precisely the velocity.
-/

def levelEnergy := cut (Sway.levelBow book.toPattern)
def levelSig := -cardan (Sway.levelBow book.toPattern)

section
variable [Horizontal] [Sway.MotionClear] [BookHorizontal]

theorem level_margin : Margin levelEnergy levelSig limit :=
  (bow_margin _ (Sway.MotionClear.clear _ (BookHorizontal.ok (c 9))).1).neg

end

abbrev Top := Strut ⊕ Chamber
abbrev LowPair := Chamber ⊕ Chamber

abbrev Bend := Chamber → Chamber → ℝ

def plane (b : Bend) := Sway.planeBow book.toPattern b

def turnRadius (i : Chamber) := book.R i / book.m i
def planeEnergy (b : Bend) (e : Chamber → ℝ) : Matrix Top Top ℂ :=
  fromBlocks (cut (plane b)) 0 0 (diagonal fun i => (e i : ℂ))
def planeSig (b : Bend) : Matrix Top Top ℂ :=
  fromBlocks (cardan (plane b)) 0 0 (diagonal fun i => ((-book.R i : ℝ) : ℂ))

theorem plane_margin [Horizontal] [Sway.MotionClear] [BookHorizontal]
    {b : Bend} (hb : Sway.Bend b) (e) :
    Margin (planeEnergy b e) (planeSig b) limit :=
  (bow_margin _ ((Sway.MotionClear.clear _ (BookHorizontal.ok (c 9))).2 b hb)).join
    (Margin.diag limit_pos _ _ fun i => neg_ne_zero.mpr (book_good.R_pos i).ne')

def planeSign : LowPair → ℂ :=
  Sum.elim (fun i => -(book.R i : ℂ)) (fun i => (book.R i : ℂ))

theorem planeSign_ne (i) : planeSign i ≠ 0 := by
  have h (j) := Complex.ofReal_ne_zero.mpr (book_good.R_pos j).ne'
  rcases i with i|i
  · exact neg_ne_zero.mpr (h i)
  · exact h i

section
variable (b : Bend) (u : Chamber → ℝ)

/-- Scaled coupling. -/
def stroke : Matrix Top LowPair ℂ := Matrix.of (Sum.elim
  (Sum.elim
    (fun i => Sum.elim (fun j => if i = j then I * u i else 0) 0)
    (fun i => Sum.elim (fun j => if i = j then -(turnRadius i : ℂ) * u i else 0) 0))
  0)

theorem stroke_z (y i) :
    (stroke u *ᵥ y) (inl (inl i)) = I * u i * y (inl i) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,stroke,ite_mul]

theorem stroke_p (y i) :
    (stroke u *ᵥ y) (inl (inr i)) = -(turnRadius i : ℂ) * u i * y (inl i) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,stroke,ite_mul]

theorem stroke_return (x i) :
    ((stroke u)ᴴ *ᵥ x) (inl i) = -I * u i * x (inl (inl i)) +
      -(turnRadius i : ℂ) * u i * x (inl (inr i)) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,stroke,apply_ite (starRingEnd ℂ),ite_mul]

theorem stroke_return₀ (x i) : ((stroke u)ᴴ *ᵥ x) (inr i) = 0 := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,stroke]

theorem return_energy {x y} (eq : planeSig b *ᵥ x + stroke u *ᵥ y = 0)
    (i) :
    ((stroke u)ᴴ *ᵥ x) (inl i) =
      ((3 * turnRadius i * u i ^ 2 / book.factor : ℝ) : ℂ) * y (inl i) := by
  rw [planeSig, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add] at eq
  have z := congrFun eq (inl (inl i))
  have p := congrFun eq (inl (inr i))
  rw [Pi.add_apply,Sum.elim_inl,post,Function.comp_apply,stroke_z,
    mul_left_comm _ I,mul_assoc I,← mul_add,Pi.zero_apply] at z
  rw [Pi.add_apply,Sum.elim_inl,turn,Function.comp_apply,Function.comp_apply,
    show (plane b).twist i = (turnRadius i : ℂ) from rfl,
    stroke_p, Pi.zero_apply] at p
  have z' := (mul_eq_zero.mp z).resolve_left Complex.I_ne_zero
  rw [stroke_return]
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.mpr factor_pos.ne')]
  linear_combination u i * p - 2 * turnRadius i * u i * z'

theorem sees_velocity {y : LowPair → ℂ} (ny : y ≠ 0)
    (iso : ∑ i, conj (y i) * (planeSign i * y i) = 0) :
    ∃ i, y (inl i) ≠ 0 := by
  by_contra! zero
  rw [Fintype.sum_sum_type] at iso
  simp only [zero,mul_zero,Finset.sum_const_zero,zero_add] at iso
  have r : ∑ i, book.R i * Complex.normSq (y (inr i)) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [Complex.ofReal_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) iso
    rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,mul_left_comm]
    rfl
  have all := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (book_good.R_pos i).le (Complex.normSq_nonneg _))).mp r
  refine ny (funext ?_)
  rintro (i|i)
  · exact zero i
  · exact Complex.normSq_eq_zero.mp
      ((mul_eq_zero.mp (all i (Finset.mem_univ i))).resolve_left (book_good.R_pos i).ne')

def chase (i : Chamber) := -(Dome.mass i / book.R i)
def planeRate : LowPair → ℂ := Sum.elim (fun i => chase i) (fun i => chase i)

theorem chase_neg (i) : chase i < 0 :=
  neg_neg_of_pos (div_pos (mass_pos i) (book_good.R_pos i))

theorem planeRate_ne (i) : planeRate i ≠ 0 := by
  rcases i with i|i <;> exact Complex.ofReal_ne_zero.mpr (chase_neg i).ne

theorem rush (hu : ∀ i, 0 < u i)
    (y : LowPair → ℂ) (ny : y ≠ 0)
    (iso : ∑ i, conj (y i) * (planeSign i * y i) = 0)
    (x) (eq : planeSig b *ᵥ x + stroke u *ᵥ y = 0) :
    0 < (∑ i, conj (y i) * (-(planeRate i * ((stroke u)ᴴ *ᵥ x) i))).re := by
  let c (i) := 3 * turnRadius i * u i ^ 2 / book.factor
  let val (i) := -chase i * c i * Complex.normSq (y (inl i))
  have cp (i) : 0 < -chase i * c i := by
    refine mul_pos (neg_pos.mpr (chase_neg i))
      (div_pos (mul_pos (mul_pos (by norm_num) ?_) (pow_pos (hu i) _)) factor_pos)
    exact div_pos (book_good.R_pos i) (book_good.m_pos i)
  obtain ⟨i,vi⟩ := sees_velocity ny iso
  have pos : 0 < ∑ i, val i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (cp i).le (Complex.normSq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (cp i) (Complex.normSq_pos.mpr vi)⟩
  rw [Fintype.sum_sum_type]
  simp only [stroke_return₀,mul_zero,neg_zero,Finset.sum_const_zero,add_zero,
    return_energy b u eq]
  rw [← Complex.ofReal_re (∑ i, val i),Complex.ofReal_sum] at pos
  refine lt_of_lt_of_eq pos (congrArg Complex.re (Finset.sum_congr rfl fun i _ => ?_))
  rw [planeRate, Sum.elim_inl]
  unfold val c
  rw [Complex.ofReal_mul, Complex.ofReal_mul,Complex.ofReal_neg,Complex.normSq_eq_conj_mul_self]
  ring

theorem chase_injective : Function.Injective chase := by
  intro i j eq
  rw [chase,chase,mass,mass,mul_div_assoc,mul_div_assoc,neg_inj] at eq
  exact book_good.minority (mul_left_cancel₀ factor_pos.ne' eq)

variable [Block]

def dial : LowPair → KC := Sum.elim
  (fun i => -(K.real (book.R i) : KC)) (fun i => (K.real (book.R i) : KC))

theorem dial_sign (i) : Shadows (dial i) (planeSign i) := by
  rcases i with i|i
  · exact (Shadows.real (book.R i)).ofK.neg
  · exact (Shadows.real (book.R i)).ofK

def flight (e : Chamber → ℝ) (t : K) (w : Chamber → K) : Vibe Top LowPair where
  a := planeEnergy b e
  g := planeSig b
  coupling := stroke u
  t := t
  speed := Sum.elim (fun i => w i) (fun i => w i)
  rate := planeRate
  dial := dial
  sign := planeSign

theorem flight_good [Horizontal] [Sway.MotionClear] [BookHorizontal]
    (hb : Sway.Bend b) (hu : ∀ i, 0 < u i) (e)
    {t : K} (ht : t ≠ 0) (st : Shadows t⁻¹ 0)
    {w : Chamber → K} (sw : ∀ i, Shadows (t⁻¹ ^ 2 * w i) (chase i)) :
    (flight b u e t w).Good limit := by
  refine ⟨plane_margin hb e, (KC.ofK_eq_zero t).not.mpr ht, KC.conj_ofK t, ?_, ?_, ?_,
    planeRate_ne,dial_sign,planeSign_ne, fun y ny _ _ => rush b u hu y ny⟩
  · simpa only [flight, KC.ofK_inv, Complex.ofReal_zero] using st.ofK
  · rintro (i|i) <;>
      simpa only [KC.ofK_mul,KC.ofK_pow,KC.ofK_inv] using! (sw i).ofK
  · rintro (i|i) (j|j) h
    all_goals
      have ij : i = j := chase_injective (Complex.ofReal_injective h)
      subst ij; rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Vane

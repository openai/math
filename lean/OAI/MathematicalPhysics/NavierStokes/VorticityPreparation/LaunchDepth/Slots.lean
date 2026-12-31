module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Polar.Tensor
public import OAI.Analysis.AsymptoticField.Hyperfinite.TraversalWords
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory


open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Polynomial

variable [Scale]

/-- Data of a varying gap in a fixed depth interval, with input parameters in
a model space. Depths are in chunks unless part of a hole (single levels). -/
structure GapFamily (I : Type) {I₀ : ℕ → Type} [Model I I₀]
    (d : Excursion.Drum) (s : Single) (interval : Set (Hyper ℕ)) where
  /-- Pre-insertion depth. -/
  l : Hyper ℕ
  /-- First chunk affected. -/
  start : Hyper ℕ
  le : start ≤ l
  /-- Gap length in chunks. -/
  g : I → Hyper ℕ
  ni : NearlyInternal g
  mem (i : I) : l + g i ∈ interval
  h : Hole I
  start_eq : h.s = d.w.d * start
  gap_eq (i : I) : h.gap i = d.w.d * g i
  valid : h.Valid s.m
  shade : Shade I
  spectral : h.Spectral s shade
  count : shade.fit (fun i => (d.w.scheme.count.ipow (g i)).colNat) 0
  mask : I → Mask
  ni_mask : NearlyInternal mask
  masked (a) : h.Masked mask a

/-- Hypotheses on a scalar masked response. -/
structure MaskSpectrum (d : Excursion.Drum) (s : Single) (interval : Set (Hyper ℕ))
    (F : Mask → Hyper ℕ → 𝓡) (w : Weight) : Prop where
  ni : NearlyInternalOn (Function.uncurry F) (Set.univ ×ˢ interval)
  mask {I : Type} {I₀ : ℕ → Type} [Model I I₀] [Nonempty I]
    (shade : Shade I) (μ : I → Mask) (rule : MaskRule shade s.α μ)
    (l) (hl : l ∈ interval) : shade.fit (fun i => F (μ i) l) 0
  gap {I : Type} {I₀ : ℕ → Type} [Model I I₀] [Nonempty I]
    (G : GapFamily I d s interval) :
    G.shade.fit (fun i => F (G.mask i) (G.l + G.g i)) w

/-- Application to a segment starting at depth l. -/
def Drum.KillsSpectrum (d : Excursion.Drum) (s : Single) (p : Hyper ℝ[X]) (w : Weight) : Prop :=
  ∀ (F : Mask → Hyper ℕ → 𝓡) (l : Hyper ℕ),
    d.j ≤ l → l + p.natDegree ≤ d.N + d.j →
    MaskSpectrum d s (Set.Icc l (l + p.natDegree)) F w →
    p.Kills (fun k => F Mask.clear (l + k))

/-!
## Gap exponentials

We polarize the elementary exponential rates, whose bases are Laurent
monomials in the alphabet. The gap-spectrum assumption then allows us
to test by a stencil whose roots include the monomials of the right
weight. Also winding size estimates used to choose such gaps.
-/

namespace Polar

section
variable {d : Excursion.Drum} {s : Single}

/-- Winding numbers agree between the abstractions `Drum` and `Single`. -/
structure Accord (d : Excursion.Drum) (s : Single) : Prop where
  valid : d.Valid
  eqm : d.w.m = s.m

abbrev letters (d : Excursion.Drum) (s : Single) := d.alphabet s.α s.σ

namespace Accord

variable (h : Accord d s)
include h

lemma m_pow (u) : s.m.ipow (d.w.d * u) = d.w.M.ipow u := by
  rw [← h.eqm]
  transfer i
  exact pow_mul ..

lemma fits {k} (le : k ≤ d.N + d.j) : s.fits (d.w.d * k) := by
  have N : s.fits (d.w.d * d.N) := by rw [Single.fits, h.m_pow]; exact h.valid.poly
  have j := h.valid.j_le
  exact (N.add N).mono (by rw [← mul_add]; gcongr; exact le.trans (by gcongr))

/-- A standard-positive fraction of the short depth still gives
strictly growing length. -/
lemma stretch {k} (le : k ≤ d.N + d.j) {c : ℕ} (lower : d.j ≤ k * .std c) :
    1 < ‖s.len (d.w.d * k)‖ := by
  by_contra! small
  have sm : (s.m.ipow (d.w.d * k)).Small :=
    (h.fits le).poly.moderate.represents.slow_iff.mpr small
  have sm' : (d.w.M.ipow d.j).Small := by
    apply (sm.pow c).mono
    rw [← h.m_pow]
    have pos := s.one_le_m
    transfer i [lower, pos]
    rw [← pow_mul, mul_assoc]
    exact Nat.pow_le_pow_right pos (by gcongr)
  exact h.valid.stretch.not_ge sm'.slow.norm_col

end Accord

/-- Test roots requested at weight w. -/
def Roots (r : Excursion.Alphabet) (p : Hyper ℝ[X]) (w : Weight) : Prop :=
  ∀ i j k : ℤ, ((-i : ℤ) : Weight) ≤ w → p.evalAt (r.mono i j k) = 0

def Positive (r : Excursion.Alphabet) := 0 < r.A ∧ 0 < r.S ∧ 0 < r.B

lemma Accord.positive (h : Accord d s) : Positive (letters d s) :=
  ⟨s.α_pow_pos _, zero_lt_one.trans_le (s.one_le_σ_pow _),
    Hyper.up_zero.ge.trans_lt (Hyper.up_lt.mpr h.valid.count_pos)⟩

omit [Scale] in
lemma Positive.mul {r} (h : Positive r) (i j k i' j' k') :
    r.mono (i + i') (j + j') (k + k') = r.mono i j k * r.mono i' j' k' := by
  obtain ⟨a, s, b⟩ := h
  transfer n [a, s, b]
  rw [zpow_add₀ a.ne', zpow_add₀ s.ne', zpow_add₀ b.ne']
  ac_rfl

/-- Gap exponential whose base is the indicated Laurent monomial. -/
def Eigen (r : Excursion.Alphabet) (g : Hyper ℕ → Hyper ℕ)
    (f : Hyper ℕ → 𝓡) (i j k : ℤ) : Prop :=
  ∀ x, ((r.mono i j k).ipow (g x)).ProjectsTo (f x)

variable {r : Excursion.Alphabet} {g : Hyper ℕ → Hyper ℕ}

namespace Eigen

variable {f f' : Hyper ℕ → 𝓡} {i j k i' j' k' : ℤ}

lemma ni (hg : NearlyInternal g) (e : Eigen r g f i j k) : NearlyInternal f :=
  (NearlyInternalOn.hcol (by ni_hyper; exact hg) (fun x _ => (e x).moderate)).congr
    (fun x _ => (e x).col.symm)

lemma mul (p : Positive r) (e : Eigen r g f i j k) (e' : Eigen r g f' i' j' k') :
    Eigen r g (fun x => f x * f' x) (i + i') (j + j') (k + k') := by
  intro x
  rw [p.mul]
  convert (e x).mul (e' x) using 1
  transfer n
  exact mul_pow ..

lemma inv (e : Eigen r g f i j k) (ne : ∀ x, f x ≠ 0) :
    Eigen r g (fun x => (f x)⁻¹) (-i) (-j) (-k) := by
  intro x
  convert (e x).inv (ne x) using 1
  transfer n
  rw [zpow_neg, zpow_neg, zpow_neg, ← mul_inv, ← mul_inv, inv_pow]

lemma one : Eigen r g (fun _ => 1) 0 0 0 := by
  intro x
  rw [show (r.mono 0 0 0).ipow (g x) = 1 by transfer n; simp]
  simpa using (Hyper.slow_one (K := ℝ)).moderate.represents

omit [Scale] in
private lemma dot_geom (p : ℝ[X]) (a : ℝ) (gap : ℕ) :
    Raw.dot p (fun x => a ^ (gap + x)) = a ^ gap * p.eval a := by
  rw [Raw.dot, eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [pow_add]; ac_rfl

lemma dot_zero {n p} (v : Valid n p) (e : Eigen r g f i j k)
    (zero : p.evalAt (r.mono i j k) = 0) (gap) (eq : ∀ x ≤ p.natDegree, g x = gap + x) :
    dot p f = 0 := by
  let a := r.mono i j k
  let F := ⌜fun x => (↧a) ^ (↧gap + x)⌝
  -- Pairing represented by evaluation (up to a shift), hence zero.
  have d := v.dot_rep F (f := f) (fun x hx => by
    convert e x using 1
    rw [eq x hx]
    transfer n; rfl)
  have z : p.stencilDot F = 0 := by
    transfer n [zero]
    exact (dot_geom ..).trans (by rw [zero, mul_zero])
  rw [← d.col, z, Hyper.col_zero]

end Eigen

/-- Generators at weight w are exponentials whose base monomial
has transverse exponent i with -i ≤ w. -/
def eigenSeeds (p : Positive r) (hg : NearlyInternal g) : Seeds ℕ where
  has f w := ∃ i j k, Eigen r g f i j k ∧ ((-i : ℤ) : Weight) ≤ w
  ni := by rintro _ _ ⟨_, _, _, e, _⟩; exact e.ni hg
  mono := by rintro _ _ _ ⟨_, _, _, e, h⟩ l; exact ⟨_, _, _, e, h.trans l⟩
  one := ⟨_, _, _, .one, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨_, _, _, e, h⟩ ⟨_, _, _, e', h'⟩
    exact ⟨_, _, _, Eigen.mul p e e', by
      rw [neg_add, WithTop.coe_add]
      exact add_le_add h h'⟩

variable {n : Hyper ℕ} {p : Hyper ℝ[X]}

/-- If f belongs to the gap shade on the stencil range,
pair with stencil coefficients. This annihilates the generators. -/
lemma Valid.test_eigen {w} (v : Valid n p) (rt : Roots r p w)
    (pos : Positive r) (hg : NearlyInternal g) (gap) (eq : ∀ x ≤ p.natDegree, g x = gap + x)
    {f : Hyper ℕ → 𝓡} (fit : (eigenSeeds pos hg).Hull (p.natDegree + 1).range f w) :
    dot p f = 0 := by
  refine fit.2 (fun i => (p.coeffAt i).col)
    (NearlyInternalOn.hcol (by ni_hyper) (fun i _ => (v.coeff i).moderate)) ?_
  rintro f ⟨i, j, k, e, le⟩
  exact Eigen.dot_zero v e (rt i j k le) gap eq

/-- The elementary exponentials through a bounded gap. -/
lemma eigen_spectral (h : Accord d s) (hg : NearlyInternal g) (bound : ∀ x, g x ≤ d.N + d.j)
    {hole : Hole (Hyper ℕ)} (eq : ∀ x, hole.gap x = d.w.d * g x)
    {S : Hyper (Finset ℕ)} (hs : S.card.Small) :
    hole.Spectral s ((eigenSeeds h.positive hg).shade hs) := by
  have fits (x) : s.fits (hole.gap x) := eq x ▸ h.fits (bound x)
  have ew : Eigen (letters d s) g (fun x => s.wid (hole.gap x)) 1 0 0 := by
    intro x
    convert! (s.α_slow _).moderate.represents using 1
    rw [eq]; transfer i; simp [pow_mul]
  have es : Eigen (letters d s) g (fun x => s.size (hole.gap x)) 0 1 0 := by
    intro x
    convert! (fits x).σ_slow.moderate.represents using 1
    rw [eq]; transfer i; simp [pow_mul]
  have w := ew.inv (fun x => (s.wid_pos (fits x)).ne')
  have z := es.inv (fun x => (s.size_pos (fits x)).ne')
  -- Inverse length given by the determinant relation
  have el : Eigen (letters d s) g (fun x => (s.len (hole.gap x))⁻¹) 2 3 0 := by
    let P := h.positive
    convert! Eigen.mul P (Eigen.mul P (Eigen.mul P es es) es) (Eigen.mul P ew ew) using 1
    funext x
    rw [← pow_two, ← pow_succ, ← pow_two]
    exact inv_eq_of_mul_eq_one_left (s.det_pow (fits x))
  have l : Eigen (letters d s) g (fun x => s.len (hole.gap x)) (-2) (-3) 0 := by
    simpa only [inv_inv, neg_zero] using el.inv
      (fun x => inv_ne_zero (s.len_pos (fits x)).ne')
  constructor <;> apply Seeds.hull
  · exact ⟨_, _, _, ew, le_rfl⟩
  · exact ⟨_, _, _, es, le_rfl⟩
  · exact ⟨_, _, _, l, le_rfl⟩
  · exact ⟨_, _, _, w, le_rfl⟩
  · exact ⟨_, _, _, z, le_rfl⟩
  · exact ⟨_, _, _, el, le_rfl⟩

lemma eigen_count (h : Accord d s) (bound : ∀ x, g x ≤ d.N + d.j) :
    Eigen (letters d s) g (fun x => (d.w.scheme.count.ipow (g x)).colNat) 0 0 1 := by
  intro x
  convert! (h.valid.trips_small (bound x)).slow.moderate.represents using 1
  transfer i
  simp

variable {st : Excursion.Stencil} {j : Hyper ℕ}

lemma Roots.full (valid : st.Valid j r.neg r.nonneg) : Roots r st.both ⊤ := by
  intro i j k _
  have prod (x) : st.both.evalAt x = st.neg.evalAt x * st.pos.evalAt x := by
    transfer n
    exact eval_mul
  rw [prod]
  rcases le_or_gt i 0 with h | h
  · rw [valid.roots_pos _ ⟨i, j, k, h, rfl⟩, mul_zero]
  · rw [valid.roots_neg _ ⟨i, j, k, h, rfl⟩, zero_mul]

lemma Roots.bad (valid : st.Valid j r.neg r.nonneg) : Roots r st.neg (-1) := by
  intro i j k le
  have : -i ≤ -1 := WithTop.coe_le_coe.mp le
  exact valid.roots_neg _ ⟨i, j, k, by omega, rfl⟩

end

/-!
## Suppression slots

Dyadic slots indexed deep-to-shallow within the initial segment
of j chunks, expanded by a tuple of extra lengths. Slots are
independently suppressed according to bits.

We verify the mask window and gap geometry, then apply the
tensor amplification lemma.
-/

namespace Raw
open Finset Function
omit [Scale]

/-- Slot r ends at edge r, starts at edge (r+1). -/
def edge (n j : ℕ) (x : Tuple) (r : ℕ) : ℕ :=
  j / 2 ^ r + ∑ i ∈ Ico r n, x i

def width (j r : ℕ) : ℕ := j / 2 ^ r - j / 2 ^ (r + 1)

variable {n j : ℕ} {x : Tuple} {r : ℕ}

lemma edge_zero : edge n j x 0 = j + mass n x := by simp [edge, mass]

lemma edge_anti : Antitone (edge n j x) := by
  intro a b h
  unfold edge
  gcongr

lemma step (lt : r < n) : edge n j x r = edge n j x (r + 1) + (width j r + x r) := by
  rw [edge, edge, width, sum_eq_sum_Ico_succ_bot lt]
  have : j / 2 ^ (r + 1) ≤ j / 2 ^ r := by gcongr; omega
  omega

lemma width_le : width j r ≤ j :=
  (Nat.sub_le ..).trans (Nat.div_le_self ..)

lemma width_lower (big : 2 ^ (r + 1) ≤ j) :
    j ≤ width j r * (2 ^ (r + 1) * 2) := by
  have pos : 0 < 2 ^ (r + 1) := by positivity
  have one := Nat.div_pos big pos
  have hw : j / 2 ^ (r + 1) ≤ width j r := by
    rw [width, pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  rw [mul_left_comm, mul_comm]
  exact le_of_lt ((Nat.div_lt_iff_lt_mul pos).mp (by omega))

/-- Edges above (shallower than) the varying slot don't move. -/
lemma shallow {k} (gt : r < k) (a) :
    edge n j (update x r a) k = edge n j x k := by
  unfold edge
  rw [sum_congr (g := x) rfl (fun i hi => update_of_ne
    (gt.trans_le (mem_Ico.mp hi).1).ne' _ _)]

lemma step_up (lt : r < n) (a) :
    edge n j (update x r a) r = edge n j x (r + 1) + (width j r + a) := by
  rw [step lt, shallow (by omega), update_self]

/-- The remaining edges move with the varying gap. -/
lemma pre (lt : r < n) {k} (le : k ≤ r) :
    ∃ b ≥ edge n j x (r + 1), ∀ a, edge n j (update x r a) k = b + (width j r + a) := by
  induction le using Nat.decreasingInduction with
  | self => exact ⟨_, le_rfl, step_up lt⟩
  | of_succ k hk ih =>
    obtain ⟨b, ge, h⟩ := ih
    refine ⟨b + (width j k + x k), ge.trans le_self_add, fun a => ?_⟩
    rw [step (hk.trans lt), h, update_of_ne hk.ne, add_right_comm]

/-- So too does total depth. -/
lemma total (lt : r < n) {l} (hl : j ≤ l) :
    ∃ b ≥ edge n j x (r + 1), ∀ a, l + mass n (update x r a) = b + (width j r + a) := by
  obtain ⟨b, ge, h⟩ := pre (j := j) (x := x) lt (Nat.zero_le _)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨e + b, ge.trans le_add_self, fun a => ?_⟩
  rw [add_comm j, add_assoc, ← edge_zero, h, add_assoc]

open scoped Classical

/-- Bits suppress slots. Allow bits outside [0,n); these won't be
needed but it saves an index condition throughout. -/
def paint (n j D : ℕ) (c : Finset ℕ) (x : Tuple) (t : ℕ) : Bool :=
  decide (∃ k ∈ c, D * edge n j x (k + 1) ≤ t ∧ t < D * edge n j x k)

variable {D t : ℕ} {c : Finset ℕ}

lemma paint_gap (lt : r < n) (bit : r ∈ c) (a)
    (lo : D * edge n j x (r + 1) ≤ t)
    (hi : t < D * edge n j x (r + 1) + D * (width j r + a)) :
    paint n j D c (update x r a) t = true := by
  refine decide_eq_true ⟨r, bit, ?_, ?_⟩
  · rwa [shallow (by omega)]
  · rwa [step_up lt, mul_add]

/-- Paint fixed on both sides of gap, in gap-relative coordinates. -/
lemma paint_ins (lt : r < n) (a a') :
    let u a := if t < D * edge n j x (r + 1) then t else t + D * (width j r + a)
    paint n j D c (update x r a) (u a) = paint n j D c (update x r a') (u a') := by
  intro u
  have cmp k : D * edge n j (update x r a) k ≤ u a ↔
      D * edge n j (update x r a') k ≤ u a' := by
    rcases lt_or_ge r k with h | h
    · rw [shallow h, shallow h]
      have : D * edge n j x k ≤ D * edge n j x (r + 1) :=
        Nat.mul_le_mul_left D (edge_anti h)
      unfold u; split <;> omega
    · obtain ⟨b, ge, e⟩ := pre (x := x) (j := j) lt h
      have := Nat.mul_le_mul_left D ge
      rw [e, e, mul_add D b, mul_add D b]
      unfold u; split <;> omega
  simp only [paint, ← not_le, cmp]

lemma paint_toggle (out : ¬ (D * edge n j x (r + 1) ≤ t ∧ t < D * edge n j x r)) :
    paint n j D (toggle r c) x t = paint n j D c x t := by
  unfold paint
  simp only [decide_eq_decide]
  refine exists_congr fun k => and_congr_left fun hit => ?_
  have ne : k ≠ r := fun e => out (e ▸ hit)
  unfold toggle
  split <;> simp [ne]

end Raw

open Filter

def paint (n : Hyper ℕ) (d : Excursion.Drum) (c : Bits) (x : Hyper Tuple) : Mask :=
  ⌜Raw.paint ↧n ↧(d.j) ↧(d.w.d) ↧c ↧x⌝

def start (n : Hyper ℕ) (d : Excursion.Drum) (x : Hyper Tuple) (r : ℕ) :=
  ⌜Raw.edge ↧n ↧(d.j) ↧x (r + 1)⌝

def width (d : Excursion.Drum) (r : ℕ) := ⌜Raw.width ↧(d.j) r⌝

variable {n : Hyper ℕ} {p : Hyper ℝ[X]} {d : Excursion.Drum} {s : Single}

omit [Scale] in
lemma width_bound (r) : width d r ≤ d.N + d.j := by
  transfer i
  exact Raw.width_le.trans (Nat.le_add_left ..)

namespace Accord

variable (h : Accord d s)
include h

lemma start_pos (n x r) : 0 < d.w.d * start n d x r := by
  refine mul_pos h.valid.d_pos ?_
  have big := h.valid.j_big (2 ^ (r + 1))
  transfer i [big]
  exact Nat.add_pos_left (Nat.div_pos big (by positivity)) _

lemma width_stretch (r) : 1 < ‖s.len (d.w.d * width d r)‖ := by
  apply h.stretch (width_bound _) (c := 2 ^ (r + 1) * 2)
  have big := h.valid.j_big (2 ^ (r + 1))
  transfer i [big]
  exact Raw.width_lower big

/-- Recent mask window: if we've reached a standard slot,
look back an additional standard slot; otherwise go back to zero. -/
lemma window (hn : n.Big) (x a) :
    ∃ u ≤ a, (u = 0 ∨ ‖(s.α.ipow (a - u)).col‖ < 1) ∧
      ∀ᶠ k in atTop, ∀ c t, u ≤ t → t ≤ a →
        paint n d (flip k c) x t = paint n d c x t := by
  let endpt (r : ℕ) := d.w.d * ⌜Raw.edge ↧n ↧(d.j) ↧x r⌝
  by_cases reach : ∃ r, endpt r ≤ a
  · obtain ⟨r, ra⟩ := reach
    let u := d.w.d * start n d x r
    have rn := hn.gt r
    have le : u + d.w.d * width d r ≤ a := by
      refine le_trans ?_ ra
      transfer i [rn]
      rw [Raw.step rn, ← mul_add]
      gcongr; omega
    refine ⟨u, (le_self_add.trans le), .inr ?_, ?_⟩
    · exact (s.norm_wid_anti (le_tsub_of_add_le_left le)).trans_lt
        (s.norm_wid_lt (h.fits (width_bound _)) (h.width_stretch r))
    · filter_upwards [eventually_gt_atTop r] with k rk c t ut _
      have et : endpt k ≤ t := by
        refine le_trans ?_ ut
        transfer i
        exact Nat.mul_le_mul_left _ (Raw.edge_anti rk)
      transfer i [et]
      exact Raw.paint_toggle fun p => p.2.not_ge et
  · refine ⟨0, zero_le, .inl rfl, Eventually.of_forall fun k c t _ ta => ?_⟩
    have no : ¬ endpt (k + 1) ≤ t := fun h => reach ⟨_, h.trans ta⟩
    transfer i [no]
    exact Raw.paint_toggle fun p => no p.1

def rule (hn : n.Big) (x) {S : Hyper (Finset (Finset ℕ))} (hs : S.card.Small) :
    MaskRule (quietSeeds.shade hs) s.α (fun c => paint n d c x) where
  flips := flip
  window := h.window hn x
  ni := by ni_hyper
  fit hf hq := Seeds.hull _ _ ⟨hf, hq⟩

end Accord

omit [Scale] in
lemma interval_mem (l) {x} (hx : x ∈ box n p) :
    l + mass n x ∈ Set.Icc l (l + (p.ipow n).natDegree) :=
  ⟨le_self_add, add_le_add le_rfl (mass_le hx)⟩

/-- One-slot stencil when a standard bit is set: exhibit that varying
slot as a gap family and test against stencil coefficients. -/
lemma slot_zero (v : Valid n p) (h : Accord d s)
    {F w l} (rt : Roots (letters d s) p w) (jl : d.j ≤ l)
    (upper : l + (p.ipow n).natDegree ≤ d.N + d.j)
    (spec : MaskSpectrum d s (Set.Icc l (l + (p.ipow n).natDegree)) F w)
    (c : Bits) (r : ℕ) (bit : Hyper.std r ∈ c)
    {x} (hx : x ∈ box n p) :
    let cl (a) := min a p.natDegree
    let y a := put x (.std r) (cl a)
    dot p (fun a => F (paint n d c (y a)) (l + mass n (y a))) = 0 := by
  intro cl y
  have rn := v.big.gt r
  -- Present varying depth as b + g(a).
  let g a := width d r + cl a
  obtain ⟨b, sb, total⟩ : ∃ b ≥ start n d x r, ∀ a, l + mass n (y a) = b + g a := by
    transfer i [rn, jl]
    obtain ⟨b, sb, e⟩ := Raw.total rn jl
    exact ⟨b, sb, fun _ => e _⟩
  have mem a : b + g a ∈ Set.Icc l (l + (p.ipow n).natDegree) :=
    total a ▸ interval_mem l (put_mem hx rn (min_le_right ..))
  have bound a : b + g a ≤ d.N + d.j := (mem a).2.trans upper
  have gb a : g a ≤ d.N + d.j := le_add_self.trans (bound a)
  let hole : Hole (Hyper ℕ) := ⟨_, h.start_pos n x r, fun a => d.w.d * g a⟩
  -- Validity (large stretch across varying slot) and mask coherence.
  let mask a := paint n d c (y a)
  have valid : hole.Valid s.m := by
    refine ⟨?_, ⟨_, (h.fits le_rfl).poly, ?_⟩, ⟨_, h.width_stretch r, ?_⟩⟩
    · ni_hyper
    · intro a
      change d.w.d * _ + d.w.d * _ ≤ _
      rw [← mul_add]
      exact mul_le_mul_right (le_trans (add_le_add sb le_rfl) (bound a)) _
    · intro a
      exact s.norm_len_mono (h.fits (gb a)) (mul_le_mul_right le_self_add _)
  have masked k : hole.Masked mask k := by
    constructor
    · intro _ i t lo hi
      transfer j [rn, bit, lo, hi]
      exact Raw.paint_gap rn bit _ lo hi
    · intro i j t
      transfer z [rn]
      exact Raw.paint_ins rn _ _
  -- Use the polar shade of exponentials in this gap length g.
  have ng : NearlyInternal g := by ni_hyper
  have small : (p.natDegree + 1).range.card.Small := by
    rw [Hyper.card_range]
    exact v.degree
  have fit := spec.gap ⟨b, _, sb, g, ng, mem, hole, rfl, fun _ => rfl, valid,
    _, eigen_spectral h ng gb (fun _ => rfl) small,
    Seeds.hull _ _ ⟨_, _, _, eigen_count h gb, le_rfl⟩, mask, by ni_hyper, masked⟩
  simp_rw [total]
  exact v.test_eigen rt h.positive ng (width d r) (fun a ha => by simp [g, cl, ha]) fit

lemma kills (v : Valid n p) (h : Accord d s) {w} (rt : Roots (letters d s) p w) :
    (Drum.KillsSpectrum d) s (p.ipow n) w := by
  intro F l jl upper spec
  refine v.amplify (fun c x => F (paint n d c x) (l + mass n x))
    ?_ ?_ (fun c r bit _ hx => slot_zero v h rt jl upper spec c r bit hx) _ ?_
  · refine spec.ni.comp (.prod ?_ ?_) (fun _ hx => ⟨trivial, interval_mem _ hx.2⟩)
    · change NearlyInternalOn (fun x : Bits × Hyper Tuple => paint n d x.1 x.2) _
      ni_hyper
      · exact NearlyInternalOn.id.fst
      · exact NearlyInternalOn.id.snd
    · ni_hyper
      exact NearlyInternalOn.id.snd
  · intro x hx k le
    exact spec.mask _ _ (h.rule v.big x (Parity.cube_small v.cube_count le))
      _ (interval_mem l hx)
  · intro x _
    have eq : paint n d clean x = Mask.clear := by
      transfer i
      funext t; simp [Raw.paint]
    rw [eq]

/-- Mask amplification: the two stencils annihilate unmasked output as
a sequence in total depth, given `MaskSpectrum` at the respective weight. -/
theorem amplify (hd : d.Valid) (s : Single) (hm : d.w.m = s.m) {st : Excursion.Stencil}
    (valid : st.Valid d.j (d.alphabet s.α s.σ).neg (d.alphabet s.α s.σ).nonneg) :
    (Drum.KillsSpectrum d) s st.fullPower ⊤ ∧ (Drum.KillsSpectrum d) s st.badPower (-1) := by
  have h : Accord _ s := ⟨hd, hm⟩
  have small := hd.chunks_small.mono hd.j_le
  exact ⟨kills (.of_slot valid.both valid.large valid.small small) h (.full valid),
         kills (.of_slot valid.neg valid.large valid.small small) h (.bad valid)⟩

end Polar
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Dirac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import Mathlib.Tactic.ScopedNS

/-!
# Weyl tensors in the right frame

Proof of `DiracTheory`: encoding Weyl tensors by electric/magnetic
components, and covariance of the spin two equations under spatial
isometries including orientation-reversing.

For the component calculations we split time and space, with spatial
Levi-Civita symbol `eps`. For instance if `F` is skew, we can explicitly
test on pairs

* `0, i.succ`
* `(fstC i).succ, (sndC i).succ`.

For index calculations with sums we can instead express the latter
via `eps`.

See also `Dirac` for the conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped TensorLinear TensorRing.Gen

open Matrix

/-! ## Spatial ε -/

section

variable (E : Type) [Field E]

/-- Levi-Civita symbol, spatial. -/
def eps (i j k : Fin 3) : E := xGen i k j

theorem x_eq : ∀ i j k, xGen (E := E) i j k = eps E i k j := fun _ _ _ => rfl

theorem eps_rot (i j k) : eps E i j k = eps E j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem eps_pair (i k) :
    eps E k (fstC i) (sndC i) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> rfl

theorem eps_eq (i j k) :
    eps E i j k =
      (if j = fstC i then 1 else 0) * (if k = sndC i then 1 else 0) -
      (if j = sndC i then 1 else 0) * (if k = fstC i then 1 else 0) := by
  have h : fstC i ≠ sndC i := (by decide : ∀ i, fstC i ≠ sndC i) i
  by_cases hj : j = sndC i
  · subst j; simp [eps, xGen, h.symm]; split <;> simp
  · by_cases hf : j = fstC i
    · subst j; simp [eps, xGen, h]
    · simp [eps, xGen, hj, hf]

variable [CharZero E]

theorem eps_sum (i) (f : Fin 3 → Fin 3 → E) :
    ∑ j, ∑ k, eps E i j k * f j k =
    f (fstC i) (sndC i) - f (sndC i) (fstC i) := by
  simp only [eps_eq]
  tensor_ring

theorem eps_skew (i j k) : eps E i j k = -eps E i k j := by
  rw [eps_eq, eps_eq]
  tensor_ring

end

variable {E : Type} [Field E] [CharZero E]

/-- To compare skew pairs, test on three standard pairs. -/
theorem skew_ext (f g : Fin 3 → Fin 3 → E)
    (hf : ∀ i j, f i j = -f j i) (hg : ∀ i j, g i j = -g j i)
    (he : ∀ i, f (fstC i) (sndC i) = g (fstC i) (sndC i)) (i j) :
    f i j = g i j := by
  have cases' : ∀ i j, i = j ∨ (∃ k, i = fstC k ∧ j = sndC k) ∨
                               (∃ k, i = sndC k ∧ j = fstC k) := by decide
  rcases cases' i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · tensor_ring [hf, hg]
  · apply he
  · rw [hf, hg, he]

theorem eps_eps (E : Type) [Field E] [CharZero E] (i j k l) :
    ∑ a, eps E a i j * eps E a k l =
    (if i = k then 1 else 0) * (if j = l then 1 else 0) -
    (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  revert i j
  apply skew_ext
  · intros; tensor_ring [eps_skew E]
  · intros; tensor_ring
  · intro p
    simp only [eps_pair]
    refine Eq.trans (b := eps E p k l) (by tensor_ring) ?_
    rw [eps_eq]; tensor_ring

/-- Expand a spatial skew pair using ε and the three standard pairs. -/
theorem skew_space (f : Fin 3 → Fin 3 → E) (hf : ∀ i j, f i j = -f j i) :
    ∀ i j, f i j = ∑ k, eps E k i j * f (fstC k) (sndC k) := by
  apply skew_ext _ _ hf
  · tensor_linear [eps_skew E]
  · intro i; simp only [eps_pair]; tensor_ring

/-! ## Spatial alternating triples -/

/-- Test an alternating spatial triple at the positively ordered axes. -/
theorem alt_zero (f : Fin 3 → Fin 3 → Fin 3 → E)
    (hf : ∀ i j k, f i j k = -f i k j) (hr : ∀ i j k, f i j k = f j k i)
    (h : f 0 1 2 = 0) (i j k) : f i j k = 0 := by
  revert j k
  apply skew_ext _ _ (hf i)
  · simp
  · intro j
    have cases' : ∀ i j, i = j ∨ i = fstC j ∨ i = sndC j := by decide
    rcases cases' i j with rfl | rfl | rfl
    · fin_cases i
      · exact h
      · exact (hr 0 1 2).symm.trans h
      · exact (hr 2 0 1).trans h
    · tensor_ring [hf, hr]
    · tensor_ring [hf, hr]

/-- Contraction against ε extracts the oriented component. -/
theorem alt_eps (f : Fin 3 → Fin 3 → Fin 3 → E)
    (hf : ∀ i j k, f i j k = -f i k j) (hr : ∀ i j k, f i j k = f j k i) :
    ∑ i, ∑ j, ∑ k, eps E i j k * f i j k = 6 * f 0 1 2 := by
  simp only [eps_sum]
  simp only [Fin.sum_univ_three, fstC_zero, sndC_zero, fstC_one, sndC_one,
    fstC_two, sndC_two]
  tensor_ring [hf, hr]

theorem eps_det (O : M3 E) (i j k) :
    ∑ p, ∑ q, ∑ r, eps E p q r * (O p i * O q j * O r k) = O.det * eps E i j k := by
  rw [← sub_eq_zero]; revert i j k
  apply alt_zero
  · intros; tensor_ring [eps_skew E]
  · intros; tensor_ring [eps_rot E]
  · rw [show eps E 0 1 2 = 1 from rfl, det_fin_three]
    have h p := eps_sum E p (fun q r => O p 0 * O q 1 * O r 2)
    simp only [h]
    rw [Fin.sum_univ_three, fstC_zero, sndC_zero, fstC_one, sndC_one, fstC_two, sndC_two]
    tensor_ring

variable {O : M3 E}

omit [CharZero E] in
theorem det_det (hO : Oᵀ * O = 1) : O.det * O.det = 1 := by
  have e := congrArg det hO
  rwa [det_mul, det_transpose, det_one] at e

/-- Cross product identity. -/
theorem eps_orth (hO : Oᵀ * O = 1) (i q r) :
    ∑ j, ∑ k, eps E i j k * (O q j * O r k) =
    O.det * ∑ p, O p i * eps E p q r := by
  have h : ∀ p q r, ∑ a, ∑ b, ∑ c, eps E a b c * (O p a * O q b * O r c) =
      O.det * eps E p q r := by
    intro p q r
    exact det_transpose O ▸ eps_det Oᵀ p q r
  tensor_linear [h => [1], hO]

/-! ## Spacetime pairs and triples -/

theorem pair_ext (f g : Fin 4 → Fin 4 → E)
    (hf : ∀ a b, f a b = -f b a) (hg : ∀ a b, g a b = -g b a)
    (t : ∀ i : Fin 3, f 0 i.succ = g 0 i.succ)
    (s : ∀ i, f (fstC i).succ (sndC i).succ = g (fstC i).succ (sndC i).succ) :
    ∀ a b, f a b = g a b := by
  refine Fin.cases (Fin.cases ?_ t) (fun i => Fin.cases ?_ ?_)
  · tensor_ring [hf, hg]
  · rw [hf, hg, t]
  · revert i
    exact skew_ext _ _ (fun _ _ => hf ..) (fun _ _ => hg ..) s

theorem triple_zero (f : Fin 4 → Fin 4 → Fin 4 → E)
    (hf : ∀ a b c, f a b c = -f a c b) (hr : ∀ a b c, f a b c = f b c a)
    (s : f 1 2 3 = 0) (r : ∀ i, f 0 (fstC i).succ (sndC i).succ = 0) :
    ∀ a b c, f a b c = 0 := by
  have z : ∀ b c, f 0 b c = 0 :=
    pair_ext _ _ (hf _) (by simp) (by intro i; tensor_ring [hf, hr]) r
  refine Fin.cases z (fun i => Fin.cases (fun c => (hr ..).trans (z ..))
    (fun j => Fin.cases ((hr ..).symm.trans (z ..)) ?_))
  revert i j
  exact alt_zero _ (fun _ _ _ => hf ..) (fun _ _ _ => hr ..) s

private theorem four_zero (f : R4 E)
    (hf : ∀ a b c d, f a b c d = -f a b d c)
    (hr : ∀ a b c d, f a b c d = f a c d b)
    (hg : ∀ a b c d, f a b c d = -f b a c d)
    (h : f 0 1 2 3 = 0) :
    ∀ a b c d, f a b c d = 0 := by
  have z : ∀ b c d, f 0 b c d = 0 :=
    triple_zero _ (hf _) (hr _) h (by intro i; tensor_ring [hg])
  refine Fin.cases z (fun i => triple_zero _ (hf _) (hr _) ?_ ?_)
  · have d a b c : f a a b c = 0 := by tensor_ring [hg]
    fin_cases i
    · exact d ..
    · exact (hr 2 ..).trans (d ..)
    · exact (hr 3 ..).symm.trans (d ..)
  · intro j
    rw [hg, z, neg_zero]

/-! ## Electric and magnetic decomposition

For a four-tensor skew in each pair, we check identities on four
blocks (`Bi.ext`). When also symmetric under pair exchange (`Whole`),
the cyclic identity amounts to tracelessness of the magnetic block;
the trace condition of `IsW` amounts to tracelessness of the electric
block, symmetry of the magnetic block, and space-space block equal to
minus the electric block (see `Whole.characterize`). These give
both construction (`pack_ok`) and decomposition (`decompose`).
-/

structure Bi (W : R4 E) : Prop where
  skew₁ a b c d : W a b c d = -W b a c d
  skew₂ a b c d : W a b c d = -W a b d c

variable {W : R4 E}

/-- Block time-space, space-space. -/
def crossBlock (W : R4 E) : M3 E :=
  of fun i j => W 0 i.succ (fstC j).succ (sndC j).succ

/-- Block space-space, space-space. -/
def spaceBlock (W : R4 E) : M3 E :=
  of fun i j => W (fstC i).succ (sndC i).succ (fstC j).succ (sndC j).succ

theorem Bi.ext {W' : R4 E} (h : Bi W) (h' : Bi W')
    (he : electric W = electric W') (hc : crossBlock W = crossBlock W')
    (hb : magnetic W = magnetic W') (hs : spaceBlock W = spaceBlock W') :
    W = W' := by
  have t (i : Fin 3) : ∀ c d, W 0 i.succ c d = W' 0 i.succ c d :=
    pair_ext _ _ (h.skew₂ _ _) (h'.skew₂ _ _)
      (congrFun (congrFun he i)) (congrFun (congrFun hc i))
  have s (i) : ∀ c d,
      W (fstC i).succ (sndC i).succ c d = W' (fstC i).succ (sndC i).succ c d :=
    pair_ext _ _ (h.skew₂ _ _) (h'.skew₂ _ _)
      (congrFun (congrFun hb i)) (congrFun (congrFun hs i))
  funext a b c d
  revert a b
  exact pair_ext _ _ (fun _ _ => h.skew₁ ..) (fun _ _ => h'.skew₁ ..)
    (fun _ => t ..) (fun _ => s ..)

omit [CharZero E] in
theorem crossPack (e b : M3 E) : crossBlock (pack e b) = b := by
  ext; simp [crossBlock, pack, biv_time, biv_space]

omit [CharZero E] in
theorem spacePack (e b : M3 E) : spaceBlock (pack e b) = -e := by
  ext; simp [spaceBlock, pack, biv_space]

omit [CharZero E] in
theorem biv_skew (u v : V3 E) (a b) : biv u v a b = -biv u v b a := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact (neg_zero).symm | exact (neg_neg _).symm

theorem bi_pack (e b : M3 E) : Bi (pack e b) where
  skew₁ _ _ _ _ := biv_skew ..
  skew₂ := by
    intro a b' c d
    revert a b'
    unfold pack
    apply pair_ext
    · exact biv_skew _ _
    · intro _ _; exact congrArg Neg.neg (biv_skew ..)
    · intro _; rw [biv_time, biv_time]; exact biv_skew ..
    · intro _; rw [biv_space, biv_space]; exact biv_skew ..

structure Whole (W : R4 E) : Prop extends Bi W where
  swap a b c d : W a b c d = W c d a b

omit [CharZero E] in
theorem whole_of_isW (h : IsW W) : Whole W := ⟨⟨h.skew₁, h.skew₂⟩, h.swap⟩

theorem whole_pack {e b : M3 E} (he : eᵀ = e) (hb : bᵀ = b) : Whole (pack e b) := by
  have h := bi_pack e b
  let W' : R4 E := fun i j k l => pack e b k l i j
  have h' : Bi W' := ⟨fun _ _ _ _ => h.skew₂ .., fun _ _ _ _ => h.skew₁ ..⟩
  suffices W' = pack e b from
    ⟨h, fun i j k l => congrArg (fun w : R4 E => w i j k l) this.symm⟩
  apply h'.ext h
  · change (electric (pack e b))ᵀ = _
    rwa [electric_pack]
  · change (magnetic (pack e b))ᵀ = _
    rwa [magnetic_pack, crossPack]
  · change (crossBlock (pack e b))ᵀ = _
    rwa [crossPack, magnetic_pack]
  · change (spaceBlock (pack e b))ᵀ = _
    rw [spacePack, transpose_neg, he]

namespace Whole

omit [CharZero E] in
theorem electric_sym (h : Whole W) : (electric W)ᵀ = electric W := by
  ext; exact h.swap ..

omit [CharZero E] in
theorem cross_eq (h : Whole W) : crossBlock W = (magnetic W)ᵀ := by
  ext; exact h.swap ..

omit [CharZero E] in
theorem cyc_standard (h : Whole W) :
    W 0 1 2 3 + W 0 2 3 1 + W 0 3 1 2 = (magnetic W).trace := by
  rw [h.swap, h.swap 0 2, h.swap 0 3, trace, Fin.sum_univ_three]
  rfl

theorem cyc_iff (h : Whole W) :
    (∀ a b c d, W a b c d + W a c d b + W a d b c = 0) ↔ (magnetic W).trace = 0 := by
  rw [← h.cyc_standard]
  refine ⟨fun e => e .., fun e => four_zero _ ?_ ?_ ?_ e⟩
  · intros; tensor_ring [h.skew₂]
  · intros; tensor_ring
  · intros; tensor_ring [h.skew₁, h.skew₂, h.swap]

def tr (W : R4 E) (a b : Fin 4) : E := -W 0 a 0 b + ∑ i : Fin 3, W i.succ a i.succ b

theorem tr_sym (h : Whole W) (a b) : tr W a b = tr W b a := by
  unfold tr; tensor_ring [h.swap]

theorem tr_tt (h : Whole W) : tr W 0 0 = (electric W).trace := by
  simp only [tr, trace, electric, diag_apply, of_apply]
  tensor_ring! [h.skew₁, h.skew₂]

theorem sp_t (h : Whole W) (i j k : Fin 3) :
    W i.succ j.succ 0 k.succ = ∑ p, eps E p i j * magnetic W p k :=
  skew_space (fun i j => W i.succ j.succ 0 k.succ) (fun _ _ => h.skew₁ ..) i j

theorem tr_st (h : Whole W) (j : Fin 3) :
    tr W j.succ 0 = -∑ k, ∑ i, eps E j k i * magnetic W k i := by
  calc
    _ = -∑ i : Fin 3, W i.succ j.succ 0 i.succ := by
      unfold tr; tensor_ring! [h.skew₂]
    _ = _ := by tensor_linear [h.sp_t, eps_rot E]

theorem sp_sp (h : Whole W) (i j k l : Fin 3) :
    W i.succ j.succ k.succ l.succ =
    ∑ p, ∑ q, eps E p i j * eps E q k l * spaceBlock W p q := by
  have g (p) : W (fstC p).succ (sndC p).succ k.succ l.succ =
      ∑ q, eps E q k l * spaceBlock W p q :=
    skew_space (fun k l => W _ _ k.succ l.succ) (fun _ _ => h.skew₂ ..) k l
  refine (skew_space (fun i j => W i.succ j.succ _ _) (fun _ _ => h.skew₁ ..) i j).trans ?_
  tensor_linear [g]

theorem tr_ss (h : Whole W) (j l : Fin 3) :
    tr W j.succ l.succ = -electric W j l +
      ((if j = l then 1 else 0) * (spaceBlock W).trace - spaceBlock W l j) := by
  simp only [tr, electric, of_apply, trace, diag_apply, h.sp_sp]
  tensor_ring! [eps_rot E, eps_eps E]

theorem characterize (h : Whole W) :
    IsW W ↔ Stf (electric W) ∧ Stf (magnetic W) ∧ spaceBlock W = -electric W := by
  have tt := h.tr_tt
  have st := h.tr_st
  have ss := h.tr_ss
  constructor
  · intro hw
    have t : tr W 0 0 = 0 := hw.trace ..
    have et := tt.symm.trans t
    refine ⟨⟨h.electric_sym, et⟩, ⟨?_, h.cyc_iff.mp hw.cyclic⟩, ?_⟩
    · have b (j : Fin 3) := (st j).symm.trans (hw.trace ..)
      suffices ∀ p q, magnetic W p q = magnetic W q p by ext; exact this ..
      intro p q
      calc
        magnetic W p q = magnetic W q p +
            ∑ j, eps E j p q * ∑ k, ∑ i, eps E j k i * magnetic W k i := by
          tensor_ring [eps_eps E]
        _ = _ := by tensor_linear [b]
    · have z (j l : Fin 3) := (ss j l).symm.trans (hw.trace ..)
      simp only [trace, diag_apply] at z et
      tensor_linear [z => [0, 2], et, h.electric_sym]
  · rintro ⟨e, b, s⟩
    refine ⟨h.skew₁, h.skew₂, h.swap, h.cyc_iff.mpr b.2, ?_⟩
    have t (j : Fin 3) : tr W j.succ 0 = 0 := by
      tensor_linear [st, eps_skew E, b.1]
    change ∀ a l, tr W a l = 0
    refine Fin.cases (Fin.cases (tt.trans e.2) (fun j => (h.tr_sym ..).trans (t j)))
      (fun i => Fin.cases (t i) (fun j => ?_))
    rw [ss, s, trace_neg, e.2]
    tensor_linear [e.1]

end Whole

theorem pack_ok {e b : M3 E} (he : Stf e) (hb : Stf b) : IsW (pack e b) := by
  rw [(whole_pack he.1 hb.1).characterize, electric_pack, magnetic_pack]
  exact ⟨he, hb, spacePack ..⟩

theorem decompose (hw : IsW W) :
    Stf (electric W) ∧ Stf (magnetic W) ∧ pack (electric W) (magnetic W) = W := by
  have h := whole_of_isW hw
  obtain ⟨e, b, s⟩ := h.characterize.mp hw
  refine ⟨e, b, (bi_pack ..).ext h.toBi (electric_pack ..) ?_ (magnetic_pack ..) ?_⟩
  · rw [crossPack, h.cross_eq, b.1]
  · rw [spacePack, s]

/-! ## Covariant spatial derivative

We convert bare derivatives to covariant ones. In the right frame the
matrix of the spatial connection is minus infinitesimal rotation about
the respective axis.
-/

def symPart (c : M3 E) : M3 E := (2 : E)⁻¹ • (c + cᵀ)

/-- Curl along the first tensor slot, given covariant derivatives. -/
def curlM (dc : Fin 3 → M3 E) : M3 E :=
  of fun i j => ∑ k, ∑ l, eps E i k l * dc k l j

/-- Convert bare to covariant derivative, vector. -/
def covV (v : V3 E) (dv : Fin 3 → V3 E) (i : Fin 3) : V3 E :=
  dv i - xGen i *ᵥ v

/-- Convert bare to covariant derivative, two-tensor. -/
def covM (c : M3 E) (dc : Fin 3 → M3 E) (i : Fin 3) : M3 E :=
  dc i - xGen i * c + c * xGen i

variable {c : M3 E}

omit [CharZero E] in
theorem stf_tr (hc : Stf c) : ∑ i, c i i = 0 := hc.2

theorem curl_covV (v : V3 E) (dv : Fin 3 → V3 E) :
    ∀ i, curl v dv i = ∑ k, ∑ l, eps E i k l * covV v dv k l := by
  intro i; rw [curl, ← eps_sum E i dv]
  tensor_linear unfolding [covV] [x_eq E, eps_rot E, eps_eps E]

theorem div_covM (hc : cᵀ = c) (dc : Fin 3 → M3 E) :
    div dc = div (covM c dc) := by
  tensor_linear unfolding [div, covM] [x_eq E, eps_rot E, eps_skew E, hc]

theorem curlM_covM (hc : Stf c) (dc : Fin 3 → M3 E) :
    curlM (covM c dc) = curlM dc + (3 : E) • c := by
  tensor_linear unfolding [curlM, covM] [x_eq E, eps_rot E, eps_eps E, hc.1, stf_tr hc]

theorem symcurl_covM (hc : Stf c) (dc : Fin 3 → M3 E) :
    symcurl c dc = symPart (curlM (covM c dc)) := by
  rw [curlM_covM hc]
  ext i j
  rw [symcurl, of_apply, ← eps_sum E i (fun k l => dc k l j),
    ← eps_sum E j (fun k l => dc k l i)]
  tensor_linear unfolding [symPart, curlM] [hc.1]

/-! ## Covariance

For the jet of an orthogonal frame change as in `Dirac`, the
covariant derivative transforms tensorially (`covV_pull`,
`covM_pull`). Thus the divergence transforms tensorially and
curl and symmetrized curl transform with an extra sign given by
the determinant.
-/

theorem x_skew : ∀ i, (xGen (E := E) i)ᵀ = -xGen i := by
  tensor_linear [x_eq E, eps_skew E]

theorem x_orth (hO : Oᵀ * O = 1) :
    ∀ i, ∑ j, O j i • (xGen j * O) = O.det • (O * xGen i) := by
  -- Use eps_orth for Oᵀ: two columns
  have h : ∀ p j k, ∑ q, ∑ r, eps E p q r * (O q j * O r k) =
      O.det * ∑ i, O p i * eps E i j k := by
    intro p j k
    have g := eps_orth (O := Oᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hO) p j k
    rw [det_transpose] at g
    exact g
  tensor_linear [x_eq E, eps_rot E, h]

theorem covV_pull (hO : Oᵀ * O = 1) (v : V3 E) (dv : Fin 4 → V3 E) (i : Fin 3) :
    covV (Oᵀ *ᵥ v) (pullDV O v dv ∘ Fin.succ) i =
    ∑ j, O j i • (Oᵀ *ᵥ covV v (dv ∘ Fin.succ) j) := by
  rw [covV, Function.comp_apply, pullDV, Fin.cases_succ]
  tensor_linear unfolding [pullO, covV] [x_orth hO, x_skew (E := E)]

theorem covM_pull (hO : Oᵀ * O = 1) (c : M3 E) (dc : Fin 4 → M3 E) (i : Fin 3) :
    covM (pullC O c) (pullDC O c dc ∘ Fin.succ) i =
    ∑ j, O j i • pullC O (covM c (dc ∘ Fin.succ) j) := by
  rw [covM, Function.comp_apply, pullDC, Fin.cases_succ]
  tensor_linear unfolding [pullC, pullO, covM] [x_orth hO, x_skew (E := E)]

theorem curl_pull (hO : Oᵀ * O = 1) (v : V3 E) (dv : Fin 4 → V3 E) :
    curl (Oᵀ *ᵥ v) (pullDV O v dv ∘ Fin.succ) =
    O.det • (Oᵀ *ᵥ curl v (dv ∘ Fin.succ)) := by
  tensor_linear [curl_covV (Oᵀ *ᵥ v) (pullDV O v dv ∘ Fin.succ),
    curl_covV v (dv ∘ Fin.succ), covV_pull hO v dv, eps_orth hO]

theorem stf_pull (hO : Oᵀ * O = 1) (hc : Stf c) : Stf (pullC O c) := by
  constructor
  · tensor_linear unfolding [pullC] [hc.1]
  · change ∑ i, pullC O c i i = 0
    tensor_linear unfolding [pullC] [mul_eq_one_comm.mp hO, stf_tr hc]

theorem div_pull (hO : Oᵀ * O = 1) (hc : Stf c) (dc : Fin 4 → M3 E) :
    div (pullDC O c dc ∘ Fin.succ) = Oᵀ *ᵥ div (dc ∘ Fin.succ) := by
  rw [div_covM (stf_pull hO hc).1, div_covM hc.1 (dc ∘ Fin.succ)]
  tensor_linear unfolding [div, pullC] [covM_pull hO c dc, mul_eq_one_comm.mp hO]

theorem symcurl_pull (hO : Oᵀ * O = 1) (hc : Stf c) (dc : Fin 4 → M3 E) :
    symcurl (pullC O c) (pullDC O c dc ∘ Fin.succ) =
    O.det • pullC O (symcurl c (dc ∘ Fin.succ)) := by
  rw [symcurl_covM (stf_pull hO hc), symcurl_covM hc]
  have z : curlM (covM (pullC O c) (pullDC O c dc ∘ Fin.succ)) =
      O.det • pullC O (curlM (covM c (dc ∘ Fin.succ))) := by
    tensor_linear unfolding [curlM, pullC] [covM_pull hO c dc, eps_orth hO]
  rw [z]
  tensor_linear unfolding [symPart, pullC]

/-! ## Assembly -/

theorem makeDirac : DiracTheory where
  isW_pack := pack_ok
  electric_stf hw := (decompose hw).1
  magnetic_stf hw := (decompose hw).2.1
  pack_eq hw := (decompose hw).2.2
  chiral_stf hw χ := by
    obtain ⟨e, b, _⟩ := decompose hw
    simp [Stf, chiral, e.1, b.1, e.2, b.2]
  isW_both e b χ := by
    apply pack_ok <;> simp [Stf, e.1, b.1, e.2, b.2]
  pullC_stf := stf_pull
  dirac_pull hO hc χ dc := by
    refine Prod.ext ?_ (div_pull hO hc dc)
    simp only [dirac, pullB, symcurl_pull hO hc]
    rw [pullDC, Fin.cases_zero]
    simp [pullC, mul_add, add_mul, mul_smul]
  compat_pull {E} _ _ {O} {b} hO hb χ db := by
    let du := fun a => (db a).1
    let dv := fun a => (db a).2
    change
      div (pullDC O b.1 du ∘ Fin.succ) - pullDV O b.2 dv 0 -
        (χ / 2) • curl (Oᵀ *ᵥ b.2) (pullDV O b.2 dv ∘ Fin.succ) =
      Oᵀ *ᵥ (div (du ∘ Fin.succ) - dv 0 - (χ * O.det / 2) • curl b.2 (dv ∘ Fin.succ))
    rw [div_pull hO hb, curl_pull hO, pullDV, Fin.cases_zero]
    tensor_linear

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WCart.Frame.makeDirac

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Frame

module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Geometry
import OAI.Analysis.AsymptoticField.Hahn
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Growth


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.MaterialKernel

/-! ## Maximal-volume selection -/

section

open Matrix Finset

variable {ι : Type*} {k : ℕ}

/-- Among finitely many rows in dimension `k`, can select at most `k`
such that for every linear test, the max absolute value on the rows
is at most `k` times that on the selection (zero if empty).

Use a maximal determinant, pivoting in fresh rows. To avoid dealing
with rank deficiency, complete from the standard basis. -/
theorem exists_sub_max_dot (A : ι → Fin k → ℝ) (s : Finset ι) :
    ∃ p ⊆ s, p.card ≤ k ∧ ∀ x ∈ s, ∀ ξ t, 0 ≤ t →
      (∀ y ∈ p, |A y ⬝ᵥ ξ| ≤ t) → |A x ⬝ᵥ ξ| ≤ k * t := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, by simp⟩
  -- Fill slots in u with actual rows, using identity rows for the rest.
  let M (u : Finset (Fin k)) (z : Fin k → s) : Matrix (Fin k) (Fin k) ℝ :=
    of fun i => if i ∈ u then A (z i) else (1 : Matrix (Fin k) (Fin k) ℝ) i
  -- First maximize number of actual rows, then determinant for that mask.
  let masks := univ.filter (fun u => ∃ z, (M u z).det ≠ 0)
  have hmask : masks.Nonempty := by
    let z (_ : Fin k) : s := ⟨x₀, hx₀⟩
    have : M ∅ z = 1 := by ext; simp [M]
    exact ⟨∅, mem_filter.mpr ⟨mem_univ _, z, by rw [this, det_one]; exact one_ne_zero⟩⟩
  obtain ⟨u, hu, hmax⟩ := masks.exists_max_image card hmask
  obtain ⟨z₀, hz₀⟩ := (mem_filter.mp hu).2
  obtain ⟨z, _, hz⟩ := univ.exists_max_image (fun z => |(M u z).det|) ⟨z₀, mem_univ _⟩
  let B := M u z
  have hB : 0 < |B.det| := (abs_pos.mpr hz₀).trans_le (hz z₀ (mem_univ _))
  refine ⟨univ.image (fun i => (z i).1), ?_, card_image_le.trans (by simp), ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (z i).2
  intro x hx ξ t ht hp
  apply le_of_mul_le_mul_right _ hB
  calc
    |A x ⬝ᵥ ξ| * |B.det| = |B *ᵥ ξ ⬝ᵥ (Bᵀ.cramer (A x))| := by
      rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_cramer, det_transpose,
        dotProduct_smul, smul_eq_mul, abs_mul, dotProduct_comm _ ξ, mul_comm]
    _ ≤ ∑ i, |(B i ⬝ᵥ ξ) * Bᵀ.cramer (A x) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, t * |B.det| := ?_
    _ = _ := by simp [mul_assoc]
  apply sum_le_sum
  intro i _
  let z' := Function.update z i ⟨x, hx⟩
  have h : B.updateRow i (A x) = M (insert i u) z' := by
    ext j l
    by_cases he : j = i
    · subst j; simp [M, z']
    · rw [updateRow_ne he]
      simp [B, M, he, z']
  -- Replacement determinant: bounded by maximality at actual rows;
  -- *zero* at dummy rows (else we could enlarge the mask).
  rw [cramer_transpose_apply, h, abs_mul]
  by_cases hi : i ∈ u
  · have hrow : B i = A (z i) := by ext; simp [B, M, hi]
    rw [insert_eq_of_mem hi, hrow]
    exact mul_le_mul (hp _ (mem_image_of_mem _ (mem_univ i)))
      (hz z' (mem_univ _)) (abs_nonneg _) ht
  · have hzero : (M (insert i u) z').det = 0 := by
      by_contra hn
      have := hmax _ (mem_filter.mpr ⟨mem_univ _, z', hn⟩)
      simp [hi] at this
    rw [hzero, abs_zero, mul_zero]
    exact mul_nonneg ht hB.le

end

/-! ## Transferring comparisons -/

open Analysis.AsymptoticField Set Filter
open Real (exp)
open scoped FastCol Fast Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Pivot

abbrev Rows (R : Grid) := ∀ i, R.Index i

def atRow {R : Grid} (r : Rows R) := R.loc (Ultra.mk r)

lemma sites {R : Grid} {x} (hx : x ∈ R.sites) :
    ∃ r : Rows R, atRow r = x := by
  obtain ⟨j, rfl⟩ := hx
  exact ⟨reprSeq j, congrArg _ (Ultra.mk_reprSeq j)⟩

variable {A : Aperture} {R S : Grid} {M} (d : RankFactors A R S M)

/-- Component sums along columns are themselves given by real dot products. -/
lemma columns (v : Fin 3) (a : S.sites → 𝓡) (s : Finset S.sites) :
    ∃ ξ : ∀ i, Fin (d.k i) → ℝ, ∀ (r : Rows R) (u : Fin 3),
      Represents (fun i => d.α i (r i) u ⬝ᵥ ξ i)
        (∑ y ∈ s, a y * M (atRow r) y u v) := by
  choose c hc using fun y : S.sites => sites y.prop
  refine ⟨fun i => ∑ y ∈ s, reprSeq (a y) i • d.β i (c y i) v, fun r u => ?_⟩
  simp only [dotProduct_sum, dotProduct_smul]
  refine Represents.sum (fun y => ?_) s
  have h : Represents (fun i => d.α i (r i) u ⬝ᵥ d.β i (c y i) v)
      (M (atRow r) (atRow (c y)) u v) := d.factored ..
  rw [hc] at h
  exact (represents_reprSeq _).mul h

/-- Domination on raw real rows at one index, with loss `k` = rank bound. -/
def Dom (i : ℕ) (r : R.Index i) (far : R.Index i → Prop) : Prop :=
  ∀ ξ t, 0 ≤ t → (∀ r', far r' → ∀ u, |d.α i r' u ⬝ᵥ ξ| ≤ t) →
    ∀ u, |d.α i r u ⬝ᵥ ξ| ≤ d.k i * t

/-- Transfer raw domination to a comparison with the far family.
Use a tiny slack on `t` to transfer a uniform far-family bound to
an eventual bound at *all* far representatives. -/
lemma dom_col {r : Rows R} {far : ∀ i, R.Index i → Prop}
    (hd : Ev i, Dom d i (r i) (far i))
    {f : AsymptoticVector3 → Fin 3 → 𝓡} {ξ : ∀ i, Fin (d.k i) → ℝ}
    (hf : ∀ (r : Rows R) (u : Fin 3),
      Represents (fun i => d.α i (r i) u ⬝ᵥ ξ i) (f (atRow r) u))
    {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r' : Rows R, (Ev i, far i (r' i)) → ∀ u, ‖f (atRow r') u‖ ≤ t)
    (u : Fin 3) :
    ‖f (atRow r) u‖ ≤ exp (0.03 * A.q) * t := by
  refine dc_le_by_exp (by positivity) fun b hb => ?_
  let a := b - 0.02 * A.q
  have gap : t < exp a := by unfold a; trop [hb, ht, A.budget]
  have hb : Ev i, ∀ r', far i r' → ∀ v, |d.α i r' v ⬝ᵥ ξ i| ≤ scalePower a i := by
    refine holds_all_dep.mpr fun r' => holds_imp.mpr fun hr => holds_all_fin.mpr fun v => ?_
    exact ((hf r' v).eventually_lt ((h _ hr v).trans_lt gap)).mono
      fun i hi => hi.le
  refine (hf r u).norm_le_exp_iff.mpr (Growth.of_le_scalePower ?_)
  filter_upwards [hd, hb, d.small] with i hi hbi hk
  rw [← add_sub_cancel (0.02 * A.q) b, scalePower_add_apply]
  exact (hi _ _ (scalePower_pos _ _).le hbi u).trans
    (mul_le_mul_of_nonneg_right hk (scalePower_pos _ _).le)

/-- Hahn–Banach, prescribing evaluation of each matrix entry. -/
lemma compare {r : Rows R} {far : ∀ i, R.Index i → Prop}
    (hd : Ev i, Dom d i (r i) (far i))
    (F : Set AsymptoticVector3) (hF : ∀ r' : Rows R, (Ev i, far i (r' i)) → atRow r' ∈ F) :
    ∃ L : (F → AsymptoticMatrix3) →ₗ[𝓡] AsymptoticMatrix3,
      (∀ y ∈ S.sites, L (fun x => M x y) = M (atRow r) y) ∧
      ∀ f t, 0 ≤ t → (∀ i, ‖f i‖ ≤ t) → ‖L f‖ ≤ exp (0.03 * A.q) * t := by
  let P := UltraGauge.uniform (LinearMap.id : (F × Fin 3 → 𝓡) →ₗ[𝓡] _)
  have create (u v : Fin 3) := P.prescribe
    (fun y : S.sites => fun i => M i.1 y i.2 v)
    (fun y => M (atRow r) y u v)
    (Real.exp_nonneg (0.03 * A.q))
    (by
      intro s a t h
      obtain ⟨ξ, hξ⟩ := columns d v a s
      let f x u := ∑ y ∈ s, a y * M x y u v
      refine dom_col d hd (f := f) hξ h.1 ?_ u
      intro r' hr i
      have := h.2 (⟨_, hF _ hr⟩, i)
      rw [LinearMap.id_apply, Finset.sum_apply] at this
      exact this)
  choose l hl hn using create
  let col (f : F → AsymptoticMatrix3) (v : Fin 3) (i : F × Fin 3) := f i.1 i.2 v
  let L : (F → AsymptoticMatrix3) →ₗ[𝓡] AsymptoticMatrix3 := {
    toFun := fun f => Matrix.of fun u v => l u v (col f v)
    map_add' := fun f g => Matrix.ext fun u v => map_add (l u v) (col f v) (col g v)
    map_smul' := fun a f => Matrix.ext fun u v => (l u v).map_smul a (col f v)
  }
  refine ⟨L, fun y hy => Matrix.ext fun u v => hl u v ⟨y, hy⟩, fun f t ht hf => ?_⟩
  rw [Matrix.norm_le_iff (by positivity)]
  intro u v
  apply hn
  exact ⟨ht, fun i => (Matrix.norm_le_iff ht).mp (hf i.1) i.2 v⟩

/-! ## The pivoting step on the representative level -/

abbrev Site (i) := Fin (4 * d.k i + 1)

open Finset in
/-- From a pool of centers at one index, discard those containing
pivots in either of their two zones (near; near at depth).
Then for each remaining center, its nearby rows of either type are
dominated by those of that type at other centers from the pool. -/
lemma prune (i) (pool : Finset (Site d i)) (near : Bool → Site d i → R.Index i → Prop) :
    ∃ s ⊆ pool, pool.card ≤ s.card + 2 * d.k i ∧
    ∀ p ∈ s, ∀ b r, near b p r →
      Dom d i r (fun r' => ∃ p' ∈ pool, p' ≠ p ∧ near b p' r') := by
  classical
  let zones (b : Bool) := (univ : Finset (Site d i × R.Index i × Fin 3)).filter
    fun j => j.1 ∈ pool ∧ near b j.1 j.2.1
  choose piv hin hcard hdom using fun b =>
    exists_sub_max_dot (fun j => d.α i j.2.1 j.2.2) (zones b)
  let bad := ((piv true) ∪ (piv false)).image Prod.fst
  refine ⟨pool \ bad, sdiff_subset, ?_, ?_⟩
  · have hc : bad.card ≤ d.k i + d.k i :=
      card_image_le.trans ((Finset.card_union_le ..).trans (Nat.add_le_add (hcard _) (hcard _)))
    have := le_card_sdiff bad pool
    omega
  intro p hp b r hr ξ t ht h u
  obtain ⟨hp, hgood⟩ := mem_sdiff.mp hp
  refine hdom b (p, r, u) (mem_filter.mpr ⟨mem_univ _, hp, hr⟩) ξ t ht ?_
  intro j hj
  obtain ⟨_, hpool, hnear⟩ := mem_filter.mp (hin b hj)
  refine h _ ⟨_, hpool, ?_, hnear⟩ _
  rintro rfl
  apply hgood
  refine mem_image_of_mem _ (mem_union.mpr ?_)
  cases b
  exacts [Or.inr hj, Or.inl hj]

/-! ## Spaced family of windows -/

abbrev Addr := ∀ i, Site d i
abbrev Vec := Fin 3 → ℝ

structure Family where
  center : Addr d → A.plane
  raw : ∀ i, Site d i → Vec
  represents (p) : Represents (fun i => raw i (p i)) (center p).val
  sep (p p') : (Ev i, p i ≠ p' i) →
    exp (-0.5 * A.q) ≤ ‖(center p).val 2 - (center p').val 2‖

lemma lift_addr (p : Addr d) :
    ∃ x : 𝓡, Represents (fun i => ((p i).val : ℝ)) x ∧ ‖x‖ ≤ exp (0.02 * A.q) := by
  have hy := (Represents.natCast 4).mul (represents_cpowN (0.02 * A.q))
  have h : Ev i, ‖((p i).val : ℝ)‖ ≤ ‖((4 : ℕ) : ℝ) * scalePower (0.02 * A.q) i‖ := by
    filter_upwards [d.small] with i hi
    rw [Real.norm_natCast]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    exact_mod_cast Nat.lt_succ_iff.mp (p i).isLt
  obtain ⟨x, hx⟩ := (poly_iff_represents (X := 𝓡)).mp (hy.poly.mono h)
  refine ⟨x, hx, (hx.norm_le_norm_of_ev hy h).trans ?_⟩
  rw [norm_mul, norm_natCast_col (by decide), norm_cpowN, one_mul]

omit [Scale] in
lemma nat_sep {m n : ℕ} (h : m ≠ n) : (1 : ℝ) ≤ |(m : ℝ) - n| := by
  have : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.add_one_le_iff.mpr <| abs_pos.mpr (by omega)
  exact_mod_cast this

lemma exists_family (z : AsymptoticVector3) (hz : z ∈ A.plane) :
    ∃ f : Family d, ∀ p, ∃ t : 𝓡, ‖t‖ ≤ exp (-0.3 * A.q) ∧
      (f.center p).val = z + t • asymptoticUnitVec 2 := by
  choose x hx hsmall using lift_addr d
  let t p := cpowN (-0.5 * A.q) * x p
  have ht p : ‖t p‖ ≤ exp (-0.3 * A.q) := by
    unfold t
    trop [A.budget, hsmall p]
  have he := norm_asymptoticUnitVec (2 : Fin 3)
  have hc (p) : z + t p • asymptoticUnitVec 2 ∈ A.plane := by
    constructor
    · trop [hz.1, ht p, he, A.budget]
    · simp [asymptoticUnitVec, hz.2]
  let raw i (k : Site d i) :=
    reprSeq z i + (scalePower (-0.5 * A.q) i * k.val) • reprSeq
      (asymptoticUnitVec 2 : AsymptoticVector3) i
  have hr p : Represents (fun i => raw i (p i)) (z + t p • asymptoticUnitVec 2) :=
    (represents_reprSeq z).add (((represents_cpowN _).mul (hx p)).smul (represents_reprSeq _))
  refine ⟨⟨fun p => ⟨_, hc p⟩, raw, hr, ?_⟩, fun p => ⟨_, ht p, rfl⟩⟩
  intro p p' hne
  have h : ‖(1 : 𝓡)‖ ≤ ‖x p - x p'‖ :=
    Represents.one.norm_le_norm_of_ev ((hx _).sub (hx _)) (hne.mono fun i hi => by
      rw [norm_one]
      exact nat_sep (fun e => hi (Fin.ext e)))
  rw [norm_one] at h
  simp only [Pi.add_apply, Pi.smul_apply, asymptoticUnitVec, Pi.single_eq_same, smul_eq_mul,
    mul_one, add_sub_add_left_eq_sub, t, ← mul_sub]
  rw [norm_mul, norm_cpowN]
  exact le_mul_of_one_le_right (Real.exp_nonneg _) h

/-! ## Zones and comparison with representatives -/

/-- Raw membership test with a little slack: near representatives
eventually pass; those eventually passing obey slightly enlarged bounds. -/
def zone (A : Aperture) (l : ℝ) (b : Bool) (i : ℕ) (z x : Vec) : Prop :=
  ‖x - z‖ ≤ scalePower (l + A.β) i ∧ (b = true → scalePower (l - A.β) i ≤ ‖x 1‖)

variable {z x : AsymptoticVector3} {z₀ x₀ : ℕ → Vec} {l : ℝ} {b : Bool}

lemma in_zone (hz : Represents z₀ z) (hx : Represents x₀ x) (h : ‖x - z‖ ≤ exp l)
    (hb : b = true → exp l ≤ ‖x 1‖) :
    Ev i, zone A l b i (z₀ i) (x₀ i) := by
  refine holds_and.mpr ⟨?_, holds_imp.mpr (fun hb' => ?_)⟩
  · have h' := h.trans_lt (Real.exp_lt_exp.mpr (lt_add_of_pos_right l A.β_pos))
    exact ((hx.sub hz).eventually_lt h').mono fun _ hi => hi.le
  · by_contra hn
    have hsmall : ‖x 1‖ ≤ exp (l - A.β) :=
      (hx 1).norm_le_exp_iff.mpr (Growth.of_le_scalePower
        ((holds_not.mpr hn).mono fun _ hi => le_of_not_ge hi))
    exact (Real.exp_lt_exp.mpr (sub_lt_self l A.β_pos)).not_ge
      ((hb (of_holds_const hb')).trans hsmall)

lemma of_zone (hz : Represents z₀ z) (hx : Represents x₀ x)
    (h : Ev i, zone A l b i (z₀ i) (x₀ i)) :
    ‖x - z‖ ≤ exp (l + A.β) ∧ (b = true → exp (l - A.β) ≤ ‖x 1‖) := by
  constructor
  · exact (hx.sub hz).norm_le_exp_iff.mpr (Growth.of_le_scalePower (h.mono fun _ hi => hi.1))
  · intro hb
    rw [← norm_cpowN]
    refine (represents_cpowN _).norm_le_norm_of_ev (hx 1) (h.mono fun i hi => ?_)
    rw [Real.norm_eq_abs, abs_scalePower]
    exact hi.2 hb

lemma third_sep {z' : AsymptoticVector3} (hu : l ≤ -A.q - 10 * A.β)
    (hs : exp (-0.5 * A.q) ≤ ‖z' 2 - z 2‖) (hx : ‖x - z'‖ ≤ exp (l + A.β)) :
    exp (-0.5 * A.q) ≤ ‖x 2 - z 2‖ := by
  have h : ‖x 2 - z' 2‖ ≤ exp (l + A.β) := (norm_le_pi_norm (x - z') 2).trans hx
  rw [← sub_add_sub_cancel (x 2) (z' 2)]
  trop [h, hs, lin% hu, A.budget]

/-! ## One pass on a pool of centers -/

abbrev Pool := ∀ i, Finset (Site d i)

variable {d}

lemma pass (f : Family d) (pool : Pool d) (l : ℝ) (allowed : Set AsymptoticVector3)
    (ha : ∀ p : Addr d, (Ev i, p i ∈ pool i) →
      ∀ x : AsymptoticVector3, ‖x - (f.center p).val‖ ≤ exp (l + A.β) → x ∈ allowed) :
    ∃ s : Pool d, (∀ i, s i ⊆ pool i) ∧
      (∀ i, (pool i).card ≤ (s i).card + 2 * d.k i) ∧
      ∀ p : Addr d, (Ev i, p i ∈ s i) → ∀ w : Window A,
        w.z = (f.center p).val → w.l = l → w.Good R S M allowed := by
  obtain ⟨loc, hl⟩ := R.ni
  have hr (r : Rows R) : Represents (fun i => loc i (r i)) (atRow r) :=
    hl (mem_univ _) (Ultra.represents_mk r)
  let near (i) b p r := zone A l b i (f.raw i p) (loc i r)
  -- Prune on representatives.
  choose s hsub hcard hd using fun i => prune d i (pool i) (near i)
  refine ⟨s, hsub, hcard, ?_⟩
  rintro p hp w hw rfl x hx hnear b hb
  obtain ⟨r, rfl⟩ := sites hx
  have hn : Ev i, near i b (p i) (r i) :=
    in_zone (hw ▸ f.represents p : Represents _ w.z) (hr r) hnear hb
  let far i r' := ∃ p' ∈ pool i, p' ≠ p i ∧ near i b p' r'
  -- Compare the nearly-internal row with a family also indexed internally...
  refine compare d (far := far) ((hp.and hn).mono fun i hi => hd i _ hi.1 _ _ hi.2) _ ?_
  -- ... then check the actual locations of this family qualify as far.
  intro r' hr'
  obtain ⟨p', hp'⟩ := holds_exists_dep.mp hr'
  obtain ⟨hp', he⟩ := holds_and.mp hp'
  obtain ⟨hne, he⟩ := holds_and.mp he
  obtain ⟨hnear', hh⟩ := of_zone (f.represents p') (hr r') he
  refine ⟨⟨_, rfl⟩, ha _ hp' _ hnear', ?_, hh⟩
  rw [hw]
  exact third_sep w.upper (f.sep _ _ hne) hnear'

open Window

lemma two_pass (f : Family d) : ∃ p, Fine R S M (f.center p) := by
  obtain ⟨s, _, hs, hc⟩ := pass f (fun _ => Finset.univ) (-A.q - 10 * A.β)
    univ (fun _ _ _ _ => mem_univ _)
  have hc' (p : Addr d) (hp : Ev i, p i ∈ s i) : Coarse R S M (f.center p) :=
    hc p hp (coarse _) rfl rfl
  obtain ⟨t, hsub, ht, hf⟩ := pass f s (-A.q - 40 * A.β)
    (recovered R S M A) (fun p hp _ hx => ⟨_, hc' p hp, fine_in_coarse _ hx⟩)
  have hn (i) : ∃ j, j ∈ t i := by
    have hs' := hs i
    simp only [Finset.card_univ, Site, Fintype.card_fin] at hs'
    have := ht i
    exact Finset.card_pos.mp (by omega)
  choose p hp using hn
  exact ⟨p, hc' p (holds_of_all fun i => hsub i (hp i)),
    hf p (holds_of_all hp) (fine _) rfl rfl⟩

end Pivot

/-- At any center, by a tiny shift in the third direction we can find
a center that works for both passes. -/
public theorem exists_fine {A R S M} (h : LowRank A R S M)
    (z) (hz : z ∈ A.plane) : ∃ y : A.plane, Window.Fine R S M y ∧
      ∃ t : 𝓡, ‖t‖ ≤ exp (-0.3 * A.q) ∧ y.val = z + t • asymptoticUnitVec 2 := by
  obtain ⟨d⟩ := h
  obtain ⟨f, hf⟩ := Pivot.exists_family d z hz
  obtain ⟨p, hp⟩ := Pivot.two_pass f
  exact ⟨_, hp, hf p⟩

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes

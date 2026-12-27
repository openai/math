module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Twist

/-!
# Change of periods

With matching Lie coordinates on a twist by a ∈ L, compare all the
archimedean period factors. The change is explicit up to rational:
the square root of an absolute norm, together with powers of shapes.
A real place contributes its shape once per complex place over it and
once per real place over it where a is negative.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

open Abelian NumberField NumberField.InfinitePlace
open scoped Classical

variable {K L : Type} [Field K] [Field L]

lemma realMap_complex (w : RealPlace K) :
    (algebraMap ℝ ℂ).comp (realMap w) = w.val.embedding :=
  RingHom.ext (embedding_of_isReal_apply w.property)

lemma realMap_comp (f : K →+* L) (w : RealPlace K) (u : RealPlace L)
    (h : u.val.comap f = w.val) :
    (realMap u).comp f = realMap w := by
  have he : u.val.embedding.comp f = w.val.embedding := by
    rw [← h, comap_embedding_of_isReal _ (IsReal.comap _ u.property)]
  apply RingHom.ext; intro x
  apply (algebraMap ℝ ℂ).injective
  exact DFunLike.congr_fun (by rw [realMap_complex,realMap_complex]; exact he :
    ((algebraMap ℝ ℂ).comp (realMap u)).comp f = (algebraMap ℝ ℂ).comp (realMap w)) x

/-! ## Place counting -/

def Flip (a : K) (w : InfinitePlace K) : Prop :=
  ∀ h : w.IsReal, realMap ⟨w,h⟩ a < 0

lemma flip_real (a : K) (w : RealPlace K) :
    Flip a w.val ↔ realMap w a < 0 :=
  ⟨fun h => h w.property, fun h _ => h⟩

section

variable [Algebra K L]

def below (K : Type) [Field K] [Algebra K L] (u : InfinitePlace L) : InfinitePlace K :=
  u.comap (algebraMap K L)

def flips (a : L) (w : InfinitePlace K) : ℕ :=
  Nat.card {u : InfinitePlace L // below K u = w ∧ Flip a u}

def localDegree (K : Type) [Field K] [Algebra K L] (u : InfinitePlace L) : ℕ :=
  if u.IsUnramified K then 1 else 2

variable (L) [NumberField L]

def fiber (w : InfinitePlace K) := Finset.univ.filter (fun u : InfinitePlace L => below K u = w)

lemma mem_fiber (w : InfinitePlace K) (u : InfinitePlace L) :
    u ∈ fiber L w ↔ below K u = w := by simp [fiber]

variable {L}

lemma flips_card (a : L) (w : InfinitePlace K) :
    flips a w = ((fiber L w).filter (Flip a)).card := by
  simp [flips,fiber,Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]

variable (L) [NumberField K]

lemma fiber_count (w : InfinitePlace K) :
    ((fiber L w).filter (·.IsUnramified K)).card +
      2 * ((fiber L w).filter (¬ ·.IsUnramified K)).card = Module.finrank K L := by
  have e (u : InfinitePlace L) : u.val.LiesOver w.val ↔ below K u = w :=
    ⟨fun h => Subtype.ext h.under_eq,fun h => ⟨congrArg Subtype.val h⟩⟩
  have he : unramifiedPlacesOver L w = ↑((fiber L w).filter (·.IsUnramified K)) := by
    ext; simp [unramifiedPlacesOver, e, mem_fiber]
  have he' : ramifiedPlacesOver L w = ↑((fiber L w).filter (¬ ·.IsUnramified K)) := by
    ext; simp [ramifiedPlacesOver, IsRamified, e, mem_fiber]
  rw [← unramifedPlacesOver_ncard_add_eq_finrank L w,he,he']
  rw [Set.ncard_coe_finset,Set.ncard_coe_finset]

lemma fiber_degree (w : InfinitePlace K) :
    ∑ u ∈ fiber L w, localDegree K u = Module.finrank K L := by
  rw [← fiber_count L w]
  simp [localDegree, Finset.sum_ite, mul_comm]

end

variable {E : Points K}

lemma flips_count [NumberField K] (x : Sample E) (w : RealPlace K) :
    flips x.a w.val = x.count w := rfl

def localRoot (a : K) (w : InfinitePlace K) : ℝ :=
  Real.sqrt (w a ^ w.mult)

def normRoot [NumberField K] (a : K) : ℝ :=
  Real.sqrt |(Algebra.norm ℚ a : ℝ)|

lemma localRoot_real (a : K) (w : RealPlace K) :
    localRoot a w.val = Real.sqrt |realMap w a| := by
  rw [localRoot, mult_isReal w,pow_one, realMap, ← Real.norm_eq_abs,norm_embedding_of_isReal]

lemma localRoot_complex (a : K) (w : InfinitePlace K) (hw : w.IsComplex) :
    localRoot a w = ‖w.embedding a‖ := by
  have e : w.mult = 2 := mult_isComplex ⟨w,hw⟩
  rw [localRoot,e,← w.norm_embedding_eq,Real.sqrt_sq (norm_nonneg _)]

lemma prod_localRoot [NumberField K] (a : K) :
    ∏ w, localRoot a w = normRoot a := by
  unfold localRoot normRoot
  rw [← Rat.cast_abs, ← prod_eq_abs_norm, Real.sqrt_prod]
  exact fun w _ => pow_nonneg (apply_nonneg ..) _

lemma normRoot_pos [NumberField K] {a : K} (ha : a ≠ 0) : 0 < normRoot a := by
  rw [normRoot, Real.sqrt_pos, abs_pos, Rat.cast_ne_zero, Algebra.norm_ne_zero_iff]
  exact ha


/-! ## Mass by place -/

namespace Curve

variable (A B : Curve K)

def mass (w : InfinitePlace K) : ℝ :=
  if h : w.IsReal then (A.realFiber ⟨w,h⟩).width else (A.bc w.embedding).area

def ratio (w : InfinitePlace K) : ℝ :=
  if h : w.IsReal then A.shape ⟨w,h⟩ else 1

def total [NumberField K] : ℝ := ∏ w, A.mass w

lemma mass_real (w : RealPlace K) : A.mass w.val = (A.realFiber w).width :=
  _root_.dite_eq_left w.property

lemma ratio_real (w : RealPlace K) : A.ratio w.val = A.shape w :=
  _root_.dite_eq_left w.property

lemma mass_complex (w : InfinitePlace K) (hw : w.IsComplex) :
    A.mass w = (A.bc w.embedding).area :=
  _root_.dite_eq_right (not_isReal_iff_isComplex.mpr hw)

lemma ratio_complex (w : InfinitePlace K) (hw : w.IsComplex) : A.ratio w = 1 :=
  _root_.dite_eq_right (not_isReal_iff_isComplex.mpr hw)

lemma mass_pos (w : InfinitePlace K) : 0 < A.mass w := by
  unfold mass
  split
  · exact width_pos _
  · exact area_pos _

lemma total_pos [NumberField K] : 0 < A.total :=
  Finset.prod_pos fun _ _ => mass_pos ..

lemma area_embedding_real (w : RealPlace K) :
    Scaled ℚ (A.bc w.val.embedding).area (A.mass w.val ^ 2 * A.ratio w.val) := by
  rw [mass_real,ratio_real, ← realMap_complex, ← bc_bc]
  exact (A.realFiber w).axes_area.symm

/-! ## Twist -/

variable {A B} {a : K}


lemma Match.twist_area (h : A.Match B a) (ha : a ≠ 0) (σ : K →+* ℂ) :
    Scaled ℚ (‖σ a‖ * (B.bc σ).area) (A.bc σ).area := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (σ a) (by decide : 0 < 2)
  have nr : r ≠ 0 := fun hz => (map_ne_zero _).mpr ha (hr.symm.trans (by simp [hz]))
  have e := ((A.bc σ).area_mul (B.bc σ) r⁻¹ (inv_ne_zero nr) (h _ _ hr)).symm
  rw [← hr,norm_pow]
  have H := e.mul_left (‖r‖ ^ 2)
  rw [norm_inv,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nr))] at H
  exact H

lemma Match.twist_width (h : A.Match B a) (ha : a ≠ 0) (σ : K →+* ℝ) :
    Scaled ℚ (Real.sqrt |σ a| * (B.bc σ).width)
      (if σ a < 0 then (A.bc σ).rise else (A.bc σ).width) := by
  let R := A.bc σ
  let S := B.bc σ
  let r := Real.sqrt |σ a|
  have na := (map_ne_zero σ).mpr ha
  have rp : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr na)
  have rs : r ^ 2 = |σ a| := Real.sq_sqrt (abs_nonneg _)
  have e (z : ℂ) (hz : z^2 = (σ a : ℂ)) :
      ∀ x ∈ R.c.grid, z⁻¹ * x ∈ S.c.grid := by
    have := h ((algebraMap ℝ ℂ).comp σ) z hz
    rw [← bc_bc, ← bc_bc] at this
    exact this
  have get (x : ℝ) (hx : 0 < x) (hg : (↑(r⁻¹ * x) : ℂ) ∈ S.c.grid) :
      Scaled ℚ (r * S.width) x := by
    have := (S.width_scaled hg (by positivity)).symm.mul_left r
    simpa [rp.ne'] using this
  split
  next hneg =>
    apply get R.rise R.rise_pos
    have hz : ((r : ℂ) * Complex.I)^2 = σ a := by
      rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,rs,abs_of_neg hneg]
      simp
    have m := e _ hz _ R.rise_mem
    rw [mul_inv,mul_mul_mul_comm,inv_mul_cancel₀ Complex.I_ne_zero,mul_one] at m
    push_cast
    exact m
  next hn =>
    apply get R.width R.width_pos
    push_cast
    apply e r _ _ R.width_complex
    rw [← Complex.ofReal_pow,rs,abs_of_nonneg (not_lt.mp hn)]


/-! ## Extension -/

variable [Algebra K L]

abbrev extend (A : Curve K) (L : Type) [Field L] [Algebra K L] := A.bc (algebraMap K L)

lemma area_below (A : Curve K) (u : InfinitePlace L) :
    Scaled ℚ ((A.extend L).bc u.embedding).area (A.bc (below K u).embedding).area := by
  rw [extend,bc_bc]
  have he : InfinitePlace.mk (u.embedding.comp (algebraMap K L)) =
      InfinitePlace.mk (below K u).embedding := by
    rw [mk_embedding, ← comap_mk, mk_embedding]; rfl
  rcases InfinitePlace.mk_eq_iff.mp he with h|h
  · rw [h]
  · apply area_conj
    exact fun z hz => (A.mem_grid_star h z).mpr hz

variable {D : Curve L} {b : L}

lemma Match.over_real (h : (A.extend L).Match D b) (hb : b ≠ 0)
    (u : RealPlace L) (w : RealPlace K) (hw : below K u.val = w.val) :
    Scaled ℚ (localRoot b u.val * D.mass u.val)
      (A.mass w.val * if Flip b u.val then A.ratio w.val else 1) := by
  have e := h.twist_width hb (realMap u)
  rw [extend, bc_bc, realMap_comp _ w u hw] at e
  rw [localRoot_real,mass_real,mass_real,ratio_real]
  simp_rw [flip_real]
  split <;> rename_i hu
  · rw [_root_.ite_eq_left hu] at e
    rw [shape,width_slope]
    exact e
  · rw [_root_.ite_eq_right hu] at e
    rw [mul_one]
    exact e

lemma Match.over (h : (A.extend L).Match D b) (hb : b ≠ 0)
    (u : InfinitePlace L) (w : InfinitePlace K) (hw : below K u = w) :
    Scaled ℚ (localRoot b u * D.mass u)
      (A.mass w ^ localDegree K u * if Flip b u then A.ratio w else 1) := by
  subst w
  unfold localDegree
  rcases u.isReal_or_isComplex with hu|hu
  · rw [_root_.ite_eq_left (hu.isUnramified K),pow_one]
    exact h.over_real hb ⟨u,hu⟩ ⟨_,hu.comap _⟩ rfl
  · have hn := not_isReal_iff_isComplex.mpr hu
    rw [_root_.ite_eq_left (show Flip b u from fun hf => (hn hf).elim),
      localRoot_complex _ _ hu, mass_complex _ _ hu]
    refine (h.twist_area hb u.embedding).trans ((A.area_below u).trans ?_)
    split
    next he =>
      have hw : (below K u).IsComplex := (isUnramified_iff.mp he).resolve_left hn
      rw [pow_one, ratio_complex _ _ hw,mul_one,mass_complex _ _ hw]
    next he =>
      exact A.area_embedding_real ⟨_, (isRamified_iff.mp he).2⟩

variable [NumberField K] [NumberField L]

lemma Match.over_fiber (h : (A.extend L).Match D b) (hb : b ≠ 0)
    (w : InfinitePlace K) :
    Scaled ℚ (∏ u ∈ fiber L w, localRoot b u * D.mass u)
      (A.mass w ^ Module.finrank K L * A.ratio w ^ flips b w) := by
  have e := Scaled.prod (fiber L w) (fun u hu => h.over hb u w ((mem_fiber ..).mp hu))
  rw [Finset.prod_mul_distrib (f := fun u => A.mass w ^ _), Finset.prod_pow_eq_pow_sum,
    fiber_degree, ← Finset.prod_filter,Finset.prod_const, ← flips_card] at e
  exact e

lemma Match.change (h : (A.extend L).Match D b) (hb : b ≠ 0) :
    Scaled ℚ (normRoot b * D.total)
      (A.total ^ Module.finrank K L *
        ∏ w : RealPlace K, A.shape w ^ flips b w.val) := by
  have e := Scaled.prod Finset.univ (fun w _ => h.over_fiber hb w)
  unfold fiber at e
  rw [Finset.prod_fiberwise _ (below K), Finset.prod_mul_distrib,prod_localRoot,
    Finset.prod_mul_distrib, Finset.prod_pow] at e
  rw [prod_eq_prod_mul_prod (fun w => A.ratio w ^ flips b w)] at e
  have rc (w : {w : InfinitePlace K // w.IsComplex}) : A.ratio w.val = 1 :=
    ratio_complex _ _ w.property
  simp only [ratio_real,rc, one_pow, Finset.prod_const_one, mul_one] at e
  exact e

end Curve
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

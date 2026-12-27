module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Circle.Circle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GPencilData.GeoBaseChange
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.Reduced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Evaluation of BG coordinates on fibers

The generic fiber of a pencil at t gives a square invertible matrix,
diagonalizing the multiplication operators of the splitting generators.

This yields the BG sup norm comparison (`at_infinity`, `at_finite`,
`integral`). Forward bound by the multiplication table; then bound
condition number using the discriminant from the associated Gram matrix.
At a fixed finite place and embedding, the comparison constant is
independent of the power of the pencil line.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.BG
open Common P2 Filter

section
open AlgebraicGeometry CategoryTheory Sch

variable {K : Type} [Field K]

private lemma qc (X : Sch K) [X.IsCurve] (U : X.OpenSub) : QuasiCompact U.obj.scheme.hom := by
  have : IsProper X.scheme.hom := X.proper_curve
  have : AlgebraicGeometry.IsNoetherian X.scheme.left := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
    have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
    exact ⟨⟩
  have : TopologicalSpace.NoetherianSpace U.obj.scheme.left :=
    U.ι.scheme.left.isOpenEmbedding.isEmbedding.noetherianSpace
  infer_instance

attribute [local instance] smooth_dim_curve smooth_ga

/-- A generic fiber has simple zeros. -/
private lemma simple [CharZero K] [IsAlgClosed K] {X : Sch K} [X.IsCurve]
    {L : LineBundle X} (s t : L.Section)
    (hgen : ∀ p : X.pts K, s.app p ≠ 0 ∨ t.app p ≠ 0) :
    ∀ᶠ x : K in cofinite, ∀ p, (s - x • t).app p = 0 → (s - x • t).order p = 1 := by
  let Y := (GS.Ga K).space
  let m : Y.Model := GS.Ga.model K
  have : AlgebraicGeometry.IsIntegral Y.scheme.left := by
    have : AlgebraicGeometry.IsIntegral m.obj.left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of (Polynomial K))))
    exact .of_isIso (h := this) ((Over.forget _).mapIso (compareModel m Y.model)).hom
  have : QuasiCompact Y.scheme.hom := by
    refine (prop_model_iff (@QuasiCompact) m Y.model).mp ?_
    have : IsAffine m.obj.left := inferInstanceAs (IsAffine (Spec (.of (Polynomial K))))
    infer_instance
  have := SmoothOfRelativeDimension.smooth 1 Y.scheme.hom
  have inj : Function.Injective (Y.support (f := algebraMap K K)) :=
    -- as in Sch.finite_compl_range_smooth
    fun x y h => Y.probe_injective (ext_of_apply_closedPoint_eq Y.scheme.hom
      ((probe_over x).trans spMap_id) ((probe_over y).trans spMap_id) h)
  have : SmoothOfRelativeDimension 1 t.basicOpen.obj.scheme.hom :=
    smooth_dim_etale t.basicOpen.ι
  have := SmoothOfRelativeDimension.smooth 1 t.basicOpen.obj.scheme.hom
  have := qc X t.basicOpen
  let u : t.basicOpen.obj ⟶ Y := s.ratioHom t
  obtain ⟨P,W,hW,hP,he⟩ := u.exists_open_etale 1
  have hf := finite_of_closed (X := Y) (S := (W : Set _)ᶜ) W.isOpen.isClosed_compl (by
    intro h; exact (Set.ext_iff.mp h _).mpr (Set.mem_univ _) hW)
  have hgood : ∀ᶠ x : K in cofinite, Y.support (f := algebraMap K K) x ∈ W :=
    hf.preimage inj.injOn
  filter_upwards [hgood] with x hx p hp
  have e : s.app p = x • t.app p := by simpa [sub_eq_zero] using hp
  have ht : t.SpansAt p := (t.mem_basicOpen_field p).mpr fun he' =>
    ((hgen p).resolve_right (not_not.mpr he')) (by rw [e, he', smul_zero])
  let q : t.basicOpen.obj.pts K := ⟨p, ht⟩
  have e' : u.onPts K q = x := by
    change ht.total.coord s = x
    have h : ht.total.coord (s - x • t) = 0 := by
      change ht.frame.coord ((s - x • t).app p) = 0
      rw [hp]
      simp
    rwa [LineBundle.Total.coord_sub, LineBundle.Total.coord_smul, ht.coord, mul_one,
      sub_eq_zero] at h
  have hin : P.contains q := by
    rw [P.contains_local]
    apply hP
    rw [Scheme.Hom.mem_preimage, ← support_app]
    change Y.support (u.onPts K q) ∈ W
    rwa [e']
  let z : P.obj.pts K := ⟨q,hin⟩
  have : SmoothOfRelativeDimension 1 P.obj.scheme.hom := smooth_dim_etale P.ι
  have e := (P.ι ≫ u).ramification_of_etale z
  rw [NatHom.ramification_comp_smooth, P.ι.ramification_of_etale, one_mul] at e
  exact (s.order_pencil t q x hp).trans e

-- RR: evaluation at distinct framed points is surjective for high degree.
private lemma eval_many [IsAlgClosed K] {X : Sch K} [X.IsCurve] {L : LineBundle X}
    (hL : 0 < L.degree) {ι : Type} [Fintype ι] (v : ι → L.Total (.id K))
    (hinj : Function.Injective (fun i => (v i).point)) :
    ∃ d : ℕ, Function.Surjective (fun s : (L^d).Section => fun i => (v i).read s) := by
  let d : ℕ := 2 * X.genus + Fintype.card ι
  let p (i) : X.Param (v i).point := Classical.ofNonempty
  let e (i) : ((L^d).fiber (p i).arc).Frame := Classical.ofNonempty
  let g := LineBundle.jets (fun _ => 1) p e
  have sur : g.range = ⊤ := LinearMap.range_eq_top.mpr
    (LineBundle.jets_surjective_closed _ p e hinj (by
      simp only [LineBundle.degree_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have h : (d:ℤ) ≤ d * L.degree :=
        le_mul_of_one_le_right (by positivity) (by omega)
      omega))
  let f : (L^d).Section →ₗ[K] (ι → K) := LinearMap.pi (fun i => (v i).read)
  have hk : f.ker ≤ g.ker := by
    intro s hs
    refine (LineBundle.jets_eq_zero _ p e s).mpr (fun i => ?_)
    rw [Nat.cast_one, LineBundle.Section.one_le_order_iff]
    let w := ((v i).pow d).frame
    exact (map_eq_zero_iff w.coord w.coord.injective).mp (congrFun (show f s = 0 from hs) i)
  refine ⟨d, show Function.Surjective f from LinearMap.range_eq_top.mp ?_⟩

  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have := Submodule.finrank_mono hk
  have := f.finrank_range_add_finrank_ker
  have h := g.finrank_range_add_finrank_ker
  rw [sur, finrank_top, Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at h
  rw [Module.finrank_fintype_fun_eq_card]
  omega

private lemma fiber [CharZero K] [IsAlgClosed K] {X : Sch K} [X.IsCurve] {L : LineBundle X}
    (s t : L.Section) (hL : 0 < L.degree) (hgen : ∀ p : X.pts K, s.app p ≠ 0 ∨ t.app p ≠ 0)
    (ι : Type) [Fintype ι] (hd : L.degree = Fintype.card ι) :
    ∀ᶠ x : K in cofinite, ∃ v : ι → L.Total (.id K),
      (∀ i, (v i).coord s = x ∧ (v i).coord t = 1) ∧
        ∃ d : ℕ, Function.Surjective (fun u : (L^d).Section => fun i => (v i).read u) := by
  filter_upwards [simple _ _ hgen] with x h
  have hn : s - x • t ≠ 0 := by
    intro h0
    specialize h Classical.ofNonempty (by rw [h0]; rfl)
    simp [h0] at h
  obtain ⟨y,f⟩ := LineBundle.Section.realizes_simple hn _ hd (fun p => by
    rcases eq_or_ne ((s - x • t).app p) 0 with e|e
    · exact (h p e).le
    rw [LineBundle.Section.order_eq_zero.mpr e]
    exact bot_le)
  let z := y ∘ Fintype.equivFin ι
  have hz (i) : (s - x • t).app (z i) = 0 := f.vanish _ (by simp)
  have ht (i) : t.SpansAt (z i) := (t.mem_basicOpen_field (z i)).mpr fun he => by
    have hs : s.app (z i) = 0 := by simpa [he] using hz i
    exact ((hgen (z i)).resolve_left (not_not.mpr hs)) he

  refine ⟨fun i => (ht i).total, fun i => ⟨?_, (ht i).coord⟩,
    eval_many hL _ (f.inj.comp (Fintype.equivFin ι).injective)⟩
  have hu : (ht i).total.coord (s - x • t) = 0 := by
    change (ht i).frame.coord ((s - x • t).app (z i)) = _
    rw [hz, map_zero]
  rwa [LineBundle.Total.coord_sub, LineBundle.Total.coord_smul, (ht i).coord, mul_one,
    sub_eq_zero] at hu

end

variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch} {x y : L.Section}
    (G : GPencilData X L x y)

section
variable {K : Type} [Field K] (e : AlgebraicClosure ℚ →+* K)

abbrev Eval (L : LineBundle X.toSch) (e : AlgebraicClosure ℚ →+* K) :=
  (L.bc e).Total (.id K)

private def split (u : Eval L e) (g : G.P.Gen) : K :=
  u.read ((G.split g).bc e)

private lemma read_basis (u : Eval L e) (d : ℕ) (m : G.P.HMon d) :
    u.read (G.basisBC e d m) =
      split G e u m.1.gen * u.coord (x.bc e)^m.1.x * u.coord (y.bc e)^m.1.y := by
  rw [GPencilData.basisBC_apply, LineBundle.Total.read_bc, G.read_basis]
  rfl

private def row (g h : G.P.Gen) : G.P.HMon (G.P.start g + G.P.start h) → K :=
  e ∘ (fun m => G.P.table g h m.1)

private lemma read_row (u : Eval L e) (g h : G.P.Gen) :
    u.read (G.sectionsBC e _ (row G e g h)) = split G e u g * split G e u h := by
  rw [row, GPencilData.sectionsBC_map, G.sections_table, LineBundle.Total.read_bc,
    LineBundle.Total.read_gmul]
  rfl

open Polynomial Matrix

variable {d : ℕ}

private lemma read (u : Eval L e) (a : G.P.HMon d → K) :
    u.read (G.sectionsBC e d a) = ∑ m,
      a m * (split G e u m.1.gen * u.coord (x.bc e)^m.1.x * u.coord (y.bc e)^m.1.y) := by
  rw [GPencilData.sectionsBC_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [LineBundle.Total.read_smul, read_basis]; rfl

open Classical in
private def mono (a : G.P.HMon d → K) (g : G.P.Gen) : K[X] :=
  ∑ m, monomial m.1.x (if g = m.1.gen then a m else 0)

private lemma coeff_mono (a : G.P.HMon d → K) (m) :
    (mono G a m.1.gen).coeff m.1.x = a m := by
  rw [mono, finsetSum_coeff, Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  intro n _ h
  rw [coeff_monomial]
  split_ifs with hx hg
  · have hn := n.2
    have hm := m.2
    rw [PencilData.weight] at hm hn
    rw [hg, ← hx] at hm
    exact False.elim (h (Subtype.ext (show PencilMon.mk _ _ _ = PencilMon.mk _ _ _ from
      PencilMon.mk.injEq .. |>.mpr ⟨hg.symm, hx, Nat.add_left_cancel (hn.trans hm.symm)⟩)))
  all_goals rfl

private def On (t : K) (M : Matrix G.P.Gen G.P.Gen K) :=
  ∃ v : G.P.Gen → Eval L e,
    (∀ i, (v i).coord (x.bc e) = t ∧ (v i).coord (y.bc e) = 1) ∧
    ∀ i g, M i g = split G e (v i) g

-- Reading a section through the splitting presentation
private lemma read_mono (t : K) (u : Eval L e) (a : G.P.HMon d → K)
    (h : u.coord (x.bc e) = t ∧ u.coord (y.bc e) = 1) :
    ∑ g, split G e u g * (mono G a g).eval t = u.read (G.sectionsBC e d a) := by
  simp_rw [mono, eval_finsetSum, eval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm, read]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h.1,h.2]
  rw [Finset.sum_eq_single_of_mem m.1.gen (Finset.mem_univ _)]
  · rw [_root_.ite_eq_left rfl, one_pow]; ring
  · intro _ _ hn; rw [_root_.ite_eq_right hn, zero_mul, mul_zero]

private def block (g : G.P.Gen) : Matrix G.P.Gen G.P.Gen (AlgebraicClosure ℚ)[X] :=
  Matrix.of fun h j => mono G (row G (.id _) g j) h

private lemma block_map [DecidableEq G.P.Gen] (t : K) (g h j) :
    (eval₂RingHom e t).mapMatrix (block G g) h j =
      (mono G (row G e g j) h).eval t := by
  have : ((block G g h j).map e) = mono G (row G e g j) h := by
    simp [block, row, mono, Polynomial.map_sum, apply_ite e]
  rw [← this,eval_map]
  rfl

private lemma samples [CharZero K] [IsAlgClosed K] [DecidableEq G.P.Gen]
    (hgen : ∀ p : (X.bc e).pts K, (x.bc e).app p ≠ 0 ∨ (y.bc e).app p ≠ 0) :
    ∀ᶠ t in cofinite, ∃ M, On G e t M ∧ IsUnit M ∧
      ∀ g, M * (eval₂RingHom e t).mapMatrix (block G g) = diagonal (M.col g) * M := by
  have hd : (L.bc e).degree = Fintype.card G.P.Gen :=
    (L.degree_bc e).trans G.deg_eq.symm
  have : Nonempty G.P.Gen := ⟨G.P.unit⟩
  have hp : 0 < (L.bc e).degree := by rw [hd]; exact_mod_cast Fintype.card_pos
  filter_upwards [fiber _ _ hp hgen _ hd] with t ht
  obtain ⟨v,hv,d,f⟩ := ht
  refine ⟨Matrix.of fun i => split G e (v i), ⟨v,hv, fun _ _ => rfl⟩,
    mulVec_surjective_iff_isUnit.mp ?_, fun g => ?_⟩
  · intro b
    obtain ⟨s,rfl⟩ := f b
    obtain ⟨a,rfl⟩ := (G.sectionsBC e d).surjective s
    exact ⟨_, funext (fun i => read_mono G e t _ a (hv i))⟩
  · ext i j
    rw [diagonal_mul,mul_apply]
    simp_rw [block_map]
    exact (read_mono G e t _ (row G e g j) (hv i)).trans (read_row G e _ _ _)

end
/-! ## Bounds -/

open Polynomial Matrix Circle

variable {K : Type} [NontriviallyNormedField K] (e : AlgebraicClosure ℚ →+* K) {d : ℕ}

def Normal (u : Eval L e) (x y : L.Section) : Prop :=
  max ‖u.coord (x.bc e)‖ ‖u.coord (y.bc e)‖ = 1

private lemma total (u : Eval L e) (a : G.P.HMon d → K) {D : ℝ} (hd : 0 ≤ D)
    (hu : Normal e u x y) (hs : ∀ g, ‖split G e u g‖ ≤ D) :
    ‖u.read (G.sectionsBC e d a)‖ ≤ (fee K (Fintype.card (G.P.HMon d)) * ‖a‖) * D := by
  rw [read, mul_assoc]
  refine sum_fee (by positivity) (fun m => ?_)
  obtain ⟨hx, hy⟩ := max_le_iff.mp (le_of_eq hu)
  simp only [norm_mul, norm_pow]
  apply mul_le_mul (norm_le_pi_norm a m) ?_ (by positivity) (norm_nonneg _)
  grw [hx,hy]
  simpa using hs m.1.gen

private def genFee (g : G.P.Gen) :=
  fee K (Fintype.card (G.P.HMon (G.P.start g + G.P.start g))) * ‖row G e g g‖

private lemma bound {D : ℝ} (hd : 1 ≤ D) (hD : ∀ g, genFee G e g ≤ D)
    (u) (hu : Normal e u x y) (g) : ‖split G e u g‖ ≤ D := by
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image Finset.univ (fun j => ‖split G e u j‖)
    ⟨g, Finset.mem_univ _⟩
  apply (h g (Finset.mem_univ _)).trans
  rcases (norm_nonneg (split G e u j)).eq_or_lt with z|z
  · exact z.ge.trans (zero_le_one.trans hd)
  have hrow := total G e u (row G e j j) z.le hu (fun i => h i (Finset.mem_univ _))
  rw [read_row, norm_mul] at hrow
  exact (le_of_mul_le_mul_right hrow z).trans (hD j)

/-- Compare BG coefficient and sup norms, with a common tariff in both directions. -/
def Compare (d : ℕ) (b : ℝ) : Prop :=
  ∀ a : G.P.HMon d → K,
    (∀ u, Normal e u x y → ‖u.read (G.sectionsBC e d a)‖ ≤ b * ‖a‖) ∧
    (∀ C : ℝ, 0 ≤ C → (∀ u, Normal e u x y → ‖u.read (G.sectionsBC e d a)‖ ≤ C) →
      ‖a‖ ≤ b * C)

open scoped Classical

private def Good (t : K) :=
  ∃ M, On G e t M ∧ Diag (block G) (eval₂RingHom e t) M

private lemma compare {D : ℝ} (hd : 1 ≤ D) (hD : ∀ g, genFee G e g ≤ D)
    {r c : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 < c)
    (cut : Cuts ((disc (block G)).map e) (Good G e) r c)
    {b : ℝ} (hb : 0 ≤ b) (forward : fee K (Fintype.card (G.P.HMon d)) * D ≤ b)
    (inverse : fee K (Fintype.card (Equiv.Perm G.P.Gen)) * D ^ Fintype.card G.P.Gen ≤
      c * (b * r^d)) : Compare G e d b := by
  intro a
  refine ⟨fun u hu => ?_, fun C hC ha => ?_⟩
  · apply (total G e u a (zero_le_one.trans hd) hu (bound G e hd hD u hu)).trans
    rw [mul_right_comm]
    gcongr
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro m
  have hx : m.1.x ≤ d := by
    obtain ⟨⟨_,_,_⟩, rfl⟩ := m
    simp only [PencilData.weight]
    omega
  apply le_of_mul_le_mul_right _ (pow_pos hr d)
  grw [pow_le_pow_of_le_one hr.le hr' hx]
  nth_rw 1 [← coeff_mono G a m]
  apply cut
  rintro t ht ⟨M,⟨v,hv,hM⟩,diag⟩ hmin
  rw [eval_map] at hmin
  have hdet : c ≤ ‖M.det‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rwa [← norm_pow, ← disc_map diag]
  have norm (i) : Normal e (v i) x y := by
    rw [Normal,(hv i).1,(hv i).2,norm_one,max_eq_right ht]
  have entry (i j) : ‖M i j‖ ≤ D := by
    rw [hM]
    exact bound G e hd hD _ (norm i) _
  apply le_of_mul_le_mul_left _ hc
  grw [hdet]
  apply (solve hd hC entry (v := fun g => (mono G a g).eval t) (fun i => by
    simp only [mulVec,dotProduct,hM]
    rw [read_mono G e _ _ _ (hv i)]
    exact ha _ (norm i)) m.1.gen).trans
  rw [mul_comm C, ← mul_assoc]
  grw [inverse]
  exact le_of_eq (by ring)

private lemma some_fee : ∃ D : ℝ, 1 ≤ D ∧ ∀ g, genFee G e g ≤ D := by
  obtain ⟨D,h⟩ := (Set.finite_range (genFee G e)).bddAbove
  exact ⟨max 1 D,le_max_left ..,fun g => le_max_of_le_right (h (Set.mem_range_self g))⟩

variable [CharZero K] [IsAlgClosed K]
  (hgen : ∀ p : (X.bc e).pts K, (x.bc e).app p ≠ 0 ∨ (y.bc e).app p ≠ 0)

include hgen

private lemma samples' :
    (∀ᶠ t in cofinite, Good G e t) ∧ disc (block G) ≠ 0 := by
  have h : ∀ᶠ t in cofinite, Good G e t := samples G e hgen
  obtain ⟨_,_,_,diag⟩ := h.exists
  exact ⟨h, regular diag⟩

theorem at_infinity (hc : ∀ n : ℕ, ‖(n:K)‖ = n) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ d in atTop, Compare G e d (b^d) := by
  obtain ⟨hg,hne⟩ := samples' G e hgen
  obtain ⟨D,hd,hD⟩ := some_fee G e
  obtain ⟨r,hr,hr',c,hc',cut⟩ := cuts_inf hc (show ((disc (block G)).map e) ≠ 0 by simpa) hg hb
  have hb' := one_pos.trans hb
  have hp := (inv_pos.mpr hb').trans hr
  have hstep : 1 < b * r := by rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ hb').mp hr
  have hlim := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hb).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 hb)).mul_const ((G.P.deg+1) * D)
  simp only [pow_zero, pow_one, ← add_div, add_zero, zero_mul, div_mul_eq_mul_div] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
    ((tendsto_pow_atTop_atTop_of_one_lt hstep).const_mul_atTop hc').eventually
      (eventually_ge_atTop (fee K (Fintype.card (Equiv.Perm G.P.Gen)) *
        D ^ Fintype.card G.P.Gen))] with d f g
  apply compare G e hd hD hp hr' hc' cut (by positivity)
  · apply le_trans _ ((div_lt_one (pow_pos hb' _)).mp f).le
    rw [← mul_assoc]
    have h : (Fintype.card (G.P.HMon d) : ℝ) ≤ ((d:ℝ) + 1) * G.P.deg :=
      by exact_mod_cast G.P.card_hMon_upper d
    grw [fee_hi,h]
    gcongr
    rw [mul_add,mul_one]
    gcongr
    simp
  · rw [← mul_pow]
    exact g

variable [IsUltrametricDist K]

private lemma at_fin {D : ℝ} (hd : 1 ≤ D) (hD : ∀ g, genFee G e g ≤ D)
    {c : ℝ} (hc : 0 < c) (hmin : c^2 ≤ ‖e (disc (block G)).leadingCoeff‖)
    {b : ℝ} (hb : D ≤ b) (hcost : D ^ Fintype.card G.P.Gen ≤ c * b) :
    Compare G e d b := by
  apply compare G e hd hD one_pos le_rfl hc _ (zero_le_one.trans (hd.trans hb))
  · simpa [fee, ‹IsUltrametricDist K›]
  · simpa [fee, ‹IsUltrametricDist K›]
  · exact cuts_fin (j := (disc (block G)).natDegree) (by rwa [coeff_map]) (samples' G e hgen).1

theorem at_finite : ∃ A, ∀ b ≥ A, ∀ d, Compare G e d b := by
  obtain ⟨D,hd,hD⟩ := some_fee G e
  have := (samples' G e hgen).2
  have hp : 0 < ‖e (disc (block G)).leadingCoeff‖ := by simpa
  refine ⟨max D (D ^ Fintype.card G.P.Gen / Real.sqrt ‖e (disc (block G)).leadingCoeff‖),
    fun b hb d => ?_⟩
  rw [ge_iff_le,max_le_iff,div_le_iff₀' (Real.sqrt_pos.mpr hp)] at hb
  exact at_fin G e hgen hd hD (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hp.le).le hb.1 hb.2

omit hgen [IsUltrametricDist K] in
/-- A finite set to keep integral for unit-cost comparison. -/
lemma integral :
    ∃ S : Set (AlgebraicClosure ℚ), S.Finite ∧
      ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [IsAlgClosed K] [IsUltrametricDist K]
        (e : AlgebraicClosure ℚ →+* K),
        (∀ x ∈ S, ‖e x‖ ≤ 1) →
        (∀ p : (X.bc e).pts K, (x.bc e).app p ≠ 0 ∨ (y.bc e).app p ≠ 0) →
        ∀ d, Compare G e d 1 := by
  let t (g : G.P.Gen) (m : G.P.HMon (G.P.start g + G.P.start g)) := G.P.table g g m.1
  let z := (disc (block G)).leadingCoeff
  refine ⟨insert z⁻¹ (⋃ g, Set.range (t g)),
    (Set.finite_iUnion (fun _ => Set.finite_range _)).insert _, ?_⟩
  intro K _ _ _ hu e h hgen d
  apply at_fin G e hgen le_rfl _ one_pos _ le_rfl (by simp)
  · intro g
    simp only [genFee,fee,_root_.ite_eq_left hu,one_mul,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun m => h (t g m) (.inr (Set.mem_iUnion.mpr ⟨g,m,rfl⟩))
  · have := (samples' G e hgen).2
    have hp : 0 < ‖e z‖ := by simpa [z]
    rw [one_pow]
    simpa [inv_le_one₀ hp] using h z⁻¹ (.inl rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.BG

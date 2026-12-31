module

public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.Proof.FiberLength
import OAI.ArithmeticGeometry.Langlands.BoxSmallModules

/-!
# Coherence modulo a finitely generated lattice

Modulo V fg, any fg submodule lies in the image of some qshifted standard
lattice which also contains V. Such an image is small: finite presentation
uses that of DA; the box bounds are direct. Thus so is the fg submodule.
This gives our coherence results (see API).

We also identify the physical length normalization. The colength of DA
modulo its unit qshift is log #D: use additivity under exact sequences,
testing on the cyclic label via the rectangle length formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.Proof

open ArithmeticGeometry.Langlands

open Function
open scoped ENNReal

section
variable {R : Type} [CommRing R] {X : Type} [AddCommGroup X] [Module R X]
  {U V : Submodule R X}

lemma fp_modulo (v : V.FG) (le : V ≤ U) (u : Module.FinitePresentation R U) :
    Module.FinitePresentation R (U.map V.mkQ) := by
  let f : U →ₗ[R] (U.map V.mkQ) :=
    (V.mkQ.comp U.subtype).codRestrict _ (fun x => ⟨x, x.property, rfl⟩)
  have hf : Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  apply Module.finitePresentation_of_surjective f hf
  apply Submodule.fg_of_fg_map_injective U.subtype Subtype.val_injective
  have zero (x : U) : x ∈ LinearMap.ker f ↔ (x : X) ∈ V := by
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    exact Submodule.Quotient.mk_eq_zero _
  have e : (LinearMap.ker f).map U.subtype = V := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (zero x).mp hx
    · exact fun y hy => ⟨⟨y, le hy⟩, (zero _).mpr hy, rfl⟩
  rwa [e]

end

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {U V : Raw p (DA p D)}

variable (p D) in
lemma fp_qshift (q : ℚ) :
    Module.FinitePresentation (AinfC p) (qshift q (std p (DA p D))) := by
  have : Module.FinitePresentation ℤ D := by apply Module.finitePresentation_of_finite
  have : Module.FinitePresentation (AinfC p) (DA p D) :=
    Module.FinitePresentation.of_equiv (DA.tensorEquiv p D).symm
  let f := (qmul p (DA p D) q).comp (inc p _)
  rw [qshift, std, ← LinearMap.range_comp]
  exact Module.FinitePresentation.of_equiv (LinearEquiv.ofInjective f
    ((qmul_bijective p _ q).1.comp (DA.inc_injective ..)))

lemma small_piece (v : V.FG) (q b : ℚ) (hq : V ≤ qshift q (std p _))
    (hb : qshift b (std p _) ≤ V) (le : q ≤ b) :
    BoxSmall p ((qshift q (std p _)).map V.mkQ) := by
  obtain ⟨k, hk⟩ := PPower.exists_kill (p := p) (D := DA p D)
  refine ⟨fp_modulo v hq (fp_qshift p D _), k, b-q, ?_, ?_⟩
  · rintro ⟨_, x, _, rfl⟩
    apply Subtype.ext
    change _ • V.mkQ x = 0
    rw [← map_smul, killed_loc hk, map_zero]
  · rintro ⟨_, x, hx, rfl⟩
    apply Subtype.ext
    change _ • V.mkQ x = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply hb
    have eq : qshift (b-q) (qshift q (std p (DA p D))) = qshift b (std p _) :=
      by rw [← qshift_add, sub_add_cancel]
    rw [← eq]
    exact ⟨x, hx, qmul_of_nonneg (sub_nonneg.mpr le) _⟩

lemma small (hV : IsLat V) (v : V.FG)
    {N : Submodule (AinfC p) (Loc p (DA p D) ⧸ V)} (n : N.FG) :
    BoxSmall p N := by
  let F (q : ℚ) := (qshift q (std p _)).map V.mkQ
  have anti : Antitone F := fun _ _ h => Submodule.map_mono (qshift_anti h)
  have dir : Directed (· ≤ ·) F := fun q r =>
    ⟨min q r, anti (min_le_left ..), anti (min_le_right ..)⟩
  have cofinal : N ≤ ⨆ q, F q := by
    intro y _
    obtain ⟨x, rfl⟩ := V.mkQ_surjective y
    obtain ⟨k, z, e⟩ := exists_denom x
    apply le_iSup F (-k)
    refine ⟨x, ?_, rfl⟩
    change x ∈ qshift _ (std p _)
    rw [mem_qshift, neg_neg, qmul_of_nonneg (Nat.cast_nonneg _), e]
    exact ⟨z, rfl⟩
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := (Submodule.fg_iff_compact _).mp n
    (Set.range F) _ (Set.range_nonempty _) dir.directedOn_range (isLUB_sSup _) cofinal
  obtain ⟨a, b, hb, ha⟩ := isLat_iff.mp hV
  let q := min a (min b r)
  have sq : BoxSmall p (F q) := small_piece v q b (ha.trans (qshift_anti (min_le_left ..)))
    hb (le_trans (min_le_right ..) (min_le_left ..))
  have : Module.Finite (AinfC p) N := Module.Finite.iff_fg.mpr n
  exact sq.of_injective (Submodule.inclusion (hr.trans
    (anti (le_trans (min_le_right ..) (min_le_right ..))))) (Submodule.inclusion_injective _)

lemma gap_zero (hU : IsLat U) (hV : IsLat V) (v : V.FG) (h : boxGap p U V = 0) : U ≤ V := by
  have hz : boxOut p U V = 0 := by
    rw [← ENNReal.ofReal_toReal (finite_out hU hV)]
    change ENNReal.ofReal (boxGap p U V) = _
    rw [h, ENNReal.ofReal_zero]
  intro x hx
  let N := Submodule.span (AinfC p) {V.mkQ x}
  have sn : BoxSmall p N := small hV v (Submodule.fg_span_singleton _)
  have hn : boxLen p N = 0 := by
    have sub : N ≤ U.map V.mkQ := (Submodule.span_singleton_le_iff_mem ..).mpr ⟨x, hx, rfl⟩
    rw [boxLen_submodule]
    apply nonpos_iff_eq_zero.mp
    refine (boxOut_mono sub le_rfl).trans ?_
    rw [boxOut_map, Submodule.comap_bot, Submodule.ker_mkQ, hz]
  have eq := (sn.subsingleton_of_len_zero hn).allEq
    ⟨V.mkQ x, Submodule.mem_span_singleton_self _⟩ 0
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val eq)

lemma fg_inf_comap (hV : IsLat V) (v : V.FG)
    {N : Type} [AddCommGroup N] [Module (AinfC p) N]
    {U : Submodule (AinfC p) N} (u : U.FG)
    (f : N →ₗ[AinfC p] Loc p (DA p D)) :
    (U ⊓ V.comap f).FG := by
  let g := V.mkQ ∘ₗ f ∘ₗ U.subtype
  have : Module.Finite (AinfC p) U := Module.Finite.iff_fg.mpr u
  have : Module.FinitePresentation (AinfC p) g.range :=
    (small hV v (Module.Finite.iff_fg.mp inferInstance)).fp
  have ker := Module.FinitePresentation.fg_ker g.rangeRestrict g.surjective_rangeRestrict
  have e : LinearMap.ker g.rangeRestrict = (V.comap f).comap U.subtype := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    exact Submodule.Quotient.mk_eq_zero _
  rw [e] at ker
  have := ker.map U.subtype
  rwa [Submodule.map_comap_eq, Submodule.range_subtype] at this

variable (p D) in
theorem coherent : Coherent p D where
  boxSmall := small
  gap_zero := gap_zero
  fg_inf_comap := fg_inf_comap

private lemma cyclic (p : ℕ) [Fact p.Prime] (k : ℕ) :
    boxGap p (std p (DA p (ZMod (p^k)))) (qshift 1 (std p _)) = k * logP p := by
  let W := std p (DA p (ZMod (p^k)))
  let f := inc p _ ∘ₗ DA.ofCoeff p k
  have image : Submodule.map f ⊤ = W := by
    apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := DA.ofCoeff_surjective p k x
      exact ⟨a, trivial, rfl⟩
  have ker : (qshift 1 W).comap f = boxRect p k 1 :=
    Submodule.ext fun _ => DA.ofCoeff_mem_qshift p zero_le_one k _
  have len : boxOut p W (qshift 1 W) = boxOut p ⊤ (boxRect p k 1) :=
    calc
      _ = boxOut p (Submodule.map f ⊤) (qshift 1 W) := by rw [image]
      _ = _ := by rw [boxOut_map, ker]
  rw [boxGap, len, boxOut_rect, Rat.cast_one, one_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (logP_pos p).le]

variable (p D) in
lemma colength : boxGap p (std p (DA p D)) (qshift 1 (std p _)) = Real.log (Nat.card D) := by
  refine PPower.induction p
    (fun D _ _ _ => boxGap p (std p (DA p D)) (qshift 1 (std p _)) = Real.log (Nat.card D)) D ?_ ?_
  · intro E _ _ _ _
    have sub : std p (DA p E) ≤ qshift 1 (std p _) := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
      exact Submodule.zero_mem _
    rw [boxGap, boxOut_zero sub, ENNReal.toReal_zero, Nat.card_unique,
      Nat.cast_one, Real.log_one]
  · intro D _ _ _ E _ _ _ f g hf he hg card ih
    have one : boxGap p (std p (DA p (ZMod p))) (qshift 1 (std p _)) = logP p := by
      have := cyclic p 1
      rwa [pow_one, Nat.cast_one, one_mul] at this
    have hc : (Nat.card E : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := E)).ne'
    rw [gap_exact (DA.loc_exact p he) (isLat_std ..) ((isLat_std ..).qshift 1),
      sup_eq_left.mpr (qshift_le zero_le_one), comap_qshift, map_qshift, DA.comap_std p hf,
      DA.map_std p hg, one, ih, card, Nat.cast_mul, Real.log_mul hc
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), add_comm]

theorem api [ShellAPI] : API where
  slope_DA p _ D _ _ _ := congrArg (· / logP p) (colength p D)
  coherent := coherent

end OAI.NumberTheory.Langlands.Digit.Proof

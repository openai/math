module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic

/-!
# Smallness and continuity
-/

@[expose] public section
noncomputable section

/-! ## Affordability: sections realized by one page -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites

variable {k : Type} [Field k] [Points k] [HaveOmega k]
variable {R S : CommAlgCat.{0} k} {d : Deco R}
variable {b b' : Budget R} {n m : ℕ} {t t' : ℝ} {x y : d.O}

/-- Section realized by a single tiny expression on an open test. -/
def Budget.On (b : Budget R) (f : R ⟶ S) (n : ℕ) {d : Deco S} (x : d.O) (t : ℝ) : Prop :=
  ∃ e : Expr d, Expr.realize e = x ∧ b.Tiny f n e t

/-- Section realized by one page. -/
def Budget.Affords (b : Budget R) (n : ℕ) (x : d.O) (t : ℝ) : Prop :=
  ∃ p : Page d b n t, ∀ i, d.ores (p.x i) x = Expr.realize (p.e i)

namespace Budget

omit [HaveOmega k] in
theorem affords_of_on {ι : Type} [Finite ι] {f : ι → R}
    (h : Ideal.span (Set.range f) = ⊤) (hι : Nat.card ι ≤ n)
    (hon : ∀ i, b.On (toAway R (f i)) n (d.ores (f i) x) t) : b.Affords n x t := by
  choose e he he' using hon
  let p : Page d b n t :=
    { ι := ι
      card := hι
      x := f
      span := h
      e := e
      tiny := he' }
  exact ⟨p, fun i => (he i).symm⟩

theorem On.affords (h : b.On (𝟙 R) n x t) (hn : 1 ≤ n) : b.Affords n x t := by
  obtain ⟨e, rfl, he⟩ := h
  refine affords_of_on (f := fun _ : Unit => 1) ?_ (by simpa) ?_
  · simp
  · intro _
    rw [Deco.ores_realize]
    exact ⟨_, rfl, he.post (d.hom_push (toAway R 1))⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Affords.map (h : b.Affords n x t) {f : R ⟶ S} {d' : Deco S} (hf : d.Hom d' f) :
    (b.map f).Affords n (hf.omap x) t := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.map hf, fun i => ?_⟩
  change d'.ores (f (p.x i)) _ = _
  rw [hf.ores_omap, hp, Deco.Hom.omap_realize]
  rfl

theorem Affords.zero (hn : 1 ≤ n) : b.Affords n (0 : d.O) t :=
  On.affords ⟨0, map_zero _, Tiny.zero⟩ hn

omit [HaveOmega k] in
theorem Affords.mono (h : b.Affords n x t) (hb : b ≤ b') (hn : n ≤ m) (ht : t ≤ t') :
    b'.Affords m x t' := by
  obtain ⟨p, hp⟩ := h
  exact affords_of_on p.span (p.card.trans hn) (fun i =>
    ⟨p.e i, (hp i).symm, (p.tiny i).mono hb hn ht⟩)

theorem on_piece {p : Page d b n t} {x : d.O} {z : R}
    (h : ∀ i, d.ores (p.x i) x = Expr.realize (p.e i))
    (i : p.ι) (hz : p.x i ∣ z) :
    b.On (toAway R z) n (d.ores z x) t := by
  have : IsUnit (toAway R z (p.x i)) :=
    isUnit_of_dvd_unit (map_dvd (toAway R z).hom hz) (toAway_unit R z)
  obtain ⟨f, hf⟩ := (principal_toAway R _).exists_lift _ this
  have hmap : (d.push (toAway R (p.x i))).Hom (d.push (toAway R z)) f :=
    Deco.Hom.of_comp (by rw [hf]; exact d.hom_push _)
  refine ⟨Expr.map hmap (p.e i), ?_, ?_⟩
  · rw [← hmap.omap_realize, ← h, Deco.ores, ← Deco.Hom.omap_comp, Deco.ores]
    congr 2
  · have := (p.tiny i).post hmap
    rw [hf] at this
    exact this

theorem Affords.add (h : b.Affords n x t) (h' : b'.Affords m y t) :
    (b.merge b').Affords (n + m + n*m) (x + y) t := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  let f : p.ι × q.ι → R := fun e => p.x e.1 * q.x e.2
  refine affords_of_on (f := f) ?_ ?_ ?_
  · have := Ideal.span_mul_span (Set.range p.x) (Set.range q.x)
    change _ = Ideal.span (Set.image2 (· * ·) _ _) at this
    rw [p.span, q.span, Set.image2_range] at this
    simpa using this.symm
  · rw [Nat.card_prod]
    exact (Nat.mul_le_mul p.card q.card).trans (Nat.le_add_left ..)
  · rintro ⟨i,j⟩
    obtain ⟨e, he, he'⟩ := on_piece (z := f (i,j)) hp i (dvd_mul_right ..)
    obtain ⟨e', he₂, he₂'⟩ := on_piece (z := f (i,j)) hq j (dvd_mul_left ..)
    rw [map_add, ← he, ← he₂]
    exact ⟨_, map_add _ _ _, (he'.add he₂').mono le_rfl (Nat.le_add_right ..) le_rfl⟩

theorem Affords.reals (h : b.Affords n x t) {a : Reals R} (hn : n ≤ m)
    (ha : ‖a‖ * n ≤ m) :
    b.Affords m (d.act (toComplex a) x) t := by
  obtain ⟨p, hp⟩ := h
  refine affords_of_on p.span (p.card.trans hn) ?_
  intro i
  let f := toAway R (p.x i)
  let a' := Reals.map f.hom.toRingHom a
  refine ⟨a' • p.e i, ?_, (p.tiny i).reals_smul hn ?_⟩
  · rw [Expr.realize_smul, ← hp, Deco.ores, Deco.Hom.omap_act]
    rfl
  · exact (mul_le_mul_of_nonneg_right (Reals.norm_map_le ..) (Nat.cast_nonneg _)).trans ha

theorem Affords.turn (h : b.Affords n x t) : b.turn.Affords n (Complex.I • x) t := by
  obtain ⟨p, hp⟩ := h
  refine affords_of_on p.span p.card fun i => ⟨_, ?_, (p.tiny i).turn⟩
  rw [Expr.realize_i, map_smul, hp]

end Budget
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

/-! ## Small data -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory Sites Filter Topology

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}
variable {d : Deco R} {x y : ℕ → d.O}

theorem tiny_iff :
    d.Tiny x ↔ ∃ b : Budget R, b.Valid d ∧
      ∃ (N : ℕ) (t : ℕ → ℝ), Tendsto t atTop (𝓝 0) ∧ ∀ n, b.Affords N (x n) (t n) :=
  Iff.rfl

theorem Tiny.comp (h : d.Tiny x) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) :
    d.Tiny (fun n => x (i n)) := by
  obtain ⟨_, hb, _, _, ht, ha⟩ := h
  exact ⟨_, hb, _, _, ht.comp hi, fun n => ha _⟩

variable [HaveOmega k]

theorem Tiny.map (h : d.Tiny x) {f : R ⟶ S} {d' : Deco S} (hf : d.Hom d' f) :
    d'.Tiny (fun n => hf.omap (x n)) := by
  obtain ⟨_, hb, _, _, ht, ha⟩ := tiny_iff.mp h
  exact tiny_iff.mpr ⟨_, hb.map hf, _, _, ht, fun n => (ha n).map hf⟩

theorem tiny_zero (d : Deco R) : d.Tiny (fun _ => 0) :=
  tiny_iff.mpr ⟨_, Budget.valid_bot d, 1, _, tendsto_const_nhds, fun _ => .zero le_rfl⟩

theorem Tiny.add (hx : d.Tiny x) (hy : d.Tiny y) : d.Tiny (fun n => x n + y n) := by
  obtain ⟨_, hb, _, _, ht, hx⟩ := tiny_iff.mp hx
  obtain ⟨_, hc, _, _, hu, hy⟩ := tiny_iff.mp hy
  exact tiny_iff.mpr ⟨_, hb.merge hc, _, _, (max_self (0 : ℝ)) ▸ ht.max hu, fun n =>
    ((hx n).mono le_rfl le_rfl (le_max_left ..)).add
      ((hy n).mono le_rfl le_rfl (le_max_right ..))⟩

theorem Tiny.turn (h : d.Tiny x) : d.Tiny (fun n => Complex.I • x n) := by
  obtain ⟨_, hb, _, _, ht, ha⟩ := tiny_iff.mp h
  exact tiny_iff.mpr ⟨_, hb.turn, _, _, ht, fun n => (ha n).turn⟩

theorem Tiny.reals (h : d.Tiny x) {a : ℕ → Reals R} {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C) :
    d.Tiny (fun n => d.act (toComplex (a n)) (x n)) := by
  obtain ⟨_, hb, N, _, ht, hx⟩ := tiny_iff.mp h
  obtain ⟨M, hM⟩ := exists_nat_gt (max (N : ℝ) (C * N))
  exact tiny_iff.mpr ⟨_, hb, M, _, ht, fun n => (hx n).reals
    (Nat.cast_le.mp ((le_max_left ..).trans hM.le))
    ((mul_le_mul_of_nonneg_right (ha n) (Nat.cast_nonneg _)).trans
      ((le_max_right ..).trans hM.le))⟩

theorem Tiny.act (h : d.Tiny x) {a : ℕ → Complexes R} {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C) :
    d.Tiny (fun n => d.act (a n) (x n)) := by
  let re (n : ℕ) : Reals R := ⟨fun p => (a n p).re, Complex.continuous_re.comp (a n).continuous⟩
  let im (n : ℕ) : Reals R := ⟨fun p => (a n p).im, Complex.continuous_im.comp (a n).continuous⟩
  have hre n : ‖re n‖ ≤ C :=
    le_trans ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      (fun p => (Complex.abs_re_le_norm _).trans ((a n).norm_coe_le_norm p))) (ha n)
  have him n : ‖im n‖ ≤ C :=
    le_trans ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      (fun p => (Complex.abs_im_le_norm _).trans ((a n).norm_coe_le_norm p))) (ha n)
  convert (h.reals hre).add (h.reals him).turn using 1
  funext n
  have : a n = toComplex (re n) + Complex.I • toComplex (im n) := by
    ext p : 1
    change _ = (a n p).re + Complex.I * (a n p).im
    rw [mul_comm, Complex.re_add_im]
  rw [this, map_add, map_smul]
  rfl

theorem Tiny.toSmall (h : d.Tiny x) : d.Small x :=
  Locally.all fun _ f => h.map (Deco.arrow_hom f)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-! ## Convergence -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory Sites Filter Topology

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}
variable {d : Deco R} {x y : ℕ → d.O}

theorem Small.comp (h : d.Small x) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) :
    d.Small (fun n => x (i n)) :=
  Locally.mono h fun _ _ hx => hx.comp hi

theorem Small.map (h : d.Small x) {f : R ⟶ S} {d' : Deco S} (hf : d.Hom d' f) :
    d'.Small (fun n => hf.omap (x n)) := by
  refine (Locally.pull h hf.arrow).mono ?_
  intro Y g hg
  simpa only [Hom.omap, op_comp, Functor.map_comp,
    ConcreteCategory.comp_apply] using hg

theorem small_local
    (h : Locally d.test (fun _ f => Small _ (fun n => (Ω k).map f.op (x n)))) :
    d.Small x := by
  refine h.bind ?_
  intro Y f hf
  refine Locally.mono hf ?_
  intro Z g hg
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact hg

variable [HaveOmega k]

theorem small_zero (d : Deco R) : d.Small (fun _ => 0) :=
  d.tiny_zero.toSmall

theorem Small.add (hx : d.Small x) (hy : d.Small y) : d.Small (fun n => x n + y n) := by
  refine (Locally.and hx hy).mono ?_
  intro _ _ h
  simp_rw [map_add]
  exact h.1.add h.2

theorem Small.act (h : d.Small x) {a : ℕ → Complexes R} {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C) :
    d.Small (fun n => d.act (a n) (x n)) := by
  refine Locally.mono h ?_
  intro Y f hf
  have hm n : ‖(a n).comp (locMap f)‖ ≤ C :=
    le_trans ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      (fun _ => (a n).norm_coe_le_norm _)) (ha n)
  convert hf.act hm using 1
  funext n
  exact (ΩAction k).natural f _ _

theorem Small.smul (h : d.Small x) {a : ℕ → ℂ} {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C) :
    d.Small (fun n => a n • x n) := by
  have ha' (n : ℕ) : ‖(ContinuousMap.const (PrimeSpectrum R) (a n))‖ ≤ C :=
    (ContinuousMap.norm_le _ ((norm_nonneg _).trans (ha n))).mpr (fun _ => ha n)
  convert h.act ha' using 1
  funext n
  exact ((ΩAction k).act_const _ _).symm

theorem Small.neg (h : d.Small x) : d.Small (fun n => -x n) := by
  simpa using h.smul (a := fun _ => -1) (fun _ => le_rfl)

theorem Small.sub (hx : d.Small x) (hy : d.Small y) : d.Small (fun n => x n - y n) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem zero_local {x : d.O} (h : Locally d.test (fun _ f => (Ω k).map f.op x = 0)) :
    x = 0 := by
  let i : ModuleCat.of ℂ (ULift.{1} ℂ) ⟶ d.O :=
    ModuleCat.ofHom (LinearMap.smulRight ULift.moduleEquiv.toLinearMap x)
  have : i = 0 := by
    apply (isSheaf_omega k).hom_ext ⟨_, h⟩
    intro I
    have hi : (Ω k).map I.f.op x = 0 := by simpa using I.hf (𝟙 _)
    ext a
    change (Ω k).map I.f.op (a.down • x) = (Ω k).map I.f.op 0
    rw [map_smul, hi, smul_zero, map_zero]
  have hx := ConcreteCategory.congr_hom this (ULift.up 1)
  change (1 : ℂ) • x = 0 at hx
  simpa using hx

theorem tiny_realize_eq_zero {e : Expr d} (h : d.Tiny (fun _ => Expr.realize e)) :
    Expr.realize e = 0 := by
  obtain ⟨b, hb, N, t, ht, hp⟩ := tiny_iff.mp h
  have ha m : b.Affords N (Expr.realize e) (tol m) := by
    have hm : 0 < tol m := inv_pos.mpr (by positivity)
    obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hm)).exists
    exact (hp n).mono le_rfl le_rfl hn
  choose p hp using ha
  refine (Expr.realize_eq_zero _).mpr (.approx hb p ?_)
  intro n i
  apply (Expr.realize_eq_zero _).mp
  rw [map_sub, ← ores_realize, hp, sub_self]

theorem small_const (x : d.O) : d.Small (fun _ => x) ↔ x = 0 := by
  constructor
  · intro h
    apply zero_local
    refine (Locally.and (omega_locally x) h).mono ?_
    rintro _ f ⟨⟨e, he⟩, hex⟩
    exact he.symm.trans (tiny_realize_eq_zero (by rw [he]; exact hex))
  · rintro rfl
    exact small_zero _

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-! ## Continuity of multiplying a fixed section by coefficients tending to zero -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Filter Topology
open scoped TensorProduct

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k} {b : Budget R}

theorem Budget.Pays.inv_nat {d : Deco S} {f : R ⟶ S} {x : Phi S} {t} (h : b.Pays f d x t)
    {n : ℕ} (hn : 0 < n) :
    b.Pays f d ((n : ℚ)⁻¹ • x) (t * (n : ℝ)⁻¹) := by
  refine ⟨mul_nonneg h.1 (by positivity), h.2.map (DistribSMul.toAddMonoidHom _ _) ?_⟩
  rintro _ ⟨_, _, z, m, p, ha, hz, hm, hp, rfl⟩
  refine ⟨_, _, z, n*m, p, ha, hz, Nat.mul_pos hn hm, ?_, ?_⟩
  · rwa [Nat.cast_mul, mul_assoc, ← mul_assoc (m : ℝ), mul_left_comm (n : ℝ),
      mul_inv_cancel₀ (show (n : ℝ) ≠ 0 from by positivity), mul_one]
  · change (n : ℚ)⁻¹ • (_ : Phi S) = _
    rw [Nat.cast_mul, mul_inv, mul_smul, smul_comm _ z]

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

theorem tendsto_tol : Tendsto tol atTop (𝓝 0) := by
  unfold tol
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

namespace Deco

variable [HaveOmega k] {d : Deco R}

theorem tiny_realize_tol (e : Expr d) :
    d.Tiny (fun n => tol n • Expr.realize e) := by
  induction e using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add]
    exact hx.add hy
  | tmul a x =>
    obtain ⟨b, hb, hx⟩ := x.isSymbol.entry
    obtain ⟨N, ha⟩ := exists_nat_gt ‖a‖
    have hN : 0 < N := Nat.cast_pos.mp ((norm_nonneg _).trans_lt ha)
    refine tiny_iff.mpr ⟨b, hb, N, tol, tendsto_tol, fun n => ?_⟩
    let q : ℚ := ((n + 1 : ℕ) : ℚ)⁻¹
    have hq : tol n = (q : ℝ) := by simp [tol, q]
    rw [← map_smul, hq, Rat.cast_smul_eq_qsmul, TensorProduct.smul_tmul']
    rw [TensorProduct.smul_tmul]
    rw [hq.symm]
    apply Budget.On.affords _ hN
    refine ⟨_, rfl, Short.weaken (.of ⟨_, _, ha.le, ?_, rfl⟩) hN⟩
    exact Eventually.of_forall (fun m => by simpa [tol, q] using (hx m).inv_nat (Nat.succ_pos n))

theorem small_tol (x : d.O) : d.Small (fun n => tol n • x) := by
  refine (omega_locally x).mono ?_
  rintro Y f ⟨e, he⟩
  convert tiny_realize_tol e using 1
  funext n
  rw [he]
  exact (((Ω k).map f.op).hom.restrictScalars ℝ).map_smul _ _

theorem small_act (x : d.O) {a : ℕ → Complexes R} (ha : Tendsto a atTop (𝓝 0)) :
    d.Small (fun n => d.act (a n) x) := by
  let t n := ‖a n‖ + tol n
  have ht n : 0 < t n := add_pos_of_nonneg_of_pos (norm_nonneg _) (tol_pos _)
  have htt : Tendsto t atTop (𝓝 0) := by
    simpa only [norm_zero, add_zero] using ha.norm.add tendsto_tol
  obtain ⟨C, hC⟩ := htt.bddAbove_range
  let i n := ⌊(t n)⁻¹⌋₊
  have hi : Tendsto i atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t htt
      (Eventually.of_forall ht)))
  have hi' n : ‖(tol (i n))⁻¹ • a n‖ ≤ 1 + C := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (tol_pos _).le), tol, inv_inv]
    calc
      _ ≤ ((t n)⁻¹ + 1) * t n :=
        mul_le_mul (by gcongr; exact Nat.floor_le (inv_nonneg.mpr (ht _).le))
          (le_add_of_nonneg_right (tol_pos _).le) (norm_nonneg _)
          (add_nonneg (inv_nonneg.mpr (ht _).le) zero_le_one)
      _ ≤ 1 + C := by rw [add_mul, inv_mul_cancel₀ (ht _).ne', one_mul]; gcongr; exact hC ⟨_,rfl⟩
  convert ((small_tol x).comp hi).act hi' using 1
  funext n
  rw [← algebraMap_smul ℂ (tol _), ← algebraMap_smul ℂ ((tol _)⁻¹),
      map_smul d.act, LinearMap.smul_apply, map_smul, ← mul_smul,
      ← map_mul, inv_mul_cancel₀ (tol_pos _).ne', map_one, one_smul]

end Deco
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

/-! ## Harmonic sections on a site -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
open CategoryTheory Opposite Sites

variable {k : Type} [Field k] [Points k] {D E : Display k}

variable (F : Family E)

/-- Harmonic sections. -/
abbrev O : E.Testᵒᵖ ⥤ ModuleCat.{1} ℂ where
  obj X := (F.dec X.unop).O
  map f := ModuleCat.ofHom (F.hom f.unop).omap
  map_id X := (F.displayMap.functor.op ⋙ Ω k).map_id X
  map_comp f g := (F.displayMap.functor.op ⋙ Ω k).map_comp f g

/-- Continuous coefficients. -/
def OAction : CAction F.O :=
  (ΩAction k).pull F.displayMap

/-- Smallness. -/
abbrev Small {X : E.Test} (x : ℕ → F.O.obj (op X)) : Prop :=
  (F.dec X).Small x

variable {F}
variable {G : Family D} {p : DisplayMap D E}

theorem Mapping.omap
    (h : F.Mapping G p) {X Y : D.Test} (f : X ⟶ Y) (x) :
    (h X).omap ((F.hom (p.map f)).omap x) = (G.hom f).omap ((h Y).omap x) := by
  rw [← Hom.omap_comp, ← Hom.omap_comp]
  congr 2
  change (baseMap (p.map f)).unop = (baseMap f).unop
  rw [p.base_map]

/-- Natural transformation over a display map. -/
def Mapping.pull (h : F.Mapping G p) : p.functor.op ⋙ F.O ⟶ G.O where
  app X := ModuleCat.ofHom (h X.unop).omap
  naturality _ _ f := by
    ext x
    exact h.omap f.unop x

theorem Mapping.compat (h : F.Mapping G p) :
    (F.OAction.pull p).Compat G.OAction h.pull :=
  fun X a x => (h X).omap_act a x

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Color
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl

/-!
# The period shadow follows the differential
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open _root_.CategoryTheory CategoryTheory
open scoped Analytic
open Modular.Geo

variable {E}
namespace Bur

open Filter Topology

variable {w : Bur E p}

lemma unit_norm {v : (Disk p)ˣ} (h : v.val.coeff 0 = 1) : ‖v.val‖ ≤ 1 := by
  let r := app (0 : Cp p) (by simp)
  have h' : r v.val = 1 := by
    change Disk.eval _ _ _ = _
    rw [Disk.eval_zero, h, map_one]
  have hi : r v⁻¹.val = 1 := by rw [← one_mul (r _), ← h', ← map_mul, Units.mul_inv,
    map_one, h']
  have le : ‖r v⁻¹.val‖ ≤ _ := Disk.norm_eval_le ..
  rw [hi, norm_one] at le
  refine (le_mul_of_one_le_right (norm_nonneg _) le).trans ?_
  rw [← norm_mul, Units.mul_inv, norm_one]

lemma error {v : (Disk p)ˣ} (h : v.val.coeff 0 = 1) {t : Cp p} (ht : ‖t‖ < 1) (n : ℕ) :
    ‖app t ht v.val - ∑ i ∈ Finset.range n, v.val.coeff i * t ^ i‖ ≤ ‖t‖ ^ n := by
  have hs : HasSum (fun i => v.val.coeff (i+n) * t ^ (i+n))
      (app t ht v.val - ∑ i ∈ Finset.range n, v.val.coeff i * t ^ i) := by
    apply (hasSum_nat_add_iff (f := fun i => v.val.coeff i * t ^ i) n).mpr
    rw [sub_add_cancel]
    simpa only [Algebra.algebraMap_self_apply] using! Disk.hasSum_eval t ht v.val
  rw [← hs.tsum_eq]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun i => ?_)
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity)
    (_root_.le_trans (_root_.mul_le_of_le_one_left (by positivity) ((Disk.norm_coeff_le ..).trans (unit_norm h)))
      (pow_le_one₀ (norm_nonneg _) ht.le))

lemma close {v : (Disk p)ˣ} (h : v.val.coeff 0 = 1) (m : ℕ) :
    ‖thenAt p m v.val - 1‖ ≤ ‖time p m‖ := by
  simpa [h] using error h (time_lt p m) 1

lemma blend (flow : w.Flows) {m n} (t : Tray w n (q p)) (ht : t.r = thenAt p m)
    {F H : w.Color n} (cf : F.clean) (ch : H.clean) (match_ : F.Matched H)
    (le : ‖(H.get t).val‖ ≤ 1) :
    ‖(F.get t).val - (H.get t).val‖ ≤ ‖(p : Cp p)‖ := by
  obtain ⟨v, hv⟩ := flow n _ match_.flat
  have e := hv t
  rw [ht] at e
  have eq : (F.get t).val = thenAt p m v.val * (H.get t).val :=
    congrArg Units.val (div_eq_iff_eq_mul.mp e)
  rw [eq, ← sub_one_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) le).trans
    ((close (hv.evalZero (cf.div ch)) m).trans (time_le ..))

namespace Palette
variable (d : w.Palette)

lemma vat_zero (a n) : (d.v a n).val.coeff 0 = 1 :=
  Color.Poured.evalZero (d.vat a n) ((d.clean a n).pow _)

lemma wt {m n} (t : Tray w n (q p)) (ht : t.r = thenAt p m) (a) :
    ((d.f a n).get t).val ^ (p.val ^ n) = thenAt p m (d.v a n).val := by
  have h := congrArg Units.val (d.vat a n t)
  rw [ht] at h
  exact h

lemma norm {m n} (t : Tray w n (q p)) (ht : t.r = thenAt p m) (a) :
    ‖((d.f a n).get t).val‖ ≤ 1 := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (pow_ne_zero n p.prop.ne_zero),
    one_pow, ← norm_pow, d.wt t ht]
  exact (Disk.norm_eval_le ..).trans (unit_norm (d.vat_zero _ _))

variable {m : ℕ} (s : Stage w m)

abbrev u (a n) := ((d.f a n).get (s.t n)).val

lemma add (a b n) :
    ‖d.u s (a+b) n - d.u s a n * d.u s b n‖ ≤ ‖(p : Cp p)‖ := by
  apply blend d.flow (s.t n) (s.atTime n) (d.clean _ _) ((d.clean a n).mul (d.clean b n))
    (Color.Tune.matched (d.tune _ _) (Color.Tune.mul (d.tune _ _) (d.tune _ _)))
  change ‖_ * _‖ ≤ _
  rw [norm_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (d.norm _ (s.atTime n) _)) (d.norm _ (s.atTime n) _)

lemma step (a n) : ‖d.u s a (n+1)^p.val - d.u s a n‖ ≤ ‖(p : Cp p)‖ := by

  rw [u, u, ← s.prev n]
  apply blend d.flow (s.t _) (s.atTime _) ((d.clean _ _).pow p.val)
    (d.clean _ _).up (Color.Tune.matched_step (d.tune _ _) (d.tune _ _))
  exact d.norm (s.t (n+1)).prev (s.atTime (n+1)) a

lemma gal (g : Gp p) (a n) :
    ‖g • d.u s a n - d.u s (spray E g a) n *
      twist (bracket E (s.z g) (spray E g a)) n‖ ≤ ‖(p : Cp p)‖ := by
  let b := spray E g a
  let t := (s.t n).slide (s.z g)
  have h : g • d.u s a n = (((d.f a n).roll g).get t).val := by
    have e := (d.f a n).nat _ (G_q g) (t := s.t n)
    rw [s.turn] at e
    exact congrArg Units.val e.symm
  have hh : d.u s b n * twist (bracket E (s.z g) b) n =
      ((d.f b n).get t).val := by
    have e := d.tune b n (s.t n) (s.z g)
    rw [s.c_time, RingHom.id_apply] at e
    rw [← e]
    exact congrArg Units.val (mul_div_cancel ..)

  rw [h, hh]
  exact blend d.flow t (s.atTime n) ((d.clean _ _).roll g) (d.clean b n)
    (Color.Tune.matched (Color.Tune.roll g (d.tune _ _)) (d.tune _ _))
    (d.norm t (s.atTime n) b)

def lift : Lift E s.x :=
  ⟨s.z, s.kum, d.u s, fun a n => d.norm _ (s.atTime n) a, d.step s, d.add s, d.gal s⟩

lemma near (a n) : ‖(d.lift s).u a n ^ (p.val ^ n) - 1‖ ≤ ‖time p m‖ := by
  change ‖d.u s a n ^ _ - _‖ ≤ _
  rw [u, d.wt _ (s.atTime n)]
  exact close (d.vat_zero _ _) _

lemma diff (a n) :
    ‖(d.lift s).u a n ^ (p.val ^ n) - 1 - time p m * (d.v a n).val.coeff 1‖ ≤
      ‖time p m‖ ^ 2 := by
  change ‖d.u s a n ^ _ - _ - _‖ ≤ _
  rw [u, d.wt _ (s.atTime n), mul_comm, sub_sub]
  simpa [Finset.sum_range_succ, d.vat_zero] using error (d.vat_zero a n) (time_lt p m) 2

lemma slope (a) (D : Cp p)
    (lim : Tendsto (fun n => (d.v a n).val.coeff 1) atTop (𝓝 D)) :
    D = w.size • shadow E (base p) (j E _ a) := by
  let t m := (stage w m).some
  exact exact_slope (fun m => (t m).log) (fun m => d.lift (t m))
    (fun m => d.near (t m)) a _ D lim (fun m => d.diff (t m) a)

end Palette
end Bur
end BSD.P6.Spray.Vial
end

/-!
# Division points in a complex fibre
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open _root_.CategoryTheory CategoryTheory
open scoped Analytic
open Modular.Geo

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {i : ℚ →+* A} {j : ℚ →+* B} {k : ℚ →+* C}

abbrev slide (j : ℚ →+* B) (f : A →+* B) : E.pt i →+ E.pt j :=
  E.map f (Subsingleton.elim ..)

lemma slide_slide (f : A →+* B) (g : B →+* C) (x : E.pt i) :
    slide E k g (slide E j f x) = slide E k (g.comp f) x :=
  E.map_map ..

lemma slide_id (x : E.pt i) : slide E i (.id A) x = x := E.map_id x

abbrev embed (p : Nat.Primes) : AlgebraicClosure ℚ →+* Cp p :=
  (algebraMap (Ω p) (Cp p)).comp (base p).orientation

abbrev peg (b : ℚ →+* ℂ) (n : ℕ) (u : Stem E p) :=
  slide E b qbarComplex.toRingHom (E.tateCofEquiv p u n)

lemma peg_torsion (b : ℚ →+* ℂ) (n : ℕ) (z : E.pt b)
    (hz : p.val ^ n • z = 0) : ∃ u : Stem E p, peg E b n u = z := by
  obtain ⟨y, hy⟩ := (E.bijective_ntors_map (f := algebraMap ℚ _) qbarComplex.toRingHom
    (Subsingleton.elim ..) (p.val ^ n)).surjective ⟨z, hz⟩

  obtain ⟨x, rfl⟩ := Tate.proj_surjective (E.surjective_nsmul_ac p) n y
  obtain ⟨u, rfl⟩ := (E.tateCofEquiv p).surjective x
  exact ⟨u, congrArg Subtype.val hy⟩

abbrev qq {A : Type} [CommRing A] (i : ℚ_[p] →+* A) :=
  i.comp (algebraMap ℚ ℚ_[p])

lemma slide_bead (b : ℚ →+* ℂ) (c : Cp p →+* ℂ)
    (h : c.comp (embed p) = qbarComplex.toRingHom) (n : ℕ) (u : Stem E p) :
    slide E b c (bead E n u) = peg E b n u := by
  have d : bead E n u =
      slide E (qq (q p)) (embed p) (E.tateCofEquiv p u n) :=
    slide_slide E (j := qq (algebraMap ℚ_[p] (Ω p)))
      (base p).orientation (algebraMap (Ω p) (Cp p)) _
  rw [d, slide_slide, h]

variable {E}
namespace Bur

variable {w : Bur E p} {n : ℕ} {i : ℚ_[p] →+* ℂ}

def Colorless (σ : Disk p →+* ℂ) : Prop :=
  (σ.comp (algebraMap (Cp p) _)).comp (embed p) = qbarComplex.toRingHom

variable {σ : Disk p →+* ℂ}

lemma tray (w : Bur E p) (n) (σ : Disk p →+* ℂ) : ∃ i, ∃ t : Tray w n i, t.r = σ := by
  obtain ⟨y, hy⟩ := (Q E p).surjective_nsmul (σ.comp (root p)) (p.val^n)
    ((Q E p).map σ rfl w.spiral)
  exact ⟨_, ⟨σ, rfl, y, hy⟩, rfl⟩

lemma Colorless.peg (h : Colorless σ) (t : Tray w n i) (ht : t.r = σ) (u) :
    (t.slide u).y - t.y = peg E (qq i) n u := by
  subst σ
  exact (add_sub_cancel_left ..).trans (slide_bead E _ t.c h n u)

lemma Colorless.plenty (h : Colorless σ) (t s : Tray w n i) (ht : t.r = σ) (hs : s.r = σ) :
    ∃ u, t.slide u = s := by
  have hz : p.val ^ n • (s.y - t.y) = 0 := by
    rw [smul_sub, s.on, t.on, sub_eq_zero]
    exact GS.map_congr _ (hs.trans ht.symm) _
  obtain ⟨u, hu⟩ := peg_torsion E (qq i) n _ hz
  exact ⟨u, Tray.ext (ht.trans hs.symm)
    (sub_left_inj.mp ((h.peg t ht u).trans hu))⟩

abbrev r (p : Nat.Primes) (n : ℕ) := PadicInt.toZModPow (p := p.val) n

lemma Colorless.twist (h : Colorless σ) (n) (a) :
    σ (algebraMap _ _ (twist a n)) = ZMod.stdAddChar (r p n a) := by
  rw [Vial.twist, zetaPow, map_pow, map_pow, map_pow]
  have e : σ (algebraMap _ _ (embed p (bettiRoot (p.val^n)))) =
      ZMod.stdAddChar (1 : ZMod (p.val^n)) := by
    refine (DFunLike.congr_fun h _).trans ((bettiRoot_complex _).trans ?_)
    simpa using (ZMod.stdAddChar_coe (N := p.val^n) 1).symm
  rw [show algebraMap _ (Cp p) (zeta p n) = embed p (bettiRoot (p.val^n)) by rfl, e,
    ← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_zmod_val]

abbrev const (p : Nat.Primes) := algebraMap (Cp p) (Disk p)

def arc (w : Bur E p) {b : ℚ →+* Cp p} (d : ℚ →+* Disk p) (x : E.pt b) : E.pt d :=
  slide E d (const p) x + slide E d (.id _) w.spiral

lemma arc_zero (w : Bur E p) {b : ℚ →+* Cp p} (d : ℚ →+* Disk p) (x : E.pt b) :
    slide E b (app 0 (by simp)) (w.arc d x) = x := by
  rw [arc, map_add, slide_slide, slide_slide]
  have h : (app 0 (by simp)).comp (const p) = RingHom.id _ :=
    RingHom.ext (Disk.eval _ _).commutes
  rw [h, slide_id, RingHom.comp_id]
  have e := w.eval_zero_spiral (by simp)
  have e' : slide E (qq (q p)) (app 0 (by simp)) w.spiral = 0 := e
  obtain rfl : b = _ := Subsingleton.elim b (qq (q p))
  rw [e', add_zero]

structure Beam (w : Bur E p) (n : ℕ) (σ : Disk p →+* ℂ) (g : ℂ →+* ℂ) where
  u : Stem E p
  lands {b : ℚ →+* Cp p} (d : ℚ →+* Disk p) (r : ℚ →+* ℂ) (x : E.pt b) :
    ∃ y, p.val ^ n • y = slide E r σ (w.arc d x) ∧ slide E r g y - y = peg E r n u
  sends (l : w.Palette) (a : Stem E p) :
    ∃ y, y ^ (p.val ^ n) = σ (l.v a n) ∧ g y = ZMod.stdAddChar (r p n (bracket E u a)) * y

lemma beam (w : Bur E p) (n) (h : Colorless σ) (g : ℂ →+* ℂ) (hg : g.comp σ = σ) :
    Nonempty (Beam w n σ g) := by
  obtain ⟨j, t, rfl⟩ := tray w n σ
  have hj : g.comp j = j := by
    calc
      _ = g.comp (t.r.comp (root p)) := by rw [t.compat]
      _ = _ := by rw [← RingHom.comp_assoc, hg, t.compat]
  obtain ⟨u, hu⟩ := h.plenty t (t.map g hj) rfl hg
  refine ⟨⟨u, ?_, ?_⟩⟩
  · intro b d r x
    obtain rfl := Subsingleton.elim r (qq j)
    obtain ⟨z, hz⟩ := E.surjective_nsmul b (p.val ^ n) x
    change p.val ^ n • z = x at hz
    refine ⟨slide E (qq j) t.c z + t.y, ?_, ?_⟩
    · rw [smul_add, ← map_nsmul, hz, arc, map_add, slide_slide, slide_slide]
      exact congrArg (_ + ·) t.on
    · have hc : g.comp t.c = t.c := by rw [Tray.c, ← RingHom.comp_assoc, hg]
      rw [map_add, slide_slide, hc, add_sub_add_left_eq_sub]
      have hp := h.peg t rfl u
      rw [hu] at hp
      exact hp
  · intro l a
    refine ⟨((l.f a n).get t).val, congrArg Units.val (l.vat a n t), ?_⟩
    have f := congrArg Units.val ((l.f a n).nat t g hj)
    have e := l.tune a n t u
    rw [Tray.c, RingHom.comp_apply, h.twist] at e
    rw [← e]

    rw [← hu] at f
    exact f.symm.trans (congrArg Units.val (div_mul_cancel ..).symm)

lemma Beam.all {g : ℂ →+* ℂ} (hg : g.comp σ = σ)
    (m : Beam w n σ g) (l : w.Palette) (a : Stem E p) (y : ℂ)
    (hy : y ^ (p.val ^ n) = σ (l.v a n)) :
    g y = ZMod.stdAddChar (r p n (bracket E m.u a)) * y := by
  obtain ⟨x, hx, e⟩ := m.sends l a
  have h : x ≠ 0 := fun h => ((l.v a n).isUnit.map σ).ne_zero
    (by rw [← hx, h, zero_pow (NeZero.ne _)])
  let f := σ.comp ((const p).comp (embed p))
  have hf : g.comp f = f := by unfold f; rw [← RingHom.comp_assoc, hg]
  obtain ⟨k, _, ek⟩ :=
    ((bettiRoot_primitive (NeZero.ne (p.val ^ n))).map_of_injective f.injective).eq_pow_of_pow_eq_one
      (ξ := y/x) (by rw [div_pow, hy, ← hx, div_self (pow_ne_zero _ h)])
  rw [(div_eq_iff h).mp ek.symm, map_mul, map_pow, ← RingHom.comp_apply, hf, e, mul_left_comm]

lemma Color.Tune.flat {F : w.Color n} {a} (h : F.Tune a) :
    (F.pow (p.val ^ n)).Flat := by
  intro A _ i t u
  apply Units.ext
  rw [ratio_pow, Units.val_pow_eq_pow_val, h, ← map_pow, twist, ← map_pow,
    zetaPow, pow_right_comm, (zeta_primitive p n).pow_eq_one, one_pow, map_one, map_one]
  rfl

lemma Faucet.palette (h : w.Faucet σ)
    (colorless : Colorless σ)
    (source : ∀ (a : Stem E p) (n : ℕ), ∃ F : w.Color n,
      ∀ i (t : Tray w n i), t.r = σ → ∀ u,
        ((F.ratio u).get t).val = ZMod.stdAddChar (r p n (bracket E u a))) :
    Nonempty w.Palette := by
  choose f hf using source
  have tune (a n) : (f a n).washed.Tune a := by
    apply Color.Tune.washed
    exact h.tune (fun i t ht u => by rw [hf _ _ _ _ ht, colorless.twist])
  choose v hv using fun a n => h.flows n _ (Color.Tune.flat (tune a n))
  exact ⟨⟨h.flows, _, v, fun _ _ => Color.washed_clean _, tune, hv⟩⟩
end Bur
end BSD.P6.Spray.Vial
end

/-!
# Speed and the reading line
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open _root_.CategoryTheory CategoryTheory
open scoped Analytic
open Modular.Geo

variable {b : ℚ →+* Cp p}

def line (x : E.pt b) : Module.Dual (Cp p) (E.space.Tangent x) :=
  ((E.lieBasisBC b E.readingBasis).coord 0).comp (E.tangentLie x).toLinearMap

lemma line_injective (x : E.pt b) : Function.Injective (line E x) := by
  intro v w h
  apply (E.tangentLie x).injective
  apply (E.lieBasisBC b E.readingBasis).ext_elem
  intro i
  rw [Subsingleton.elim i 0]
  exact h

variable {E}
namespace Bur
variable (w : Bur E p) (x : E.pt b)

lemma arc_speed (J : Disk p →+* DualNumber (Cp p))
    (hj : ∀ f, J f = ⟨f.coeff 0, f.coeff 1⟩)
    (d : ℚ →+* Disk p)
    (u : E.space.Tangent x)
    (hu : u.gval = slide E _ J (w.arc d x)) :
    line E x u = q p w.size := by
  obtain rfl := Subsingleton.elim b (qq (q p))
  have jm : J.comp (const p) = algebraMap (Cp p) _ := by
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, hj, const, Disk.coeff_algebraMap, Disk.coeff_algebraMap,
      _root_.ite_eq_left rfl, _root_.ite_eq_right (by decide)]
    rfl
  have e : E.tangentLie x u = E.lieMap (q p) rfl w.dir := by
    refine GS.Lie.ext ?_
    rw [GS.tangentLie_val, hu, arc, map_add, slide_slide, slide_slide, jm,
      RingHom.comp_id]

    exact (add_sub_cancel_left ..).trans (w.jet_spiral J hj)
  rw [line, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  exact E.lieBasisBC_repr_lieMap E.readingBasis (q p) rfl _ _

open Filter Topology

lemma intercept (l : w.Palette) (a)
    (f : Module.Dual (Cp p) (E.space.Tangent x))
    (u) (hu : line E x u = q p w.size)
    (h : Tendsto (fun n => (l.v a n).val.coeff 1) atTop (𝓝 (f u))) (t) :
    f t = shadow E (base p) (j E _ a) * line E x t := by
  have sp : line E x u ≠ 0 := by rw [hu, map_ne_zero]; exact w.size_ne
  generalize hy : line E x t = y
  obtain rfl : t = (y / line E x u) • u :=
    line_injective E x (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ sp, hy])
  rw [map_smul, smul_eq_mul, l.slope a _ h, Algebra.smul_def,
    show algebraMap _ _ w.size = _ from hu.symm, ← mul_assoc, div_mul_cancel₀ _ sp, mul_comm]

end Bur
end BSD.P6.Spray.Vial

end
end OAI.NumberTheory.BirchSwinnertonDyer

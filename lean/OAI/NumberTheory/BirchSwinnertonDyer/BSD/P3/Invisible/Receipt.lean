module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.AdeScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.P3.Vol BSD.SharedCat BSD.Probe BSD.Probe.RAb
open scoped ENNReal

namespace BSD.P3.Invisible

attribute [-simp] End.one_def End.mul_def
attribute [local irreducible] Adic.Hat Frac.functor

variable {T : Probe} [T.Saturated] {W : Lat T}

open Adic

/-- Snake, for commuting injective endomorphisms. -/
private lemma snake {C : Type*} [Category* C] [Abelian C] {X U V : C}
    {f g : X ⟶ X} {u : X ⟶ U} {v : X ⟶ V} {a : U ⟶ U} {b : V ⟶ V}
    (s : IsSES f u) (t : IsSES g v) (h : f ≫ g = g ≫ f)
    (ha : u ≫ a = g ≫ u) (hb : v ≫ b = f ≫ v) (e : IsIso b) : IsIso a := by
  have := s.epi
  have := t.epi
  have := t.mono
  have mono (S) (y : S ⟶ X) (hy : y ≫ u ≫ a = 0) : y ≫ u = 0 := by
    rw [ha, ← Category.assoc] at hy
    let x := s.lift _ hy
    have ex : x ≫ f = y ≫ g := s.lift_f _ hy
    have zv : x ≫ v = 0 := by
      rw [← cancel_mono b, Category.assoc, hb, ← Category.assoc, ex, Category.assoc,
        t.zero, comp_zero, zero_comp]
    have zy : t.lift x zv ≫ f = y := by
      rw [← cancel_mono g, Category.assoc, h, ← Category.assoc, t.lift_f, ex]
    rw [← zy, Category.assoc, s.zero, comp_zero]
  have : Mono a := by
    refine Preadditive.mono_of_cancel_zero _ fun {S} y hy => ?_
    rw [← cancel_epi (pullback.fst y u), pullback.condition, comp_zero]
    exact mono _ _ (by rw [← Category.assoc, ← pullback.condition, Category.assoc, hy, comp_zero])
  have : Epi a := by
    refine Preadditive.epi_of_cancel_zero _ fun {S} k hk => ?_
    have z : g ≫ u ≫ k = 0 := by rw [← Category.assoc, ← ha, Category.assoc, hk, comp_zero]
    have zd : t.desc _ z = 0 := by
      rw [← cancel_epi b, ← cancel_epi v, ← Category.assoc, hb, Category.assoc, t.g_desc,
        ← Category.assoc, s.zero, zero_comp, comp_zero, comp_zero]
    rw [← cancel_epi u, ← t.g_desc _ z, zd, comp_zero, comp_zero]
  exact isIso_of_mono_of_epi a

theorem divisible_iff {x : W.A} (m : Mono (arrow x)) :
    Frac.IsLocal none (cokernel (arrow x)).src ↔
      ∀ n : ℕ, 0 < n → IsIso (Red.map n (Form.srcMap (arrow x))) := by
  have s : IsSES (Form.srcMap (arrow x)) (Form.srcMap (cokernel.π (arrow x))) :=
    (IsSES.cokernel (arrow x)).map (Form.srcFunctor T)
  rw [Frac.isLocal_none_iff]
  refine forall_congr' (fun n => forall_congr' fun hn => ?_)
  have : Mono (n • 𝟙 W.form.src) := (W.tf_disc n hn).mono
  have t : IsSES (n • 𝟙 W.form.src) (Adic.mk n _) := IsSES.cokernel _
  exact ⟨snake t s (by simp) (Red.mk_map ..) (by simp),
    snake s t (by simp) (by simp) (Red.mk_map ..)⟩

private lemma part_zero {M : Form T} (p : Nat.Primes) (h : Frac.IsLocal none M.src) :
    part p M = 0 := by
  rw [part_eq, entropy_eq_zero, IsZero.iff_id_eq_zero]
  refine Hat.hom_ext (fun n => ?_)
  have := (Frac.isLocal_none_iff _).mp h (p.val ^ n) (pow_pos p.property.pos _)
  have z : IsZero (Red (p.val^n) M.src) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (Adic.mk (p.val^n) M.src),
      ← cancel_epi (p.val^n • 𝟙 M.src),
      comp_zero, comp_zero, Category.comp_id,
      Preadditive.nsmul_comp, Category.id_comp, nsmul_mk]
  exact z.eq_of_tgt ..

variable {d : ℕ}

private lemma prim {q : LP d} (hc : LP.content q = 1) : Prim q := by
  intro M h z
  obtain ⟨⟨a, rfl⟩⟩ := (inferInstance : M.IsPrincipal)
  have dv : a.natAbs ∣ LP.content q := by
    rw [LP.dvd_content_iff, LP.cast_dvd_iff]
    intro i
    rw [Int.natCast_natAbs, abs_dvd, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    simpa using congrArg (fun p => p.coeff i) z
  rw [hc, ← Int.ofNat_dvd, Int.natCast_natAbs, abs_dvd, Nat.cast_one, ← Ideal.mem_span_singleton,
    ← Ideal.eq_top_iff_one] at dv
  exact h.ne_top dv

namespace Desk

variable (D : Desk W.A d)

theorem reduction {q : LP d} (hc : LP.content q = 1) (n : ℕ) (hn : 0 < n) :
    IsIso (Red.map n (Form.srcMap (arrow (D.eval q)))) := by
  let f := ((Red.functor (C := T.RAb) n).mapEndRingHom _).comp W.actDisc
  have k := (D.map f).fits.iso (prim hc) (LengthInf.std T.RAb) LengthInf.faithful
    (W.form.isForm.finite_cokernel_nat n hn)
  rw [D.map_eval] at k
  rw [src_arrow]
  exact k

private lemma van {M : Form T} (h : sizeT M = 0) (f : M ⟶ W.form) : f = 0 := by
  have ht : IsZero M.tgt := M.toQ.rank_eq_zero.mp h
  have : Mono W.form.hom := by rw [Lat.form_hom]; infer_instance
  apply Form.eq_zero_of_srcMap_eq_zero
  rw [← cancel_mono W.form.hom, ← Form.comm, ht.eq_of_src (Form.tgtMap f) 0, comp_zero, zero_comp]

theorem mono_prim {q : LP d} (hc : LP.content q = 1) :
    Mono (arrow (D.eval q)) := by
  have k := (D.map (actForm W)).fits.nullity_real (prim hc) sizeT
  rw [D.map_eval] at k
  exact Abelian.mono_of_kernel_ι_eq_zero _ (van k _)

theorem mono {p : LP d} (hp : p ≠ 0) : Mono (arrow (D.eval p)) := by
  obtain ⟨q,hc,eq⟩ := LP.split hp
  have := D.mono_prim hc
  have : Mono (LP.content p • 𝟙 W.form) := by
    rw [Form.mono_iff, Form.srcMap_nsmul, Form.srcMap_id]
    exact (W.tf_disc _ (LP.content_pos hp)).mono
  rw [eq, map_mul, arrow_mul, map_natCast, arrow_natCast]
  infer_instance

end Desk

section determinants

variable {M : Form T} (f : M ⟶ M) [Mono f]

lemma size_cokernel_zero : sizeT (cokernel f) = 0 := by
  have h : sizeT M = sizeT M + sizeT (cokernel f) :=
    sizeT.len_shortExact (IsSES.cokernel f).shortExact
  exact (add_eq_left.mp h.symm)

open QForm

private lemma out_zero (v : Place ℚ) :
    IsZero (realize v (cokernel f).toQ) :=
  (rank_eq_zero_realize _ v).mp (size_cokernel_zero f)

lemma iso_realize (v : Place ℚ) :
    IsIso (realizeMap v (Form.homQ f)) :=
  (((IsSES.cokernel f).map (Form.rat T)).map (realizeFunctor T v)).isIso_f_iff.mpr
    (out_zero f v)

private lemma log_origin (v : Place ℚ) :
    logDet (realizeMap v (Form.homQ f)) = origin v (cokernel f).toQ := by
  have s : IsSES (Form.homQ f) (Form.homQ (cokernel.π f)) :=
    (IsSES.cokernel f).map (Form.rat T)
  simpa only [haar_iso, add_sub_cancel_right, haar_integral v (IsSES.cokernel f), zero_add]
    using haar_iso_left v s (size_cokernel_zero f)

lemma iso_tgt : IsIso (Form.tgtMap f) := by
  rw [← archMap_homQ]
  exact iso_realize f (.infinite default)

lemma log_tgt :
    logDet (Form.tgtMap f) = (total (cokernel f)).toReal := by
  rw [← archMap_homQ]
  exact (log_origin f (.infinite default)).trans
    (Form.integral_of_isZero_tgt (out_zero f (.infinite default)))

lemma log_fin (p : Nat.Primes) :
    logDet (realizeMap (.finite p) (Form.homQ f)) = -(part p (cokernel f)).toReal :=
  (log_origin f (.finite p)).trans
    (((cokernel f).toQ.adm_completion p).generator_of_zero (out_zero f (.finite p)))

end determinants

lemma Profile.invisible {M : Form T} {a b} (h : Profile M a b) (hb : ∀ p, b p = 0)
    (p : Nat.Primes) : IsZero (M.completion p) :=
  entropy_eq_zero.mp (((ENNReal.toReal_eq_zero_iff _).mp ((h.val_part p).trans (hb _))).resolve_right
    (part_ne_top p h.zero))

lemma Profile.divisible {M : Form T} {a b} (h : Profile M a b) (hb : ∀ p, b p = 0) :
    Frac.IsLocal none M.src :=
  h.finite.local_of_ι_zero (fun p => (h.invisible hb p).eq_of_tgt ..)

namespace Bill

variable {x : W.A} {a b} (h : Bill x a b)

include h

lemma realization (v : Place ℚ) :
    IsIso (QForm.realizeMap v (Form.homQ (arrow x))) :=
  let _ := h.mono
  iso_realize _ _

lemma arch : logDet (Form.tgtMap (arrow x)) = a :=
  let _ := h.mono
  (log_tgt _).trans h.profile.val_total

lemma adic (p : Nat.Primes) :
    logDet (QForm.realizeMap (.finite p) (Form.homQ (arrow x))) = -b p :=
  let _ := h.mono
  (log_fin _ p).trans (congrArg Neg.neg (h.profile.val_part p))

lemma chart (hb : ∀ p, b p = 0) (p : Nat.Primes) :
    IsIso ((Form.completionFunctor T p).map (arrow x)) :=
  let _ := h.mono
  ((IsSES.cokernel (arrow x)).map (Form.completionFunctor T p)).isIso_f_iff.mpr
    (h.profile.invisible hb p)

lemma finiteReduction (hb : ∀ p, b p = 0) (n : ℕ) (hn : 0 < n) :
    IsIso (Red.map n (Form.srcMap (arrow x))) :=
  (divisible_iff h.mono).mp (h.profile.divisible hb) n hn

lemma not_rationalIso (hb : ∀ p, b p = 0) (ha : a ≠ 0) :
    ¬ IsIso (Form.homQ (arrow x)) := by
  have := h.mono
  have s : IsSES (Form.homQ (arrow x)) (Form.homQ (cokernel.π (arrow x))) :=
    (IsSES.cokernel (arrow x)).map (Form.rat T)
  rw [s.isIso_f_iff, ← QForm.entropy_eq_zero, ← diffuse_eq]
  intro e
  exact ha (by simpa [hb, e] using h.profile.val_diffuse.symm)

end Bill

/-! ### Reading content at finite places -/

open QForm

lemma scalar_log_fin (M : Form T) {a : ℕ} (ha : 0 < a) (p : Nat.Primes) :
    logDet (realizeMap (.finite p) (Form.homQ (a • 𝟙 M))) =
      -(sizeT M * tax a p) := by
  rw [Form.homQ_nsmul, Form.homQ_id, realizeMap_nsmul, realizeMap_id]
  change logDet (a • 𝟙 (M.toQ.adic p)) = _
  rw [← ((M.toQ.pban p).scalars).natCast a, (M.toQ.pban p).logDet_scalar _ (by exact_mod_cast ha.ne'),
    pdim_adic]
  have k : Real.log ‖(a : ℚ_[p.val])‖ = -tax a p := by
    have h : (a : ℚ_[p.val]) ≠ 0 := by exact_mod_cast ha.ne'
    rw [Padic.norm_eq_zpow_neg_valuation h, Real.log_zpow, Padic.valuation_natCast, tax,
      Nat.factorization_def _ p.property]
    simp
  exact (congrArg (rank M.toQ * ·) k).trans (mul_neg ..)

namespace Desk

variable (D : Desk W.A d)

private lemma primitive_log_fin
    {q : LP d} (hc : LP.content q = 1) (p : Nat.Primes) :
    logDet (realizeMap (.finite p) (Form.homQ (arrow (D.eval q)))) = 0 := by
  have := D.mono_prim hc
  rw [log_fin, part_zero p ((divisible_iff this).mpr (D.reduction hc)), ENNReal.toReal_zero, neg_zero]

lemma part_mahler {p : LP d} (hp : p ≠ 0) (r : Nat.Primes) :
    (part r (cokernel (arrow (D.eval p)))).toReal = W.arch.dim * tax (LP.content p) r := by
  have := D.mono hp
  rw [← neg_inj, ← log_fin]
  set a := LP.content p
  have ha : 0 < a := LP.content_pos hp
  obtain ⟨q, hc, he⟩ : ∃ q : LP d, LP.content q = 1 ∧ p = a * q := LP.split hp
  have hq : q ≠ 0 := by rintro rfl; exact hp (he.trans (mul_zero _))
  have hs := D.mono (p := (a : LP d)) (fun e => hp (he.trans (by rw [e, zero_mul])))
  rw [map_natCast, arrow_natCast] at hs
  have := iso_realize (a • 𝟙 W.form) (.finite r)
  have := D.mono hq
  have := iso_realize (arrow (D.eval q)) (.finite r)
  rw [he, map_mul, arrow_mul, map_natCast, arrow_natCast, Form.homQ_comp, realizeMap_comp,
    (W.form.toQ.lc_realize _).logDet_comp, primitive_log_fin D hc, zero_add, scalar_log_fin _ ha,
    sizeT_form]

theorem mahlerBills_of (m : LP d → ℝ)
    (arch : ∀ p : LP d, p ≠ 0 → IsIso (W.actArchA (D.eval p)).coeHom →
      logDet (W.actArchA (D.eval p)).coeHom.hom = W.arch.dim * m p) :
    D.MahlerBills m := by
  intro p hp
  have := D.mono hp
  refine ⟨this, size_cokernel_zero _, ?_, part_mahler D hp⟩
  rw [← log_tgt, tgt_arrow]
  exact arch p hp ((Ban.isIso_hom_iff _).mp (iso_tgt (arrow (D.eval p))))

end Desk
end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer

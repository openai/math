module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.CM
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire.Spark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicShort

/-!
# Bringing a CM curve into standard form
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire

open Common
open Nat (Primes)

open CategoryTheory Module
open scoped ComplexConjugate
lemma inj {K : Type} [Field K] [CharZero K] {G H : GS K}
    {u : G ⟶ H} (hu : u.IsIsogeny) :
    Function.Injective u.lie := by
  obtain ⟨n,hn,v,e,-⟩ := hu
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  replace e := congrArg GS.NatHom.lie e
  rw [GS.comp_lie,GS.nsmul_lie,GS.id_lie] at e
  have k := DFunLike.congr_fun e x
  rw [LinearMap.comp_apply,hx,map_zero,LinearMap.smul_apply,LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul K] at k
  exact (smul_eq_zero.mp k.symm).resolve_left (by exact_mod_cast hn.ne')

lemma dim_le {G H : GS ℚ} [G.IsAV] [H.IsAV] (hu : G.Isogenous H) :
    G.dim ≤ H.dim := by
  obtain ⟨u,hu⟩ := hu
  rw [←GS.finrank_lie,←GS.finrank_lie]
  exact LinearMap.finrank_le_finrank_of_injective (inj hu)

variable {E : EC ℚ}

-- Take the image of (f, [n]) as in [Rectangle](../../../../BSDSpec/Ratio/Rectangle.lean).
lemma cut {G : GS ℚ} [G.IsAV] (f : E.toGS ⟶ G) {n : ℕ} (hn : 0 < n) :
    ∃ (B : EC ℚ) (q : E.toGS ⟶ B.toGS), q.IsIsogeny ∧
      ∀ x, q.onPts ℂ x = 0 ↔ f.onPts ℂ x = 0 ∧ n • x = 0 := by
  obtain ⟨H,q,i,h⟩ := GS.exists_image (GS.prodLift f (n • 𝟙 _))
  have := h.isAV
  let v := i ≫ GS.prodSnd _ _
  have fac : q ≫ v = n • 𝟙 _ := by rw [show v = _ from rfl, ←Category.assoc,h.fac,GS.prodLift_snd]
  have : Epi q := GS.FpqcEpi.epi h.fpqcEpi
  have iso : q.IsIsogeny := by
    refine ⟨n,hn,v,fac,?_⟩
    rw [← cancel_epi q, ←Category.assoc,fac,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
      Category.id_comp,Category.comp_id]
  have eq := (dim_le iso.isogenous.symm).antisymm (dim_le iso.isogenous)
  refine ⟨⟨⟨H,inferInstance⟩,eq.trans E.dim_eq_one⟩,q,iso,fun x => ?_⟩
  change q.app _ x = _ ↔ _
  rw [← ((GS.mono_iff_app i).mp h.mono _).eq_iff,map_zero,← GS.comp_app,h.fac]
  exact iff_of_eq (Prod.mk.injEq _ _ _ _)

section
variable [Plate]
abbrev K₀ := ↥gField
abbrev curve (E : EC ℚ) := E.toGS.bc (algebraMap ℚ K₀)

lemma component (u : curve E ⟶ curve E)
    {i : K₀ →+* ℂ} {g : ℚ →+* ℂ} (e : i.comp (algebraMap ℚ K₀) = g) (x : E.pt g) :
    (curve E).resPt (.id ℂ) e ((GS.resLift u).app g x) = 0 ↔
      (u.bcMap i e).onBase x = 0 := by
  subst g
  rw [GS.resPt_resLift]
  simp
  rfl

lemma vanishing (u : curve E ⟶ curve E) (x : E.pts ℂ) :
    (GS.resLift u).onPts ℂ x = 0 ↔ ∀ i : K₀ →ₐ[ℚ] ℂ, (u.mapOver i).onBase x = 0 := by
  let A := RingPushout.embeddings ℚ K₀ ℂ
  rw [← ((curve E).resPtPi A).injective.eq_iff,map_zero,funext_iff]
  exact forall_congr' fun i => component u i.comp_algebraMap x

abbrev arch : K₀ →ₐ[ℚ] ℂ := qbarComplex.comp gField.val
abbrev dark := waveConj.comp arch

lemma two (i : K₀ →ₐ[ℚ] ℂ) : i = arch ∨ i = dark := by
  have ne : arch ≠ dark := by
    intro e
    have : gRoot = conj gRoot := DFunLike.congr_fun e ⟨_,gQa_mem⟩
    have h := congrArg Complex.im this
    simp at h
    linarith [gRoot_im_pos]
  classical
  have h : ({arch,dark} : Finset (K₀ →ₐ[ℚ] ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [ne, AlgHom.card,gField_finrank,K₀])
  simpa using (show i ∈ ({arch,dark} : Finset (K₀ →ₐ[ℚ] ℂ)) by rw [h]; exact Finset.mem_univ _)

variable {r : Spark E} (s : Sounding r.grid) (b : Bezel r.grid)

abbrev peg (b : Bezel r.grid) (z : ℂ) :=
  E.expOver ℂ ((z / b.d) • r.v)

lemma spur (a : ℂ) (ha : a ∈ clamp r.grid) :
    ∃ u : E.toGS ⟶ (curve E).res ℚ, ∀ z,
      u.onPts ℂ (peg b z) = 0 ↔ a*z ∈ r.grid ∧ conj a*z ∈ r.grid := by
  obtain ⟨w,hw,rfl⟩ := to_field (b.eq ▸ mem_hull (clamp_le ha))
  let c : K₀ := ⟨w,hw⟩
  obtain ⟨u,hu⟩ := endo_of_lattice (E:=E) (F:=gField) (b.d*c) (by
    intro v hv
    obtain ⟨z,rfl⟩ := r.scale v
    have k := test ha (b.lower z hv)
    change E.expOver ℂ ((arch (b.d*c)) • z • r.v) = _
    rw [map_mul, map_natCast, mul_comm, ← mul_smul, mul_assoc]
    exact k)
  refine ⟨GS.resLift u, fun z => ?_⟩
  have e (i : K₀ →ₐ[ℚ] ℂ) :
      (u.mapOver i).onBase (peg b z) = 0 ↔ i c * z ∈ r.grid := by
    have lie := (map_lie_scalar u i _).mpr hu
    have scalar : i (b.d * c) * (z / b.d) = i c * z := by
      rw [map_mul, map_natCast, mul_comm _ (i c), mul_assoc,
        mul_div_cancel₀ z (by exact_mod_cast b.dp.ne')]
    have vec : (u.mapOver i).lie ((z / b.d) • r.v) = (i c * z) • r.v := by
      rw [lie]
      exact (smul_smul _ _ r.v).trans (congrArg (· • r.v) scalar)
    unfold peg
    rw [r.mem_grid, GS.NatHom.onBase]
    unfold GS.expOver
    erw [(u.mapOver i).app_exp, vec]
    exact Iff.rfl
  rw [vanishing]
  simp_rw [e]
  refine ⟨fun h => ⟨h arch,h dark⟩, fun h i => ?_⟩
  rcases two i with rfl|rfl
  · exact h.1
  · exact h.2

lemma extra {z} (hz : z ∈ integers) : (b.m * b.d) • peg b z = 0 := by
  rw [peg, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul,
    ← mul_smul,mul_assoc,mul_div_cancel₀ z (b := (b.d:ℂ)) (by exact_mod_cast b.dp.ne')]
  exact test b.good hz

include s in
lemma clamp_curve :
    ∃ (B : EC ℚ) (q : E.toGS ⟶ B.toGS), q.IsIsogeny ∧
      ∀ z, q.onPts ℂ (peg b z) = 0 ↔ z ∈ integers := by
  choose f hf using fun i : b.t => spur b _ (b.mem i)
  obtain ⟨B,q,hq,h⟩ := cut (GS.piLift f) (Nat.mul_pos b.mp b.dp)
  refine ⟨B,q,hq,fun z => ?_⟩
  rw [h, funext_iff]
  change ((∀ i, (f i).onPts ℂ _ = 0) ∧ _) ↔ _
  simp_rw [hf]
  refine ⟨fun hz => b.pass s.fg z (fun i => (hz.1 i).1),
    fun hz => ⟨fun i => ⟨test (b.mem i) hz,?_⟩,extra b hz⟩⟩
  simpa using s.stable (test (b.mem i) (conj_int hz))

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

lemma standard (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsShortNF]
    (q : E.toGS ⟶ Cubic.grp W) (hq : q.IsIsogeny)
    (h : ∀ z, q.onPts ℂ (peg b z) = 0 ↔ z ∈ integers) :
    ∃ c : Palette, E.Isogenous (@refE c).toGS := by
  let t := dtOver W ℂ (q.lieOver ℂ r.v)
  have ne : t ≠ 0 := by
    intro hz
    apply r.ne
    have k := (dtOver W ℂ).injective ((hz : dtOver W ℂ _ = 0).trans (map_zero _).symm)
    exact inj (hq.bc (algebraMap ℚ ℂ)) (k.trans (map_zero _).symm)
  have real : conj t = t := by
    have e : conj t = dtOver W ℂ
        ((Complex.conjAe.restrictScalars ℚ) • q.lieOver ℂ r.v) :=
      (dtOver_map W waveConj.toRingHom waveConj.comp_algebraMap _).symm
    rwa [←q.lieOver_smul,r.stable] at e
  obtain ⟨w,hw⟩ : ∃ w : ℝ, (w:ℂ) = t := ⟨_,Complex.conj_eq_iff_re.mp real⟩
  have eq (z : ℂ) : q.onPts ℂ (peg b z) =
      flatExp W ℂ (↑(w / b.d : ℝ) * z) := by
    rw [peg, q.onPts_expOver, map_smul, flatExp_def]
    have e : dtOver W ℂ ((z/b.d) • q.lieOver ℂ r.v) = ↑(w / b.d : ℝ) * z := by
      rw [map_smul,smul_eq_mul,Complex.ofReal_div,hw,Complex.ofReal_natCast]
      unfold t
      ring
    rw [←e, LinearEquiv.symm_apply_apply]; rfl
  have pos : 0 < |w / b.d| := abs_pos.mpr (div_ne_zero
    (by exact_mod_cast (hw ▸ ne : (w:ℂ) ≠ 0)) (by exact_mod_cast b.dp.ne'))
  refine ⟨{ eqn := W, eqn_a₁ := by simp, eqn_a₂ := by simp, eqn_a₃ := by simp,
            Omega := |w / b.d|, Omega_pos := pos, periods := ?_ }, hq.isogenous⟩
  intro z
  change _ ↔ z ∈ integers
  rcases abs_choice (w / b.d) with e|e
  · rw [e, ←eq, h]
  · rw [e, Complex.ofReal_neg, neg_mul, map_neg, neg_eq_zero, ←eq, h]

end

public theorem fromCM (E : EC ℚ) (h : CM E) :
    ∃ c : Palette, E.Isogenous (@refE c).toGS := by
  obtain ⟨r⟩ := spark E
  have s := r.sounding h
  obtain ⟨p,hp⟩ := s.plate
  obtain ⟨b⟩ := bezel s hp
  obtain ⟨B,q,hq,k⟩ := clamp_curve s b
  obtain ⟨W,_,_,⟨i⟩⟩ := B.exists_short
  refine standard b W (q ≫ i.hom) (hq.comp (.of_isIso _)) (fun z => ?_)
  change i.hom.app _ (q.onPts ℂ _) = _ ↔ _
  rw [← map_zero (i.hom.app _), ((GS.mono_iff_app i.hom).mp inferInstance _).eq_iff,k]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire

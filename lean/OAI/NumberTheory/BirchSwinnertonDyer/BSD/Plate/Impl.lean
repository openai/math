module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.WKB
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Identities

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Elliptic regularity and harmonic retract

The Dirac operator has pointwise Clifford symbol; it fits the
WKB framework. We prove regularity by frames in charts.
This suffices to prove our harmonic package on compact manifolds.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Module (End)
open Complex (I)

variable {X : Type} [TopologicalSpace X] {C : Scene X}

namespace Weight
variable (w : Weight C.toStage)

@[expose] def red (x) := (C.J x).red (C.dv w.c.val x)

lemma of_red (x) :
    Blade.of (w.red x) = (C.dRDelbar w.c.form).val x :=
  (w.c.smooth x).delbar_fn.symm

lemma bar_red (x) :
    Blade.bar (Blade.of (w.red x)) = (C.dRDel w.c.form).val x := by
  rw [of_red]
  change (C.dRBar (C.dRDelbar _)).val _ = _
  rw [← C.dRDel_bar,w.bar_form]

lemma ne_red (x) (hx : C.dv w.val x ≠ 0) : (C.dRDelbar w.c.form).val x ≠ 0 := by
  intro h
  have hz : (C.dR.d w.c.form).val x = 0 := by
    rw [C.dR_split,Stage.dR_add_val,Pi.add_apply,← bar_red,of_red,h,map_zero,add_zero]
  change C.df w.c.val x = _ at hz
  rw [(w.c.smooth x).df_apply] at hz
  have e := Blade.of_injective (hz.trans (map_zero _).symm)
  refine hx (LinearMap.ext fun v ↦ Complex.ofReal_injective ?_)
  rw [LinearMap.zero_apply,Complex.ofReal_zero,← (w.smooth x).dv_ofReal]
  exact DFunLike.congr_fun e v

variable (g : Kahler C)

def speed : Weight C.toStage :=
  ⟨_, fun x ↦ (g.smoothAt_h (C.dR_good (C.dRDelbar w.c.form) x)
    (C.dR_good (C.dRDelbar w.c.form) x)).re⟩

lemma speed_eq (x) : (w.speed g) x = g.length (C.dRDelbar w.c.form).val x ^ 2 :=
  ((g.herm x).length_sq _).symm

lemma speed_pos (x) (hx : C.dv w.val x ≠ 0) : 0 < (w.speed g) x := by
  rw [w.speed_eq]
  exact pow_pos ((g.herm x).length_pos (w.ne_red _ hx)) _

end Weight
namespace Scale

variable (s : Scale C)

/-- Commutator [Dirac, scalar]. -/
@[expose] def principal (z : Scalar C.toStage) : End ℂ C.dR :=
  s.dirac * z.act - z.act * s.dirac

lemma principal_eq (z a) :
    s.principal z a =
      C.dRDelbar z.form * a -
      I • (s.g.lam (C.dRDel z.form * a) - C.dRDel z.form * s.g.lam a) := by
  change s.dirac (z.act a) - z.act (s.dirac a) = _
  rw [dirac_eq,dirac_eq,z.delbar_act,bstar_eq,z.lam_act,
    conn_act,conn_act,map_add,z.lam_act,add_sub_add_comm,← map_sub,
    smul_add,map_add,bstar_eq,map_smul,neg_smul]
  abel

lemma principal_exp (z : Scalar C.toStage) (a) :
    s.principal z.exp a = z.exp.act (s.principal z a) := by
  rw [principal_eq,z.del_exp,z.delbar_exp,principal_eq,
    ← Scalar.act_mul, ← Scalar.act_mul, ← Scalar.act_mul,Scalar.lam_act,
    ← map_sub, ← map_smul,← map_sub]

lemma principal_times (z : Scalar C.toStage) (r a) :
    s.principal (z.times r) a = r • s.principal z a := by
  simp only [principal_eq,z.times_form,map_smul,smul_mul_assoc]
  rw [← smul_sub,smul_comm I r, ← smul_sub]

variable (w : Weight C.toStage)

lemma sym_eq (a) : sym s.dirac w a = I • (s.principal w.c a) := rfl

lemma wave_law (a) :
    s.dirac ((wave w).act a) = (wave w).act (s.dirac a) + (wave w).act (sym s.dirac w a) := by
  rw [← sub_eq_iff_eq_add']
  change s.principal (wave w) a = _
  rw [wave,principal_exp,principal_times,sym_eq]

lemma principal_apply (a x) :
    (s.principal w.c a).val x = (s.g.herm x).symbol (w.red x) (a.val x) := by
  rw [principal_eq,Herm.symbol_eq,Herm.erase_red _ (show (C.J x).Red (w.red x) from
      (C.J x).red_mem _),w.bar_red,w.of_red]
  simp [Kahler.lam_apply]

lemma sym_apply (a x) :
    (sym s.dirac w a).val x = I • (s.g.herm x).symbol (w.red x) (a.val x) := by
  rw [sym_eq,Stage.dR_smul_val,Pi.smul_apply,principal_apply]

lemma length_principal (a x) :
    s.g.length (s.dirac (w.c.act a) - w.c.act (s.dirac a)).val x =
      s.g.length (C.dRDelbar w.c.form).val x * s.g.length a.val x := by
  change s.g.length (s.principal w.c a).val x = _
  unfold Kahler.length
  rw [principal_apply,Herm.length_symbol,w.of_red]

def elliptic : Elliptic s.g s.dirac where
  short := s.short_dirac
  first w := by
    ext a : 1; apply C.dR_ext
    funext x
    rw [Module.End.mul_apply,Module.End.mul_apply,sym_apply,
      Scalar.act_apply,Scalar.act_apply,sym_apply,map_smul,smul_comm]
  wave_law := s.wave_law
  coeff w := w.speed s.g
  sq w := by
    ext a : 1; apply C.dR_ext
    funext x
    rw [pow_two,Module.End.mul_apply,sym_apply,sym_apply,map_smul,
      smul_smul,Complex.I_mul_I,Herm.symbol_sq,neg_one_smul,neg_neg,Herm.h_self,w.of_red,
      Scalar.act_apply,Weight.c_apply,w.speed_eq]
    rfl
  length w a x := by
    rw [s.sym_eq,Stage.dR_smul_val,Kahler.length_smul,Complex.norm_I,one_mul,
      w.speed_eq,Real.sqrt_sq (s.g.length_nonneg ..)]
    exact s.length_principal w a x
  pos w := w.speed_pos s.g

end Scale

/-! ## Elliptic regularity -/
open Function Module Filter MeasureTheory
open scoped ContDiff Topology

section Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

private lemma frame (r : OrthonormalBasis (Fin n) ℝ E) :
    ∃ k, ∃ u d : Fin k → Blade E, ∀ x : Blade E,
      ∑ i, Blade.eval (List.ofFn r) (x * d i) • u i = x := by
  let t : Blade E →ₗ[ℂ] Dual ℂ (Blade E) := {
    toFun a := (Blade.eval (List.ofFn r)).comp (LinearMap.mulRight ℂ a)
    map_add' a b := LinearMap.ext fun x ↦ by simp [mul_add]
    map_smul' z a := LinearMap.ext fun x ↦ by simp
  }
  have h : Surjective t := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp ?_
    refine (injective_iff_map_eq_zero t).mpr fun a ha ↦
      Blade.eq_zero_of_alt_mul r.toBasis (fun x ↦ ?_)
    rw [Blade.alt_apply,OrthonormalBasis.coe_toBasis]
    exact DFunLike.congr_fun ha x
  let b := Module.finBasis ℂ (Blade E)
  choose d hd using fun i ↦ h (b.coord i)
  refine ⟨_,b,d,fun x ↦ ?_⟩
  have e (i) : Blade.eval (List.ofFn r) (x * d i) = b.repr x i :=
    DFunLike.congr_fun (hd i) x
  simp_rw [e,b.sum_repr]

structure Patch (r : OrthonormalBasis (Fin n) ℝ E) (w : Weight C.toStage) where
  β : Weight C.toStage
  K : Set X
  compact : IsCompact K
  sub : tsupport β ⊆ K
  sub' : tsupport w ⊆ K
  id (x) : w.c x * β.c x = w.c x
  f : E → X
  win : (Room E).Window C f
  pres : (Axis.ofBasis r.toBasis).room.Preserves C.orientation f
  q : X → E
  smooth : C.Smooth (Room E) q
  iso (x) : x ∈ K → C.toStage.LocalIso (Room E) q f x

variable {r : OrthonormalBasis (Fin n) ℝ E} {w : Weight C.toStage}

private lemma patch {f : E → X} (win : (Room E).Window C f)
    (pres : (Axis.ofBasis r.toBasis).room.Preserves C.orientation f)
    (hw : HasCompactSupport w) (hs : tsupport w ⊆ Set.range f) :
    Nonempty (Patch r w) := by
  obtain ⟨β,hβ,sub,id⟩ := Weight.cutoff C.toStage hw
    (fun _ hx ↦ win.isOpen_range.mem_nhds (hs hx))
  let K := tsupport w ∪ tsupport β
  have mem : K ⊆ Set.range f := Set.union_subset hs sub
  have comp : IsCompact K := hw.union hβ.compact
  have iso : ∀ x ∈ K, C.toStage.LocalIso (Room E) (invFun f) f x := by
    intro x hx
    obtain ⟨z,rfl⟩ := mem hx
    exact (win.localIso z).symm
  obtain ⟨q,hq,-,-,e⟩ := Stage.exists_smooth_compact comp (fun _ _ ↦ univ_mem)
    (fun x hx ↦ (iso x hx).smooth)
  refine ⟨β,K,comp,Set.subset_union_right,Set.subset_union_left,?_,
    f,win,pres,q,hq,fun x hx ↦ (iso x hx).congr (e x hx) .rfl⟩
  intro x
  by_cases h : w x = 0
  · simp [h]
  · simp [(id x (subset_closure h)).self_of_nhds]

namespace Patch
variable (p : Patch r w)

private lemma fq {x} (hx : x ∈ p.K) : p.f (p.q x) = x :=
  (p.iso x hx).left.self_of_nhds

private lemma range : p.K ⊆ Set.range p.f := fun _ hx ↦ ⟨_,p.fq hx⟩

private def lift (a : Blade E) : C.dR :=
  ⟨C.pull (Room E) p.q (fun _ ↦ a),
    fun x ↦ ((Stage.good_room_iff.mpr (Stage.smoothAt_const _ _)).pull (p.smooth x))⟩

private def u (a : Blade E) := C.rev (p.β.c.act (p.lift a))

private def d (a : Blade E) := w.c.act (p.lift a)

private lemma supp_u (a) : C.supp (p.u a).val ⊆ p.K :=
  (C.short_rev _).trans ((p.β.supp_act _).trans p.sub)

private lemma supp_d (a) : C.supp (p.d a).val ⊆ p.K :=
  (w.supp_act _).trans p.sub'

private def rho (v : C.dR) (y : E) :=
  Blade.eval (List.ofFn r) ((Room E).pull C p.f v.val y)

private lemma rho_smooth (v) : ContDiff ℝ ∞ (p.rho v) := by
  have h : ContDiff ℝ ∞ (fun y ↦ ((Room E).pull C p.f v.val y : Blade E)) :=
    Stage.smooth_room_iff.mp fun y ↦
      Stage.good_room_iff.mp ((C.dR_good v _).pull (p.win.smooth y))
  exact ((Blade.eval (List.ofFn r)).restrictScalars ℝ).toContinuousLinearMap.contDiff.comp h

private lemma rho_compact {v} (hv : C.supp v.val ⊆ p.K) :
    HasCompactSupport (p.rho v) := by
  have h := p.win.test_pull (Test.of_supp p.compact hv).on (hv.trans p.range)
  exact h.hasCompactSupport.comp_left (map_zero (Blade.eval (List.ofFn r)))

private def coord (a : Blade E) (v : C.dR) : Scalar C.toStage :=
  ⟨_,p.smooth.trans (Stage.smooth_room_iff.mpr (p.rho_smooth (v * p.d a)))⟩

private lemma coord_apply (a v) {x} (hx : x ∈ p.K) :
    p.coord a v x = w.c x *
      Blade.eval (List.ofFn r) (((Room E).pull C p.f v.val (p.q x) : Blade E) * a) := by
  have e : (Room E).pull C p.f (p.d a).val (p.q x) = w.c x • a := by
    rw [Stage.pull_apply,d,Scalar.act_apply,map_smul,← Stage.pull_apply]
    congr 1
    · exact congrArg _ (p.fq hx)
    · exact (p.iso x hx).pull_right _
  change p.rho (v * p.d a) (p.q x) = _
  rw [rho,Stage.dR_mul_val,map_mul,Pi.mul_apply,e,mul_smul_comm,map_smul]
  rfl

private lemma expand {k} (u₀ d₀ : Fin k → Blade E)
    (he : ∀ x, ∑ i, Blade.eval (List.ofFn r) (x * d₀ i) • u₀ i = x)
    (v : C.dR) :
    w.c.act v = ∑ i, (p.coord (d₀ i) (C.rev v)).act (p.u (u₀ i)) := by
  apply (LeftInverse.injective C.rev_rev)
  simp only [map_sum,u,Scalar.rev_act,C.rev_rev]
  apply C.dR_ext; funext x
  simp only [Stage.dR_sum_val,Finset.sum_apply,Scalar.act_apply]
  by_cases hx : x ∈ p.K
  · let a : Blade E := (Room E).pull C p.f (C.rev v).val (p.q x)
    let T : Blade E →ₗ[ℂ] Blade (C.Tx x) := (Blade.pull (C.dv p.q x)).toLinearMap
    have h : T a = (C.rev v).val x := (p.iso x hx).pull_left _
    conv_lhs => rw [← h,← he a,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_smul,p.coord_apply _ _ hx,mul_comm (w.c x),mul_smul,smul_comm (w.c x)]
    rw [smul_smul (w.c x),p.id]
    rfl
  · have e₁ := image_eq_zero_of_notMem_tsupport (mt (@p.sub x) hx)
    have e₂ := image_eq_zero_of_notMem_tsupport (mt (@p.sub' x) hx)
    simp [e₁,e₂]

variable [MeasurableSpace E] [BorelSpace E]

private lemma integral {v} (hv : C.supp v.val ⊆ p.K) (g : Scalar C.toStage)
    (b : E → ℂ) (h : ∀ x, g x = b (p.q x)) :
    C.integral (g.act v).val = ∫ y, p.rho v y * b y := by
  have ha := (g.short v).trans hv
  rw [Scene.integral,C.orientation.integral_window r.toBasis p.win p.pres
    (Test.of_supp p.compact ha).on (ha.trans p.range),Stage.roomInt_orthonormal]
  congr 1
  funext y
  rw [rho,Stage.pull_apply,Scalar.act_apply,map_smul,map_smul,Stage.pull_apply]
  by_cases hy : p.f y ∈ C.supp v.val
  · have e := p.win.inj (p.fq (hv hy))
    rw [h,e,smul_eq_mul,mul_comm]
  · simp [C.eq_zero_of_notMem_supp hy]

variable {s : Scale C} {D : End ℂ C.dR}
include p in
private lemma gain (el : Elliptic s.g D)
    {U : ℕ → C.dR →ₗ[ℂ] ℂ} (h : s.Iter D U) :
    s.Gain U w := by
  obtain ⟨k,u₀,d₀,he⟩ := frame r
  choose b hb hU hz using fun i ↦ el.smooth_density p.smooth p.compact
    (fun x hx ↦ (p.iso x hx).bijective.surjective) h (p.supp_u (u₀ i))
  let g i n : Scalar C.toStage :=
    ⟨_,p.smooth.trans (Stage.smooth_room_iff.mpr (hb i n))⟩
  refine s.gain_sum (fun i ↦ p.d (d₀ i)) (fun i ↦ .of_supp p.compact (p.supp_d _)) g ?_ ?_
  · intro m v
    rw [p.expand u₀ d₀ he,map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hv : C.supp (C.rev v * p.d (d₀ i)).val ⊆ p.K :=
      (C.supp_mul_right ..).trans (p.supp_d _)
    rw [p.integral hv _ (b i m) (fun _ ↦ rfl)]
    exact hU i m _ _ (p.rho_smooth _) (p.rho_compact hv) (fun _ ↦ rfl)
  · intro l i ε hε
    exact (hz i l ε hε).mono fun _ h' x ↦ (h' (p.q x)).le

end Patch
end Local

theorem Elliptic.regular {s : Scale C} {D : End ℂ C.dR} (el : Elliptic s.g D) :
    s.Regular D := by
  intro U h
  apply s.localize
  intro x
  let E := EuclideanSpace ℝ (Fin (C.dim x))
  let r := stdOrthonormalBasis ℝ E
  obtain ⟨f,win,pres,hx,-⟩ := C.orientation.exists_window (x := x)
    (Axis.ofBasis r.toBasis) univ_mem (by simp [E])
  refine ⟨Set.range f,win.isOpen_range.mem_nhds ⟨_,hx⟩, fun w hw hs ↦ ?_⟩
  obtain ⟨p⟩ := patch win pres hw hs
  borelize E
  exact p.gain el h

theorem Scale.regular (s : Scale C) : s.Regular s.dirac :=
  s.elliptic.regular


/-! ## Compact case -/

variable [CompactSpace X]

lemma Scale.split_lap (s : Scale C) : Split s.lap := by
  rw [← s.sq]
  exact (s.split s.regular (fun u ↦ s.duo.sym u (Test.compact _))).square

lemma Scale.package (s : Scale C) (h : s.wt = 0) :
    Nonempty s.g.Package := by
  have sp := s.split_lap
  have gr : DG.Graded C.dR C.dR sp.proj :=
    .of_part fun i ↦ sp.map_proj _ fun a ↦ (s.lap_part i a).symm
  have idem (a) := sp.proj_ker (sp.d_proj a)
  have cyc (a) := s.harmonic_closed h (Test.compact _) (sp.d_proj a)
  refine ⟨{
    p := sp.proj
    h := s.bstar * sp.green
    dR := ⟨gr,idem,fun a ↦ (cyc a).1, ?_⟩
    dol := ⟨gr,idem,fun a ↦ (cyc a).2, ?_⟩
    finite := ?_
    harmonic := ?_
    p_bar a := (sp.map_proj _ (fun x ↦ (s.lap_bar h x).symm) a).symm
    p_L a := (sp.map_proj _ (fun x ↦ (s.lap_L h x).symm) a).symm
    h_left := ?_
  }⟩
  · intro a
    rw [End.mul_apply,End.mul_apply,sp.proj_def,
      ← sp.map_green _ (fun x ↦ (s.lap_d h x).symm), ← s.flat_d h, sub_add_cancel]
  · intro a
    change sp.proj a + (C.dRDelbar (s.bstar (sp.green a)) +
      s.bstar (sp.green (C.dRDelbar a))) = a
    rw [sp.proj_def, ← sp.map_green _ (fun x ↦ (s.lap_delbar x).symm),
      ← s.lap_eq, sub_add_cancel]
  · have e : LinearMap.range sp.proj = LinearMap.ker s.lap :=
      le_antisymm (by rintro _ ⟨a,rfl⟩; exact sp.d_proj a)
        (fun _ ha ↦ ⟨_, sp.proj_ker ha⟩)
    rw [e]
    exact sp.ker_fin
  · intro a
    rw [s.harmonic h (Test.compact _)]
    exact ⟨sp.proj_ker, fun ha ↦ by rw [← ha,sp.d_proj]⟩
  · intro i a
    rw [End.mul_apply,End.mul_apply,← sp.map_green _ (fun x ↦ (s.lap_left i x).symm),
      s.bstar_left]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.nonempty_package_impl (g : Kahler C) :
    Nonempty g.Package :=
  Scale.package ⟨g,0⟩ rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

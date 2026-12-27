module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineSection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
import Mathlib.Analysis.Complex.Liouville

/-!
Diagonal sections as theta functions.

Evaluating a section in the diagonal frame of unit norm gives `Gauge.theta`.
Translation by a period multiplies it by a phase (`Gauge.period`), and
multiplying by exp(H(x,x)) makes it holomorphic (`Gauge.gaussian`). If the
diagonal line bundle is very ample, `Gauge.pos` gives Re H(x,x) > 0 for x ≠ 0.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open CategoryTheory Set

section Diagonal

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T} {M : GS R} (P : Biext M M)

abbrev diag := P.diagonal (𝟙 _)

open Classical in
def evAux (s : (diag P).Section) (u : P.line.Total f) : S :=
  if h : (u.point.1, u.point.1) = u.point then
    u.frame.coord (h ▸ (show P.line.fiber (u.point.1, u.point.1) from s.app u.point.1))
  else 0

/-- Evaluate relative to frame. Intended on diagonal. -/
def ev (s : (diag P).Section) (x : (P.obj f).E) : S :=
  evAux P s (P.frame x)

def asTotal (w : (diag P).Total f) : P.line.Total f :=
  ⟨(w.point,w.point),w.frame⟩

lemma evAux_asTotal (s : (diag P).Section) (w : (diag P).Total f) :
    evAux P s (asTotal P w) = w.coord s := by
  rw [evAux,_root_.dite_eq_left (by rfl)]
  rfl

lemma asTotal_of_diag {x : (P.obj f).E}
    (hx : (P.obj f).fst x = (P.obj f).snd x) :
    ∃ w : (diag P).Total f,
      P.frame x = asTotal P w ∧ w.point = (P.obj f).fst x := by
  have h := P.point_frame x
  rw [← hx] at h
  generalize P.frame x = u at *
  obtain ⟨a,t⟩ := u
  change a = _ at h
  subst a
  exact ⟨⟨_,t⟩,rfl,rfl⟩

lemma ev_map (s : (diag P).Section) (i : S →+* T) (e : i.comp f = g)
    {x : (P.obj f).E} (hx : (P.obj f).fst x = (P.obj f).snd x) :
    i (ev P s x) = ev P s (P.map i e x) := by
  obtain ⟨w,h,-⟩ := asTotal_of_diag P hx
  rw [ev,ev,P.frame_map,h,evAux_asTotal, ← (diag P).mapTotal_coord w i e,← evAux_asTotal]
  rfl

lemma ev_bc (s : (diag P).Section) {i : S →+* T} (x : (P.obj (i.comp f)).E) :
    ev (P.bc f) (s.bc f) (f := i) x = ev P s x := rfl

lemma ev_smul (s : (diag P).Section) (r : Sˣ) {x : (P.obj f).E}
    (hx : (P.obj f).fst x = (P.obj f).snd x) :
    ev P s (r • x) = ↑(r⁻¹) * ev P s x := by
  obtain ⟨w,h,-⟩ := asTotal_of_diag P hx
  rw [ev,ev,P.frame_smul,h,evAux_asTotal,← w.smul_coord,← evAux_asTotal]
  rfl

lemma ev_scale (s : (diag P).Section) (r : R) {x : (P.obj f).E}
    (hx : (P.obj f).fst x = (P.obj f).snd x) :
    ev P (r • s) x = f r * ev P s x := by
  obtain ⟨w,h,-⟩ := asTotal_of_diag P hx
  rw [ev,ev,h,evAux_asTotal,evAux_asTotal]
  exact map_smul w.frame.coord (f r) (s.app _)

lemma ev_ext (amp : (diag P).IsVeryAmpleClosed)
    {x y : (P.obj f).E} (hx : (P.obj f).fst x = (P.obj f).snd x)
    (hy : (P.obj f).fst y = (P.obj f).snd y)
    (h : ∀ s, ev P s x = ev P s y) :
    x = y := by
  obtain ⟨u,hx,-⟩ := asTotal_of_diag P hx
  obtain ⟨v,hy,-⟩ := asTotal_of_diag P hy
  simp only [ev,hx,hy,evAux_asTotal] at h
  apply P.frame.injective
  rw [hx,hy]
  obtain ⟨n,s,_,hp⟩ := amp
  have : u = v := (hp.lift _ (LineBundle.Generated.coords hp.generated v) (hp.vanishes v)).unique
    (funext fun i ↦ h (s i)) rfl
  rw [this]

lemma exists_ev_ne (amp : (diag P).IsVeryAmpleClosed)
    [Nontrivial S] {x : (P.obj f).E} (hx : (P.obj f).fst x = (P.obj f).snd x) :
    ∃ s, ev P s x ≠ 0 := by
  obtain ⟨u,hx,-⟩ := asTotal_of_diag P hx
  simp only [ev,hx,evAux_asTotal]
  obtain ⟨n,s,_,hp⟩ := amp
  by_contra! hh
  exact top_ne_bot (α := Ideal S) (bot_unique (by
    rw [← LineBundle.Generated.coords hp.generated u, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hh _))

/-- For holomorphicity. -/
def frameDiag := Sch.fiberProd P.proj
  (Sch.prodLift (𝟙 M.space) (𝟙 M.space))

def evHom (s : (diag P).Section) : frameDiag P ⟶ (GS.Ga R).space where
  app _ x := ev P s x.1.1
  naturality i e x :=
    (ev_map P s i e
      ((congrArg Prod.fst x.2).trans (congrArg Prod.snd x.2).symm)).symm

end Diagonal

open Filter Topology
open scoped Analytic

variable {A : AV ℚ} {P : Biext A.toGS A.toGS}

local notation "Q" => P.obj (algebraMap ℚ ℂ)
local notation "D" => A.LieOver ℂ
local notation "e" => A.expOver ℂ

private lemma bmodAux (G : GS ℂ) [G.IsAV] {f : G.Lie → ℝ} (h : Continuous f) :
    ∃ r, ∀ x : G.Lie, ∃ y, G.exp y = G.exp x ∧ f y ≤ r := by
  let u (r : ℝ) := G.exp '' (f ⁻¹' Iio r)
  have hc : IsCompact (range G.exp) := G.isClopen_range_exp.isClosed.isCompact
  have ho r : IsOpen (u r) := G.isOpenMap_exp _ (isOpen_Iio.preimage h)
  have hm : Monotone u := fun _ _ le ↦ image_mono (preimage_mono (Iio_subset_Iio le))
  have hs : range G.exp ⊆ ⋃ r, u r := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨f x + 1,x,lt_add_one (f x), rfl⟩
  obtain ⟨r,hr⟩ := hc.elim_directed_cover u ho hs hm.directed_le
  refine ⟨r,fun x ↦ ?_⟩
  obtain ⟨y,hy,eq⟩ := hr (mem_range_self x)
  exact ⟨y,eq, le_of_lt hy⟩

lemma bmod {f : D → ℝ} (h : Continuous f) :
    ∃ r, ∀ x : D, ∃ y, e y = e x ∧ f y ≤ r :=
  bmodAux (A.toGS.bc (algebraMap ℚ ℂ)) h

namespace Gauge

variable (G : Gauge P) (s : (diag P).Section)

def theta (x : D) : ℂ := ev P s (G.h x x)

lemma period (x y) (hy : e y = 0) :
    G.theta s (x+y) = ↑((G.c y x)⁻¹) * G.theta s x := by
  rw [theta, G.h_diag _ _ hy, ev_smul _ _ _ (by simp),theta]

lemma ev_hol (x : D) :
    AnalyticAt ℂ (fun y ↦ ev P s (G.f y y)) x := by
  have hp : (frameDiag P).AnalyticPtAt (f := algebraMap ℚ ℂ)
      (fun y ↦ ⟨(G.f y y,e y), Prod.ext (G.fst y y) (G.snd y y)⟩) x :=
    (Sch.fiberSquare _ _).analyticPtAt_iff.mpr
      ⟨(G.global _).comp (analyticAt_id.prod analyticAt_id), A.analyticPtAt_expOver _⟩
  exact (GS.Ga.analyticPtAt_iff _).mp (hp.app (evHom P s))

lemma theta_eq (x : D) :
    G.theta s x = (Complex.exp (G.H x x))⁻¹ * ev P s (G.f x x) := by
  rw [theta,h,ev_smul _ _ _ (by simp),Units.val_inv_eq_inv_val,val_eu]

lemma gaussian : Differentiable ℂ (fun x ↦ Complex.exp (G.H x x) * G.theta s x) := by
  simp [theta_eq]
  exact fun x ↦ (G.ev_hol s x).differentiableAt

lemma cont_theta : Continuous (G.theta s) := by
  have hc : Continuous (fun x ↦ G.H x x) :=
    ((LinearMap.toContinuousLinearMap.toLinearMap.comp G.H).toContinuousLinearMap.continuous
      ).clm_apply continuous_id
  rw [show G.theta s = _ from funext (G.theta_eq s)]
  exact (hc.cexp.inv₀ (fun _ ↦ Complex.exp_ne_zero _)).mul
    (continuous_iff_continuousAt.mpr fun x ↦ (G.ev_hol s x).continuousAt)

lemma bdd_theta : ∃ r, ∀ x, ‖G.theta s x‖ ≤ r := by
  obtain ⟨r,hr⟩ := bmod (G.cont_theta s).norm
  refine ⟨r,fun x ↦ ?_⟩
  obtain ⟨y,hy,le⟩ := hr x
  rw [← add_sub_cancel y x,G.period s y _ (by rw [map_sub,hy,sub_self])]
  simpa using le

lemma const_ev (x) (hx : (G.H x x).re ≤ 0) (c : ℂ) :
    ev P s (G.f (c • x) (c • x)) = ev P s (G.f 0 0) := by
  let k (z : ℂ) := ev P s (G.f (z • x) (z • x))
  have d : Differentiable ℂ k :=
    fun z ↦ (G.ev_hol s _).differentiableAt.comp z
      (by fun_prop)
  rw [← zero_smul ℂ x]
  apply d.apply_eq_apply_of_bounded
  obtain ⟨r,hr⟩ := G.bdd_theta s
  refine isBounded_iff_forall_norm_le.mpr ⟨r,?_⟩
  rintro _ ⟨z,rfl⟩
  have bound : (G.H (z • x) (z • x)).re ≤ 0 := by
    rw [G.left,G.right',← mul_assoc,Complex.mul_conj]
    simpa using mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg z) hx
  refine le_trans ?_ (hr (z • x))
  rw [theta_eq,norm_mul,norm_inv,Complex.norm_exp,← Real.exp_neg]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by exact neg_nonneg.mpr bound))

lemma pos (amp : (diag P).IsVeryAmpleClosed) (x) (hx : x ≠ 0) : 0 < (G.H x x).re := by
  by_contra! hn
  apply hx
  have h (z : ℂ) : e (z • x) = 0 := by
    have eq : G.f (z • x) (z • x) = G.f 0 0 :=
      ev_ext P amp (by simp) (by simp) (fun s ↦ G.const_ev s x hn z)
    simpa using congrArg (Q).fst eq
  let j (z : ℂ) : A.betti := ⟨z • x,h z⟩
  have : j 1 = j 0 :=
    PreconnectedSpace.constant inferInstance
      (show Continuous j from by unfold j; fun_prop)
  simpa [j] using congrArg Subtype.val this

local notation "J" => Fin 3

lemma model (amp : (diag P).IsVeryAmpleClosed) (sym : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (l : E ≃ₗ[ℂ] (J → D)), ∀ x y, inner ℂ y x = ∑ j, G.H (l x j) (l y j) := by
  have nonneg (x) : 0 ≤ (G.H x x).re := by
    by_cases h : x = 0
    · simp [h]
    · exact (G.pos amp _ h).le
  let c : InnerProductSpace.Core ℂ (J → D) :=
    { inner := fun y x ↦ ∑ j, G.H (x j) (y j)
      conj_inner_symm := by simp [G.herm sym]
      re_inner_nonneg := by
        intro x
        rw [RCLike.re_to_complex,Complex.re_sum]
        exact Finset.sum_nonneg fun _ _ ↦ nonneg _
      add_left := by simp [Finset.sum_add_distrib]
      smul_left := by simp [G.right', Finset.mul_sum]
      definite := by
        intro x hx
        replace hx := congrArg Complex.re hx
        rw [Complex.re_sum,Complex.zero_re,
          Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ nonneg _)] at hx
        exact funext fun j ↦ by_contra fun h ↦ (G.pos amp _ h).ne' (hx j (Finset.mem_univ _)) }
  exact ⟨_, InnerProductSpace.Core.toNormedAddCommGroup (cd := c),
    InnerProductSpace.ofCore c.toCore, LinearEquiv.refl _ _, fun _ _ ↦ rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Gauge

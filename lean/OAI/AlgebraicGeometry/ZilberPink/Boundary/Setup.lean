module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Centralizers
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Integral
public import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNeat

/-!
# Compatible levels and setup

We bundle the levels, period and projection.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG

variable (s : System)

/-- Choice of levels, Base map and step size. -/
structure Setup where
  KJ : S.jac.Level
  KS : S.pure.Level
  KB : S.big.pure.Level
  crispJ : S.jac.IntegralNeat KJ
  crispS : S.pure.IntegralNeat KS
  crispB : S.big.pure.IntegralNeat KB
  p_mem {g} : g ∈ S.jac.Gamma KJ → S.p g ∈ S.pure.Gamma KS
  lev_mem {g} : g ∈ S.jac.Gamma KJ → S.lev g ∈ S.jac.Gamma KJ
  cut (a) : a ∈ KJ.val ↔ S.i.af a ∈ KB.val
  k : ℕ+
  step_mem : S.step k 1 ∈ S.jac.Gamma KJ
  R : S.jac.Base s KJ → S.pure.Base s KS
  morph : Morph R
  proj (x) : R (S.jac.proj s KJ x) = S.pure.proj s KS (S.r x)

lemma exists_step (K : S.jac.Level) : ∃ k, S.step k 1 ∈ S.jac.Gamma K := by
  have hr : S.u 1 ∈ S.J.pts ℚ := QGrp.mem_pts_iff.mpr fun σ _ => by rw [← S.u_gal,map_one]
  obtain ⟨k,hk⟩ := power_mem (S.N_sq ..) hr (DomainLaws.arithmetic S.jac K)
  exact ⟨k,by rw [step,mul_one,← n_pow _ S.u_add]; exact hk⟩

open QGrp.Level

omit [Needs] [DomainLaws] in
lemma cut_iff {J P : QGrp} (L : J.Level) (p : J.Hom P) (K : P.Level) (a) :
    a ∈ (cut L p K).val ↔ a ∈ L.val ∧ p.af a ∈ K.val := Iff.rfl

omit [Needs] [DomainLaws] in
lemma level_choice {J P B : QGrp} (p : J.Hom P) (lev : J.Hom J) (i : J.Hom B)
    (inj : Function.Injective i) (idem : lev.comp lev = lev)
    (KJ₀ : J.Level) (KS : P.Level) (KB₀ : B.Level) :
    ∃ KJ : J.Level, ∃ KB : B.Level,
      KJ.val ≤ KJ₀.val ∧ KB.val ≤ KB₀.val ∧
      (∀ a ∈ KJ.val, p.af a ∈ KS.val) ∧
      (∀ a ∈ KJ.val, lev.af a ∈ KJ.val) ∧
      ∀ a, a ∈ KJ.val ↔ i.af a ∈ KB.val := by
  let L := cut (cut KJ₀ p KS) i KB₀
  let KJ := cut L lev L
  have k (a) : a ∈ KJ.val ↔ a ∈ L.val ∧ lev.af a ∈ L.val := cut_iff ..
  have h (a) (ha : a ∈ KJ.val) :
      (a ∈ KJ₀.val ∧ p.af a ∈ KS.val) ∧ i.af a ∈ KB₀.val := by
    obtain ⟨ha,hb⟩ := (cut_iff (cut KJ₀ p KS) i KB₀ a).mp ((k _).mp ha).1
    exact ⟨(cut_iff ..).mp ha,hb⟩
  obtain ⟨KB,hb,hi⟩ := i.exists_cut inj KJ KB₀ (fun a ha => (h a ha).2)
  refine ⟨KJ,KB,fun a ha => (h a ha).1.1,hb,fun a ha => (h a ha).1.2,?_,hi⟩
  intro a ha
  rw [k,← QGrp.Hom.comp_af,idem]
  exact and_self_iff.mpr ((k _).mp ha).2

/-- Choose compatible levels. -/
lemma setup_exists {KJ₀ : S.jac.Level} {KS : S.pure.Level} {KB₀ : S.big.pure.Level}
    (cj : S.jac.IntegralNeat KJ₀) (cs : S.pure.IntegralNeat KS) (cb : S.big.pure.IntegralNeat KB₀) :
    ∃ T : Setup S s, T.KS = KS ∧ T.KJ.val ≤ KJ₀.val ∧ T.KB.val ≤ KB₀.val := by
  obtain ⟨KJ,KB,hj,hb,hp,hl,hi⟩ := level_choice S.p S.lev S.i
    S.i_inj (QGrp.Hom.ext_fun (fun g => S.lev_lev g)) KJ₀ KS KB₀
  rw [← S.proj_map] at hp
  rw [← S.lev_map] at hl
  obtain ⟨gp,f⟩ := DomainLaws.hom_level S.projHom KJ KS hp
  have gl := (DomainLaws.hom_level S.levHom KJ KJ hl).1
  rw [S.proj_map] at gp
  rw [S.lev_map] at gl
  obtain ⟨R,morph,proj⟩ := f s
  obtain ⟨k,hk⟩ := S.exists_step KJ
  exact ⟨⟨KJ,KS,KB,cj.mono hj,cs,cb.mono hb,gp _,gl _,hi,k,hk,R,morph,proj⟩,rfl,hj,hb⟩
namespace Setup

variable {S s}
variable (T : Setup S s)

abbrev X := S.jac.Base s T.KJ
abbrev Y := S.pure.Base s T.KS
abbrev π := S.jac.proj s T.KJ
abbrev σ := S.pure.proj s T.KS
abbrev Γ := S.jac.Gamma T.KJ
abbrev Λ := S.pure.Gamma T.KS

lemma m_eq {g} (hg : g ∈ T.Γ) : S.mj g = 1 := S.mj_eq T.crispJ hg

lemma π_surj : Function.Surjective T.π := DomainLaws.proj_surj _ _ _
lemma σ_surj : Function.Surjective T.σ := DomainLaws.proj_surj _ _ _

lemma R_surj : Function.Surjective T.R := by
  intro y
  obtain ⟨b,rfl⟩ := T.σ_surj y
  obtain ⟨a,rfl⟩ := S.r_surj b
  exact ⟨_,T.proj a⟩

lemma π_hol (x) : HolAt T.π x := DomainLaws.proj_hol ..
lemma σ_hol (y) : HolAt T.σ y := DomainLaws.proj_hol ..

lemma π_act {g} (hg : g ∈ T.Γ) (x) : T.π (S.jac.act g x) = T.π x :=
  Eq.symm ((DomainLaws.proj_fiber ..).mpr ⟨_,hg,rfl⟩)
lemma σ_act {g} (hg : g ∈ T.Λ) (y) : T.σ (S.pure.act g y) = T.σ y :=
  Eq.symm ((DomainLaws.proj_fiber ..).mpr ⟨_,hg,rfl⟩)
lemma π_section (x : T.X) :
    ∃ i, HolAt i x ∧ ∀ᶠ y in 𝓝 x, T.π (i y) = y := by
  obtain ⟨a,rfl⟩ := T.π_surj x
  obtain ⟨i,hi,h⟩ := DomainLaws.inv T.crispJ s a
  refine ⟨i,hi,(DomainLaws.cover T.crispJ s).isOpenMap.nhds_le a
    (show ∀ᶠ y in map T.π (𝓝 a), T.π (i y) = y from ?_)⟩
  exact eventually_map.mpr (h.mono fun _ e => congrArg T.π e)

end Setup
end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed

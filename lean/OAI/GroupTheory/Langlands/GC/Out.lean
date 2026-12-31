module

public import OAI.GroupTheory.Langlands.GS
public import OAI.GroupTheory.Langlands.GC.Inflation
import OAI.GroupTheory.Langlands.GC.Procyclic
import OAI.NumberTheory.Langlands.ZHat.Pow

/-!
# Inflation and outlying corrections
-/

public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Filter Topology

section Correction

variable {G J H : Type} [Group G] [Group J] [Group H]
  [TopologicalSpace G] [TopologicalSpace J] [TopologicalSpace H]
  [IsTopologicalGroup H]
  {A : GMod J} {a : G →ₜ* J} {x : A.C 2} {y : (A.res a).C 1}

private theorem correction (e : (A.res a).cx.d 1 y = (A.restrict a).f 2 x)
    (r : H →ₜ* G) (s : H →ₜ* H)
    (k : ∀ t, a (r (s t)) = a (r t)) :
    ∃ z : ((A.res a).res r).H 1, ∀ t, s t = 1 →
      ∀ kt, ((A.res a).res r).evalH1 t kt z = (A.res a).eval1 y (r t) - (A.res a).eval1 y 1 := by
  let f := (A.res a).eval1 y
  have c := ((A.res a).continuous_eval1 y).comp r.continuous
  let B := (A.res a).res r
  let z := B.mk1 (fun t ↦ f (r t) - f (r (s t))) (c.sub (c.comp s.continuous))
  have d (t u) :
      f (r (t*u)) = A.ρ (a (r t)) (f (r u)) - A.eval2 x (a (r t)) (a (r u)) + f (r t) := by
    rw [map_mul,← GMod.eval2_restrict,← e,GMod.eval2_d,GMod.res_act]
    unfold f
    abel
  have hz : B.cx.d 1 z = 0 := by
    refine (B.d_mk1 ..).mpr (fun t u ↦ ?_)
    rw [map_mul s,d,d,k,k,map_sub]
    simp only [B]
    abel
  refine ⟨B.cx.cls z,fun t ht kt ↦ ?_⟩
  rw [GMod.evalH1_cls _ _ hz,B.eval1_mk1,ht,map_one]

private theorem section_zhat [CompactSpace H] [TotallyDisconnectedSpace H]
    (d : H →ₜ* Multiplicative ZHat) (h : Function.Surjective d) :
    ∃ s : Multiplicative ZHat →ₜ* H, ∀ x, d (s x) = x := by
  obtain ⟨g,hg⟩ := h (Multiplicative.ofAdd 1)
  refine ⟨ZHat.pow g, fun x ↦ ?_⟩
  have hd : DenseRange (fun n : ℕ ↦ Multiplicative.ofAdd (n : ZHat)) := ZHat.denseRange_natCast
  have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
  refine hd.induction_on x (isClosed_eq (d.continuous.comp (ZHat.pow g).continuous) continuous_id)
    (fun n ↦ ?_)
  change d (ZHat.pow g _) = _
  rw [ZHat.pow_natCast,map_pow,hg]
  exact congrArg Multiplicative.ofAdd (show n • (1 : ZHat) = n by simp)

end Correction

namespace Out

variable {K : Type} [Field K] [NumberField K]

/-- Outlying finite places. -/
abbrev W (S : Finset (Place K)) := {v : FinPlace K // v.toPlace ∉ S}

variable {S : Finset (Place K)}
@[expose] def Degrees (S : Finset (Place K)) :=
  ∀ v : W S, Function.Surjective (AbsGal.degree v.val.Comp)

@[expose] def Sparse (S : Finset (Place K)) :=
  ∀ U ∈ 𝓝 (1 : AbsGal K), ∀ᶠ v : W S in cofinite, ∀ t ∈ AbsGal.inertia v.val.Comp,
    v.val.loc.galMap t ∈ U

variable (A : GMod (GS S))

noncomputable abbrev abs := A.res (GS.pi S)
noncomputable abbrev atPlace (v : W S) := (abs A).res v.val.loc.galMap

theorem act (v : W S) (t) (ht : t ∈ AbsGal.inertia v.val.Comp) (x) :
    (atPlace A v).ρ t x = x := by
  change A.ρ (GS.loc S v.val t) x = _
  rw [GS.loc_inertia S v.val v.property ht,A.act_one]

@[expose] def Unram (v : W S) (x : (atPlace A v).H 1) :=
  ∀ t (ht : t ∈ AbsGal.inertia v.val.Comp),
    (atPlace A v).evalH1 t (act A v t ht) x = 0

/-- Matching in degree one outside S modulo unramified classes. -/
@[expose] def CanMatch :=
  ∀ y : ∀ v, (atPlace A v).H 1, (∀ᶠ v in cofinite, Unram A v (y v)) →
    ∃ x : (abs A).H 1, ∀ v, Unram A v (y v - (abs A).resH v.val.loc.galMap 1 x)

private theorem factor (d : Degrees S) (v : W S) :
    let F := v.val.Comp
    let D := AbsGal.degree F
    ∃ s : Multiplicative ZHat →ₜ* AbsGal F,
      ∀ x, GS.loc S v.val (s (D x)) = GS.loc S v.val x := by
  intro F D
  obtain ⟨s,hs⟩ := section_zhat D (d v)
  refine ⟨s, fun x ↦ ?_⟩
  rw [← div_eq_one,← map_div]
  exact GS.loc_inertia S v.val v.property (show D _ = 1 by rw [map_div,hs,div_self'])

theorem inflates [T1Space A] (y : (abs A).H 1) :
    y ∈ (A.resH (GS.pi S) 1).range ↔ ∀ v, Unram A v ((abs A).resH v.val.loc.galMap 1 y) := by
  rw [A.mem_range_resH_one (q := GS.pi S) (Kill.presents (GS.gens S))]
  constructor
  · intro h v t ht
    rw [GMod.evalH1_res]
    exact h _ ⟨_,v.property,t,ht,rfl⟩
  · rintro h _ ⟨v,hv,t,ht,rfl⟩
    exact ((abs A).evalH1_res v.loc.galMap t _ y).symm.trans (h ⟨v,hv⟩ t ht)

variable [DiscreteTopology A]

theorem loc_zero (d : Degrees S) (tor : ∀ x : A, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0)
    (v : W S) (x) :
    A.resH (GS.loc S v.val) 2 x = 0 := by
  obtain ⟨s,hs⟩ := factor d v
  let r := (GS.loc S v.val).comp s
  have e : r.comp (AbsGal.degree _) = GS.loc S v.val :=
    DFunLike.ext _ _ hs
  let t := AbsGal.degree v.val.Comp
  have k : (A.res r).resH t 2 (A.resH r 2 x) = 0 := by
    rw [procyclic (A.res r) tor (A.resH r 2 x),map_zero]
  rw [← e]
  exact (GMod.resH_comp (A := A) r t x).symm.trans k

theorem injective (d : Degrees S) (s : Sparse S) (m : CanMatch A) :
    Function.Injective (A.resH (GS.pi S) 2) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨x,dx,rfl⟩ := A.cx.exists_cls x
  rw [GMod.resH,Cx.Hom.h_cls _ dx,Cx.cls_eq_zero _ ((A.restrict _).cycle dx)] at hx
  obtain ⟨y,hy⟩ := ((abs A).cx.mem_boundaries_succ 1 _).mp hx
  let f := (abs A).eval1 y
  have localFix (v : W S) :
      ∃ z : (atPlace A v).H 1, ∀ t (ht : t ∈ AbsGal.inertia v.val.Comp),
        (atPlace A v).evalH1 t (act A v t ht) z = f (v.val.loc.galMap t) - f 1 := by
    obtain ⟨r,hr⟩ := factor d v
    obtain ⟨z,hz⟩ := correction hy v.val.loc.galMap (r.comp (AbsGal.degree _)) hr
    exact ⟨z, fun t ht ↦ hz t ((congrArg r ((AbsGal.mem_inertia _ _).mp ht)).trans
      (map_one _)) _⟩
  choose z hz using localFix
  have fin : ∀ᶠ v in cofinite, Unram A v (z v) := by
    have : ∀ᶠ t in 𝓝 1, f t = f 1 :=
      (abs A).continuous_eval1 y |>.tendsto 1 ((isOpen_discrete {f 1}).mem_nhds rfl)
    exact (s _ this).mono fun v hv t ht ↦ (hz v t ht).trans (sub_eq_zero.mpr (hv t ht))
  obtain ⟨u,hu⟩ := m z fin
  obtain ⟨u,du,rfl⟩ := (abs A).cx.exists_cls u
  have fixed : ∀ g ∈ GS.gens S,
      (abs A).eval1 (y-u) g = (abs A).eval1 (y-u) 1 := by
    rintro _ ⟨v,hv,t,ht,rfl⟩
    have e := hu ⟨v,hv⟩ t ht
    rw [map_sub,hz ⟨v,hv⟩ t ht,sub_eq_zero,GMod.evalH1_res,GMod.evalH1_cls _ _ du] at e
    rw [map_sub, Pi.sub_apply,Pi.sub_apply,GMod.eval1_one du,sub_zero]
    rw [← e,sub_sub_cancel]
  obtain ⟨u',e,_⟩ := A.descent_one (q := GS.pi S) (Kill.presents (GS.gens S)) (y-u) x
    (by rw [map_sub,hy,du,sub_zero]) fixed
  rw [← e,Cx.cls_d]

end Out

end OAI.GroupTheory.Langlands.GC

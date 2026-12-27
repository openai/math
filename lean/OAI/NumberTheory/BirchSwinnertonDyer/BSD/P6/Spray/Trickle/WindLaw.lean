module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Sluice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Ell

/-! # Cyclotomic log along arcs: passing from finite keys to locally fixed tangents -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open AlgebraicGeometry _root_.Topology Topology Hodge Drop Modular.Geo Sing Function
variable {p : Nat.Primes} {B : Vista ℚ} {Y : QP ℚ}
  {i : ℚ →+* Cp p}

local notation "C" => Cp p
local notation "K" => PadicAlgCl p
local notation "D" => Disk p
local notation "ι" => algebraMap K C

namespace Intake

variable (s : Intake B i) {z : Gp p → Stack p B.emb Y}

lemma continuous_note (hz : ∀ g, Flows (z g))
    (lc : ∀ n, IsLocallyConstant fun g => z g n) (γ : Y.space.pt (nozzle i)) :
    Continuous fun g => s.note (z g) γ := by
  let f (n) (g) := s.bend.sipVal (s.bend.pick γ (z g n))
  refine TendstoUniformly.continuous (F := f) (p := atTop)
    (Metric.tendstoUniformly_iff.mpr fun ε h => ?_) (.of_forall fun n => ?_)
  · filter_upwards [(Bend.rad_zero p).eventually (gt_mem_nhds h)] with n hn g
    rw [dist_comm]
    exact (s.bend.dist_yield (hz g) (s.bend.key_pick γ (z g n))).trans_lt hn
  · exact ((lc n).comp (fun x => s.bend.sipVal (s.bend.pick γ x))).continuous

lemma sipD_gust (g : Gp p) (u : (D)ˣ) :
    sipD (Units.map (gust g).toMonoidHom u) = g • sipD u := by
  simp [sipD, gust]
  exact (map_div₀ (wind g) _ _).symm

lemma cocycle_note (hz : ∀ g, Flows (z g))
    (g h : Gp p) (t : B.Turn) (ht : t.ring.comp s.ρ = s.ρ.comp (gust g))
    (eqn : ∀ n, z (g*h) n = z g n +
      cycTw ℚ (p.val ^ n) t.res • B.act Y _ t.res (z h n))
    (γ : Y.space.pt (nozzle i))
    (fix : Y.space.map (gust g) (Subsingleton.elim ..) γ = γ) :
    s.note (z (g*h)) γ = s.note (z g) γ + g • s.note (z h) γ := by
  let u (g) (n) := s.bend.pick γ (z g n)
  apply tendsto_nhds_unique (s.bend.tendsto (hz _)
    (fun n => u g n * Units.map (gust g).toMonoidHom (u h n)) ?_)
  · refine ((s.bend.tendsto_pick γ (hz g)).add
      ((s.bend.tendsto_pick γ (hz h)).const_smul g)).congr fun n => ?_
    rw [Bend.sipVal, Bend.sipVal, Bend.sipVal, map_mul, toAdd_mul]
    exact congrArg _ (sipD_gust _ _).symm
  · intro n
    rw [eqn]
    refine (s.bend.key_pick γ _).mul ?_
    exact fix ▸ (s.bend.key_pick γ _).bend _ _ (Subsingleton.elim ..) t ht

lemma speed_fixed (γ : Y.space.pt (nozzle i)) {x} (hx : bead γ 0 = x)
    (g : Gp p) (f : Y.space.map (wind g) (Subsingleton.elim ..) x = x)
    (fix : Y.space.map (gust g) (Subsingleton.elim ..) γ = γ) :
    Y.space.tangentMap _ _ f (speed γ hx) = speed γ hx := by
  apply Sch.Split.ext
  rw [Sch.tangentMap_val]
  unfold speed
  simp only [Y.space.map_map]
  change _ = Y.space.map dualJet (dualJet_over i) γ
  conv_rhs => rw [← fix]
  rw [Y.space.map_map]
  refine Y.space.map_congr (RingHom.ext fun v => TrivSqZeroExt.ext ?_ ?_) γ
  · change g • pearl 0 v = pearl 0 (g • v)
    simp
  · change g • Disk.coeff 1 v = Disk.coeff 1 (g • v)
    simp

lemma exists_strain_tap (hz : ∀ g, Flows (z g))
    (lc : ∀ n, IsLocallyConstant fun g => z g n)
    (law : ∀ g h : Gp p, ∃ t : B.Turn, t.ring.comp s.ρ = s.ρ.comp (gust g) ∧
      ∀ n, z (g*h) n = z g n + cycTw ℚ (p.val ^ n) t.res • B.act Y _ t.res (z h n))
    (d : Y.Dim 1) (x : Y.space.pt i) (u : Y.space.Tangent x)
    (fix : ∀ᶠ g : Gp p in 𝓝 1, ∃ f : Y.space.map (wind g) (Subsingleton.elim ..) x = x,
      Y.space.tangentMap _ _ f u = u) :
    ∃ a, Strain (fun g => s.tap (z g) x u) a := by
  obtain ⟨γ,hγ⟩ := exists_spring x
  obtain ⟨b,rfl⟩ := speed_span _ hγ.ne u
  simp_rw [map_smul, s.tapped d (hz _), smul_eq_mul]
  refine exists_strain _ (.of_forall fun g =>
    ((s.continuous_note hz lc γ).const_mul b).continuousAt) ?_
  filter_upwards [continuous_fst.continuousAt.eventually fix]
  rintro ⟨g,h⟩ ⟨f,hf⟩
  have e := hγ.fixed g _ f
  rw [LinearMap.map_smulₛₗ, speed_fixed γ hγ.zero g f e] at hf
  have bg : g • b = b := smul_left_injective _ hγ.ne hf
  obtain ⟨t,ht,l⟩ := law g h
  rw [s.cocycle_note hz g h t ht l γ e,mul_add,smul_mul',bg]

end Intake

variable [Y.space.Aff]

private lemma fixed_general {R S : Type} [CommRing R] [CommRing S] {i : ℚ →+* R}
    (x : Y.space.pt i) (j : R →+* S) (g : Gp p → S →+* S)
    (h : ∀ z, ∀ᶠ t in 𝓝 1, g t (j z) = j z) (b : ℚ →+* S) (e : j.comp i = b) :
    ∀ᶠ t in 𝓝 1,
      Y.space.map (g t) (Subsingleton.elim ..) (Y.space.map j e x) = Y.space.map j e x := by
  subst b
  have ft : Algebra.FiniteType ℚ Y.space.Func :=
    RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp
      ((Y.space.prop_func (@LocallyOfFiniteType)).mp inferInstance))
  obtain ⟨s,hs⟩ := ft.out
  let := (j.comp i).toAlgebra
  filter_upwards [(eventually_all_finset s).mpr fun f _ => h (Y.space.eval x f)] with t ht
  apply Sch.eval_injective
  simp only [Sch.eval_map]
  suffices ∀ a b : Y.space.Func →+* S, (∀ f ∈ s, a f = b f) → a = b from this _ _ ht
  intro a b hh
  have e : a.toRatAlgHom = b.toRatAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs fun f hf => hh f hf
  exact congrArg AlgHom.toRingHom e

lemma tangent_fixed {i : ℚ →+* K} (x : Y.space.pt i) (u : Y.space.Tangent x) :
    let x' := Y.space.map ι rfl x
    let u' := Y.space.tangentMap ι rfl rfl u
    ∀ᶠ g : Gp p in 𝓝 1, ∃ f : Y.space.map (wind g) (Subsingleton.elim ..) x' = x',
      Y.space.tangentMap _ _ f u' = u' := by
  have hx z : ∀ᶠ g : Gp p in 𝓝 1, wind g (ι z) = ι z := by
    filter_upwards [eventually_fixed z] with g hg
    exact (Cp.smul_algebraMap g z).trans (congrArg _ hg)
  dsimp only
  filter_upwards [fixed_general x _ _ hx _ rfl, fixed_general u.val (DualNum.map ι)
    (fun g => DualNum.map (wind g)) (fun z =>
      ((hx z.fst).and (hx z.snd)).mono fun _ h => TrivSqZeroExt.ext h.1 h.2)
    ((SplitSq.incl C C).comp ((ι).comp i)) (Subsingleton.elim ..)] with g f e
  refine ⟨f,Sch.Split.ext ?_⟩
  rw [Sch.tangentMap_val, Sch.tangentMap_val]
  exact e

lemma desc (x : Y.space.pt i)
    (h : ∀ᶠ g : Gp p in 𝓝 1, Y.space.map (wind g) (Subsingleton.elim ..) x = x)
    (j : ℚ →+* K) :
    ∃ y : Y.space.pt j, Y.space.map ι (Subsingleton.elim ..) y = x := by
  have fix (f : Y.space.Func) : ∃ y : K, ι y = Y.space.eval x f :=
    algebraic_of_fixed _ (h.mono fun g e => show wind g _ = _ by rw [← Sch.eval_map_apply _ (Subsingleton.elim ..),e])
  choose b hb using fix
  let v : Y.space.Func →+* K :=
    { toFun := b
      map_add' := by intros; apply (ι).injective; simp [hb]
      map_zero' := by apply (ι).injective; simp [hb]
      map_mul' := by intros; apply (ι).injective; simp [hb]
      map_one' := by apply (ι).injective; simp [hb] }
  obtain ⟨y,k⟩ := Sch.eval_surj (X := Y.space) (f := j) (u := v) (Subsingleton.elim ..)
  refine ⟨y,Sch.eval_injective ?_⟩
  rw [Sch.eval_map,k]
  exact RingHom.ext hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

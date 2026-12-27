module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Nonsplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bouquet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Cable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pipe.Contract
import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Workshop

/-!
# Hodge tensors and dyadic fixed spaces
-/

@[expose] public section
noncomputable section

/-! ## Orbit-span consequence for a self-paired realization -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.Box
open BSD Plate ExtQ Rzn TensorProduct Module Filter P6.Higher
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}

def tug (e : Dual ℚ V) : V ⊗[ℚ] V →ₗ[ℚ] V :=
  (TensorProduct.rid ..).toLinearMap ∘ₗ TensorProduct.map .id e

lemma tug_tmul (e : Dual ℚ V) (v w) : tug e (v ⊗ₜ w) = e w • v := rfl

/-- Orbit span with its packet properties (orbit differences suffice). -/
structure Flutter (X : Rzn V) (x : V) (P : Submodule ℚ V) : Prop where
  hull (S : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    P.baseChange ℂ ≤ S ↔ ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ x) - emb ℂ x ∈ S
  le : P.baseChange ℂ ≤ X.F 0
  find : Disjoint (P.baseChange ℂ) (X.F 1) → P ≠ ⊥ →
    ∃ y ∈ P.baseChange ℂ, y ≠ 0 ∧ ∀ᶠ g in 𝓝 1, X.rhoC g y = y

def FloatRule : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}, X.Eligible →
  ∀ a : V ⊗[ℚ] V, (∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a) →
  ∀ e : Dual ℚ V, X.F 1 ≤ (BC.row e).ker → ∃ P, Flutter X (tug e a) P

end BSD.P7.Box

/-! ## Capturing contractions by a program -/

namespace BSD.P7.Box
open BSD Plate ExtQ Rzn TensorProduct Module Filter P6.Higher
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}

open P6.PoGeo

lemma tug_pair (e : Dual ℚ V) (x y : ℂ ⊗[ℚ] V) :
    (tug e).baseChange ℂ (pair ℂ x y) = BC.row e y • x := by
  rw [tug, LinearMap.baseChange_comp, LinearMap.comp_apply, map_pair]
  simp only [LinearMap.baseChange_id, LinearMap.id_apply]
  exact Pipe.Endcap.cap_pair x (e.baseChange ℂ y)

/-- Invariant paired tensor: all contractions against rows holomorphic
in the sense of annihilating `F 1` lie in step zero of a single
program. -/
lemma balloon (w : Workshop) (hx : X.Eligible) (a : V ⊗[ℚ] V) (hne : a ≠ 0)
    (ha : ∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a) :
    ∃ L t p, ∃ r : Program L t p X.leaf,
      r.far ≤ X.F ∧ ∀ e : Dual ℚ V, X.F 1 ≤ (BC.row e).ker →
        emb ℂ (tug e a) ∈ r.far 0 := by
  obtain ⟨b, hb⟩ := w.bloom hx
  obtain ⟨n, F, G, h, hF, hG⟩ := hb.bubble
  let Y := (X.twist b).leaf
  have tag : ∀ᶠ g in 𝓝 1,
      (Y.tensor Y).gal g (emb ℚ_[2] a) = cycl₂ g ^ (b+b) • emb ℚ_[2] a := by
    filter_upwards [ha] with g hg
    have e : (X.tensor X).ρ g (emb ℚ_[2] a) = emb ℚ_[2] a := by
      rwa [← (changeV_injective dy).eq_iff, ← rhoC_changeV, changeV_emb]
    suffices ∀ z, (Y.tensor Y).gal g z = cycl₂ g ^ (b+b) • (X.tensor X).ρ g z by rw [this, e]
    intro z
    induction z using induction_pair with
    | pair =>
      rw [Leaf.tensor_gal, tensor_ρ, zpow_add₀ (cycl₂_ne_zero g)]
      simp [Y, Rzn.leaf, twist_ρ, smul_smul]
    | add => simp [*, smul_add]
  obtain ⟨i, hi, hai, he⟩ := h.spell.line w.rule (by simp [Leaf.tensor, Rzn.leaf]) a
    (tag.mono fun g hg => by rw [hg]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have e : -i = b+b := by
    apply cycl₂_zpow_inj
    have h0 := (map_ne_zero_iff _ (emb_injective ℚ_[2])).mpr hne
    filter_upwards [tag, he] with g hg hh
    exact smul_left_injective _ h0 (hh.symm.trans hg)
  rw [abs_le] at hi
  have r := h.left.call (-b) (by rw [abs_le]; omega)
  rw [twist_leaf, Leaf.twist_twist, add_neg_cancel, Leaf.twist_zero] at r
  obtain ⟨L, t, p, r, hr⟩ := r
  refine ⟨_, _, _, r, ?_, ?_⟩
  · intro j
    rw [hr]
    simpa [twist_F] using hF (j + -b)
  · intro ℓ hℓ
    rw [hr, zero_add, ← baseChange_emb, ← Submodule.mem_comap]
    refine overlay_le ?_ hai
    intro j k hjk x hx y hy
    rw [Submodule.mem_comap, tug_pair]
    by_cases l : -b ≤ j
    · exact Submodule.smul_mem _ _ (h.left.anti l hx)
    have : BC.row ℓ y = 0 := hℓ (X.good.f_anti (show 1 ≤ k+b by omega) (hG k hy))
    simp [this]

local notation "VC" => ℂ ⊗[ℚ] V

/-- Testing by a complex row gives the contraction on the other side. -/
private lemma spring (e : Dual ℚ V) (a : V ⊗[ℚ] V)
    (ha : ∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a)
    (ℓ : Dual ℂ (ℂ ⊗[ℚ] V)) :
    ∃ y : VC, (∀ f : Dual ℚ V, BC.row f y = ℓ (emb ℂ (tug f a))) ∧
      ∀ᶠ g in 𝓝 1, BC.row e (X.rhoC g y) =
        ℓ (X.rhoC g⁻¹ (emb ℂ (tug e a))) := by
  let t := TensorProduct.lift (ℓ.smulRight LinearMap.id) ∘ₗ (cross ℂ V V).symm.toLinearMap
  have hh (x y) : t (pair ℂ x y) = ℓ x • y := by simp [t]
  refine ⟨t (emb ℂ a), ?_, ?_⟩
  · intro f
    rw [← baseChange_emb]
    induction (emb ℂ a) using induction_pair <;>
      simp [*, tug_pair, smul_eq_mul, mul_comm]
  · obtain ⟨G, hG, -, h⟩ := X.exists_acts
    filter_upwards [ha, hG.mem_nhds G.one_mem] with g hg hm
    rw [← baseChange_emb]
    conv_rhs => rw [← hg]
    induction (emb ℂ a) using induction_pair with
    | pair =>
      rw [hh, rhoC_pair, tug_pair, map_smul, map_smul, map_smul, ← End.mul_apply,
        ← h.rhoC_mul (G.inv_mem hm) hm]
      simp [mul_comm]
    | add => simp [*]

private lemma mem_shift (p : Submodule ℚ V) (y : VC) :
    y ∈ p.baseChange ℂ ↔ ∀ f ∈ p.dualAnnihilator, BC.row f y = 0 := by
  have e : p = ⨅ f ∈ p.dualAnnihilator, f.ker := by
    nth_rw 1 [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := p)]
    ext; rw [Submodule.mem_dualCoannihilator]; simp
  nth_rw 1 [e]
  simp [BC.bc_iInf, BC.row_eq_zero]

private lemma test_lift {A : Type} {F : Filter A} {M : Type}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {W : Submodule ℂ M} {x : A → M}
    (h : ∀ ℓ : Dual ℂ M, W ≤ ℓ.ker ↔ ∀ᶠ g in F, ℓ (x g) = 0)
    (S : Submodule ℂ M) : W ≤ S ↔ ∀ᶠ g in F, x g ∈ S := by
  constructor
  · intro he
    let b := finBasis ℂ (M ⧸ S)
    have : ∀ᶠ g in F, ∀ i, b.repr (S.mkQ (x g)) i = 0 :=
      eventually_all.mpr fun i => (h (b.coord i ∘ₗ S.mkQ)).mp (he.trans (fun y hy => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, show S.mkQ y = 0 by simpa, map_zero]))
    filter_upwards [this] with g hg
    have : S.mkQ (x g) = 0 := b.ext_elem (by simpa)
    simpa
  · intro e y hy
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),
      Submodule.mem_dualCoannihilator]
    exact fun ℓ hℓ => (h ℓ).mpr (e.mono fun _ => (Submodule.mem_dualAnnihilator ℓ).mp hℓ _) hy

/-- The orbit-difference hull of the contraction is rational
and generated by contractions against rational rows still
annihilating `F 1`. Use the period orbit theorem to obtain a
rational annihilator `p` containing `F 1`; use the invariant
to dualize using contraction. -/
lemma wake (hx : X.Eligible) (a : V ⊗[ℚ] V)
    (ha : ∀ᶠ g in 𝓝 1, (X.tensor X).rhoC g (emb ℂ a) = emb ℂ a)
    (e : Dual ℚ V) (he : X.F 1 ≤ (BC.row e).ker)
    {B : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hB : ∀ f : Dual ℚ V, X.F 1 ≤ (BC.row f).ker → emb ℂ (tug f a) ∈ B) :
    ∃ P : Submodule ℚ V, P.baseChange ℂ ≤ B ∧
      ∀ S, P.baseChange ℂ ≤ S ↔
        ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ (tug e a)) - emb ℂ (tug e a) ∈ S := by
  obtain ⟨p, hp⟩ := orbitC_fixed hx e
  have hf : X.F 1 ≤ p.baseChange ℂ := by
    rw [← hx.rationalF 1, Submodule.span_le]
    obtain ⟨_, hg, h⟩ := orbitC hx e
    rintro x ⟨hd, hx⟩
    have hz : BC.row e x = 0 := he hx
    exact (hp x).mpr (by rw [hz]; exact (hg x).mp (h x hd hz))
  let P := Submodule.span ℚ {v | ∃ f ∈ p.dualAnnihilator, tug f a = v}
  have le (S) : P.baseChange ℂ ≤ S ↔ ∀ f ∈ p.dualAnnihilator, emb ℂ (tug f a) ∈ S := by
    rw [BC.bc_le]
    change P ≤ (S.restrictScalars ℚ).comap (emb ℂ) ↔ _
    simp [P, Submodule.span_le, Set.subset_def]
  refine ⟨P, (le B).mpr fun f h => hB f (fun x hx => (mem_shift p x).mp (hf hx) f h), ?_⟩
  have := X.finite
  apply test_lift
  intro ℓ
  obtain ⟨y, hy, hy'⟩ := spring e a ha ℓ
  simp only [le, LinearMap.mem_ker, ← hy, ← mem_shift, hp]
  nth_rw 2 [show (𝓝 (1 : GalAbs ℚ)) = Filter.map Inv.inv (𝓝 1) by simpa using nhds_inv (GalAbs ℚ) 1]
  rw [eventually_map]
  apply eventually_congr
  filter_upwards [hy'] with g hg
  rw [hg, map_sub, sub_eq_zero, hy]

private lemma reef (P : Submodule ℚ V) (x : VC)
    (h : ∀ S, P.baseChange ℂ ≤ S ↔ ∀ᶠ g in 𝓝 1, X.rhoC g x - x ∈ S) :
    ∃ Y : Leaf P, Y.mono = 1 ∧ Y.Hom X.leaf P.subtype := by
  have stab : ∀ᶠ g in 𝓝 1, P.baseChange ℂ ≤ (P.baseChange ℂ).comap (X.rhoC g) := by
    obtain ⟨K, hK, -, hk⟩ := exists_small ((h _).mp le_rfl)
    obtain ⟨G, hG, -, hg⟩ := X.exists_acts
    filter_upwards [hK.mem_nhds K.one_mem, hG.mem_nhds G.one_mem] with g a b
    rw [h]
    filter_upwards [hK.mem_nhds K.one_mem, hG.mem_nhds G.one_mem] with f c d
    rw [Submodule.mem_comap, map_sub, ← End.mul_apply, ← hg.rhoC_mul b d]
    simpa using Submodule.sub_mem _ (hk _ (K.mul_mem a c)) (hk _ a)
  let f := P.subtype.baseChange ℚ_[2]
  refine ⟨⟨1, fun g => f.leftInverse ∘ₗ X.ρ g ∘ₗ f⟩, rfl, fun _ => rfl, ?_⟩
  filter_upwards [stab] with g hg y
  rw [← changeS_baseChange dy] at hg
  have e : X.ρ g (f y) ∈ P.baseChange ℚ_[2] := by
    rw [← changeV_mem dy, ← rhoC_changeV]
    exact hg ((changeV_mem ..).mpr ⟨_, rfl⟩)
  change f (f.leftInverse (X.ρ g (f y))) = X.ρ g (f y)
  obtain ⟨z, hz⟩ := e
  rw [← hz, LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr ((BC.injective_bc _).mpr P.subtype_injective))]

lemma carry (w : Workshop) : FloatRule := by
  intro V _ _ X hx a ha e he
  by_cases h0 : a = 0
  · subst a
    exact ⟨⊥, by constructor <;> simp⟩
  obtain ⟨_, _, _, r, hr, h⟩ := balloon w hx a h0 ha
  obtain ⟨P, hP, hull⟩ := wake hx a ha e he h
  refine ⟨P, hull, hP.trans (hr 0), fun hd hn => ?_⟩
  have := X.finite
  have := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨Y, hy, hf⟩ := reef _ _ hull
  obtain ⟨y, hyne, hgal⟩ := w.rule.beacon Y hy
    (r.thenPipe (hf.reverse P.subtype_injective))
    (by
      rw [Program.far_thenPipe, Leaf.Hom.hits_reverse]
      exact top_unique (fun y _ => hP ⟨y, rfl⟩))
    (by
      rw [Program.far_thenPipe, Leaf.Hom.hits_reverse]
      exact bot_unique (fun y hy =>
        (map_eq_zero_iff _ ((BC.injective_bc _).mpr P.subtype_injective)).mp
          ((Submodule.disjoint_def.mp hd) _ ⟨y, rfl⟩ (hr 1 hy))))
  refine ⟨changeV dy (P.subtype.baseChange ℚ_[2] y), ?_, ?_, ?_⟩
  · rw [← changeS_baseChange dy, changeV_mem]
    exact ⟨_, rfl⟩
  · simp [map_eq_zero_iff _ (changeV_injective dy),
      map_eq_zero_iff _ ((BC.injective_bc _).mpr P.subtype_injective), hyne]
  · filter_upwards [hf.gal, hgal] with g hg hgy
    simpa [Rzn.leaf, hgy] using congrArg (changeV dy) (hg y).symm

end BSD.P7.Box

/-! ## The Beaufort argument: Hodge implies locally Tate -/

namespace BSDSpec.Trace.Sato
open BSD Plate ExtQ Rzn _root_.Matrix Matrix TensorProduct Module P6.Higher P7.Box Filter
open scoped Topology Kronecker

variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]
  {j : G →* GalAbs ℚ} {w : ℤ} {V : G →* GL n ℂ} {r : Rotor n}

private lemma residual [IsTopologicalGroup G]
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ G M) (h : ρ.IsSemisimpleRepresentation)
    (x : M) :
    ∃ Q : Submodule ℂ M, (∀ᶠ g in 𝓝 1, ρ g x - x ∈ Q) ∧
      (∀ y ∈ Q, (∀ᶠ g in 𝓝 1, ρ g y = y) → y = 0) := by
  let P : Subrepresentation ρ :=
    { toSubmodule := {
        carrier := {y | ∀ᶠ g in 𝓝 1, ρ g y = y}
        add_mem' := fun h k => (h.and k).mono fun _ e => by rw [map_add, e.1, e.2]
        zero_mem' := .of_forall fun _ => map_zero _
        smul_mem' := fun _ _ h => h.mono fun _ e => by rw [map_smul, e] }
      apply_mem_toSubmodule := by
        intro g y hy
        change ∀ᶠ k in 𝓝 1, ρ k (ρ g y) = ρ g y
        have : Tendsto (fun k => g⁻¹ * k * g) (𝓝 1) (𝓝 1) := by
          simpa [ContinuousAt] using
            (show Continuous (fun k => g⁻¹ * k * g) from by fun_prop).continuousAt (x := 1)
        change ∀ᶠ k in 𝓝 1, ρ k y = y at hy
        filter_upwards [this.eventually hy] with k e
        apply_fun (ρ g) at e
        rwa [← End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul] at e }
  obtain ⟨Q, hQ⟩ := h.complement P
  refine ⟨_, ?_, fun y hy hs => (Submodule.disjoint_def.mp hQ.disjoint) _ hs hy⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    (hQ.sup_eq_top.ge (show x ∈ ⊤ from trivial))
  change ∀ᶠ g in 𝓝 1, ρ g u = u at hu
  filter_upwards [hu] with g hg
  simpa [hg] using Q.toSubmodule.sub_mem (Q.apply_mem_toSubmodule g hv) hv

namespace Cloak

variable (s : Cloak j w V r) {p : ℤ} (mid : 2*p = w)

local notation "W" => s.A.X.twist p
local notation "E" => ℂ ⊗[ℚ] s.A.V

include mid in
private lemma clean {N : Submodule ℚ s.A.V} (hle : N.baseChange ℂ ≤ (W).F 0)
    (hil : N.baseChange ℂ ≤ s.load.range) :
    Disjoint (N.baseChange ℂ) ((W).F 1) := by
  rw [twist_F, zero_add] at hle
  rw [Submodule.disjoint_def, twist_F]
  intro y hy hf
  have hz i : BC.row (s.read i) y = 0 :=
    Starts.hush (show 0 < 2*(1+p)-w by omega) (by
      simpa only [s.noon p mid hle hy] using s.fil (1+p) _ hf i)
  obtain ⟨z, rfl⟩ := hil hy
  have : z = 0 := funext fun i => (s.read_load ..).symm.trans (hz i)
  rw [this, map_zero]

private def hook (x : n → ℚ) : Dual ℚ s.A.V :=
  ∑ i, x i • s.read i

include mid in
private lemma hook_ker (x : n → ℚ)
    (hx : ∀ z, r z *ᵥ (fun i => (x i : ℂ)) = (fun i => (x i : ℂ))) :
    (W).F 1 ≤ (BC.row (s.hook x)).ker := by
  rw [twist_F]
  intro y hy
  have e : BC.row (s.hook x) y = ∑ i, x i * BC.row (s.read i) y := by
    clear hy
    induction y using induction_emb with
    | emb => simp [hook, row_emb, LinearMap.sum_apply]
    | add => simp [*, mul_add, Finset.sum_add_distrib]
    | smul => simp [*, Finset.mul_sum, mul_left_comm]
  rw [LinearMap.mem_ker, e]
  apply Starts.hush (show 0 < 2*(1+p)-w by omega)
  convert Starts.finset_sum Finset.univ (fun i => (s.fil (1+p) _ hy i).scale (x i)) using 1
  funext z
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have rot (i) : ∑ b, (x b : ℂ) * r z i b = x i := by
    simpa [mulVec, dotProduct, mul_comm] using congrFun (hx z) i
  simp only [← mul_assoc, ← Finset.sum_mul, rot]

variable (ej : map j (𝓝 1) = 𝓝 1)
variable (P : Matrix n n ℤ)

local notation "C" => P.castInt ℂ

variable (unit : IsUnit (P.castInt ℂ))
  (sim : ∀ g, (V g).valᵀ * P.castInt ℂ * (V g).val = cycC (j g)^w • P.castInt ℂ)

private def loft : (n → ℂ) →ₗ[ℂ] E := s.load ∘ₗ (C).toLin'

include unit in
private lemma loft_injective : Function.Injective (s.loft P) :=
  s.injective_load.comp (mulVec_injective_of_isUnit unit)

private def kite : s.A.V ⊗[ℚ] s.A.V :=
  ∑ i, ∑ k, P i k • (s.post i ⊗ₜ s.post k)

private lemma kite_loft (x : n → ℚ) :
    emb ℂ (tug (s.hook x) (s.kite P)) = s.loft P (fun i => x i) := by
  have h k : s.hook x (s.post k) = x k := by simp [hook, LinearMap.sum_apply, s.split]
  simp [kite, loft, map_zsmul, tug_tmul, h, load_apply, mulVec, dotProduct,
    Finset.sum_smul, mul_smul, Int.cast_smul_eq_zsmul, Rat.cast_smul_eq_qsmul]

include ej mid sim in
private lemma kite_inv :
    ∀ᶠ g in 𝓝 1, ((W).tensor W).rhoC g (emb ℂ (s.kite P)) = emb ℂ (s.kite P) := by
  have t : TateLocal j (kron V V) w (roll C) :=
    .of_forall fun g => by rw [val_kron, roll_mul, sim]; rfl
  have tag := ((s.tensor s).tate_iff ej ..).mp t
  have e : emb ℂ (s.kite P) = (s.tensor s).load (roll C) := by
    rw [load_apply, Fintype.sum_prod_type]
    change _ = ∑ i, ∑ k, (P i k : ℂ) • emb ℂ (s.post i ⊗ₜ[ℚ] s.post k)
    simp [kite, Int.cast_smul_eq_zsmul]
  filter_upwards [tag] with g hg
  rw [e]
  refine Eq.trans ?_ hg
  suffices ∀ z, ((W).tensor W).rhoC g z = ((s.A.X.tensor s.A.X).twist w).rhoC g z from this _
  intro z
  have : p + p = w := by omega
  induction z using induction_pair with
  | add => simp [*]
  | pair =>
    rw [rhoC_pair, rhoC_twist, rhoC_twist]
    simp only [LinearMap.smul_apply, rhoC_pair, map_smul, smul_smul]
    rw [← zpow_add₀ (cycC_ne_zero _), this]

variable [IsTopologicalGroup G]

include sim mid in
private lemma wind :
    ∀ᶠ g in 𝓝 1, ∀ x, (W).rhoC (j g) (s.loft P x) =
      s.loft P (cycC (j g)^(-p) • ((V g).val *ᵥ x)) := by
  have inv : Tendsto Inv.inv (𝓝 (1:G)) (𝓝 1) := by simpa using (continuousAt_inv (x := (1:G))).tendsto
  filter_upwards [inv.eventually s.tag] with g hg x
  rw [map_inv, inv_inv] at hg
  have h : (V g⁻¹).valᵀ * C = cycC (j g)^(-w) • (C * (V g).val) := by
    apply (smul_right_injective _ (zpow_ne_zero w (cycC_ne_zero (j g))))
    dsimp only
    rw [zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ (cycC_ne_zero _)), ← Matrix.mul_smul,
      ← sim, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, map_inv, Units.mul_inv,
      transpose_one, Matrix.one_mul]
  change (W).rhoC (j g) (s.load (C *ᵥ x)) =
    s.load (C *ᵥ (cycC (j g)^(-p) • ((V g).val *ᵥ x)))
  rw [rhoC_twist, LinearMap.smul_apply, hg, mulVec_mulVec, h, smul_mulVec, ← map_smul,
    smul_smul, ← zpow_add₀ (cycC_ne_zero _), show p + -w = -p by omega,
    mulVec_smul, mulVec_mulVec]

include s ej mid unit sim in
/-- Rational Hodge implies locally Tate. -/
theorem beaufort (rule : FloatRule) (ss : (Rho.ofGL V).Semisimple)
    (x : n → ℚ) (hx : ∀ z, r z *ᵥ (fun i => (x i : ℂ)) = (fun i => (x i : ℂ))) :
    ∀ᶠ g in 𝓝 1, (V g).val *ᵥ (fun i => (x i : ℂ)) =
      cycC (j g)^p • (fun i => (x i : ℂ)) := by
  let y i := (x i : ℂ)
  obtain ⟨N, h⟩ := rule (s.eligible.twist p) _ (s.kite_inv mid ej P sim) _ (s.hook_ker mid x hx)
  have hull := h.hull
  rw [s.kite_loft P x, ← ej] at hull
  let χ := (zpowGroupHom (-p)).comp (cycC.comp j)
  let ρ : Representation ℂ G (n → ℂ) := (Rho.ofGL V).ρ.twist χ
  obtain ⟨Q, hQ, hz⟩ := residual ρ
    (Representation.IsSemisimpleRepresentation.twist ss χ) y
  have move := s.wind mid P sim
  have le : N.baseChange ℂ ≤ Q.map (s.loft P) := by
    rw [hull, eventually_map]
    filter_upwards [move, hQ] with g hg hd
    exact ⟨_, hd, by rw [hg, map_sub]; rfl⟩
  have hn : N = ⊥ := by
    by_contra ne
    obtain ⟨z, hz', nz, fixed⟩ := h.find (s.clean mid h.le (le.trans (by
      rintro _ ⟨_, _, rfl⟩; exact ⟨_, rfl⟩))) ne
    obtain ⟨u, hu, rfl⟩ := le hz'
    rw [← ej, eventually_map] at fixed
    have : u = 0 := hz u hu (by
      filter_upwards [move, fixed] with g hg hf
      rw [hg] at hf
      exact s.loft_injective P unit hf)
    simp [this] at nz
  have h0 := (hull ⊥).mp (by simp [hn])
  rw [eventually_map] at h0
  filter_upwards [move, h0] with g hg hh
  rw [hg, Submodule.mem_bot, sub_eq_zero, (s.loft_injective P unit).eq_iff, zpow_neg,
    inv_smul_eq_iff₀ (zpow_ne_zero _ (cycC_ne_zero _))] at hh
  exact hh

end Cloak

end BSDSpec.Trace.Sato

/-! ## The cloak fills the fleet (both MT directions) -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

namespace Stow

open P6.Higher

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}
  {P : Matrix n n ℤ} {r : Rotor n} (s : Stow V ok P r)

include s

variable {d : ℕ}

private theorem antecedent (y : Ix n (2*d) → ℂ) (hq : ∀ i, y i ∈ qq) :
    ∃ x : Ix n (2*d) → ℚ, y = net P _ *ᵥ (fun i => (x i : ℂ)) := by
  let u := (s.netUnit (2*d)).unit
  let z := u⁻¹.val *ᵥ y
  have hy : net P _ *ᵥ z = y := by
    change u.val *ᵥ _ = _
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  let l := Algebra.linearMap ℚ ℂ ∘ₗ f
  refine ⟨fun i => f (z i), ?_⟩
  funext i
  change y i = (net P _ *ᵥ (fun j => l (z j))) i
  have fix : l (y i) = y i := by
    obtain ⟨q, hq⟩ := hq i
    rw [← hq]
    exact congrArg (algebraMap ℚ ℂ) (DFunLike.congr_fun hf q)
  nth_rw 1 [← fix, ← hy]
  simp [mulVec, dotProduct, net, ← zsmul_eq_mul]

private theorem rise {y : Ix n (2*d) → ℂ} (hq : ∀ i, y i ∈ qq)
    (hr : Ra r y) : Adrift V little y := by
  obtain ⟨x, rfl⟩ := s.antecedent y hq
  rw [s.ra_net] at hr
  rw [s.adrift_net]
  simp_rw [← s.cyc, ← zpow_natCast]
  refine (s.cloak.power (2*d)).beaufort (p := (d : ℤ)) (by simp)
    s.ej _ (s.netUnit (2*d)) ?_ (P7.Box.carry P6.PoGeo.workshop)
    ((s.fan.toGlows.powers _).ss _) x hr
  intro g
  rw [mul_one, zpow_natCast]
  exact net_scale (by rw [s.fan.scale, ← s.cyc]; rfl) _

private theorem tate (w : Wrapping V r d) (t : Loom n d) :
    SoftCentre (wind V d) t ↔
      TateLocal s.j (wind V (2*d) little) d (w.wire t) :=
  (w.adrift little t).symm.trans (eventually_congr (.of_forall fun g => by
    rw [← s.cyc, zpow_natCast]; rfl))

theorem ship : Ship V r := by
  intro d
  obtain ⟨w⟩ := s.wrapping d
  refine ⟨(s.shell.power d).abroad s.cont s.openMap, ?_, ?_⟩
  · intro t ht f
    rw [s.tate w] at ht ⊢
    rw [w.map]
    exact (s.cloak.power (2*d)).rational s.ej ht f
  · intro t hi
    rw [← w.ra]
    exact ⟨fun ht => (s.cloak.power (2*d)).turn s.ej (by simp) ((s.tate w t).mp ht),
      fun hr => (w.adrift little t).mp (s.rise (w.rat t hi) hr)⟩

end Stow

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer

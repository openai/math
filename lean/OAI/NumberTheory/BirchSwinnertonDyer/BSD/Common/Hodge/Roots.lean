module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Row
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.FixedMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
open Filter Topology

variable {p : Nat.Primes}

lemma Jet.fixed (K : Base p) {n : ℕ} {x : Jet p n}
    (h : ∀ g, K.iota g • x = x) :
    ∃ c : K, algebraMap _ _ c = x := by
  obtain ⟨z,rfl⟩ := surjective p n x
  obtain ⟨c,hc⟩ := BDR.fixed_mod_fil K (x := algebraMap _ _ z) (i := n) (by
    intro g
    rw [← BDRPlus.algebraMap_smul, ← map_sub, BDR.mem_fil_nat, ← eq_zero, map_sub,
      algebraMap_smul,h,sub_self])
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply K (BDRPlus p), ← map_sub, BDR.mem_fil_nat,
    ← eq_zero, map_sub, ← IsScalarTower.algebraMap_apply, sub_eq_zero] at hc
  exact hc.symm

lemma Jet.eventually_fixed (K : Base p) {n : ℕ} {x : Jet p n}
    (h : ∀ᶠ g in 𝓝 1, K.iota g • x = x) :
    ∃ c : PadicAlgCl p, algebraMap _ _ c = x := by
  let H := (MulAction.stabilizer (Gp p) x).comap K.iota.toMonoidHom
  obtain ⟨L,le,hl⟩ := K.exists_range_res H (H.isOpen_of_mem_nhds (g := 1) h)
  obtain ⟨c,hc⟩ := fixed L (x := x) (by
    intro g
    rw [← K.iota_res L le]
    change K.res L le g ∈ H
    rw [← hl]
    exact ⟨_,rfl⟩)
  rw [IsScalarTower.algebraMap_apply L (PadicAlgCl p)] at hc
  exact ⟨_,hc⟩

namespace Jet

lemma u_ne_one : algebraMap _ (Jet p 2) (AInf.u p) ≠ 1 := by
  intro h
  have ht := BDRPlus.log_spec (BDRPlus.θ_u p) 2
  rw [logJet_two, ← BDRPlus.t, ← BDRPlus.span_t, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← eq_zero,map_sub,map_sub,
    ← IsScalarTower.algebraMap_apply,h,map_one,sub_self,sub_zero] at ht
  have := (last_eq_zero 1 (1 : BDRPlus p)).mp (by simpa using ht)
  simp at this

lemma u_root (n : ℕ) :
    ∃ x : AInf p, x ^ (p.val^n) = AInf.u p ∧
      θ (algebraMap _ (Jet p 2) x) = algebraMap _ _ (zeta p n) := by
  obtain ⟨e,he⟩ := (iterateFrobeniusEquiv (TiltInt p) p.val n).surjective (epsilon p)
  rw [iterateFrobeniusEquiv_def] at he
  refine ⟨AInf.teich e, by rw [← map_pow,he,AInf.u], ?_⟩
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), θ_algebraMap, BDRPlus.θ_teich,
    TiltInt.coe_sharp, ← Tilt.coord_pow _ n, ← map_pow, ← epsilon_coord, ← he]
  rfl

private lemma derivative {x y : Jet p 2} (h : θ x = θ y) (k : ℕ) :
    x ^ k - y ^ k = k * x ^ (k-1) * (x-y) := by
  have he : (x-y)*y = (x-y)*x := by
    have hz : x-y ∈ tangentIdeal p := by
      change θ (x-y) = 0
      rw [map_sub,h,sub_self]
    have hh := Ideal.mul_mem_mul hz hz
    rw [← sq, tangentIdeal_sq, Ideal.mem_bot, mul_sub, sub_eq_zero] at hh
    exact hh.symm
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      rw [pow_succ,pow_succ y (j+1), show
          x^(j+1)*x - y^(j+1)*y = x^(j+1)*(x-y) + (x^(j+1)-y^(j+1))*y by ring,
        ih,mul_assoc _ (x-y),he,Nat.cast_succ,Nat.add_sub_cancel,Nat.add_sub_cancel,
        pow_succ]
      push_cast
      ring

lemma zeta_unbounded (C : ℝ)
    (h : ∀ n, ‖algebraMap _ (Jet p 2) (zeta p n)‖ ≤ C) : False := by
  let d := algebraMap _ (Jet p 2) (AInf.u p)-1
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr u_ne_one)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (Padic.norm_p_lt_one (p := p.val))).mul_const (1+C) |>.eventually
      (gt_mem_nhds (show 0*(1+C) < ‖d‖ from by rwa [zero_mul]))).exists
  apply (not_le_of_gt hn)
  obtain ⟨a,ha,hθ⟩ := u_root (p := p) n
  let x := algebraMap _ (Jet p 2) a
  let y := algebraMap _ (Jet p 2) (zeta p n)
  have e : d = ((p.val : ℚ_[p])^n) • (x^(p.val^n-1)*(x-y)) := by
    have he : θ x = θ y := hθ.trans (θ.commutes _).symm
    rw [Algebra.smul_def, map_pow, map_natCast, ← Nat.cast_pow,
      ← mul_assoc, ← derivative he]
    unfold x y
    rw [← map_pow,ha,← map_pow,(zeta_primitive p n).pow_eq_one,map_one]
  have hm : ‖x ^ (p.val^n-1)‖ ≤ 1 := by
    unfold x
    rw [← map_pow]
    exact norm_ainf_le ..
  rw [e,norm_smul,norm_pow]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans ?_) (by positivity)
  exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
    ((norm_sub_le _ _).trans (add_le_add (norm_ainf_le ..) (h n)))

structure RootVaries (r : ℕ → Jet p 2) : Prop where
  bounded : ∃ C : ℝ, ∀ n, ‖r n‖ ≤ C
  varies (n : ℕ) : θ (r n) = algebraMap _ _ (zeta p n) * θ (r 0)

namespace RootVaries

variable {a b : ℕ → Jet p 2}

lemma zero : RootVaries (fun _ => (0 : Jet p 2)) where
  bounded := ⟨0,by simp⟩
  varies := by simp

lemma add (ha : RootVaries a) (hb : RootVaries b) : RootVaries (fun n => a n + b n) where
  bounded :=
    let ⟨A,hA⟩ := ha.bounded
    let ⟨B,hB⟩ := hb.bounded
    ⟨_,fun n => (norm_add_le _ _).trans (add_le_add (hA n) (hB n))⟩
  varies n := by rw [map_add,ha.varies n,hb.varies n,map_add,mul_add]

lemma sub (ha : RootVaries a) (hb : RootVaries b) : RootVaries (fun n => a n - b n) where
  bounded :=
    let ⟨A,hA⟩ := ha.bounded
    let ⟨B,hB⟩ := hb.bounded
    ⟨_,fun n => (norm_sub_le _ _).trans (add_le_add (hA n) (hB n))⟩
  varies n := by rw [map_sub,ha.varies n,hb.varies n,map_sub,mul_sub]

lemma mul_const (ha : RootVaries a) (x : Jet p 2) : RootVaries (fun n => a n * x) where
  bounded :=
    let ⟨A,hA⟩ := ha.bounded
    ⟨_,fun n => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))⟩
  varies n := by rw [map_mul,ha.varies n,map_mul,mul_assoc]

lemma vanishes (ha : RootVaries a) (K : Base p)
    (h : ∀ n, ∀ᶠ g in 𝓝 1, K.iota g • a n = a n) (n : ℕ) :
    a n = 0 := by
  choose c hc using fun j => eventually_fixed K (h j)
  have hd (j) : c j = zeta p j * c 0 := by
    apply (algebraMap _ (Cp p)).injective
    simpa only [← hc, θ.commutes, map_mul] using ha.varies j
  by_cases hz : c 0 = 0
  · rw [← hc,hd n,hz,mul_zero,map_zero]
  obtain ⟨C,hC⟩ := ha.bounded
  refine (zeta_unbounded (p := p)
    (C * ‖algebraMap _ (Jet p 2) ((c 0)⁻¹)‖) (fun j => ?_)).elim
  have e : zeta p j = c j * (c 0)⁻¹ := by rw [hd j,mul_inv_cancel_right₀ hz]
  rw [e,map_mul,hc]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _))

end RootVaries
end Jet

/-- Root variation of BDR elements (includes regularity). -/
@[expose] def RootVaries (r : ℕ → BDR p) : Prop :=
  ∃ x, Jet.RootVaries x ∧ ∀ n, MatchesJet (r n) (x n)

namespace RootVaries

variable {a b : ℕ → BDR p}

lemma zero : RootVaries (fun _ => (0 : BDR p)) :=
  ⟨_, .zero, fun _ => .zero⟩

lemma add (ha : RootVaries a) (hb : RootVaries b) : RootVaries (fun n => a n + b n) :=
  let ⟨_,hx,he⟩ := ha
  let ⟨_,hy,hf⟩ := hb
  ⟨_, hx.add hy, fun n => (he n).add (hf n)⟩

lemma mul_const (ha : RootVaries a) {c : BDR p} (hc : c ∈ BDR.plus p) :
    RootVaries (fun n => a n * c) := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨z,rfl⟩ := hc
  exact ⟨_, hx.mul_const (algebraMap _ _ z), fun n => (he n).mul (.algebraMap _)⟩

lemma sum {ι : Type*} {f : ι → ℕ → BDR p} {s : Finset ι}
    (h : ∀ i ∈ s, RootVaries (f i)) :
    RootVaries (fun n => ∑ i ∈ s, f i n) := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction f RootVaries (fun _ _ => add) zero h

end RootVaries

lemma RootVaries.compare {a : ℕ → BDR p} (ha : RootVaries a)
    {η : ℕ → Jet p 2} (hη : Jet.RootVaries η) (K : Base p)
    (h : ∀ j, ∀ᶠ g in 𝓝 1,
      MatchesJet (K.iota g • a j - a j) (K.iota g • η j - η j))
    (n : ℕ) :
    MatchesJet (a n) (η n) := by
  obtain ⟨x,hx,he⟩ := ha
  suffices x n - η n = 0 from sub_eq_zero.mp this ▸ he n
  refine (hx.sub hη).vanishes K (fun j => ?_) n
  filter_upwards [h j] with g hg
  rw [smul_sub,← sub_eq_zero,sub_sub_sub_comm,hg.unique (((he j).galois _).sub (he j)),sub_self]

lemma MatchesJet.agrees {n : ℕ} [NeZero n] {x : BDR p} {y : Jet p n}
    (h : MatchesJet x y) {K : Base p} {a : K} (e : Jet.θ y = -Algebra.algebraMap _ _ a) :
    x + Algebra.algebraMap _ _ a ∈ BDR.fil p 1 := by
  have ha : Algebra.algebraMap _ (BDR p) a ∈ BDR.plus p := by
    rw [IsScalarTower.algebraMap_apply K (PadicAlgCl p)]
    exact (BDR.plus p).algebraMap_mem _
  rw [← BDR.residue_eq_zero_iff ((BDR.plus p).add_mem h.plus ha),
    map_add,h.residue,e,K.residue_algebraMap,neg_add_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

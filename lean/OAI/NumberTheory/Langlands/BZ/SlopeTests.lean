module

public import OAI.NumberTheory.Langlands.BZ.Irr.Stability
import OAI.NumberTheory.Langlands.BZ.Resolution.Resolve
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.BZ.ExponentBasic
import OAI.NumberTheory.Langlands.SmRep.Length
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Relating block slopes, cuts and Jacquet spectra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Polynomial Irr

section

variable {n a b : ℕ} {π : SmRep (MGL n K)} {x y : Irr K}

lemma norm_central_unif (x : Irr K) :
    ‖(x.central (uniformizer K) : ℂ)‖ =
      (resCard K : ℝ) ^ (-(x.rank * x.slope)) := by
  rw [LocalChar.norm_apply, ← rank_mul_slope, modulus_uniformizer, NNReal.coe_inv,
    NNReal.coe_natCast, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]

variable [LengthTheory K] [PairTheory K]

lemma spectral_test (h : a + b = n) (i : π.Irred) (u : Kˣ) (c : ℂ) (R : ℂ → Prop)
    (g : ∀ x y : Irr K, (x,y) ∈ (ofRep π).cuts → x.rank = a → y.rank = b →
       R (c * (x.central u : ℂ))) :
    ∃ p : ℂ[X], p.Monic ∧
      aeval (c • (jacquet a b h π).ρ (MGL.scalar (Fin a) u, 1)) p = 0 ∧
      ∀ z, p.IsRoot z → R z := by
  have l := finiteLength_jacquet a b h i.finiteLength
  refine exists_aeval_hasFactors _ _ _ l.hasFactors (fun x mx => ?_)
  have e : pairOf x.out ∈ pairs (jacquet a b h π) :=
    Multiset.mem_map.mpr ⟨_,mx,rfl⟩
  have m : pairOf x.out ∈ (ofRep π).cuts := by
    rw [cuts_ofRep i]
    exact ((mem_pairs_jacquet h).mp e).1
  exact ⟨_,pairOf_scalar u x.irred,g (pairOf x.out).1 (pairOf x.out).2 m rfl rfl⟩

lemma spectral_eigen (h : a + b = n) (i : π.Irred) (u : Kˣ)
    (m : (x,y) ∈ (ofRep π).cuts) (r : x.rank = a) :
    Module.End.HasEigenvalue ((jacquet a b h π).ρ (MGL.scalar (Fin a) u, 1))
      (x.central u : ℂ) := by
  rw [cuts_ofRep i] at m
  exact hasEigenvalue_pairs u (finiteLength_jacquet a b h i.finiteLength)
    (p := (x,y)) ((mem_pairs_jacquet h).mpr ⟨m,r⟩)

end

variable {x : Irr K} [StringTheory K]

lemma lower_iff (x : Irr K) (t : ℝ) :
    x.Lower t ↔ ∀ s ∈ x.blocks, t ≤ s.exp := by
  obtain ⟨l,e,a,_⟩ := Resolution.has x
  have hx := (Resolution.lies a x).mpr e.symm
  rw [← e]
  constructor
  · intro h
    cases l with
    | nil => simp
    | cons s l =>
      obtain ⟨_,c,_⟩ := hx.cut_cons
      have ts : t ≤ s.exp := by
        rw [← st_slope]
        exact (excess_nonneg s.pos).mp (h _ c)
      intro s' m
      rcases List.mem_cons.mp m with rfl | m
      · exact ts
      exact ts.trans ((List.pairwise_cons.mp a).1 _ m)
  · intro h
    refine lower_packet ?_ hx.mem
    intro y m
    obtain ⟨s,n,rfl⟩ := List.mem_map.mp m
    exact (semi_st s).1.mono (h _ n)

lemma semi_iff (x : Irr K) (t : ℝ) :
    x.Semi t ↔ ∀ s ∈ x.blocks, s.exp = t := by
  constructor
  · intro h
    obtain ⟨l,c,p⟩ := h.exists_packet
    have a : l.Pairwise (fun s t => s.exp ≤ t.exp) := by
      rw [List.pairwise_iff_get]
      intro i j _
      rw [c _ (List.get_mem ..),c _ (List.get_mem ..)]
    rw [(Resolution.lies a x).mp (lies_of_packet_eq p)]
    exact c
  · intro c
    obtain ⟨l,e,a,_⟩ := Resolution.has x
    rw [← e] at c
    apply semi_packet _ ((Resolution.lies a x).mpr e.symm).mem
    intro y m
    obtain ⟨s,n,rfl⟩ := List.mem_map.mp m
    rw [← c s n]
    exact semi_st _

lemma square_test (x : Irr K) (r : 0 < x.rank) (t : ℝ) :
    (x.Semi t ∧
      ∀ y z : Irr K, (y,z) ∈ x.cuts → 0 < y.rank → 0 < z.rank → 0 < y.excess t) ↔
      ∃ s : Seg K, s.exp = t ∧ x = s.st := by
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨l,c,b⟩ := h.exists_packet
    have hx := lies_of_packet_eq b
    rcases l with _ | ⟨s,l⟩
    · rw [lies_nil.mp hx,rank_one] at r; omega
    have e := c s List.mem_cons_self
    rcases l with _ | ⟨s',l⟩
    · exact ⟨s,e,lies_singleton.mp hx⟩
    obtain ⟨z,k,f⟩ := hx.cut_cons
    have zp : 0 < z.rank := f.rank.symm ▸ Nat.add_pos_left s'.pos _
    subst t
    exact ((p _ _ k s.pos zp).ne' (excess_st _)).elim
  · rintro ⟨s,rfl,rfl⟩
    exact ⟨semi_st s, fun _ _ => positive_st⟩

end OAI.NumberTheory.Langlands.BZ

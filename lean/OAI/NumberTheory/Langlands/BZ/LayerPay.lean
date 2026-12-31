module

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
public import OAI.NumberTheory.Langlands.BZ.Multisupport
public import OAI.NumberTheory.Langlands.BZ.LayerPay.LayerMatrix
import OAI.NumberTheory.Langlands.BZ.SupportProof
import OAI.NumberTheory.Langlands.JacquetBasic
import OAI.NumberTheory.Langlands.BinaryLower
import OAI.NumberTheory.Langlands.SmRep.Length
import OAI.NumberTheory.Langlands.GLPairs
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.SmRep.DualLength
import OAI.NumberTheory.Langlands.BZ.Central
import Mathlib.Data.Finset.Max

/-!
# Successive slot recognition for multilinear forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.LayerPay

open SmRep MGL
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma orbit_factor {G : Type} [Group G] [TopologicalSpace G]
    {π : SmRep G} (h : π.FiniteLength) :
    ∀ B : π →ₗ[ℂ] V, B ≠ 0 →
    ∃ (σ : SmRep G) (D : σ →ₗ[ℂ] V),
      σ.Irred ∧ σ.IsSubquotient π ∧ D ≠ 0 ∧
      ∀ x, ∃ y, ∀ g, D (σ.ρ g x) = B (π.ρ g y) := by
  -- Keep final subquotient in original π
  refine h.induction_subquotient (P := fun ν => ∀ B : ν →ₗ[ℂ] V, B ≠ 0 →
    ∃ (σ : SmRep G) (D : σ →ₗ[ℂ] V),
      σ.Irred ∧ σ.IsSubquotient π ∧ D ≠ 0 ∧
      ∀ x, ∃ y, ∀ g, D (σ.ρ g x) = B (ν.ρ g y)) ?_ ?_ ?_
  · intro ν _ _ B hb
    exact (hb (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero])).elim
  · exact fun ν i s B hb => ⟨_,_,i,s,hb,fun x => ⟨x,fun _ => rfl⟩⟩
  intro μ ν ρ i p e _ _ _ ih ih' B hb
  by_cases z : B.comp i.toLinearMap = 0
  · obtain ⟨f,hf⟩ := p.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr e.surjective)
    have t (y) : (B.comp f) (p y) = B y := by
      obtain ⟨x,hx⟩ := (e.exact (f (p y) - y)).mp (by
        rw [map_sub,show p (f (p y)) = p y from DFunLike.congr_fun hf _, sub_self])
      rw [LinearMap.comp_apply,← sub_eq_zero,← map_sub,← hx]
      exact DFunLike.congr_fun z x
    obtain ⟨σ,D,h1,h2,h3,q⟩ := ih' (B.comp f) (fun w =>
      hb (LinearMap.ext fun y => by rw [← t,w]; rfl))
    refine ⟨σ,D,h1,h2,h3,fun x => ?_⟩
    obtain ⟨v,q⟩ := q x
    obtain ⟨y,rfl⟩ := e.surjective v
    exact ⟨y,fun g => by rw [q,← p.comm,t]⟩
  · obtain ⟨σ,D,h1,h2,h3,q⟩ := ih _ z
    refine ⟨σ,D,h1,h2,h3,fun x => ?_⟩
    obtain ⟨v,q⟩ := q x
    exact ⟨i v,fun g => by rw [q,← i.comm]; rfl⟩

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [HopfTheory K]
variable {a b n : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
private lemma split_pair (h : a+b=n) {π : SmRep (MGL n K)} (hp : π.Irred)
    (B : π →ₗ[ℂ] V) (hb : B ≠ 0)
    (hu : ∀ g ∈ (Blocks.bin a b h).lowerUnipotent K, ∀ v, B (π.ρ g v) = B v) :
    ∃ (σ : SmRep (MGL b K)) (ρ : SmRep (MGL a K)) (D : σ.V ⊗[ℂ] ρ.V →ₗ[ℂ] V),
      σ.Irred ∧ ρ.Irred ∧
      (Irr.ofRep σ).support + (Irr.ofRep ρ).support = (Irr.ofRep π).support ∧
      D ≠ 0 ∧ ∀ (x : σ) (y : ρ), ∃ v, D (x ⊗ₜ y) = B v ∧ ∀ g k,
        (deltaHalf (k,g) : ℂ) • D (σ.ρ k x ⊗ₜ ρ.ρ g y) = B (π.ρ (block₂ a b h (g,k)) v) := by
  have h' := (Nat.add_comm b a).trans h
  let w : MGL n K := swap₂ b a h'
  obtain ⟨C,hC⟩ := (isCoinv_jacquetProj b a h' π).factor (B.comp (π.ρ w))
    (by
      intro u v
      change B (π.ρ w (π.ρ u.val v)) = (1:ℂ) • B (π.ρ w v)
      rw [one_smul,← π.ρ_mul,← inv_mul_cancel_right (w*u.val) w,π.ρ_mul]
      exact hu _ (swap₂_conj_mem_lowerUnipotent h' u.property) _)
  change ∀ v, C (jacquetProj _ _ _ π v) = B (π.ρ w v) at hC
  have fl := finiteLength_jacquet b a h' hp.finiteLength
  obtain ⟨ν,D,i,s,ne,t⟩ := orbit_factor fl C (by
    rintro rfl
    exact hb (LinearMap.ext fun v => by
      simpa [← π.ρ_mul] using (hC (π.ρ w⁻¹ v)).symm))
  obtain ⟨e⟩ := (isIso_pairOf i).symm
  refine ⟨(pairOf ν).1.rep,(pairOf ν).2.rep,D.comp e.toLinearMap,
    (pairOf ν).1.irred,(pairOf ν).2.irred,?_,?_,?_⟩
  · erw [Irr.ofRep_rep,Irr.ofRep_rep]
    apply Irr.support_cut
    rw [Irr.cuts_ofRep hp,mem_cutsRep]
    exact ⟨⟨b,a,h'⟩,(pairOf_mem_pairs i fl).mpr s⟩
  · intro z
    apply ne
    refine LinearMap.ext fun v => ?_
    obtain ⟨v,rfl⟩ := e.surjective v
    exact DFunLike.congr_fun z v
  intro x y
  obtain ⟨v,t⟩ := t (e (x ⊗ₜ y))
  obtain ⟨v,rfl⟩ := jacquetProj_surjective b a h' π v
  refine ⟨π.ρ w v,?_,fun g k => ?_⟩
  · specialize t 1
    rw [ν.ρ_one,SmRep.ρ_one,hC] at t
    exact t
  specialize t (k,g)
  rw [← e.comm] at t
  rw [← π.ρ_mul]
  erw [← swap₂_mul_block₂ h' (k,g),π.ρ_mul,← hC,jacquetProj_block,map_smul, ← t]
  erw [outer_ρ_tmul (pairOf ν).1.rep (pairOf ν).2.rep (k,g) x y]
  rfl

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {s : Blocks n ι}
variable {τ : ∀ i, SmRep (MGL (s.size i) K)}
local notation "Form" => MultilinearMap ℂ (fun i => SmRep.V (τ i)) ℂ

private lemma paired (i : ι) {σ : SmRep (MGL (s.size i) K)}
    (hs : σ.Irred) (ht : (τ i).Irred)
    (B : σ →ₗ[ℂ] Form) (hb : B ≠ 0)
    (hi : ∀ g x w, B (σ.ρ g x) (Function.update w i ((τ i).ρ g (w i))) = B x w) :
    Irr.ofRep σ = (Irr.ofRep (τ i)).dual := by
  obtain ⟨x,w,e⟩ : ∃ x w, B x w ≠ 0 := by
    by_contra! z
    exact hb (by ext; apply z)
  rw [Irr.dual_ofRep ht]
  let p : σ →ₗ[ℂ] τ i →ₗ[ℂ] ℂ :=
    { toFun := fun x => (B x).toLinearMap w i
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  let f := Hom.ofPairing _ _ p (by
    intro g x y
    simpa using! hi g x (Function.update w i y))
  refine Irr.ofRep_congr (hs.isIso (ht.dual (BasicTheory.admissible ht)) (f := f) ?_)
  intro z
  have eq : p x (w i) = 0 := by
    change (τ i).eval (f x) (w i) = _
    simp [z]
  change B x (Function.update w i (w i)) = 0 at eq
  exact e (by simpa using! eq)

private structure Good (S : Finset ι) {π : SmRep (MGL a K)}
    (B : π →ₗ[ℂ] Form) : Prop where
  low (i) (hi : i ∈ S) {k c} (h : s.offset i + s.size i=k) (l : k+c=a) :
    ∀ g ∈ (Blocks.bin _ _ h).lowerUnipotent K,
      ∀ v, B (π.ρ (pad l g) v) = B v
  slot (i) (hi : i ∈ S) {k c} (h : s.offset i + s.size i=k) (l : k+c=a) :
    ∀ d v w, B (π.ρ (pad l (block₂ _ _ h (1,d))) v)
      (Function.update w i ((τ i).ρ d (w i))) = fee (s.offset i) c d * B v w

private lemma step (ht : ∀ i, (τ i).Irred) (i : ι) (h : s.offset i + s.size i=a)
    {π : SmRep (MGL a K)} (hp : π.Irred)
    (B : π →ₗ[ℂ] Form) (hb : B ≠ 0)
    (S : Finset ι) (ok : Good (insert i S) B) :
    ∃ (ρ : SmRep (MGL (s.offset i) K)) (C : ρ →ₗ[ℂ] Form), ρ.Irred ∧ C ≠ 0 ∧ Good S C ∧
      (Irr.ofRep π).support = (Irr.ofRep (τ i)).dual.support + (Irr.ofRep ρ).support := by
  have hi := Finset.mem_insert_self i S
  obtain ⟨σ,ρ,D,hs,hr,eq,hn,lift⟩ := split_pair h hp B hb (fun g hg v => by
    simpa only [pad_zero] using ok.low i hi h (Nat.add_zero a) g hg v)
  obtain ⟨x,y,d⟩ : ∃ x y, D (x ⊗ₜ y) ≠ 0 := by
    by_contra! t
    apply hn
    ext x y
    simp [t]
  have es : Irr.ofRep σ = (Irr.ofRep (τ i)).dual := by
    apply paired i hs (ht i) ((TensorProduct.curry D).flip y)
      (fun z => d (DFunLike.congr_fun z x))
    intro k z w
    obtain ⟨v,e,g⟩ := lift z y
    specialize g 1 k
    rw [ρ.ρ_one] at g
    have l := ok.slot i hi h (Nat.add_zero a) k v w
    rw [pad_zero,← g,← e,fee_last] at l
    exact mul_left_cancel₀ (Units.ne_zero _) l
  refine ⟨ρ,TensorProduct.curry D x,hr,(fun z => d (DFunLike.congr_fun z y)),⟨?_,?_⟩,
    es ▸ eq.symm⟩
  · intro j hj k c hj' l g hg u
    obtain ⟨v,e,t⟩ := lift x u
    specialize t (pad l g) 1
    rw [σ.ρ_one,free_prior hj' l _ hg, Units.val_one,one_smul] at t
    change D (x ⊗ₜ _) = D (x ⊗ₜ u)
    rw [t,e]
    change B (π.ρ (pad h (pad l g)) v) = _
    rw [pad_more]
    exact ok.low j (Finset.mem_insert_of_mem hj) hj' _ g hg v
  · intro j hj k c hj' l d u w
    obtain ⟨v,e,t⟩ := lift x u
    specialize t (pad l (block₂ _ _ hj' (1,d))) 1
    rw [σ.ρ_one] at t
    have z := ok.slot j (Finset.mem_insert_of_mem hj) hj'
      (show k+(c+s.size i)=a by omega) d v w
    rw [← pad_more l h, pad, ← t,← e,fee_prior hj' l, mul_assoc] at z
    exact mul_left_cancel₀ (Units.ne_zero _) z

private lemma calc_slots (ht : ∀ i, (τ i).Irred)
    {π : SmRep (MGL a K)} (hp : π.Irred)
    (B : π →ₗ[ℂ] Form) (hb : B ≠ 0) (S : Finset ι)
    (down : ∀ i ∈ S, ∀ j, j < i → j ∈ S)
    (tot : ∑ i ∈ S, s.size i = a) (ok : Good S B) :
    (Irr.ofRep π).support = ∑ i ∈ S, (Irr.ofRep (τ i)).dual.support := by
  induction S using Finset.induction_on_max generalizing a with
  | empty =>
    rw [Finset.sum_empty] at tot ⊢
    rw [Irr.eq_one_of_rank_zero (x := .ofRep π) tot.symm]
    exact add_left_cancel
      ((Irr.support_cut (Irr.left_mem_cuts 1)).trans (add_zero _).symm)
  | insert i S lt ih =>
    have hi : i ∉ S := fun e => lt_irrefl _ (lt i e)
    have mem j : j ∈ S ↔ j < i :=
      ⟨lt j,fun h => (Finset.mem_insert.mp
        (down _ (Finset.mem_insert_self ..) _ h)).resolve_left h.ne⟩
    have e : ∑ j ∈ S, s.size j = s.offset i := by
      rw [Blocks.offset,← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp [mem]) fun _ _ => rfl
    rw [Finset.sum_insert hi,e,add_comm] at tot
    obtain ⟨ρ,C,hr,nz,g,p⟩ := step ht i tot hp B hb S ok
    rw [Finset.sum_insert hi,p,ih hr C nz (fun x hx y hy => (mem y).mpr
      (hy.trans (lt x hx))) e g]

theorem slots {K : Type} [NontriviallyNormedField K] [HopfTheory K] : Multisupport K where
  support_of_lower s _ τ hp ht B hb hu hd := by
    apply calc_slots ht hp B hb Finset.univ (by simp) s.total
    constructor
    · intro i _ _ _ h l g hg v
      ext w
      exact hu _ (lower_middle _ _ h l hg) _ _
    · intro i _ k c h l d v w
      have e : Function.update w i ((τ i).ρ d (w i)) =
          fun j => (τ j).ρ ((Pi.mulSingle i d : ∀ j, MGL (s.size j) K) j) (w j) := by
        ext j
        by_cases hh : j = i
        · subst j; simp
        · simp [hh]
      rw [block_middle,e,hd,price _ i (show _ + c = _ by omega)]

end OAI.NumberTheory.Langlands.BZ.LayerPay

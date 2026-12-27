module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U.Couple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Block.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API

/-!
# Dimension boost

Turn an arbitrary even-dimensional principal open into a potent
example in higher dimension. Uses basic geometric facts listed
as `Gain`. Also toric examples.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root
open Plate U Module

public structure Gain : Prop where
  couple {d e} (f : Poly (Fin d) Qbar) (g : Poly (Fin e) Qbar) :
    ((realize f).tensor (realize g)).Piece (realize (U.couple f g))
  thicken {d} (f : Poly (Fin d) Qbar) (n) :
    (realize f).Piece (realize (U.thicken f n))
  one : (Rzn.tate (-1)).Piece (realize (Block.one Qbar))
  det : (Rzn.tate (-3)).Piece (realize (Block.det Qbar))
  absorb {V : Type} [AddCommGroup V] [Module ℚ V] (X : Rzn V) : X.Eligible →
    ∃ (n : ℕ) (f : Poly (Fin (2*n)) Qbar) (t : ℤ), X.Piece ((realize f).twist t)

variable {d : ℕ} {f : Poly (Fin d) Qbar}

section
open scoped TensorProduct
open MvPolynomial

lemma score_surj {b : ℕ} (h : Score f b) : ∀ z ∈ (realize f).D,
    ∃ P : MvPolynomial (Fin d) Qbar, P.totalDegree ≤ b ∧ top f (U.eval f P * inv f ^ 3) = z := by
  let W := restrictTotalDegree (Fin d) Qbar b
  let L := (LinearMap.mulRight Qbar (inv f ^ 3)).comp ((U.eval f).toLinearMap.comp W.subtype)
  have : LinearMap.ker (top f) ⊔ L.range = ⊤ := by
    refine h _ (fun i z => Submodule.mem_sup_left (show diff f i z ∈ LinearMap.ker _ from top_diff ..)) ?_
    rintro _ ⟨P,hP,rfl⟩
    exact Submodule.mem_sup_right ⟨⟨P,(mem_restrictTotalDegree ..).mpr hP⟩,rfl⟩
  intro z hz
  obtain ⟨y,rfl⟩ := top_surj _ z hz
  obtain ⟨x,hx,_,⟨⟨P,hP⟩,rfl⟩,rfl⟩ :=
    Submodule.mem_sup.mp (show y ∈ _ from this.ge (by trivial))
  rw [map_add, show top f x = 0 from hx, zero_add]
  exact ⟨P, (mem_restrictTotalDegree ..).mp hP, rfl⟩

lemma simple_line (h : Simple f) (h₁ : 1 ≤ finrank ℚ (B f)) :
    top f (inv f) ≠ 0 ∧ finrank ℚ (B f) = 1 := by
  let L := ℂ ∙ top f (inv f)
  have hL : L = ⊤ := by
    have he : L.comap (top f) = ⊤ := by
      apply h
      · intro i z
        rw [Submodule.mem_comap, top_diff]
        exact L.zero_mem
      · rintro _ rfl
        exact Submodule.subset_span (Set.mem_singleton _)
    refine top_unique ?_
    rw [← (realize f).form.span]
    refine Submodule.span_le.mpr (fun z hz => ?_)
    obtain ⟨y,rfl⟩ := top_surj _ z hz
    exact (show y ∈ L.comap (top f) from he.ge (by trivial))
  have e : finrank ℂ L = finrank ℚ (B f) := by
    rw [hL, finrank_top, finrank_baseChange]
  have nz : top f (inv f) ≠ 0 := by
    intro hz
    have z : L = ⊥ := by unfold L; rw [hz,Submodule.span_zero_singleton]
    rw [← e,z,finrank_bot] at h₁
    contradiction
  exact ⟨nz,e.symm.trans (finrank_span_singleton nz)⟩

end

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {X : Rzn V} {Y : Rzn W}

lemma rank_le (h : X.Piece Y) : finrank ℚ V ≤ finrank ℚ W := by
  have := Y.finite
  obtain ⟨A,i,p,_,_,hi,hp⟩ := h
  exact (LinearMap.finrank_le_finrank_of_surjective hp).trans
    (LinearMap.finrank_le_finrank_of_injective hi)

lemma iso (h : X.Piece Y) (he : finrank ℚ V = finrank ℚ W) :
    ∃ e : W ≃ₗ[ℚ] V, Y.Hom X e := by
  have hv := X.finite
  have hw := Y.finite
  obtain ⟨A,i,p,I,P,hi,hp⟩ := h
  have a := LinearMap.finrank_le_finrank_of_surjective hp
  have b := LinearMap.finrank_le_finrank_of_injective hi
  let i' := LinearEquiv.ofBijective i ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by omega)).mp hi⟩
  let p' := LinearEquiv.ofBijective p ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by omega)).mpr hp,hp⟩
  exact ⟨i'.symm.trans p', P.comp (Rzn.Hom.symm (e := i') I)⟩

lemma right_pad {t : ℤ} (h : (Rzn.tate t).Piece Y) : (X.twist t).Piece (X.tensor Y) :=
  ((X.hom_rid_tate t).piece_surj (TensorProduct.rid ..).surjective).trans
    ((Rzn.Piece.refl X).tensor h)

namespace Gain
variable (G : Gain)
include G

private theorem toric_poly (d : ℕ) (hd : d ≠ 0) :
    ∃ f : Poly (Fin d) Qbar, f.degree ≤ d ∧ Simple f ∧
      (Rzn.tate (-(d:ℤ))).Piece (realize f) := by
  have hs : Simple (Block.one Qbar) := fun M ex h =>
    Block.one_top M ex (h (Set.mem_singleton _))
  induction d with
  | zero => contradiction
  | succ d ih =>
    by_cases dz : d = 0
    · subst d
      exact ⟨_, Block.degree_one, hs, G.one⟩
    obtain ⟨f,hf,s,p⟩ := ih dz
    refine ⟨U.couple f (Block.one Qbar),
      (couple_degree ..).trans (Nat.add_le_add hf Block.degree_one),
      simple_couple _ _ s hs, ?_⟩
    rw [show -((d+1:ℕ):ℤ) = -(d:ℤ) + -1 by omega, ← Rzn.twist_tate]
    exact (p.twist _).trans ((right_pad G.one).trans (G.couple ..))

public theorem toric (n : ℕ) (hn : 0 < n) :
    ∃ b : BaseLeaf (2*n) Qbar, top b.g (inv b.g) ≠ 0 ∧
      ∃ e : B b.g ≃ₗ[ℚ] ℚ, (center b.g).Hom (Rzn.tate (-(n : ℤ))) e := by
  obtain ⟨f,hf,s,p⟩ := G.toric_poly (2*n) (by omega)
  obtain ⟨nz,r⟩ := simple_line s ((finrank_self ℚ).symm.le.trans (rank_le p))
  refine ⟨⟨f,hf⟩, nz, ?_⟩
  rw [show -(n:ℤ) = -((2*n:ℕ):ℤ)+n by omega, ← Rzn.twist_tate]
  exact iso (p.twist _) ((finrank_self ℚ).trans r.symm)

private def Stage (X : Rzn V) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (f : Poly (Fin d) Qbar) (t : ℤ) (b : ℕ),
    Even d ∧ f.degree ≤ d+k ∧ b ≤ d+k ∧ Score f b ∧
    (k = 0 → 0 < d ∧ ExactD f (inv f)) ∧
    (X.twist t).Piece (realize f)

private theorem start (h : X.Eligible) : ∃ k, Stage X k := by
  obtain ⟨n,f,t,p⟩ := G.absorb X h
  have q := p.twist (-t)
  rw [Rzn.twist_twist, add_neg_cancel, Rzn.twist_zero] at q
  obtain ⟨m,b,s⟩ := exists_score f
  refine ⟨(U.thicken f m).degree+b+1, _, _, _, _, ⟨n, two_mul n⟩,
    ?_, ?_, s, by omega, q.trans (G.thicken ..)⟩ <;> omega

omit G in
private theorem score_det : Score (Block.det Qbar) 2 := by
  intro M ex h
  refine Block.det_top M ex (h ⟨_, Block.degree_det, ?_⟩)
  rw [← den, pow_succ', ← mul_assoc, den_inv, one_mul]

private theorem step {k} (h : Stage X (k+1)) : Stage X k := by
  obtain ⟨d,f,t,b,ev,deg,cost,s,_,p⟩ := h
  refine ⟨d+4, U.couple f (Block.det Qbar), t + -3, b+2, ev.add ⟨2,rfl⟩,
    (couple_degree ..).trans ((Nat.add_le_add deg Block.degree_det).trans (by omega)), by omega,
    score_couple _ _ _ _ s score_det,
    fun _ => ⟨by omega, couple_exact _ _ (fun _ ex => Block.det_inv_mem _ ex)⟩, ?_⟩
  rw [← Rzn.twist_twist]
  exact (p.twist _).trans ((right_pad G.det).trans (G.couple ..))

private theorem stage_zero (h : X.Eligible) : Stage X 0 := by
  obtain ⟨k,hk⟩ := G.start h
  induction k with
  | zero => exact hk
  | succ _ ih => exact ih (G.step hk)

private theorem potent_high (h : X.Eligible) (r : 3 ≤ finrank ℚ V) :
    ∃ (n : ℕ) (b : BaseLeaf (2*n) Qbar) (t : ℤ),
      0 < n ∧ b.Potent ∧ (X.twist t).Piece (center b.g) := by
  obtain ⟨d,f,t,b,⟨n,ev⟩,deg,cost,s,e,p⟩ := G.stage_zero h
  rw [← two_mul] at ev
  subst d
  obtain ⟨pos,exactD⟩ := e rfl
  refine ⟨n, ⟨f,deg⟩, t+n, by omega, ⟨r.trans (rank_le p), ?_, ?_⟩,
    by rw [← Rzn.twist_twist]; exact p.twist _⟩
  · exact exactD (LinearMap.ker _) (fun i z => top_diff ..)
  · intro z hz
    obtain ⟨P,hP,eq⟩ := score_surj s z hz
    exact ⟨P, hP.trans (by unfold branchDegree; omega), eq⟩

public theorem potent (X : Rzn V) (h : X.Eligible) :
    ∃ (n : ℕ) (b : BaseLeaf (2*n) Qbar) (t : ℤ),
      0 < n ∧ b.Potent ∧ (X.twist t).Piece (center b.g) := by
  have := X.finite
  let Y := Rzn.unit.prod (Rzn.unit.prod Rzn.unit)
  have hy : Y.Eligible := Rzn.unit_eligible.prod (Rzn.unit_eligible.prod Rzn.unit_eligible)
  have le : 3 ≤ finrank ℚ (V × ℚ × ℚ × ℚ) := by
    rw [finrank_prod, finrank_prod, finrank_prod, finrank_self]
    omega
  obtain ⟨n,b,t,pos,pot,p⟩ := G.potent_high (h.prod hy) le
  have i : X.Piece (X.prod Y) := (X.hom_fst Y).piece_surj (fun x => ⟨(x,0), rfl⟩)
  exact ⟨n,b,t,pos,pot,(i.twist _).trans p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Gain

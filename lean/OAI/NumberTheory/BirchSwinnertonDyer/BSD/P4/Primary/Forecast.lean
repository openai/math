module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Candidate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.VoucherAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.API

/-!
# Existence of candidate archimedean filtrations

This part only uses the primary vocabulary, geometry, and local results,
not the synthetic Hodge comparison. Existence works by induction.

We aren't yet trying to prove uniqueness or reality; instead we produce
a candidate and simultaneously a candidate containing its semilinear
conjugate. In the case of a low primary represented using a 1-motive and
a Gaussian-equivariant isomorphism, we can transport through that
isomorphism and through its complex conjugate, respectively.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped _root_.Matrix
namespace BSD.P4.Primary

open Coeff Common

section Conjugate

variable {A B : Coeff}

private def mirror (A : Coeff) : MIso A.ι A.ι ℤ :=
  ⟨A.conj, A.conj, A.conj_mul_conj, A.conj_mul_conj⟩

private def reflection (e : KIso A B) : KIso A B where
  matrix := mirror B * e.matrix * mirror A
  isKEquivariant := by
    intro ℓ g hg
    have t := e.isKEquivariant.geo.spec_mul ℓ g qbarConj
    rw [GeoMap.conj_qbarConj, IsKEquivariant.geo_matrix,
      e.isKEquivariant.geo_conj_notMem] at t
    · exact t
    rw [← gaussChar_eq_one, map_mul, (gaussChar_eq_one g).mpr hg]
    simp

private lemma reflection_mul (e : KIso A B) (x) :
    (reflection e).matrix.val.castInt ℂ *ᵥ A.archStar x =
      B.archStar (e.matrix.val.castInt ℂ *ᵥ x) := by
  rw [archStar_apply, archStar_apply, ← star_castInt_mulVec]
  change star ((B.conj * e.matrix.val * A.conj).castInt ℂ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.castInt_mul,
    ← Matrix.castInt_mul, Matrix.mul_assoc, A.conj_mul_conj, Matrix.mul_one]

end Conjugate

private def Twin (A : Primary) : Prop :=
  ∃ F G, A.Candidate F ∧ A.Candidate G ∧ ∀ x ∈ F, A.obj.archStar x ∈ G

variable (A B C : Primary)

private lemma through (e : KIso A.obj B.obj) {F} (h : A.Candidate F) :
    B.Candidate (F.map (e.matrix.val.castInt ℂ).toLin') where
  customs := h.customs.of_ki e (fun x hx => ⟨x,hx,rfl⟩)
  rank := rankMatch_transport A B h.rank e

private lemma travel (e : KIso A.obj B.obj) (t : Twin A) : Twin B := by
  obtain ⟨F,G,h,k,r⟩ := t
  refine ⟨_, _, through A B e h, through A B (reflection e) k, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_, r x hx, reflection_mul e x⟩

section Geometry

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

public lemma motive_candidate : M.primary.Candidate (LinearMap.ker M.per) where
  customs := cof_customs M
  rank := by
    rw [rankMatch_codim]
    intro p
    have e := (M.per.quotKerEquivOfSurjective M.per_surjective).finrank_eq
    rw [GS.finrank_lieOver] at e
    exact e.trans ((M.cofLieChart p).finrank_eq.trans Y.finrank_lieOver).symm

private lemma motive_twin : Twin M.primary := by
  refine ⟨_, _, motive_candidate M, motive_candidate M, ?_⟩
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [archStar_apply, star_castInt_mulVec]
  exact (M.per_conj x).trans (by erw [hx, smul_zero])

end Geometry

private lemma low (h : A.Low) : Twin A := by
  obtain ⟨Y, a, M, hs, ⟨e⟩⟩ := h.geometric
  exact travel M.primary A e.symm (motive_twin M)

private lemma twist (e : B.obj = A.obj.twist) (s : B.obj.Sticker) (t : Twin A) : Twin B := by
  obtain ⟨_,s⟩ := s.positive
  have h : B.Candidate ⊥ := by
    refine ⟨?_, rankMatch_positive B s⟩
    rw [e]
    obtain ⟨_, _, h, _⟩ := t
    exact h.customs.twist
  exact ⟨_, _, h, h, by simp⟩

section Coupon

variable (i : A.obj ⟶ B.obj) (p : B.obj ⟶ C.obj)
  (hs : Nonempty (Matrix.Splitting i.matrix p.matrix))
  (hc : C.obj.KTrivial) (c : Coupon i p)

include hs hc in
public lemma candidate_coupon {F} (h : A.Candidate F) :
    B.Candidate (c.F ⊔ F.map (i.matrix.castInt ℂ).toLin') where
  customs := by
    exact c.customs hs.some h.customs le_sup_left (fun x hx => Submodule.mem_sup_right ⟨x,hx,rfl⟩)
  rank := by
    refine rankMatch_sup A B C i p hs ?_ h.rank ?_
    · exact fun _ hx => h.customs.archFil_le (c.strict hx)
    · have e : c.F.map (p.matrix.castInt ℂ).toLin' = ⊤ :=
        top_unique (fun y _ => c.surjective y)
      rw [e]
      exact C.rankMatch_nonpositive hc.drWeights

private lemma from_stamp (h : Stamp i p) (t : Twin A) : Twin B := by
  obtain ⟨c⟩ := vouch_iff.mp h.vouch
  obtain ⟨F,G,hF,hG,r⟩ := t
  refine ⟨_,_, candidate_coupon A B C i p h.split h.kTrivial c hF,
    candidate_coupon A B C i p h.split h.kTrivial c hG, ?_⟩
  intro x hx
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (c.real hy) ⟨_,r z hz,(i.archStar z).symm⟩

end Coupon

private lemma candidate_sum {F G} (h : A.Candidate F) (k : B.Candidate G) :
    (A.sum B).Candidate
      (G.map ((inr A.obj B.obj).matrix.castInt ℂ).toLin' ⊔
        F.map ((inl A.obj B.obj).matrix.castInt ℂ).toLin') where
  customs := by
    exact h.customs.sum k.customs (fun x hx => Submodule.mem_sup_right ⟨x,hx,rfl⟩)
      (fun x hx => Submodule.mem_sup_left ⟨x,hx,rfl⟩)
  rank := by
    refine rankMatch_sup A (A.sum B) B (inl _ _) (snd _ _)
      ⟨Matrix.Splitting.standard _ _ _⟩ ?_ h.rank ?_
    · intro x hx
      obtain ⟨y,_,e⟩ := hx
      change (inr A.obj B.obj).matrix.castInt ℂ *ᵥ y = (inl A.obj B.obj).matrix.castInt ℂ *ᵥ x at e
      have hy := congrArg (((fst A.obj B.obj).matrix.castInt ℂ) *ᵥ ·) e
      simp only [Matrix.mulVec_mulVec, ← Matrix.castInt_mul,
        ← comp_matrix, inr_fst, inl_fst, zero_matrix, id_matrix,
        Matrix.castInt_zero, Matrix.castInt_one, Matrix.zero_mulVec, Matrix.one_mulVec] at hy
      exact hy ▸ F.zero_mem
    · erw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Matrix.castInt_mul,
        ← comp_matrix, inr_snd, id_matrix, Matrix.castInt_one, Matrix.toLin'_one, Submodule.map_id]
      exact k.rank

private lemma sum_twin (s : Twin A) (t : Twin B) : Twin (A.sum B) := by
  obtain ⟨_,_,h,h',r⟩ := s
  obtain ⟨_,_,k,k',u⟩ := t
  refine ⟨_,_,candidate_sum A B h k, candidate_sum A B h' k', ?_⟩
  intro x hx
  obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup ⟨_,u y hy,((inr _ _).archStar y).symm⟩
    ⟨_,r z hz,((inl _ _).archStar z).symm⟩

public theorem exists_pair :
    ∃ F G, A.Candidate F ∧ A.Candidate G ∧ ∀ x ∈ F, A.obj.archStar x ∈ G := by
  change Twin A
  induction A using Primary.twist_induction with
  | low _ h => exact low _ h
  | twist _ _ _ e s _ t => exact twist _ _ e s t
  | stamp A B C i p h t _ => exact from_stamp A B C i p h t
  | sum _ _ t u => exact sum_twin _ _ t u
  | iso _ _ e t => exact travel _ _ (.ofIso e) t

public theorem exists_candidate : ∃ F, A.Candidate F := by
  obtain ⟨F,_,h,_⟩ := A.exists_pair
  exact ⟨F,h⟩

public theorem customs_top : A.obj.Customs ⊤ := by
  obtain ⟨F,h⟩ := A.exists_candidate
  exact h.customs.mono le_top

end BSD.P4.Primary

end OAI.NumberTheory.BirchSwinnertonDyer

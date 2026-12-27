module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteMap

/-!
# Patching the pencil map
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

namespace Cell
open AlgebraicGeometry Sch QP

variable {S : Type} [CommRing S] {a : k →+* S} {j : Y ⟶ ga k}

open PLine

section Ratio

variable {R T : Type} [CommRing R] [CommRing T]

def Ratio (a b : R) (x : PS.Point Bool R) : Prop :=
  (IsUnit b ∧ ∃ z, a = b*z ∧ x = std true z) ∨
  (IsUnit a ∧ ∃ z, b = a*z ∧ x = std false z)

lemma Ratio.map {a b : R} {x} (h : Ratio a b x) (i : R →+* S) :
    Ratio (i a) (i b) (x.map i) := by
  rcases h with ⟨u,z,rfl,rfl⟩|⟨u,z,rfl,rfl⟩
  · exact .inl ⟨u.map _, _, map_mul _ _ _, map_std ..⟩
  · exact .inr ⟨u.map _, _, map_mul _ _ _, map_std ..⟩

lemma Ratio.unique {a b c d : R} {x y} (h : Ratio a b x) (h' : Ratio c d y)
    (cross : a*d = c*b) : x = y := by
  rcases h with ⟨u,z,rfl,rfl⟩|⟨u,z,rfl,rfl⟩ <;>
    rcases h' with ⟨v,w,rfl,rfl⟩|⟨v,w,rfl,rfl⟩
  · congr 1
    apply (u.mul v).mul_left_cancel
    linear_combination cross
  · apply (std_eq_flip true _ _).mpr
    apply (u.mul v).mul_left_cancel
    linear_combination cross
  · apply (std_eq_flip false _ _).mpr
    apply (u.mul v).mul_left_cancel
    linear_combination -cross
  · congr 1
    apply (u.mul v).mul_left_cancel
    linear_combination -cross


lemma exists_ratio (a b : R) (h : IsUnit a ∨ IsUnit b) : ∃ x, Ratio a b x := by
  rcases h with h|h
  · obtain ⟨z,hz⟩ := (show a ∣ b from h.dvd)
    exact ⟨_,.inr ⟨h,z,hz,rfl⟩⟩
  · obtain ⟨z,hz⟩ := (show b ∣ a from h.dvd)
    exact ⟨_,.inl ⟨h,z,hz,rfl⟩⟩

lemma patch {ι : Type} (a b : ι → R) (cross : ∀ p q, a p * b q = a q * b p)
    (span : ∀ {S : Type} [CommRing S] [IsDomain S] (i : R →+* S),
      ∃ p, i (a p) ≠ 0 ∨ i (b p) ≠ 0) :
    ∃ x : PS.Point Bool R, ∀ {S : Type} [CommRing S] (i : R →+* S) (p : ι) {y},
      Ratio (i (a p)) (i (b p)) y → x.map i = y := by
  refine (PS.Point.patch (fun i y => ∃ p, Ratio (i (a p)) (i (b p)) y) ?_ ?_).imp
    fun x hx {_} _ i p _ h => hx ⟨p,h⟩
  · rintro S T A _ _ _ i j x y ⟨p,h⟩ ⟨q,k⟩ f g w
    apply (h.map f).unique (k.map g)
    simp only [← RingHom.comp_apply, w, ← map_mul, cross p q]
  by_contra n
  obtain ⟨m,_,hm⟩ := Ideal.exists_le_maximal _ n
  obtain ⟨p,h|h⟩ := span (Ideal.Quotient.mk m)

  · refine h (Ideal.Quotient.eq_zero_iff_mem.mpr (hm (Ideal.subset_span ?_)))
    let i := algebraMap R (Localization.Away (a p))
    obtain ⟨x,hx⟩ := exists_ratio (i (a p)) (i (b p)) (.inl
      (IsLocalization.Away.algebraMap_isUnit _))
    exact ⟨x,p,hx⟩
  · refine h (Ideal.Quotient.eq_zero_iff_mem.mpr (hm (Ideal.subset_span ?_)))
    let i := algebraMap R (Localization.Away (b p))
    obtain ⟨x,hx⟩ := exists_ratio (i (a p)) (i (b p)) (.inr
      (IsLocalization.Away.algebraMap_isUnit _))
    exact ⟨x,p,hx⟩

end Ratio

abbrev P (k : Type) [Field k] := QP.ps k Bool

def zpt (a : k →+* S) : (P k).space.pt a := std true 0
def polept (a : k →+* S) : (P k).space.pt a := std false 0

namespace Weights

variable {n : ℕ} {D : Kernel j} (W : Weights D n)

def Represents (t : Y ⟶ P k) :=
  ∀ {S : Type} [CommRing S] {a : k →+* S} (x : Y.space.pt a) (g), W.Vanish g →
    ∀ {p}, Ratio (Y.space.eval x g) (Y.space.eval x (W.denom g)) p →
      t.hom.app a x = p


lemma exists_rep [Y.space.Aff] (hy : Y.Dim 1) : ∃ t, W.Represents t := by
  obtain ⟨p,hp⟩ := patch (fun g : {g // W.Vanish g} => g.val)
    (fun g => W.denom g.val) (fun g h => W.cross g.2 h.2) (by
      intro S _ _ i
      obtain ⟨x,hx⟩ := Y.space.eval_surj (u := i) rfl
      obtain ⟨g,hg,h⟩ := W.pair hy x
      rw [hx] at h
      exact ⟨⟨g,hg⟩,h⟩)
  let t : Y ⟶ P k := ⟨⟨fun _ x => p.map (Y.space.eval x), by
    intro _ _ _ _ _ _ i w x
    rw [Sch.eval_map]
    exact (p.map_map _ _).symm⟩⟩
  exact ⟨t, fun x g hg _ h => hp (Y.space.eval x) ⟨g,hg⟩ h⟩


variable [Y.space.Aff]
variable (hy : Y.Dim 1) {t : Y ⟶ P k} (ht : W.Represents t)

include hy ht in
lemma zero {z} (hz : z ∈ W.F) :
    t.hom.app _ z = zpt (.id k) := by
  obtain ⟨g,hg,h⟩ := W.exists_denom_ne hy hz
  exact ht z g hg (.inl ⟨h.isUnit,0,by rw [mul_zero,hg _ hz],rfl⟩)

include ht in
lemma mem_of_zero {L : Type} [Field L] {a : k →+* L}
    {x : Y.space.pt a} (hx : t.hom.app a x = zpt a) :
    ∃ z ∈ W.F, x = Y.space.map a rfl z := by
  by_contra! ne
  obtain ⟨g,hg,h⟩ := separate_finite x W.F ne
  obtain ⟨u,hu⟩ := (show Y.space.eval x g ∣ Y.space.eval x (W.denom g) from h.isUnit.dvd)
  have e := ht x g hg (.inr ⟨h.isUnit,u,hu,rfl⟩)
  simpa using (std_eq_flip true _ _).mp (hx.symm.trans e)


def slope (z : Y.space.pt (.id k)) (v : Y.space.Tangent z) :=
  dval j z v / (W.w z * D.residue z)

omit [Y.space.Aff] in
lemma slope_spec {z} (hz : z ∈ W.F) (v : Y.space.Tangent z) :
    dval j z v = (W.w z * D.residue z) * W.slope z v := by
  have ne := mul_ne_zero (W.ne z hz) (W.res z hz)
  rw [slope, mul_div_cancel₀ _ ne]

include hy ht in
lemma app_slope {z} (hz : z ∈ W.F) (v : Y.space.Tangent z) :
    t.hom.app _ v.val = std true (TrivSqZeroExt.inr (W.slope z v)) := by
  obtain ⟨g,hg,h⟩ := W.exists_denom_ne hy hz
  apply ht v.val g hg
  refine .inl ⟨TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simpa using h.isUnit),
    _, ?_,rfl⟩
  apply TrivSqZeroExt.ext
  · simp [hg _ hz]
  simp only [TrivSqZeroExt.snd_mul, fst_eval, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.fst_inr, MulOpposite.op_zero, zero_smul, add_zero, smul_eq_mul,
    ← deval_apply]
  apply mul_left_cancel₀ (mul_ne_zero (W.ne z hz) (W.res z hz))
  rw [← W.denom_derivative hg hz,W.slope_spec hz,mul_left_comm]



lemma p_dim (k : Type) [Field k] : (P k).Dim 1 := by
  simpa [Nat.card_eq_fintype_card] using ps_dim k Bool

include hy ht

lemma bijective {z} (hz : z ∈ W.F) :
    Function.Bijective (t.hom.tangent z) := by
  have := p_dim k
  apply (t.hom.injective_tangent_iff_bijective 1 _).mp
  intro x y e
  have h := congrArg Split.val e
  rw [NatHom.tangent_val,NatHom.tangent_val,
    W.app_slope hy ht hz, W.app_slope hy ht hz] at h
  have eq := TrivSqZeroExt.inr_injective (std_injective _ h)
  apply D.injective z (W.res z hz)
  rw [W.slope_spec hz,W.slope_spec hz,eq]

lemma zero_iff (z : Y.space.pt (.id k)) :
    t.hom.app _ z = zpt (.id k) ↔ z ∈ W.F := by
  refine ⟨fun h => ?_,W.zero hy ht⟩
  obtain ⟨x,hx,e⟩ := W.mem_of_zero ht h
  rwa [e,Y.space.map_id]

lemma clear (v : k →+* ℂ) : Clear t v (zpt (.id k)) := by
  have e : (P k).space.map (g := v.comp (RingHom.id k)) v rfl (zpt (.id k)) = zpt v := by
    change (std true (0:k)).map v = std true 0
    rw [map_std,map_zero]
  unfold Clear
  rw [e]
  refine ⟨?_,fun x hx => ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := W.mem_of_zero ht hx
    exact t.hom.bijective_tangent_map (W.bijective hy ht hz) _ _
  · obtain ⟨z,_,rfl⟩ := W.mem_of_zero ht hx
    exact ⟨z,rfl⟩


lemma eventually_app (v : k →+* ℂ) (fin : IsFinite j.hom.scheme.left) :
    ∀ᶠ x : Y.space.pt v in cocompact _, t.hom.app _ x = std false (W.tail x) := by
  filter_upwards [W.eventually_tail v fin] with x hx
  obtain ⟨g,hg,h⟩ := W.pair hy x
  have ne : Y.space.eval x g ≠ 0 := by
    intro hn; simp [hx g hg, hn] at h
  exact ht x g hg (.inr ⟨ne.isUnit,_,(hx g hg).trans (mul_comm ..),rfl⟩)

end Weights

def cell (v : k →+* ℂ) (i : Bool) : ℂ → (P k).space.pt v := std i

lemma emb (v : k →+* ℂ) (i : Bool) : IsOpenEmbedding (cell v i) := by
  have h := (PLine.stdHom k i).isOpenEmbedding_app v
  change @IsOpenEmbedding _ _ ((ga k).space.pointTopology v) _ (cell v i) at h
  rwa [ga_topo v] at h

lemma range_cell (v : k →+* ℂ) :
    Set.range (cell v true) = {polept v}ᶜ := by
  ext x
  change x ∈ Set.range (std true) ↔ x ≠ std false 0
  rw [range_std,ne_eq,← not_inChart_iff,not_not]
  rfl

lemma p_connected (v : k →+* ℂ) : ConnectedSpace ((P k).space.pt v) := by
  have e : Set.range (cell v true) ∪ Set.range (cell v false) = Set.univ := by
    rw [range_cell]
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases h : x = polept v
    · exact .inr ⟨0,h.symm⟩
    · exact .inl h
  rw [connectedSpace_iff_univ, ← e]
  refine IsConnected.union ?_ (isConnected_range (emb v _).continuous)
    (isConnected_range (emb v _).continuous)
  exact ⟨cell v false 1,⟨1,(std_eq_flip true _ _).mpr (one_mul _)⟩,⟨1,rfl⟩⟩

lemma map_polept (v : k →+* ℂ) :
    (P k).space.map v rfl (polept (.id k)) = polept v := by
  change (std false 0).map v = std false 0
  rw [map_std,map_zero]

end Cell
end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.LocalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Local.Stiff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-!
# Totally ramified trace calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

namespace Local

open IsLocalRing LocalFld
open scoped LocalNorm LocalIntAlgebra

section

variable {F L : Type} [NontriviallyNormedField F] [LocalFld F]
  [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra F L] (A : AV F)
local notation "R" => LocalInt F
local notation "S" => LocalInt L
local notation "k" => LocalRes F
local notation "l" => LocalRes L

local notation "a" => algebraMap R S
local notation "b" => algebraMap k l
local notation "G" => GroupModel.scheme A.localNeron

private lemma resSquare : (b).comp (residue R) = (residue S).comp a :=
  RingHom.ext (fun x => by
    rw [RingHom.comp_apply, ← LocalRes.map_algebraMap F L, LocalRes.map_residue]
    rfl)

private lemma align (h : localDeg F L = 1) (x : (G).pts S) :
    ∃ y : (G).pts R, (G).map (residue S) rfl ((G).map a rfl y) =
      (G).map (residue S) rfl x := by
  let e := RingEquiv.ofBijective b (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)
  let i := e.symm.toRingHom
  have hi : i.comp ((residue S).comp a) = residue R := by
    rw [← resSquare]
    exact RingHom.ext fun y => e.symm_apply_apply (residue R y)
  obtain ⟨y,hy⟩ := liftRed (G) ((G).map i hi ((G).map (residue S) rfl x))
  refine ⟨y, ((G).map_map ..).trans ?_⟩
  refine Eq.trans ?_ ((congrArg ((G).map b resSquare) hy).trans
    (((G).map_map ..).trans (((G).map_congr (show (b).comp i = RingHom.id l from
      RingHom.ext fun _ => e.apply_symm_apply _) _).trans ((G).map_id _))))
  exact ((G).map_congr resSquare.symm y).trans ((G).map_map ..).symm

private def eval : (G).pts S →+ A.pts L :=
  (A.localNeron.generic.app (algebraMap F L)).comp ((G).map (algebraMap S L) rfl)

private lemma eval_bijective (hg : A.Good) :
    Function.Bijective (eval A (L := L)) := by
  have := hg.proper
  have := A.localNeron_spec.iso
  exact (GS.isoPt (asIso A.localNeron.generic) (algebraMap F L)).bijective.comp
    ((G).map_bijective_valuation rfl)

private lemma eval_base (x : (G).pts R) :
    eval A ((G).map a rfl x) = A.extend F L (A.localNeron.points x) := by
  refine Eq.trans ?_ (A.localNeron.generic.naturality (algebraMap F L) (f := .id F) rfl _)
  exact congrArg (A.localNeron.generic.app _) (((G).map_map a rfl (algebraMap S L) rfl x).trans
    ((G).map_map (algebraMap R F) rfl (algebraMap F L) rfl x).symm)

private lemma eval_move (h : localDeg F L = 1) (g : L →ₐ[F] L) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (x : (G).pts S) :
    ∃ y, eval A y = A.mapPts g (eval A x) ∧
      (G).map (residue S) rfl y = (G).map (residue S) rfl x := by
  let i := LocalInt.map g.toRingHom hg
  have hi : i.comp a = a := RingHom.ext fun z => Subtype.ext (g.commutes z.val)
  refine ⟨(G).map i hi x, ?_, ?_⟩
  · refine Eq.trans ?_ (A.localNeron.generic.naturality _ g.comp_algebraMap _)
    exact congrArg (A.localNeron.generic.app _) (((G).map_map i hi (algebraMap S L) rfl x).trans
      ((G).map_map (algebraMap S L) rfl g.toRingHom _ x).symm)
  · have hid t : LocalRes.map g.toRingHom hg t = t := by
      obtain ⟨z,rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 t
      obtain ⟨z,rfl⟩ := residue_surjective z
      rw [show b (residue R z) = residue S (a z) from RingHom.congr_fun resSquare _, LocalRes.map_residue]
      exact congrArg _ (RingHom.congr_fun hi z)
    have rr : (residue S).comp i = residue S := RingHom.ext fun z =>
      (LocalRes.map_residue _ hg z).symm.trans (hid _)
    exact ((G).map_map ..).trans ((G).map_congr rr x)

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]

private lemma plus (hg : A.Good) (h : localDeg F L = 1) {d : ℕ} (hd : ¬ p ∣ d)
    (x : A.pts L) :
    ∃ y z, A.extend F L y + d • z = x := by
  obtain ⟨x,rfl⟩ := (eval_bijective A hg).2 x
  obtain ⟨y,hy⟩ := align A h x
  let t := (G).map a rfl y
  have he : (G).map (residue S) rfl (x - t) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hy.symm
  obtain ⟨z,hz⟩ := liftMul ((G).bc a) p hd (x - t) he
  change (G).pts S at z
  refine ⟨A.localNeron.points y,eval A z,?_⟩
  rw [← eval_base,← map_nsmul,← map_add]
  exact congrArg _ (eq_sub_iff_add_eq'.mp hz)

private lemma rigid (hg : A.Good) (h : localDeg F L = 1) (hn : Module.finrank ℚ_[p] L < p-1)
    (g : L →ₐ[F] L) (hi : ∀ x, ‖g x‖ = ‖x‖) (x : A.pts L)
    (ht : IsOfFinAddOrder (A.mapPts g x - x)) : A.mapPts g x = x := by
  obtain ⟨x,rfl⟩ := (eval_bijective A hg).2 x
  obtain ⟨y,hy,hr⟩ := eval_move A h g hi x
  rw [← hy] at ht ⊢
  apply congrArg
  refine sub_eq_zero.mp (noSmallTor ((G).bc a) p hn (y - x) ?_ ?_)
  · exact (map_sub ((G).map (residue S) rfl) _ _).trans (sub_eq_zero.mpr hr)
  · rw [← map_sub] at ht
    exact (eval_bijective A hg).1.isOfFinAddOrder_iff.mp ht

end

open IntermediateField

private lemma fieldData {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (c : GalAbs F →ₜ* Multiplicative (ZMod n))
    (hc : ∀ i, ∃ σ ∈ localInertia F, c σ = i) :
    ∃ L : IntermediateField F (AlgebraicClosure F),
      L.fixingSubgroup = c.ker ∧ Normal F L ∧ Module.finrank F L = n ∧
      ∃ _ : FiniteDimensional F L, localDeg F L = 1 := by
  let L := fixedField c.ker
  have fix : L.fixingSubgroup = c.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_,isClosed_eq c.continuous continuous_const⟩
  have : FiniteDimensional F L := by
    rw [← InfiniteGalois.isOpen_iff_finite, fix]
    exact (isOpen_discrete {1}).preimage c.continuous
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective L.val
  have r : (GalAbs.restrict i).range = c.ker := by
    rw [GalAbs.range_restrict, hi, fieldRange_val, fix]
  refine ⟨L,fix, by unfold L; infer_instance, ?_, this, ?_⟩
  · rw [← GalAbs.index_range_restrict (L := L) i,r]
    have sur : c.toMonoidHom.range = ⊤ :=
      MonoidHom.range_eq_top.mpr fun j => by obtain ⟨σ,_,e⟩ := hc j; exact ⟨_,e⟩
    change c.toMonoidHom.ker.index = _
    rw [Subgroup.index_ker,sur,Subgroup.card_top]
    exact (Nat.card_congr Multiplicative.toAdd).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])
  · have sup : c.ker ⊔ localInertia F = ⊤ := by
      apply top_unique
      intro σ _
      obtain ⟨g,hg,e⟩ := hc (c σ)
      have h : σ * g⁻¹ ∈ c.ker := by
        change c _ = 1; rw [map_mul,map_inv,e,mul_inv_cancel]
      simpa only [inv_mul_cancel_right] using
        (c.ker ⊔ localInertia F).mul_mem (Subgroup.mem_sup_left h) (Subgroup.mem_sup_right hg)
    rw [← index_range_restrict_sup_localInertia (E := L) i]
    change ((GalAbs.restrict i).range ⊔ localInertia F).index = 1
    rw [r,sup,Subgroup.index_top]

section

variable {F : Type} [Field F] [CharZero F] (A : GS F)
    (L : IntermediateField F (AlgebraicClosure F))

local notation "F'" => AlgebraicClosure F

private lemma fixed (x : A.pts F') :
    (∀ σ ∈ L.fixingSubgroup, σ • x = x) ↔ ∃ y, A.extend L F' y = x := by
  constructor
  · intro hx
    apply A.space.exists_extend_eq_of_fixed x
    intro z hz
    refine ⟨⟨z,?_⟩,rfl⟩
    suffices z ∈ fixedField L.fixingSubgroup by rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
    exact (mem_fixedField_iff ..).mpr fun σ hσ =>
      hz (.ofRingEquiv (f := σ.toRingEquiv)
        (fun a => (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ _ a.property)) (hx σ hσ)
  · rintro ⟨y,rfl⟩ σ hσ
    change A.mapPts σ.toAlgHom (A.mapPts L.val y) = _
    have : σ.toAlgHom.comp L.val = L.val :=
      AlgHom.ext fun z => (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ _ z.property
    rw [GS.mapPts_mapPts,this]
    rfl

omit [CharZero F] in
private lemma moveL [Normal F L] (y : A.pts L) (σ : GalAbs F) :
    A.extend L F' (A.mapPts (σ.restrictNormal L).toAlgHom y) = σ • A.extend L F' y := by
  change A.mapPts L.val _ = A.mapPts σ.toAlgHom (A.mapPts L.val y)
  rw [GS.mapPts_mapPts,GS.mapPts_mapPts]
  exact congrArg (fun i => A.mapPts i y) (AlgHom.ext (σ.restrictNormal_commutes L))

end

variable {q : Nat.Primes}
local notation "F" => ℚ_[q]
local notation "F'" => AlgebraicClosure F

private lemma slotData (A : AV F) (hg : A.Good) (c : GalAbs F →ₜ* Multiplicative (ZMod n))
    (hc : ∀ i, ∃ σ ∈ localInertia F, c σ = i) (x : A.pts F')
    (hx : ∀ σ ∈ c.ker, σ • x = x) :
    (∀ k : ℕ, ¬ q.val ∣ k →
      ∃ y z, (∀ σ ∈ c.ker, σ • z = z) ∧ A.extend F F' y + k • z = x) ∧
    (n < q.val - 1 → ∀ g : GalAbs F, IsOfFinAddOrder (g • x - x) → g • x = x) := by
  obtain ⟨L,hL,hN,hf,hfin,h⟩ := fieldData c hc
  rw [← hL] at hx ⊢
  obtain ⟨x,rfl⟩ := (fixed A.toGS L _).mp hx
  constructor
  · intro k hk
    obtain ⟨y,z,e⟩ := plus A q.val hg h hk x
    change A.pts L at z
    change A.extend F L y + k • z = x at e
    subst x
    exact ⟨y, A.extend L F' z, (fixed ..).mpr ⟨_,rfl⟩, by rw [map_add,map_nsmul,GS.extend_extend]⟩
  · intro hn g ht
    rw [← moveL] at ht ⊢
    rw [← map_sub] at ht
    exact congrArg _ (rigid A q.val hg h (hf ▸ hn) _ (norm_algHom _) x
      ((A.extend_injective ..).isOfFinAddOrder_iff.mp ht))

-- Match the algebra tower in tuple identities.
local instance (priority := high) : Algebra ℚ F' := AlgebraicClosure.instAlgebra F

private abbrev route (q : Nat.Primes) : Ω →ₐ[ℚ] AlgebraicClosure ℚ_[q] :=
  Place.prolong (.finite (ratPlace q))

local notation "j" => route q
local notation "C" => W.χ.comp (GalAbs.restrict j)
local notation "A" => E.bc (algebraMap ℚ F)
local notation "e" => W.tuple j 0

private lemma onto (ht : W.Total q) (i) :
    ∃ σ ∈ localInertia F, C σ = i := by
  obtain ⟨_,⟨σ,hσ,rfl⟩,hs⟩ := ht i.toAdd
  exact ⟨σ,hσ,hs⟩

private lemma ker (x : W.X.pts F) (σ) (h : σ ∈ (C).ker) :
    σ.restrictScalars ℚ • e x = e x := by
  change W.χj j σ = 0 at h
  rw [← tuple_res,h,add_zero]

private lemma inj (ht : W.Total q) : Function.Injective e := by
  intro x y he
  refine W.tuple_ext j (fun i => ?_)
  obtain ⟨σ,_,h⟩ := onto W ht (Multiplicative.ofAdd i)
  have : i = 0 + W.χj j σ := by rw [zero_add]; exact congrArg Multiplicative.toAdd h.symm
  rw [this, tuple_res, tuple_res, he]

private lemma atZero (ht : W.Total q) (z : (A).pts F')
    (hz : ∀ σ ∈ (C).ker, σ • z = z) :
    ∃ x, e x = z := by
  choose f _ hf using fun i => onto W ht (Multiplicative.ofAdd i)
  obtain ⟨x,hx⟩ := W.exists_tuple j (fun i => f i • z) (fun σ i => by
    change σ • f i • z = f (i + (C σ).toAdd) • z
    rw [← mul_smul, ← inv_smul_eq_iff, ← mul_smul]
    apply hz
    change C _ = 1
    rw [map_mul,map_inv,map_mul,hf,hf]
    rw [ofAdd_add,ofAdd_toAdd,mul_comm (C σ),inv_mul_cancel])
  exact ⟨x,(hx _).trans (hz _ (hf 0))⟩

lemma diag_total (ht : W.Total q) (hg : E.GoodAt (ratPlace q)) {k : ℕ} (hk : ¬ q.val ∣ k)
    (y : W.X.pts F) : ∃ x y', W.diag.onPts F x + k • y' = y := by
  obtain ⟨x,z,hz,h⟩ := (slotData A hg C (onto W ht) (e y) (ker W y)).1 k hk
  obtain ⟨t,ht'⟩ := atZero W ht z hz
  refine ⟨x,t,inj W ht ?_⟩
  rw [map_add,tuple_diag,map_nsmul,ht']
  exact h

lemma aug_total (ht : W.Total q) (hg : E.GoodAt (ratPlace q)) (hn : ¬ q.val ∣ n)
    (y : E.pts F) :
    (∃ x, W.aug.onPts F x = y) ↔ ∃ t, n • t = y := by
  have aug x : W.aug.onPts F (W.diag.onPts F x) = n • x :=
    congrArg (fun u => u.onPts F x) W.diag_aug
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,t,rfl⟩ := diag_total W ht hg hn x
    exact ⟨z + W.aug.onPts F t, by rw [map_add,map_nsmul,aug,smul_add]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,aug t⟩

private lemma stiff' (ht : W.Total q) (hg : E.GoodAt (ratPlace q)) (hn : n < q.val - 1)
    (x : W.X.pts F) (a : ℕ)
    (hx : IsOfFinAddOrder ((W.s ^ a).onPts F x - x)) :
    (W.s ^ a).onPts F x = x := by
  apply inj W ht
  obtain ⟨σ,_,hσ⟩ := onto W ht (Multiplicative.ofAdd (-(a : ZMod n) : ZMod n))
  change W.χj j σ = -(a : ZMod n) at hσ
  have hm : e ((W.s ^ a).onPts F x) = σ.restrictScalars ℚ • e x := by
    rw [← tuple_res,hσ,tuple_pow,sub_eq_add_neg]
  have ho := (e).isOfFinAddOrder hx
  rw [map_sub,hm] at ho
  rw [hm]
  exact (slotData A hg C (onto W ht) (e x) (ker W x)).2 hn σ ho

lemma stiff (ht : W.Total q) (hg : E.GoodAt (ratPlace q)) (hn : n < q.val - 1)
    (x : W.X.pts ℚ) (a : ℕ)
    (hx : IsOfFinAddOrder ((W.s ^ a).onPts ℚ x - x)) :
    (W.s ^ a).onPts ℚ x = x := by
  apply W.X.extend_injective ℚ F
  have ho := (W.X.extend ℚ F).isOfFinAddOrder hx
  rw [map_sub] at ho
  rw [GS.extend, ← onPts_mapPts] at ho ⊢
  exact stiff' W ht hg hn _ a ho

end Local
end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

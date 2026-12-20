module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Correction
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Estimates
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Arith
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.AdicPurity

/-! # Two main terms of the point count -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Correction

open FFPoly
open OAI.NumberTheory.Transcendence.PeriodRelations
open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization


variable {k Ω : Type} [Field k] [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]

open Polynomial in
private lemma trace_le {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module.Finite ℚ_[ℓ] V]
    (f : Module.End ℚ_[ℓ] V) (j : ℚ_[ℓ] →+* ℂ)
    {q : ℝ} (hq : 1 ≤ q) {i : ℤ} (hi : 2 ≤ i)
    (h : ∀ x, (f.charpoly.map j).IsRoot x → ‖x‖^2 = q ^ (-i)) :
    q * ‖j (LinearMap.trace ℚ_[ℓ] _ f)‖ ≤ Module.finrank ℚ_[ℓ] V := by
  rw [Spectral.trace_eq, map_neg, ← nextCoeff_map_eq,
    (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (f.charpoly_monic.map _), neg_neg,
    ← f.charpoly_natDegree, ← natDegree_map (f := j),
    (IsAlgClosed.splits _).natDegree_eq_card_roots]
  have qp : 0 < q := by linarith

  rw [mul_comm, ← le_div_iff₀ qp, div_eq_mul_inv]
  refine norm_sum_card _ _ fun x hx => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [h _ (isRoot_of_mem_roots hx),inv_pow,← zpow_ofNat,← zpow_neg]
  exact zpow_le_zpow_right₀ hq (neg_le_neg hi)

private lemma trace_zero (Y : SchFT Ω) [ConnectedSpace Y.X]
    [Module.Finite ℚ_[ℓ] (Et.cohomQ Y.X ℓ 0)] (f : Y.X ⟶ Y.X) :
    LinearMap.trace ℚ_[ℓ] _ (Et.pullQ ℓ 0 f) = 1 := by
  let e := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℚ_[ℓ] _ (Et.oneQ Y.X ℓ)) (CycleClass.etaleQ.h0 ℓ Y)
  have h : Et.pullQ ℓ 0 f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    change Et.pullQ ℓ 0 f (a • Et.oneQ Y.X ℓ) = a • Et.oneQ Y.X ℓ
    rw [map_smul]
    exact congrArg _ (Et.pullTower_oneQ ℓ f)
  rw [h,LinearMap.trace_id,← e.finrank_eq,Module.finrank_self,Nat.cast_one]


private lemma estimate [Finite k] (X : SchFT k) {d : ℕ} (Y : SchFT Ω) [ConnectedSpace Y.X]
    (fin : ∀ i, Module.Finite ℚ_[ℓ] (Et.cohomQ Y.X ℓ i))
    (f : Y.X ⟶ Y.X) (a : Mu.ArithResults X (d+1) Y f ℓ)
    {z : ℚ} (hz : (z : ℚ_[ℓ]) = -(Nat.card k : ℚ_[ℓ]) *
      LinearMap.trace ℚ_[ℓ] _ (Et.pullQ ℓ 1 f)) :
    |(Nat.card {x : Sp k ⟶ X.X // x ≫ X.π = 𝟙 _} : ℝ) / (Nat.card k : ℝ)^d -
      (Nat.card k + z)| ≤
      ∑ i ∈ Finset.range (2*d+1), (Module.finrank ℚ_[ℓ] (Et.cohomQ Y.X ℓ (i+2)) : ℝ) := by
  let t i := LinearMap.trace ℚ_[ℓ] _ (Et.pullQ ℓ i f)
  let s (i : ℕ) := (-1)^i * t i
  let N := Nat.card {x : Sp k ⟶ X.X // x ≫ X.π = 𝟙 _}
  let q := Nat.card k
  have qp : 0 < q := Nat.card_pos
  have eq : (∑ i ∈ Finset.range (2*d+1+1+1), s i) = (N : ℚ_[ℓ]) / (q : ℚ_[ℓ])^(d+1) := by
    rw [show 2*d+1+1+1 = 2*(d+1)+1 by ring]
    exact a.trace

  rw [Finset.sum_range_succ', Finset.sum_range_succ',
    show s 0 = 1 by simpa [s,t] using trace_zero (ℓ:=ℓ) Y f] at eq
  have z' : (z : ℚ_[ℓ]) = q * s (0+1) := by rw [hz]; simp [s,t,q]
  have e : (N : ℚ_[ℓ]) / (q : ℚ_[ℓ])^d - (q + z) =
      q * ∑ i ∈ Finset.range (2*d+1), s (i+2) := by
    have nq : (q : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast qp.ne'
    rw [z', ← div_mul_cancel₀ ((N : ℚ_[ℓ]) / _) nq, div_div, ← pow_succ, ←eq]
    ring
  let j := Arith.Local.stdEmb ℓ
  have g := congrArg j e
  rw [map_sub,map_div₀,map_natCast,map_pow,map_natCast,map_add,map_natCast,
    map_ratCast,map_mul,map_sum,map_natCast,Finset.mul_sum] at g
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [g]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_natCast]
  unfold s
  rw [map_mul,norm_mul,map_pow,map_neg,map_one,norm_pow,norm_neg,norm_one,
    one_pow,one_mul,Nat.cast_add,Nat.cast_ofNat]
  exact trace_le _ _ (by exact_mod_cast qp) (by omega) (fun _ => a.weight _ _)


variable {p : ℕ} [Fact p.Prime]

private lemma card_eq {X : SchFT (ZMod p)} {Y : SchFT k}
    {v : ZMod p →+* k} (b : SFT.Cart (Sp.map v) Y X) :
    Nat.card (X.X.pt k) = Nat.card {x : Sp k ⟶ Y.X // x ≫ Y.π = 𝟙 _} := by
  symm
  let g : {x : Sp k ⟶ Y.X // x ≫ Y.π = 𝟙 _} → X.X.pt k :=
    fun x => ⟨x.1 ≫ b.hom⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨fun x y e => ?_, fun x => ?_⟩)
  · exact Subtype.ext (b.pb.hom_ext (congrArg Scheme.pt.hom e) (x.2.trans y.2.symm))
  · have h : x.hom ≫ X.π = 𝟙 _ ≫ Sp.map v := by
      rw [Category.id_comp,← Sp.map_pre (x.hom ≫ X.π)]
      exact congrArg Sp.map (Subsingleton.elim _ _)
    exact ⟨⟨b.pb.lift _ _ h,b.pb.lift_snd ..⟩,Scheme.pt.ext (b.pb.lift_fst ..)⟩

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange
theorem two_terms [Mu.Weil] [FFPoly.Available] [PicCore.PicVar] [Finiteness]
    (X : SchFT (ZMod p)) [GeometricallyConnected X.π] [IsProjective X.π]
    (x : PicCore.star (ZMod p) ⟶ X)
    {d : ℕ} (hd : SmoothOfRelativeDimension (d+1) X.π) :
    ∃ (L : PolyFrac ℚ) (C : ℝ), 0 < L.eval 1 ∧ 0 ≤ C ∧

      ∀ (K : Type) [Field K] [Finite K] [CharP K p] (n : ℕ), 0 < n → Nat.card K = p ^ n →
        |(Nat.card (X.X.pt K) : ℝ) / (Nat.card K : ℝ)^d - (Nat.card K + L.ghost n)| ≤ C := by
  obtain ⟨ℓ,_,hℓ⟩ := FFPoly.exists_ell (ZMod p)
  let u := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  obtain ⟨σ,hσ⟩ := FFPoly.exists_arith u
  let Y := X.baseChange (Sp.map u)
  let c : SFT.Cart (Sp.map u) Y X := X.cart _
  have := SmoothOfRelativeDimension.smooth (d+1) X.π
  have : Smooth Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  have : GeometricallyConnected Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  have := GeometricallyConnected.connectedSpace Y.π Y.π.isOpenMap
  have : IsProper Y.π := MorphismProperty.of_isPullback c.pb (IsProjective.isProper X.π)
  have fin := (Finiteness.smooth Y.π (l:=ℓ) (by simpa using u.injective.ne hℓ)).finiteQ
  obtain ⟨f,L,h₁,h₂,pos,gh⟩ := correction X x c σ hσ hℓ
  refine ⟨L,∑ i ∈ Finset.range (2*d+1), (Module.finrank ℚ_[ℓ] (Et.cohomQ Y.X ℓ (i+2)) : ℝ),
    pos,by positivity,fun K _ _ _ n hn hc => ?_⟩
  let v := ZMod.castHom (show p ∣ p from dvd_rfl) K
  let Z := X.baseChange (Sp.map v)
  let b : SFT.Cart (Sp.map v) Z X := X.cart _
  have : IsProjective Z.π := MorphismProperty.of_isPullback b.pb inferInstance
  have dz : SmoothOfRelativeDimension (d+1) Z.π := MorphismProperty.of_isPullback b.pb hd
  have cd : Nat.card K = Nat.card (ZMod p) ^ n := by rw [hc,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨j,e,τ,g,-,-,t,r,s,k⟩ := Mu.arith_power_lift c σ hσ f h₁ h₂ cd b
  have a := Mu.Weil.arith Z dz e τ t g r s (ℓ:=ℓ) (by simpa using v.injective.ne hℓ)
  rw [card_eq b]
  apply estimate Z Y fin g a
  rw [k,cd,Nat.cast_pow]
  exact gh n hn

end OAI.AlgebraicGeometry.FunctionFieldBSD.Correction

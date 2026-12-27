module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.FiniteStability
import Mathlib.FieldTheory.Galois.Infinite

/-! Rationality criteria. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.GF.F
open Polynomial Auto
open scoped LaurentSeries MatrixGroups

variable (σ : ℂ ≃+* ℂ) {f : F}

public section

lemma gal_aeval (p : ℂ[X]) : gal σ (aeval j p) = aeval j (p.map σ.toRingHom) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [map_add,map_add,h,k,Polynomial.map_add,map_add]
  | monomial n c => simp [gal_j,gal_const]

lemma gal_jRing (m : f ∈ jRing) : gal σ f ∈ jRing := by
  rw [jRing,Algebra.adjoin_singleton_eq_range_aeval] at *
  obtain ⟨p,rfl⟩ := m
  exact ⟨_,(gal_aeval σ p).symm⟩

lemma Hol.gal (h : f.Hol) : (F.gal σ f).Hol :=
  hol_of_integral_map h.integral (F.gal σ).toRingHom (fun x ↦ jRing_le (gal_jRing _ x.property))

lemma hol_gal_iff : (gal σ f).Hol ↔ f.Hol :=
  ⟨fun h ↦ by simpa [← gal_mul,gal_one] using h.gal σ⁻¹,fun h ↦ h.gal _⟩

lemma gal_aevalQ (p : ℚ[X]) : gal σ (aeval j p) = aeval j p := by
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [map_add,map_add,h,k]
  | monomial n c => simp [gal_j]


lemma gal_baseQ (r : RatFunc ℚ) : gal σ (algebraMap _ F r) = algebraMap _ F r := by
  simp [baseQ_num, gal_aevalQ]

lemma hol_aevalQ (p : ℚ[X]) : (aeval j p).Hol := by
  rw [← aeval_map_algebraMap ℂ]; exact hol_aeval _

lemma slash_aevalQ (p : ℚ[X]) (γ) : slash (GQ.int γ) (aeval j p) = aeval j p := by
  rw [← aeval_map_algebraMap ℂ,slash_aeval]

end

private lemma desc (p : ℂ[X]) (e : ∀ σ, gal σ (aeval j p) = aeval j p) :
    ∃ q : ℚ[X], aeval j q = aeval j p := by
  have c (n) : ∃ x, algebraMap ℚ ℂ x = p.coeff n := by
    have h (σ : ℂ ≃+* ℂ) : σ (p.coeff n) = p.coeff n := by
      have m : p.map σ.toRingHom = p :=
        transcendental_iff_injective.mp transcendental_j (by rw [← gal_aeval,e])
      exact (coeff_map ..).symm.trans (congrArg (fun p : ℂ[X] ↦ p.coeff n) m)
    simpa using rat_of_fixed _ h
  obtain ⟨q,rfl⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr c)
  exact ⟨q, (aeval_map_algebraMap ℂ _ _).symm⟩

public lemma polynomialQ (l : f.Level 1) (h : f.Hol) (e : ∀ σ, gal σ f = f) :
    ∃ p : ℚ[X], aeval j p = f := by
  obtain ⟨p,rfl⟩ := polynomial l h
  exact desc _ e


public lemma clear_stable (f : F) :
    ∃ p : ℂ[X], p ≠ 0 ∧ (aeval j p * f).Hol ∧
      ∀ σ, gal σ f = f → p.map σ.toRingHom = p := by
  let S : Set ℂ[X] := {p | p ≠ 0 ∧ (aeval j p * f).Hol}
  have w : WellFounded (fun p q : ℂ[X] ↦ p.degree < q.degree) :=
    InvImage.wf _ wellFounded_lt
  obtain ⟨q,⟨n,h⟩,min⟩ := w.has_min S (clear f)
  let c := C q.leadingCoeff⁻¹
  let p := q * c
  have m : p.Monic := monic_mul_leadingCoeff_inv n
  have hp : (aeval j p * f).Hol := by
    dsimp only [p]
    rw [map_mul,mul_right_comm]
    exact h.mul (hol_aeval _)
  refine ⟨p,m.ne_zero,hp,fun σ e ↦ ?_⟩
  have k := hp.gal σ
  rw [map_mul,gal_aeval,e] at k
  symm
  by_contra ne
  apply min (p - p.map σ.toRingHom)
  · exact ⟨sub_ne_zero.mpr ne,by rw [map_sub,sub_mul]; exact holRing.sub_mem hp k⟩
  · exact lt_of_lt_of_eq (_root_.Polynomial.degree_sub_lt_left (by simp) m.ne_zero
      (m.trans (m.map σ.toRingHom).symm)) (degree_mul_leadingCoeff_inv _ n)


public section

lemma clearQ (e : ∀ σ, gal σ f = f) : ∃ p : ℚ[X], p ≠ 0 ∧ (aeval j p * f).Hol := by
  obtain ⟨q,n,h,k⟩ := clear_stable f
  obtain ⟨p,t⟩ := desc q fun σ ↦ by rw [gal_aeval,k σ (e _)]
  exact ⟨p,fun z ↦ transcendental_j ⟨q,n,by rw [← t,z,map_zero]⟩,by rwa [t]⟩

lemma rational (l : f.Level 1) (e : ∀ σ, gal σ f = f) :
    ∃ r, algebraMap (RatFunc ℚ) F r = f := by
  obtain ⟨p,n,h⟩ := clearQ e
  obtain ⟨q,t⟩ := polynomialQ ((level_one.mpr (slash_aevalQ p)).mul l) h fun σ ↦
    by rw [map_mul,gal_aevalQ,e]
  exact ⟨algebraMap ℚ[X] _ q / algebraMap ℚ[X] _ p,by
    rw [map_div₀,baseQ_poly,baseQ_poly,t,mul_comm,mul_div_cancel_right₀]
    exact fun z ↦ transcendental_j.of_tower_top ℚ ⟨p,n,z⟩⟩

@[expose] def galOrbit (f : F) := Set.range fun σ ↦ gal σ f

/-- Finite combined orbit under slash and Galois. -/
lemma big_orbit (h : (galOrbit f).Finite) :
    ∃ S : Set F, S.Finite ∧ f ∈ S ∧ (∀ γ, Set.MapsTo (slash (GQ.int γ)) S S) ∧
      (∀ τ, Set.MapsTo (gal τ) S S) ∧ (f.Hol → ∀ g ∈ S, Hol g) := by

  refine ⟨_,h.biUnion (fun g _ ↦ orbit_finite g),?_,?_,?_,?_⟩
  · exact Set.mem_biUnion (show f ∈ galOrbit f from ⟨1,gal_one f⟩) f.mem_orbit
  · intro γ x hx
    obtain ⟨g,e,m⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_biUnion e (orbit_slash g γ m)
  · intro τ x hx
    obtain ⟨g,⟨σ,rfl⟩,γ,rfl⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_biUnion (show gal (τ*σ) f ∈ galOrbit f from ⟨_,rfl⟩) ?_
    obtain ⟨N,n,l⟩ := level (gal σ f)
    have : NeZero N := ⟨n.ne'⟩
    obtain ⟨δ,r⟩ := exists_twist N τ γ
    rw [gal_mul]
    exact ⟨δ,(gal_slash τ l r).symm⟩
  · intro k x hx
    obtain ⟨g,⟨σ,rfl⟩,γ,rfl⟩ := Set.mem_iUnion₂.mp hx
    exact (k.gal _).slash _

lemma algebraic_of_finite (h : (galOrbit f).Finite) : IsAlgebraic (RatFunc ℚ) f :=
  let ⟨_,fin,m,a,b,_⟩ := big_orbit h
  (Orbit.integral fin m (algebraMap (RatFunc ℚ) _).injective (fun _ ↦
    rational (level_one.mpr (fun γ ↦ Orbit.fixed _ _ (a γ) _))
      (fun τ ↦ Orbit.fixed _ _ (b τ) _))).isAlgebraic


lemma algebraic_iff : IsAlgebraic (RatFunc ℚ) f ↔ (galOrbit f).Finite := by
  refine ⟨?_,algebraic_of_finite⟩
  rintro ⟨p,n,h⟩
  apply (p.rootSet_finite F).subset
  rintro _ ⟨τ,rfl⟩
  rw [mem_rootSet_of_ne n]
  let u : F →ₐ[RatFunc ℚ] F := { (gal τ).toRingHom with commutes' := gal_baseQ τ }
  change aeval (u f) p = 0
  rw [aeval_algHom_apply,h,map_zero]

lemma algebraic_of_fixed (h : ∀ σ, gal σ f = f) : IsAlgebraic (RatFunc ℚ) f :=
  algebraic_of_finite <| (Set.finite_singleton f).subset (by rintro _ ⟨τ,rfl⟩; exact h _)

lemma Hol.integralQ (h : f.Hol) (a : IsAlgebraic (RatFunc ℚ) f) :
    IsIntegral (Algebra.adjoin ℚ ({j} : Set F)) f := by
  obtain ⟨_,fin,m,x,y,c⟩ := big_orbit (algebraic_iff.mp a)
  refine Orbit.integral fin m Subtype.val_injective fun n ↦ ⟨⟨_,?_⟩,rfl⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact polynomialQ (level_one.mpr fun γ ↦ Orbit.fixed _ _ (x γ) _)
    (Orbit.coeff_mem _ holRing.toSubring (c h) n)
    (fun τ ↦ Orbit.fixed _ _ (y τ) _)


end
end BSD.Modular.GF.F

namespace BSD.Modular.GF

export BSD.Common (mem_subfield extend_aut fixed_aut)

open Auto
open scoped IntermediateField LaurentSeries

public lemma cyc_one {N : ℕ} [NeZero N] (σ : ℂ ≃+* ℂ) :
    cyc N σ = 1 ↔ σ (qp N 1) = qp N 1 := by
  rw [Units.ext_iff,cyc_unique N σ (qp_primitive N)]
  have e := root_nat N 1
  rw [root,Nat.cast_one,pow_one] at e
  rw [Units.val_one,e]

public lemma Weight.coeff_mem {N : ℕ} [NeZero N] {k : ℤ} {u}
    (h : Weight N k u) {A s} (q : (u A).HasQ N s) (i) :
    s.coeff i ∈ ℚ⟮qp N 1⟯ :=
  (mem_subfield ..).mpr fun σ e ↦ by
    have t := (cyc_one σ).mpr (e _ (IntermediateField.mem_adjoin_simple_self ℚ (qp N 1)))
    have r := h.coeff q σ
    rw [dmat,t,show GL2.diag (R := ZMod N) 1 1 = 1 from by ext i j; fin_cases i <;> fin_cases j <;> simp,mul_one] at r
    rw [← coeffMap_coeff,r.unique q]


namespace F
variable {d N : ℕ} {f : F}

private lemma fg (x : ℂ) : (Algebra.adjoin ℚ ({x} : Set ℂ)).FG :=
  ⟨{x},by simp⟩

private lemma sm {R S : Subalgebra ℚ ℂ} (h : R ≤ S) : R.toSubring ≤ S.toSubring := h

private def small (N : ℕ) [NeZero N] : IntermediateField ℂ F where
  carrier := {f | ∃ s, (mer f).HasQ N s ∧ ∃ R : Subalgebra ℚ ℂ, R.FG ∧ CoeffIn R.toSubring s}
  add_mem' := by
    rintro _ _ ⟨_,a,_,p,h⟩ ⟨_,b,_,q,k⟩
    refine ⟨_,by rw [map_add]; exact a.add b,_,p.sup q,(h.mono ?_).add (k.mono ?_)⟩
    · exact sm le_sup_left
    · exact sm le_sup_right
  mul_mem' := by
    rintro _ _ ⟨_,a,_,p,h⟩ ⟨_,b,_,q,k⟩
    refine ⟨_,by rw [map_mul]; exact a.mul b,_,p.sup q,(h.mono ?_).mul (k.mono ?_)⟩
    · exact sm le_sup_left
    · exact sm le_sup_right
  inv_mem' := by
    rintro _ ⟨s,a,_,p,h⟩
    refine ⟨_,by rw [map_inv₀]; exact a.inv,_,p.sup (fg s.leadingCoeff⁻¹),(h.mono ?_).inv ?_⟩
    · exact sm le_sup_left
    · exact sm le_sup_right (Algebra.subset_adjoin rfl)
  algebraMap_mem' c :=
    ⟨_,by rw [AlgHom.commutes]; exact Mer.q_const (NeZero.pos _) _,_,fg c,
      CoeffIn.algebraMap (Algebra.subset_adjoin rfl)⟩


private lemma small_all (N : ℕ) [NeZero N] : levelField N ≤ small N := by
  apply packets_generate
  intro u h A
  obtain ⟨s,q⟩ := h.has A
  refine ⟨s,q,ℚ⟮qp N 1⟯.toSubalgebra,?_,h.coeff_mem q⟩
  have i : IsAlgebraic ℚ (qp N 1) :=
    ⟨_,Polynomial.X_pow_sub_C_ne_zero (NeZero.pos N) 1,
     by simp [(qp_primitive N).pow_eq_one]⟩
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic i]
  exact fg _

public lemma coefficients_fg {s} (h : f.mer.HasQ d s) :
    ∃ R : Subalgebra ℚ ℂ, R.FG ∧ ∀ i, s.coeff i ∈ R := by
  obtain ⟨M,m,l⟩ := f.level
  have : NeZero M := ⟨m.ne'⟩
  have : NeZero d := ⟨h.pos.ne'⟩
  obtain ⟨_,q,R,r,k⟩ := small_all _ (l.mono (dvd_mul_left M d))
  rw [q.unique (h.dilate M)] at k
  exact ⟨R,r,fun i ↦ by rw [← dilate_coeff_mul M s]; exact k _⟩


open scoped TensorProduct

private lemma detect_aux (B : Type) (C : Type) {A : Type}
    [CommRing B] [CommRing A] [CommRing C] [IsNoetherianRing B]
    [Algebra B A] [Algebra B C] [Algebra.FiniteType B A]
    {ι : Type} (x : ι → A) :
    ∃ S : Set ι, S.Finite ∧ ∀ f g : A →ₐ[B] C, (∀ i ∈ S, f (x i) = g (x i)) →
      ∀ i, f (x i) = g (x i) := by
  let d (i : ι) := x i ⊗ₜ[B] (1 : A) - 1 ⊗ₜ[B] x i
  have := Algebra.FiniteType.isNoetherianRing B A
  have := Algebra.FiniteType.isNoetherianRing A (A ⊗[B] A)
  obtain ⟨t,p,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (Ideal.span (Set.range d)))
  choose r hr using (fun y : t ↦ p y.property)
  refine ⟨Set.range r,Set.finite_range _,fun f g h i ↦ ?_⟩
  let v := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
  have eq (j) : d j ∈ RingHom.ker v ↔ f (x j) = g (x j) := by
    simp [d,RingHom.mem_ker,v,sub_eq_zero]
  have k : Submodule.span _ (Set.range d) ≤ RingHom.ker v := by
    rw [e]
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    have z : d (r ⟨y,hy⟩) = y := hr _
    exact z ▸ (eq _).mpr (h _ ⟨⟨y,hy⟩,rfl⟩)
  exact (eq _).mp (k (Submodule.subset_span ⟨_,rfl⟩))


public section

lemma detect_coeff {s} (h : f.mer.HasQ d s) :
    ∃ S : Set ℤ, S.Finite ∧ ∀ σ τ : ℂ ≃+* ℂ,
      (∀ i ∈ S, σ (s.coeff i) = τ (s.coeff i)) →
      ∀ i, σ (s.coeff i) = τ (s.coeff i) := by
  obtain ⟨A,p,q⟩ := coefficients_fg h
  have := (A.fg_iff_finiteType).mp p
  obtain ⟨S,fin,k⟩ := detect_aux ℚ ℂ (fun i ↦ (⟨_,q i⟩ : A))
  let r (σ : ℂ ≃+* ℂ) : ℂ →ₐ[ℚ] ℂ := { σ.toRingHom with commutes' _ := map_ratCast σ _ }
  exact ⟨S,fin,fun σ τ ↦ k ((r σ).comp A.val) ((r τ).comp A.val)⟩


lemma detect_gal {s} (h : f.mer.HasQ d s) :
    ∃ S : Set ℤ, S.Finite ∧ ∀ σ τ : ℂ ≃+* ℂ,
      (∀ i ∈ S, σ (s.coeff i) = τ (s.coeff i)) → gal σ f = gal τ f := by
  obtain ⟨S,fin,k⟩ := detect_coeff h
  refine ⟨S,fin,fun σ τ e ↦ gal_eq _ h ?_⟩
  have r : coeffMap σ s = coeffMap τ s := by ext; simp [k σ τ e]
  rw [r]; exact q_gal τ h

lemma coeff_finite {s} (h : f.mer.HasQ d s) :
    ∃ S : Set ℤ, S.Finite ∧ ∀ i, s.coeff i ∈ IntermediateField.adjoin ℚ (s.coeff '' S) := by
  obtain ⟨S,fin,k⟩ := detect_coeff h
  exact ⟨S,fin,fun i ↦ (mem_subfield ..).mpr fun σ e ↦ k σ 1 (fun j m ↦
    e _ (IntermediateField.subset_adjoin _ _ ⟨j,m,rfl⟩)) i⟩

end

/-! Algebraicity read off from coefficients -/

private def autoRange (x : ℂ) := Set.range fun σ : ℂ ≃+* ℂ ↦ σ x


private lemma alg_auto (x : ℂ) : IsAlgebraic ℚ x ↔ (autoRange x).Finite := by
  constructor
  · rintro ⟨p,n,h⟩
    apply (p.rootSet_finite ℂ).subset
    rintro _ ⟨σ,rfl⟩
    let u : ℂ →ₐ[ℚ] ℂ := { σ.toRingHom with commutes' _ := map_ratCast σ _ }
    exact Polynomial.mem_rootSet.mpr ⟨n,(Polynomial.aeval_algHom_apply u x p).trans (by rw [h,map_zero])⟩
  · intro fin
    apply (Orbit.integral fin (x := x) ⟨1,rfl⟩ (algebraMap ℚ ℂ).injective ?_).isAlgebraic
    intro i
    obtain ⟨c,e⟩ := rat_of_fixed _ (fun σ ↦ Orbit.fixed fin σ
      (by rintro _ ⟨τ,rfl⟩; exact ⟨σ * τ,rfl⟩) i)
    exact ⟨c,by simpa⟩

public lemma algebraic_iff_coeff {s} (h : f.mer.HasQ d s) :
    IsAlgebraic (RatFunc ℚ) f ↔ ∀ i, IsAlgebraic ℚ (s.coeff i) := by
  rw [algebraic_iff]
  simp_rw [alg_auto]
  constructor
  · intro fin i
    apply (fin.image (fun g ↦ (qexp d g).coeff i)).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨gal σ f,⟨σ,rfl⟩,by simp [qexp_eq (q_gal σ h)]⟩

  · intro k
    obtain ⟨S,fin,r⟩ := detect_gal h
    let : Finite S := fin
    let (i : ℤ) : Finite (autoRange (s.coeff i)) := k i
    let u (σ : ℂ ≃+* ℂ) (i : S) : autoRange (s.coeff i) := ⟨_,σ,rfl⟩
    apply (Set.finite_range fun y ↦ gal (Function.invFun u y) f).subset
    rintro _ ⟨σ,rfl⟩
    have e : u (Function.invFun u (u σ)) = u σ := Function.invFun_eq ⟨_,rfl⟩
    exact ⟨u σ,r _ _ (fun i m ↦ congrArg Subtype.val (congrFun e ⟨i,m⟩))⟩

end F
end BSD.Modular.GF

end OAI.NumberTheory.BirchSwinnertonDyer

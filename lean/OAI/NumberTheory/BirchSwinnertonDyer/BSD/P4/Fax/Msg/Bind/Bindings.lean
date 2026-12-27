module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Bind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.LevelTopology

/-!
# Constructing a binder and lanes
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.Matrix Matrix

noncomputable section

namespace BSD.P4.Fax.Msg.Bind
open Common P2 P3

variable {ℓ : Nat.Primes}

private abbrev O (ℓ : Nat.Primes) := ℤ_[ℓ]
private abbrev L (ℓ : Nat.Primes) := ℚ_[ℓ]
private abbrev j (ℓ : Nat.Primes) := algebraMap (O ℓ) (L ℓ)

section
variable {I : Type} [Fintype I] [DecidableEq I]


private def cast : (I → O ℓ) →ₗ[O ℓ] I → L ℓ :=
  LinearMap.pi fun i => Algebra.linearMap _ _ ∘ₗ LinearMap.proj i

omit [DecidableEq I] in
private lemma cast_mv (A : Matrix I I (O ℓ)) (x) :
    cast (A *ᵥ x) = A.map (j ℓ) *ᵥ cast x :=
  funext fun _ => (j ℓ).map_mulVec ..

omit [DecidableEq I] [Fintype I] in
private lemma cast_inj : Function.Injective (cast (I := I) (ℓ := ℓ)) :=
  fun _ _ h => funext fun i => PadicInt.ext (congrFun h i)

/-- Project onto the intersection of the lattice with a subspace. -/
private lemma projector (W : Submodule (L ℓ) (I → L ℓ)) :
    ∃ P : Matrix I I (O ℓ),
      (∀ x, cast (P *ᵥ x) ∈ W) ∧
      (∀ x, cast x ∈ W → P *ᵥ x = x) := by
  let f := W.mkQ.restrictScalars (O ℓ) ∘ₗ cast
  have e (x) : f.rangeRestrict x = 0 ↔ cast x ∈ W := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero W
  have : Module.IsTorsionFree (O ℓ) ((I → L ℓ) ⧸ W) := Module.IsTorsionFree.trans (L ℓ)
  obtain ⟨g,h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ f.rangeRestrict), fun x => ?_, fun x hx => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec, ← e, LinearMap.sub_apply, map_sub,
      LinearMap.id_apply, LinearMap.comp_apply, ← LinearMap.comp_apply _ g, h, LinearMap.id_apply, sub_self]
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply,LinearMap.id_apply, LinearMap.comp_apply,
      (e x).2 hx, map_zero, sub_zero]


end

variable {m : Msg} {Y : Coeff}

private abbrev V (m : Msg) (ℓ : Nat.Primes) (Y : Coeff) := (Y.atPrime m.p ℓ).V

variable (b : m.Bind ℓ)

private abbrev inc (_b : m.Bind ℓ) (i : Y ⟶ m.A.obj) :
    V m ℓ Y →ₗ[L ℓ] m.shape → L ℓ :=
  Matrix.toLin' (i.matrix.castInt _)

private abbrev one :
    (Unit → L ℓ) →ₗ[L ℓ] m.shape → L ℓ :=
  Matrix.toLin' (b.v.map (j ℓ))

private lemma cast_run (i : Y ⟶ m.A.obj) (k : b.K) {x y z}
    (e : cast x = inc b i y + one b z) :
    cast (b.run k *ᵥ x) = inc b i ((V m ℓ Y).ρ k.val y) + one b z := by
  rw [cast_mv,e,mulVec_add]
  congr 1
  · change _ *ᵥ (_ *ᵥ y) = i.matrix.castInt _ *ᵥ
      (((Y.atPrime m.p ℓ).act k.val).map (j ℓ) *ᵥ y)
    have h : (i.matrix.castInt _).map (j ℓ) = i.matrix.castInt _ :=
      Matrix.ext fun _ _ => map_intCast (j ℓ) _
    rw [← h,mulVec_mulVec,mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 2
    exact i.act ℓ _
  · change _ *ᵥ ((b.v.map _) *ᵥ z) = b.v.map _ *ᵥ z
    rw [mulVec_mulVec, ← Matrix.map_mul,b.run_v]


variable {i : Y ⟶ m.A.obj} (h : Coeff.Designated i b.toUnit.projection)

include h
private lemma decompose (x) : ∃ y z, cast x = inc b i y + one b z := by
  obtain ⟨s⟩ := h.split
  let t : Matrix.Splitting (i.matrix.castInt (L ℓ)) (b.toUnit.πMatrix.castInt _) :=
    s.map (Int.castRingHom (L ℓ))
  let z := b.toUnit.πMatrix.castInt _ *ᵥ cast x
  have : b.toUnit.πMatrix.castInt _ *ᵥ (cast x - one b z) = 0 := by
    rw [mulVec_sub,sub_eq_zero]
    change z = _ *ᵥ ((b.v.map _) *ᵥ z)
    have e : b.π.map (j ℓ) = b.toUnit.πMatrix.castInt _ :=
      Matrix.ext fun _ _ => map_intCast (j ℓ) _
    rw [mulVec_mulVec, ← e, ← Matrix.map_mul,b.π_v]
    simp
  obtain ⟨y,hy⟩ := (t.exact_iff _).mp this
  exact ⟨y,z,sub_eq_iff_eq_add.mp hy.symm⟩


private lemma cast_U {x y z} (e : cast x = inc b i y + one b z) :
    cast (b.U *ᵥ x) = one b z := by
  rw [cast_mv,e,U,Matrix.map_mul, ← mulVec_mulVec,mulVec_add]
  obtain ⟨s⟩ := h.split
  have a : b.π.map (j ℓ) *ᵥ inc b i y = 0 := by
    have eq : b.π.map (j ℓ) = b.toUnit.πMatrix.castInt _ :=
      Matrix.ext fun _ _ => map_intCast (j ℓ) _
    change _ *ᵥ (i.matrix.castInt _ *ᵥ y) = _
    rw [eq,mulVec_mulVec, ← Matrix.castInt_mul,s.zero,Matrix.castInt_zero,zero_mulVec]
  have c : b.π.map (j ℓ) *ᵥ one b z = z := by
    change _ *ᵥ ((b.v.map _) *ᵥ z) = _
    rw [mulVec_mulVec, ← Matrix.map_mul,b.π_v]
    simp
  rw [a,c,zero_add]; rfl


variable {H : Subgroup (GalAbs ℚ_[m.p])} (sub : b.K ≤ H)

omit h in
private lemma clear (q : ℚ) (h₀ : q ≠ 0) (h₁ : q ≠ 1) :
    ∃ n d : ℤ, n ≠ 0 ∧ d-n ≠ 0 ∧ d * q = n := by
  refine ⟨q.num,q.den,by simpa,sub_ne_zero.mpr ?_,by simp⟩
  intro e
  apply h₁
  rw [← q.num_div_den, ← e]
  simp [q.den_ne_zero]

omit h in
private lemma cast_linear {x y z} (e : cast x = inc b i y + one b z)
    (k) (q : ℚ) {d n : ℤ} (eq : d * q = n) :
    cast ((d • b.run k - n • (1 : m.Sq ℓ)) *ᵥ x) =
      d • inc b i ((V m ℓ Y).ρ k.val y - (q : L ℓ) • y) + (d-n) • one b z := by
  have eq' : d • (q : L ℓ) = (n : L ℓ) := by simpa using congrArg ((↑) : ℚ → L ℓ) eq
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, map_sub,map_zsmul,map_zsmul,
    cast_run b i k e, e, map_sub, map_smul, smul_sub, ← smul_assoc, eq',
    Int.cast_smul_eq_zsmul]
  rw [smul_add,smul_add,sub_smul]
  abel


include sub

private lemma of_fold (f : Packet.Fold (V m ℓ Y) H b.forward.val) : Nonempty b.Fold := by
  let W := f.U.map (inc b i) ⊔ (one b).range
  obtain ⟨P,mem,fix⟩ := projector W
  have decomp x : ∃ y ∈ f.U, ∃ z, cast (P *ᵥ x) = inc b i y + one b z := by
    obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,rfl⟩,eq⟩ := Submodule.mem_sup.mp (mem x)
    exact ⟨y,hy,z,eq.symm⟩
  have left y (hy : y ∈ f.U) : inc b i y ∈ W := Submodule.mem_sup_left ⟨_,hy,rfl⟩
  have right z : one b z ∈ W := Submodule.mem_sup_right ⟨_,rfl⟩
  obtain ⟨n,d,ne,ne',eq⟩ := clear f.bot f.bot₀ f.bot₁
  refine ⟨⟨P, ?_,?_,?_,?_,n,d,ne,ne',?_,?_⟩⟩
  · apply ext_of_mulVec_single; intro j
    rw [← mulVec_mulVec]
    exact fix _ (mem _)
  · intro k; apply ext_of_mulVec_single; intro j
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    apply fix
    obtain ⟨y,hy,z,e⟩ := decomp (Pi.single j 1)
    rw [cast_run b i k e]
    exact W.add_mem (left _ (f.stable _ (sub k.property) y hy)) (right _)
  · intro k hk; apply ext_of_mulVec_single; intro j
    apply cast_inj
    obtain ⟨y,hy,z,e⟩ := decomp (Pi.single j 1)
    rw [← mulVec_mulVec,cast_run b i k e,e,f.unram₁ _ (sub k.property) hk y hy]

  · intro k hk; apply ext_of_mulVec_single; intro j
    rw [← mulVec_mulVec]
    apply fix
    obtain ⟨y,z,e⟩ := decompose b h (Pi.single j 1)
    rw [sub_mulVec,one_mulVec,map_sub,cast_run b i k e,e,
      add_sub_add_right_eq_sub, ← map_sub]
    exact left _ (f.unram₂ _ (sub k.property) hk y)
  · apply ext_of_mulVec_single; intro j
    apply cast_inj
    obtain ⟨y,hy,z,e⟩ := decomp (Pi.single j 1)
    rw [← mulVec_mulVec, cast_linear b e _ f.bot eq, Subgroup.coe_inv,
      f.bot_act _ hy, sub_self,map_zero,smul_zero,zero_add,
      smul_mulVec, ← mulVec_mulVec, map_zsmul,cast_U b h e]
  · obtain ⟨n,d,_,ne,eq⟩ := clear f.top f.top₀ f.top₁
    refine ⟨n,d,ne,?_⟩
    apply ext_of_mulVec_single; intro j
    rw [← mulVec_mulVec]
    apply fix
    obtain ⟨y,z,e⟩ := decompose b h (Pi.single j 1)
    rw [cast_linear b e _ f.top eq]
    exact W.add_mem (zsmul_mem (left _ (f.top_act y)) _) (zsmul_mem (right _) _)


open Polynomial

omit h sub in
private lemma poly (f : Packet.Flat (V m ℓ Y) H b.forward.val) :
    ∃ Q : ℤ[X], Q.eval 1 ≠ 0 ∧ aeval ((V m ℓ Y).ρ (b.forward.val⁻¹)) Q = 0 := by
  obtain ⟨P,n,h⟩ := f.rational
  obtain ⟨d,hd,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) P,?_,?_⟩
  case refine_2 =>
    rw [← aeval_map_algebraMap (L ℓ), IsScalarTower.algebraMap_eq ℤ ℚ (L ℓ),
      ← Polynomial.map_map,e]
    rw [show Polynomial.map _ (d • P) = _ from map_zsmul (mapRingHom (algebraMap ℚ (L ℓ))) d P,
      map_zsmul]
    exact (congrArg (d • ·) h).trans (smul_zero _)
  intro z
  have t := congrArg (algebraMap ℤ ℚ) z
  rw [map_zero, ← eval₂_at_apply, map_one, ← eval_map,e] at t
  have nd : d ≠ 0 := nonZeroDivisors.ne_zero hd
  simp [zsmul_eq_mul,n,nd] at t


private lemma of_flat (f : Packet.Flat (V m ℓ Y) H b.forward.val) : b.Flat where
  unram k hk := by
    apply ext_of_mulVec_single; intro j
    apply cast_inj
    obtain ⟨y,z,e⟩ := decompose b h (Pi.single j 1)
    rw [one_mulVec, cast_run b i k e, e, f.unram _ (sub k.property) hk]
    rfl
  projector := by
    obtain ⟨P,n,hp⟩ := poly b f
    refine ⟨P.natDegree+1, P.coeff,P.eval 1,n,?_⟩
    apply ext_of_mulVec_single; intro j
    apply cast_inj
    obtain ⟨y,z,e⟩ := decompose b h (Pi.single j 1)
    rw [sum_mulVec, map_sum,smul_mulVec,map_zsmul,cast_U b h e]
    have a (n) :
        cast (b.turn ^ n *ᵥ Pi.single j 1) =
        inc b i ((((V m ℓ Y).ρ (b.forward.val⁻¹)) ^ n) y) + one b z := by
      rw [turn, ← map_pow,cast_run b i _ e]
      rw [Subgroup.coe_pow, Subgroup.coe_inv, map_pow]
    simp only [smul_mulVec,map_zsmul,a,smul_add]
    simp only [← map_zsmul (inc b i),
      Finset.sum_add_distrib, ← map_sum (inc b i)]
    rw [aeval_eq_sum_range] at hp
    have w := LinearMap.congr_fun hp y
    rw [LinearMap.sum_apply,LinearMap.zero_apply] at w
    simp only [LinearMap.smul_apply] at w
    rw [w,map_zero,zero_add,eval_eq_sum_range]
    simp only [one_pow,mul_one, Finset.sum_smul]


omit h sub

private lemma geometry {p : Nat.Primes} {H : Subgroup (GalAbs ℚ_[p])}
    (h : IsOpen (H : Set (GalAbs ℚ_[p]))) :
    ∃ F : Level, (locals F p).ker ≤ H ∧ ∃ w : WeilGroup p,
      4 ≤ w.deg ∧ WeilGroup.gal w ∈ (locals F p).ker := by
  have e : Topology.IsInducing (ratPlace p).loc := ((ratPlace p).loc.continuous.isClosedEmbedding
    (ratPlace p).loc_injective).isInducing
  have hn := h.mem_nhds H.one_mem
  rw [e.nhds_eq_comap,map_one] at hn
  obtain ⟨s,hs,sub⟩ := hn
  obtain ⟨F,k⟩ := Level.exists_ker_res_subset hs
  let n := orderOf (locals F p (WeilGroup.gal (WeilGroup.frob p)))
  refine ⟨F,fun g hg => sub (k hg), WeilGroup.frob p ^ (n*4), ?_,?_⟩
  · have : 0 < n := orderOf_pos _
    simp
    omega
  · rw [map_pow,MonoidHom.mem_ker,map_pow,pow_mul,pow_orderOf_eq_one,one_pow]


open Filter

public theorem bindings (a : m.ToUnit) (high : HighSeed a.proj m.p) :
    ∃ (ℓ : Nat.Primes) (b : m.Bind ℓ), b.Flat ∨ Nonempty b.Fold := by
  obtain ⟨Y,i,h,pack⟩ := high
  obtain ⟨ℓ,⟨p,ne⟩,integ⟩ :=
    ((pack.and (eventually_cofinite_ne m.p)).and m.input.integ).exists
  obtain ⟨H,ho,good⟩ := p
  obtain ⟨F,sub,w,d,mem⟩ := geometry ho
  choose v hv using integ
  let b : m.Bind ℓ := ⟨a,⟨Y,i,h,pack⟩,ne,F,w,d,mem,Matrix.of (fun i _ => v i),hv⟩
  refine ⟨ℓ,b,?_⟩
  rcases good _ (sub mem) _ d (WeilGroup.degree_gal w) with a|⟨⟨a⟩⟩
  · exact .inl (of_flat b h sub a)
  · exact .inr (of_fold b h sub a)

end BSD.P4.Fax.Msg.Bind

end
end OAI.NumberTheory.BirchSwinnertonDyer

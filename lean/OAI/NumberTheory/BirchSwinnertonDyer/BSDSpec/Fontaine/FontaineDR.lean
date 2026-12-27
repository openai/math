module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine.FontaineSource
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.EnvelopeComplete

/-!
# Uniqueness of B_dR in the criterion

After the A_inf comparison, it's just the definition of completion
and checking compatibilities. We also provide canonicality of ι on algebraic elements.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine

open BSD.Common.Hodge

attribute [local instance] q_adic isFractionRing

variable {p : Nat.Primes} {ζ : ℕ → PadicAlgCl p} (M N : Fontaine p ζ)

/-- Graph on A[1/p]. -/
private def Graph (x : M.plus) (y : N.plus) : Prop :=
  ∃ (m : ℕ) (c : M.A), p^m * x = M.fP c ∧ p^m * y = N.fP (M.a N c)

private lemma graph_fP (c : M.A) : Graph M N (M.fP c) (N.fP (M.a N c)) :=
  ⟨0, c, by simp⟩

namespace Graph
variable {M N} {x x' : M.plus} {y y' : N.plus}

private lemma neg (h : Graph M N x y) : Graph M N (-x) (-y) := by
  obtain ⟨m,c,hx,hy⟩ := h
  exact ⟨m,-c, by rw [mul_neg,hx,map_neg], by rw [mul_neg,hy,map_neg,map_neg]⟩
private lemma add (h : Graph M N x y) (h' : Graph M N x' y') :
    Graph M N (x+x') (y+y') := by
  obtain ⟨m,c,hx,hy⟩ := h
  obtain ⟨n,d,hx',hy'⟩ := h'
  refine ⟨m+n, p^n*c + p^m*d, ?_, ?_⟩ <;>
    simp only [map_add,map_mul,map_pow,map_natCast,pow_add,mul_add,mul_assoc]
  · rw [mul_left_comm _ _ x,hx,hx']
  · rw [mul_left_comm _ _ y,hy,hy']

private lemma sub (h : Graph M N x y) (h' : Graph M N x' y') :
    Graph M N (x-x') (y-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

private lemma mul (h : Graph M N x y) (h' : Graph M N x' y') :
    Graph M N (x*x') (y*y') := by
  obtain ⟨m,c,hx,hy⟩ := h
  obtain ⟨n,d,hx',hy'⟩ := h'
  exact ⟨m+n,c*d, by rw [pow_add,mul_mul_mul_comm,hx,hx',map_mul],
    by rw [pow_add,mul_mul_mul_comm,hy,hy',map_mul,map_mul]⟩

private lemma dvd (h : Graph M N x y) (n : ℕ) (hdiv : M.q^n ∣ x) : N.q^n ∣ y := by
  obtain ⟨m,c,hx,hy⟩ := h
  rw [← (N.unit_p.pow m).dvd_mul_left, hy, q_pow_dvd,
    ← a_ξ M N, ← map_pow]
  apply map_dvd
  rw [← q_pow_dvd,hx.symm]
  exact dvd_mul_of_dvd_right hdiv _

end Graph

private lemma existsP : ∃ P : M.plus →+* N.plus, ∀ c, P (M.fP c) = N.fP (M.a N c) := by
  obtain ⟨P,hP⟩ := extend_adic (Graph M N)
    (by simpa using graph_fP M N 0)
    (by simpa using graph_fP M N 1)
    Graph.add Graph.mul
    (fun h h' => (h.sub h').dvd)
    (fun x n => by
      obtain ⟨y,m,c,hx,hy⟩ := M.approxP x n
      obtain ⟨z,hz⟩ := N.fractionP m (M.a N c)
      exact ⟨_,_,⟨m,c,hy,hz⟩,hx⟩)
  exact ⟨P, fun c => hP (graph_fP M N c)⟩

private def P := (existsP M N).choose

private lemma P_fP (c) : P M N (M.fP c) = N.fP (M.a N c) :=
  (existsP M N).choose_spec c

private lemma P_left (x) : P N M (P M N x) = x := by
  symm
  apply M.extP M (RingHom.id _) ((P N M).comp (P M N)) (dvd_refl _)
  intro c
  rw [RingHom.id_apply,RingHom.comp_apply,P_fP,P_fP,a_left]

def eP : M.plus ≃+* N.plus where
  __ := P M N
  invFun := P N M
  left_inv := P_left M N
  right_inv := P_left N M

lemma eP_fP (c) : M.eP N (M.fP c) = N.fP (M.a N c) := P_fP M N c

lemma eP_q : M.eP N M.q = N.q := by rw [q,eP_fP,a_ξ,q]

def e : M.D ≃+* N.D :=
  IsFractionRing.ringEquivOfRingEquiv (M.eP N)

lemma e_plus_apply (x : M.plus) : M.e N x = M.eP N x :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (M.eP N) x

lemma plus_e (x) : M.e N x ∈ N.plus ↔ x ∈ M.plus := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (M.eP N).surjective ⟨M.e N x,h⟩
    have he : x = y := (M.e N).injective (by rw [e_plus_apply,hy])
    exact he.symm ▸ y.property
  · intro h
    simpa only [←e_plus_apply] using (M.eP N ⟨_,h⟩).property

lemma e_f (c) : M.e N (M.f c) = N.f (M.a N c) := by
  rw [← val_fP,e_plus_apply,eP_fP,val_fP]

lemma e_ξ : M.e N (M.f M.ξ) = N.f N.ξ := by rw [e_f,a_ξ]

lemma e_unique (g : M.D →+* N.D) (hg : ∀ x ∈ M.plus, g x ∈ N.plus)
    (he : ∀ c, g (M.f c) = N.f (M.a N c)) :
    ∀ x, M.e N x = g x := by
  refine M.extD N (M.e N).toRingHom g (fun x hx => (plus_e ..).mpr hx) hg ?_ ?_
  · change M.e N _ / _ ∈ _
    rw [e_ξ, div_self N.ξ_ne]
    exact N.plus.one_mem
  · exact fun c => (e_f ..).trans (he c).symm

lemma Iso.e_eq (i : Iso M N) : i.e = M.e N :=
  (RingEquiv.ext (M.e_unique N i.e.toRingHom (fun x hx => (i.plus x).mpr hx) (fun c => by
    change i.e _ = _
    simpa only [i.a_eq] using i.f c))).symm

lemma e_left (x) : N.e M (M.e N x) = x := by
  symm
  refine M.extD M (RingHom.id _) ((N.e M).toRingHom.comp (M.e N).toRingHom)
    (fun _ h => h) (fun _ h => (plus_e ..).mpr ((plus_e ..).mpr h)) ?_ ?_ x
  · rw [RingHom.id_apply,div_self M.ξ_ne]
    exact M.plus.one_mem
  · intro c
    change _ = N.e M (M.e N _)
    rw [e_f,e_f,a_left,RingHom.id_apply]

lemma θ_eP : ∀ x, M.c N (M.θ x) = N.θ (M.eP N x) := by
  refine M.extP' ((M.c N).toRingHom.comp M.θ) (N.θ.comp (M.eP N).toRingHom) 0 ?_ ?_ ?_
  · intro x h
    simpa using h 1
  · rw [RingHom.comp_apply,(M.q_dvd _).mp (dvd_refl _),map_zero]
  · intro c
    change M.c N (M.θ _) = N.θ (M.eP N _)
    rw [θ_fP,eP_fP,θ_fP,leg_a]

lemma θ_e (x : M.plus) :
    M.c N (M.θ x) = N.θ ⟨M.e N x, (M.plus_e N x).mpr x.property⟩ := by
  rw [θ_eP]
  exact congrArg _ (Subtype.ext (e_plus_apply ..).symm)

lemma div_sep (x : M.D) (h : ∀ n : ℕ, x / M.f M.ξ ^ (n+1) ∈ M.plus) : x = 0 := by
  have h0 := h 0
  rw [zero_add,pow_one] at h0
  have hx : x ∈ M.plus := by
    simpa only [div_mul_cancel₀ x M.ξ_ne] using M.plus.mul_mem h0 (M.f_plus M.ξ)
  suffices (⟨x,hx⟩ : M.plus) = 0 from congrArg Subtype.val this
  refine adic_zero M.q ?_
  rintro (_|n)
  · simp
  · rw [← div_mem _ _ _ (pow_ne_zero _ M.q_ne),Subring.coe_pow]
    exact h n

lemma e_t : M.e N M.t = N.t := by
  refine sub_eq_zero.mp (N.div_sep _ fun n => ?_)
  have hm := (M.plus_e N _).mpr (M.log n)
  simp only [map_div₀,map_add,map_sub,map_pow,map_one,map_sum,map_natCast,
    e_f,a_u,a_ξ] at hm
  have h := N.plus.sub_mem hm (N.log n)
  rw [← sub_div,add_sub_add_right_eq_sub] at h
  exact h

private lemma gal_ξ (g) : M.gal g (M.f M.ξ) / M.f M.ξ ∈ M.plus := by
  obtain ⟨b,hb,h⟩ := M.gal_f g M.ξ
  have hz := h 0 0
  rw [map_zero,map_zero,(M.ker_leg _).mpr (dvd_refl _),dist_self,dist_eq_zero,ker_leg] at hz
  obtain ⟨c,rfl⟩ := hz
  rw [hb,map_mul,mul_div_cancel_left₀ _ M.ξ_ne]
  exact M.f_plus c

lemma gal_e (g) : ∀ x, M.e N (M.gal g x) = N.gal g (M.e N x) := by
  refine M.extD N ((M.e N).toRingHom.comp (M.gal g))
    ((N.gal g).comp (M.e N).toRingHom)
    (fun _ h => (plus_e ..).mpr (M.gal_plus _ _ h))
    (fun _ h => N.gal_plus _ _ ((plus_e ..).mpr h)) ?_ ?_
  · change M.e N _ / _ ∈ _
    rw [← e_ξ M N, ← map_div₀,plus_e]
    exact M.gal_ξ g
  intro a
  obtain ⟨b,hb,h⟩ := M.gal_f g a
  obtain ⟨b',hb',h'⟩ := N.gal_f g (M.a N a)
  change M.e N (M.gal g _) = N.gal g (M.e N _)
  rw [hb,e_f,e_f,hb']
  refine congrArg _ (N.toSource.leg_injective fun n => ?_)
  suffices hall : ∀ y, dist (N.leg n (M.a N b)) y = dist (N.leg n b') y by
    simpa using hall (N.leg n b')
  intro y
  refine N.dense.induction_on y (isClosed_eq (continuous_const.dist continuous_id')
    (continuous_const.dist continuous_id')) ?_
  intro z
  obtain ⟨x,rfl⟩ := g.surjective z
  rw [h',leg_a,leg_a,← c_emb M N,← c_emb M N x,(M.isometry_c N).dist_eq,h,
    (M.isometry_c N).dist_eq]

private lemma int_lift :
    ∃ i : ℤ_[p] →+* M.A, ∀ x, M.f (i x) = M.scalar (algebraMap _ _ x) := by
  let j := M.scalar.comp (algebraMap ℤ_[p] _)
  have hj (x) : ∃ a, M.f a = j x := M.ι_int _ x.property
  choose i hi using hj
  exact ⟨{
    toFun := i
    map_zero' := M.injective (by rw [hi,map_zero,map_zero])
    map_one' := M.injective (by rw [hi,map_one,map_one])
    map_add' x y := M.injective (by rw [hi,map_add,map_add,hi,hi])
    map_mul' x y := M.injective (by rw [hi,map_mul,map_mul,hi,hi])
  }, hi⟩

lemma e_scalar (x) : M.e N (M.scalar x) = N.scalar x := by
  refine DFunLike.congr_fun (show (M.e N).toRingHom.comp M.scalar = N.scalar from ?_) x
  apply IsFractionRing.ringHom_ext (A := ℤ_[p])
  intro z
  obtain ⟨i,hi⟩ := M.int_lift
  obtain ⟨j,hj⟩ := N.int_lift
  have := N.adic
  have he : M.a N (i z) = j z :=
    DFunLike.congr_fun (padicHom_ext ((M.a N).toRingHom.comp i) j) z
  change M.e N (M.scalar _) = _
  rw [← hi,← hj,e_f,he]

private lemma integral_ext {K L R S : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [CommRing R] [IsDomain R] [CommRing S] [Nontrivial S]
    (f g : L →+* R) (h : R →+* S)
    (hb : ∀ x : K, f (algebraMap _ _ x) = g (algebraMap _ _ x))
    (x : L) (he : h (f x) = h (g x)) : f x = g x := by
  let := (g.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] R := { f with commutes' := hb }
  let g' : L →ₐ[K] R := { g with commutes' := fun _ => rfl }
  have hi := Algebra.IsIntegral.isIntegral (R := K) x
  have hd : IsIntegral K (f x - g x) := (hi.map f').sub (hi.map g')
  by_contra hn
  exact ((hd.isUnit (sub_ne_zero.mpr hn)).map h).ne_zero (by rw [map_sub,he,sub_self])

lemma e_ι (x) : M.e N (M.ι x) = N.ι x := by
  rw [← val_ιP, ← val_ιP N, e_plus_apply]
  congr 1
  refine integral_ext ((M.eP N).toRingHom.comp M.ιP) N.ιP N.θ
    (fun y : ℚ_[p] => ?_) x ?_
  · apply Subtype.ext
    change (M.eP N _).val = _
    rw [← e_plus_apply]
    exact M.e_scalar N y
  · change N.θ (M.eP N (M.ιP x)) = _
    rw [← θ_eP,θ_ιP,θ_ιP,c_emb]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine

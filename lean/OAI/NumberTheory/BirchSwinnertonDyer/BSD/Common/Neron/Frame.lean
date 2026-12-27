module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Smoothening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Lifting

/-! # Frames and the order comparison -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open TrivSqZeroExt
open scoped Matrix

structure Frame (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] (G : GS K) (n : ℕ) where
  U : Type
  [ring : CommRing U]
  [algebra : Algebra R U]
  smooth : Algebra.Smooth R U
  prime : Prime (varpi R U)
  z : Fin n → U
  axis : Axis R z
  x : J R G U
  opens : x.Open

attribute [instance] Frame.ring Frame.algebra Frame.smooth

variable {R B C A T : Type} [CommRing R] [CommRing B] [CommRing C]
    [CommRing A] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R A] [Algebra R T]
    {n m : ℕ}

private def push (i : A →ₐ[R] T) : DualNumber A →ₐ[R] DualNumber T where
  toFun x := ⟨i x.fst,i x.snd⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp [algebraMap_eq_inl']

private abbrev Multi (A : Type) (n : ℕ) := TrivSqZeroExt A (Fin n → A)

private def eval (i : A →ₐ[R] T) (v : Fin n → T) :
    Multi A n →ₐ[R] DualNumber T where
  toFun x := ⟨i x.fst,∑ j, i (x.snd j) * v j⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [add_mul,Finset.sum_add_distrib]
  map_one' := by ext <;> simp
  map_mul' _ _ := by
    apply TrivSqZeroExt.ext
    · simp
    simp only [snd_mul, snd_mk, fst_mk, op_smul_eq_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add,map_mul,add_mul,
      Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  commutes' _ := by ext <;> simp [algebraMap_eq_inl']

private lemma hits_multi :
    HitsMax (fstHom R A (Fin n → A)) := by
  intro m hm
  let i := inlAlgHom R A (Fin n → A)
  refine ⟨m.comap i.toRingHom,inferInstance,?_⟩
  ext x
  change i x.fst ∈ m ↔ _
  have : i x.fst - x ∈ m := by
    apply hm.isPrime.mem_of_pow_mem (n := 2)
    have : (i x.fst - x)^2 = 0 := by ext <;> simp [sq,i]
    rw [this]
    exact zero_mem _
  exact ⟨fun h => by simpa using m.sub_mem h this, fun h => by simpa using m.add_mem this h⟩

variable [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K] {G : GS K}

namespace Frame

variable (F : Frame R G n) (H : Frame R G m)

instance : Nontrivial F.U := nontrivial_of_ne _ _ F.prime.ne_zero

open J

def dx (f : F.U →ₐ[R] A) (v : Fin n → A) : J R G (DualNumber A) :=
  J.map (F.axis.dual f v).choose F.x - J.map (inlAlgHom R A A) (J.map f F.x)

lemma dx_eq (f : F.U →ₐ[R] A) (v : Fin n → A) (D : F.U →ₐ[R] DualNumber A)
    (hD : (fstHom R A A).comp D = f) (hz : ∀ i, (D (F.z i)).snd = v i) :
    F.dx f v = J.map D F.x - J.map (inlAlgHom R A A) (J.map f F.x) := by
  have hh := (F.axis.dual f v).choose_spec
  rw [dx,F.axis.dual_ext (hh.1.trans hD.symm)
    (fun i => (hh.2 i).trans (hz i).symm)]

private lemma dx_push (i : A →ₐ[R] T) (f : F.U →ₐ[R] A) (v : Fin n → A) :
    J.map (push i) (F.dx f v) = F.dx (i.comp f) (i ∘ v) := by
  obtain ⟨D,hD,hv⟩ := F.axis.dual f v
  have : (push i).comp (inlAlgHom R A A) = (inlAlgHom R T T).comp i := by
    apply AlgHom.ext; intro a; ext <;> simp [push]
  rw [F.dx_eq _ _ D hD hv, F.dx_eq _ _ ((push i).comp D),map_sub,
    ← J.map_comp (push i) (inlAlgHom ..),this, J.map_comp,J.map_comp,J.map_comp]
  · change i.comp ((fstHom R A A).comp D) = _
    rw [hD]
  · exact fun j => congrArg i (hv j)

lemma dx_inj (ha : IsUnit (varpi R A)) (f : F.U →ₐ[R] A) :
    Function.Injective (F.dx f) := by
  intro v w he
  obtain ⟨D,hD,hv⟩ := F.axis.dual f v
  obtain ⟨E,hE,hw⟩ := F.axis.dual f w
  rw [F.dx_eq _ _ D hD hv,F.dx_eq _ _ E hE hw] at he
  have := F.opens.mono (unit_of_map (inlAlgHom R A A) ha) (sub_left_inj.mp he)
  subst E
  exact funext (fun j => (hv j).symm.trans (hw j))

def Transition (f : F.U →ₐ[R] A) (g : H.U →ₐ[R] A) (M : Matrix (Fin m) (Fin n) A) : Prop :=
  ∀ {T} [CommRing T] [Algebra R T] (i : A →ₐ[R] T) (v : Fin n → T),
    F.dx (i.comp f) v = H.dx (i.comp g) ((M.map i) *ᵥ v)

lemma exists_transition (ha : IsUnit (varpi R A)) (f : F.U →ₐ[R] A) (g : H.U →ₐ[R] A) :
    ∃ M, Transition F H f g M := by
  let q := fstHom R A (Fin n → A)
  let s := inlAlgHom R A (Fin n → A)
  obtain ⟨D,hD,hz⟩ := F.axis.lift (q := q) (tiny_fst ..) f
    (fun j => ⟨f (F.z j),fun k => if k = j then 1 else 0⟩) (fun _ => rfl)
  let y := J.map D F.x - J.map s (J.map f F.x) + J.map s (J.map g H.x)
  have qs z : J.map q (J.map s z) = (z : J R G A) := rfl
  have hy : J.map q y = J.map g H.x := by
    unfold y
    rw [map_add,map_sub,qs,qs,← J.map_comp,hD,sub_self,zero_add]
  obtain ⟨E,hE⟩ := H.opens.reflects (unit_of_map s ha) q hits_multi y ⟨g,hy.symm⟩
  have he : q.comp E = g := H.opens.mono ha (by rw [J.map_comp,hE,hy])
  refine ⟨Matrix.of (fun j => (E (H.z j)).snd),?_⟩
  intro T _ _ i v
  have hs : (eval i v).comp s = (inlAlgHom R T T).comp i := by
    apply AlgHom.ext; intro a; ext <;> simp [s,eval]
  rw [F.dx_eq _ _ ((eval i v).comp D),H.dx_eq _ _ ((eval i v).comp E)]
  · rw [J.map_comp,J.map_comp,J.map_comp,J.map_comp,hE]
    unfold y
    rw [map_add,map_sub,← J.map_comp (eval i v) s,← J.map_comp (eval i v) s,hs,
      J.map_comp,J.map_comp,add_sub_cancel_right]
  · change i.comp (q.comp E) = _; rw [he]
  · exact fun _ => rfl
  · change i.comp (q.comp D) = _; rw [hD]
  · intro j; simp [hz,eval,apply_ite i]

lemma Transition.eval {F : Frame R G n} {H : Frame R G m}
    {f : F.U →ₐ[R] A} {g : H.U →ₐ[R] A} {M} (h : Transition F H f g M) (v : Fin n → A) :
    F.dx f v = H.dx g (M *ᵥ v) :=
  h (.id _ _) v

lemma rank_le [Nontrivial A] (ha : IsUnit (varpi R A))
    (f : F.U →ₐ[R] A) (g : H.U →ₐ[R] A) : n ≤ m := by
  obtain ⟨M,hM⟩ := F.exists_transition H ha f g
  have : Function.Injective M.mulVecLin :=
    fun v w he => F.dx_inj ha f ((hM.eval v).trans ((congrArg (H.dx g) he).trans
      (hM.eval w).symm))
  exact StrongRankCondition.le_of_fin_injective M.mulVecLin this

lemma Transition.det_unit {F H : Frame R G n}
    {f : F.U →ₐ[R] A} {g : H.U →ₐ[R] A} {M} (h : Transition F H f g M)
    (ha : IsUnit (varpi R A)) : IsUnit M.det := by
  obtain ⟨N,hN⟩ := H.exists_transition F ha g f
  have : M*N = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
    exact H.dx_inj ha g (by rw [← h.eval,← hN.eval])
  exact isUnit_iff_exists_inv.mpr ⟨N.det,by rw [← Matrix.det_mul,this,Matrix.det_one]⟩

structure Ref (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] (G : GS K) (n : ℕ) where
  frame : Frame R G n
  s : frame.U →ₐ[R] R

namespace Ref

variable (L : Ref R G n)

variable (A) in
def atRing : L.frame.U →ₐ[R] A := (alg R R A).comp L.s

lemma at_comp (i : A →ₐ[R] T) : i.comp (L.atRing A) = L.atRing T :=
  AlgHom.ext (fun a => i.commutes (L.s a))

include L in
lemma rank_eq (H : Frame R G m) : n = m := by
  have := (toFF_injective (R := R) (A := H.U)).nontrivial
  exact le_antisymm (L.frame.rank_le H unit_ff (L.atRing _) (toFF R H.U))
    (H.rank_le L.frame unit_ff (toFF R H.U) (L.atRing _))

end Ref

variable (L : Ref R G n)

def jac : Matrix (Fin n) (Fin n) (FF R F.U) :=
  (F.exists_transition L.frame unit_ff (toFF R F.U) (L.atRing _)).choose

lemma jac_trans : Transition F L.frame (toFF R F.U) (L.atRing _) (F.jac L) :=
  (F.exists_transition L.frame unit_ff _ _).choose_spec

def det : (FF R F.U)ˣ :=
  (Transition.det_unit (F.jac_trans L) unit_ff).unit

/-- Order of the frame w.r.t. reference frame. -/
def order : ℤ := (FF.factor (fun _ => F.prime) (F.det L)).choose

private def mat (f : F.U →ₐ[R] C) : Matrix (Fin n) (Fin n) (FF R C) :=
  (F.jac L).map (FF.map f)

private lemma mat_dx (f : F.U →ₐ[R] C) (v : Fin n → C) :
    J.map (push (toFF R C)) (F.dx f v) =
      L.frame.dx (L.atRing _) (F.mat L f *ᵥ (toFF R C ∘ v)) := by
  have : (FF.map f).comp (toFF R F.U) = (toFF R C).comp f :=
    AlgHom.ext (FF.map_toFF f)
  rw [dx_push,← this,F.jac_trans L (FF.map f),L.at_comp]
  rfl

private lemma mat_det (f : F.U →ₐ[R] C) :
    ∃ u : Cˣ, (F.mat L f).det = toFF R C (u : C) *
      ((FF.scale R C ^ F.order L : (FF R C)ˣ) : FF R C) := by
  obtain ⟨u,hu⟩ : ∃ u, F.det L = FF.integral R F.U u * FF.scale R F.U ^ F.order L :=
    (FF.factor (fun _ => F.prime) (F.det L)).choose_spec
  refine ⟨Units.map f u, ?_⟩
  have h : (F.mat L f).det = (FF.mapUnit R f (F.det L) : FF R C) :=
    ((FF.map f).map_det _).symm
  rw [h,hu,map_mul,FF.map_integral,map_zpow,FF.map_scale]
  rfl

private lemma compare_det (V : Frame R G n) [Module.IsTorsionFree R C]
    (hc : ¬ IsUnit (varpi R C)) (ho : F.order L ≤ V.order L)
    {f : F.U →ₐ[R] C} {g : V.U →ₐ[R] C} (D : Matrix (Fin n) (Fin n) C)
    (hD : ∀ i, F.dx f (Pi.single i 1) = V.dx g (D.col i)) :
    F.order L = V.order L ∧ IsUnit D.det := by
  have he : F.mat L f = V.mat L g * D.map (toFF R C) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    apply L.frame.dx_inj unit_ff (L.atRing _)
    have : toFF R C ∘ Pi.single i 1 = Pi.single i 1 := by
      funext j; simp [Pi.single_apply]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single (D.map _), MulOpposite.op_one, one_smul]
    change _ = L.frame.dx _ (_ *ᵥ (toFF R C ∘ D.col i))
    rw [← this,← mat_dx, ← mat_dx,hD]
  obtain ⟨k,hk⟩ : ∃ k : ℕ, V.order L = F.order L + k := ⟨(V.order L - F.order L).toNat,by omega⟩
  obtain ⟨u,hu⟩ := F.mat_det L f
  obtain ⟨v,hv⟩ := V.mat_det L g
  have hd : toFF R C D.det = (D.map (toFF R C)).det := (toFF R C).map_det D
  rw [he, Matrix.det_mul, ← hd, hv,hk,zpow_add,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val] at hu
  have : (u : C) = varpi R C ^ k * (v : C) * D.det := by
    apply toFF_injective (R := R)
    apply (FF.scale R C ^ F.order L).isUnit.mul_left_inj.mp
    rw [← hu,map_mul,map_mul,map_pow,show (FF.scale R C : FF R C) = toFF R C (varpi R C) from rfl]
    ring
  have hi := this ▸ u.isUnit
  refine ⟨?_,isUnit_of_mul_isUnit_right hi⟩
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ'] at hi
    exact (hc (isUnit_of_mul_isUnit_left
      (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hi)))).elim

/-- Compare orders under a transition. Given maps into a common ring C
identifying frames up to translation from B, if the first map comes from
a formally smooth map over B then order does not increase; equality
implies the second map has the same property. -/
lemma compare (V : Frame R G n)
    [Algebra B C] [IsScalarTower R B C] [Algebra.FormallySmooth B C]
    [Module.IsTorsionFree R C] (hc : ¬ IsUnit (varpi R C))
    (ho : F.order L ≤ V.order L)
    (f : F.U →ₐ[R] C) (hf : Twin (alg R B C) f)
    (g : V.U →ₐ[R] C) (y : J R G B)
    (he : J.map g V.x = J.map (alg R B C) y + J.map f F.x) :
    F.order L = V.order L ∧ Twin (alg R B C) g := by
  choose d l hd hb heq hz using fun i => F.axis.dual_data hf (Pi.single i 1)
  let D := Matrix.of (fun i j => l j (g (V.z i)))
  have hD i : F.dx f (Pi.single i 1) = V.dx g (D.col i) := by
    rw [F.dx_eq _ _ ((d i).comp f), V.dx_eq _ _ ((d i).comp g)]
    · rw [J.map_comp,J.map_comp,he,map_add,map_add,← J.map_comp (d i) (alg R B C),
        hb,J.map_comp,add_sub_add_left_eq_sub]
    · rw [← AlgHom.comp_assoc,hd,AlgHom.id_comp]
    · exact fun _ => heq _ _
    · rw [← AlgHom.comp_assoc,hd,AlgHom.id_comp]
    · exact fun _ => (heq i _).trans (hz i _)
  obtain ⟨h,hu⟩ := F.compare_det L V hc ho D hD
  exact ⟨h,V.axis.twin_matrix g l D (fun _ _ => rfl) hu⟩

end Frame

open IsLocalRing

omit [Algebra R A] in
private lemma prime_shrink [IsNoetherianRing A] (I p : Ideal A) [p.IsPrime]
    (h : (I.map (algebraMap A (Localization.AtPrime p))).IsPrime) :
    ∃ a ∉ p, (I.map (algebraMap A (Localization.Away a))).IsPrime := by
  classical
  let f := algebraMap A (Localization.AtPrime p)
  let P := (I.map f).comap f
  have : P.IsPrime := Ideal.IsPrime.comap f
  obtain ⟨s,hs⟩ := isNoetherian_def.mp inferInstance P
  change Ideal.span _ = _ at hs
  have hx (x : s) : ∃ m ∈ p.primeCompl, m * x.val ∈ I := by
    have : x.val ∈ P := hs ▸ Ideal.subset_span x.2
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl
      (Localization.AtPrime p) I _).mp this
  choose m hm he using hx
  let a := ∏ x, m x
  have ha : a ∈ p.primeCompl := prod_mem (fun x _ => hm x)
  have hn : a ∉ P :=
    (I.map f).notMem_of_isUnit (IsLocalization.map_units _ (⟨a,ha⟩ : p.primeCompl))
  refine ⟨a,ha,?_⟩
  let g := algebraMap A (Localization.Away a)
  have hv : I.map g = P.map g := by
    refine le_antisymm (Ideal.map_mono Ideal.le_comap_map)
      (Ideal.map_le_iff_le_comap.mpr ?_)
    rw [← hs]
    refine Ideal.span_le.mpr (fun x hx => ?_)
    show g x ∈ I.map g
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a) _ _ _).mpr
    exact ⟨a,Submonoid.mem_powers _,I.mem_of_dvd
      (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨x,hx⟩ : ↥s))) dvd_rfl) (he ⟨x,hx⟩)⟩
  rw [hv]
  exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) _ _ this
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hn)

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma extend_away (f : A →ₐ[R] B) (a : A) (h : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[R] B, g.comp (alg R A _) = f := by
  have hu (x : Submonoid.powers a) : IsUnit (f x) := by
    obtain ⟨_,n,rfl⟩ := x
    change IsUnit (f (a^n))
    rw [map_pow]; exact h.pow _
  exact ⟨IsLocalization.liftAlgHom hu,AlgHom.ext
    (IsLocalization.lift_eq (S := Localization.Away a) hu)⟩

private lemma frame_of_standard [IsLocalRing T] [Algebra.IsStandardSmooth R A]
    (ht : ¬ IsUnit (varpi R T))
    (x : J R G T) (w : J R G A) (hw : w.Open) (hx : x.Fits w) :
    ∃ (n : ℕ) (F : Frame R G n), x.Fits F.x := by
  obtain ⟨f,rfl⟩ := hx
  obtain ⟨n,z,hz⟩ := Axis.exists_axis R A
  have := Algebra.EssFiniteType.isNoetherianRing R A
  have hp := prime_varpi_at R A (center f) (fun h => (varpi_at_unit_iff _).mp h
    ((mem_center _ _).mpr (by rw [map_varpi]; exact ht)))
  obtain ⟨a,ha,hp⟩ := prime_shrink (Ideal.span {varpi R A}) (center f) (by
    rw [Ideal.map_span, Set.image_singleton, algebraMap_varpi, Ideal.span_singleton_prime hp.ne_zero]
    exact hp)
  obtain ⟨g,hg⟩ := extend_away f a (not_not.mp ha)
  let L := Localization.Away a
  have : Algebra.Smooth A L := .of_isLocalization_Away a
  have : Algebra.Smooth R L := .comp R A L
  have : Nontrivial L := g.toRingHom.domain_nontrivial
  rw [Ideal.map_span, Set.image_singleton, algebraMap_varpi,
    Ideal.span_singleton_prime (regular_varpi R L).ne_zero] at hp
  refine ⟨n,⟨L,inferInstance,hp,_,hz.extend (fe_loc (Submonoid.powers a)),
    w.extend L,hw.localize (Submonoid.powers a)⟩,g,?_⟩
  change J.map (g.comp (alg R A L)) w = _
  rw [hg]

variable [IsDomain T] [ValuationRing T] [Module.IsTorsionFree R T]

omit [ValuationRing T] in
lemma ff_domain : IsDomain (FF R T) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (varpi R T)) _
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp (regular_varpi R T)))

omit [IsDomain R] [IsDiscreteValuationRing R] [Module.IsTorsionFree R T] in
lemma ff_val [IsDomain (FF R T)] : ValuationRing (FF R T) := by
  suffices PreValuationRing (FF R T) from {}
  constructor
  intro x y
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (den R T) ![x,y]
  obtain ⟨u,hu⟩ := hb 0
  obtain ⟨v,hv⟩ := hb 1
  simp only [Algebra.smul_def,Matrix.cons_val_zero,Matrix.cons_val_one] at hu hv
  have : algebraMap T (FF R T) (b : T) ≠ 0 :=
    (IsLocalization.map_units _ b).ne_zero
  suffices x ∣ y ∨ y ∣ x by
    rcases this with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact ⟨_,.inl rfl⟩
    · exact ⟨_,.inr rfl⟩
  rw [← mul_dvd_mul_iff_left this,← mul_dvd_mul_iff_left this (b := y),← hu,← hv]
  exact (ValuationRing.dvd_total u v).imp (map_dvd _) (map_dvd _)

variable [IsFractionRing R K] [PerfectField (ResidueField R)]
    [AlgebraicGeometry.Smooth G.space.scheme.hom]

/-- Every valuation probe (at uniformizer π) fits a frame. -/
lemma exists_frame (hm : maximalIdeal T = Ideal.span {varpi R T}) (x : J R G T) :
    ∃ (n : ℕ) (F : Frame R G n), x.Fits F.x := by
  have : IsDomain (FF R T) := ff_domain
  have : ValuationRing (FF R T) := ff_val
  obtain ⟨W,_,_,w,_,hw,f,hf⟩ := smoothen hm x
  obtain ⟨a,ha,h⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R (center f)
  obtain ⟨g,rfl⟩ := extend_away f a (not_not.mp ha)
  have ht : varpi R T ∈ maximalIdeal T := hm.ge (Ideal.mem_span_singleton_self _)
  exact frame_of_standard ht x (w.extend (Localization.Away a))
    (hw.localize (Submonoid.powers a)) ⟨g,hf⟩

variable (R G) in
lemma exists_reference : ∃ n, Nonempty (Frame.Ref R G n) := by
  have hm : maximalIdeal R = Ideal.span {varpi R R} := (irreducible_uniformizer R).maximalIdeal_eq
  obtain ⟨n,F,s,-⟩ := exists_frame hm (0 : J R G R)
  exact ⟨_,⟨⟨F,s⟩⟩⟩

lemma Frame.Ref.smoothen (L : Frame.Ref R G n)
    (hm : maximalIdeal T = Ideal.span {varpi R T}) (x : J R G T) :
    ∃ F : Frame R G n, x.Fits F.x := by
  obtain ⟨m,F,h⟩ := exists_frame hm x
  cases L.rank_eq F
  exact ⟨F,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

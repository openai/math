module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteGroupsQuotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AffineGroupsCharacter

/-!
# Simple quotients over algebraically closed fields
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section
noncomputable section
open CategoryTheory

namespace BSD.Common.GS

variable {k : Type} [Field k] {G : GS k} [G.FiniteFree]

lemma finite_pts : Finite (G.pts k) :=
  Finite.of_equiv _ (G.ptsEquiv k).symm

private lemma nil_of_vanishes {A : Type} [CommRing A] [Algebra k A]
    [Module.Finite k A] [IsAlgClosed k] (x : A)
    (h : ∀ i : A →ₐ[k] k, i x = 0) :
    IsNilpotent x := by
  have := IsArtinianRing.of_finite k A
  rw [nilpotent_iff_mem_prime]
  intro P hP
  let := Ideal.Quotient.field P
  let i : (A ⧸ P) →ₐ[k] k := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply i.injective
  rw [map_zero]
  exact h (i.comp (Ideal.Quotient.mkₐ _ P))

private lemma survives {X : Type*} {o : X} (f : X → X)
    (x : X) (hx : x ≠ o) (n : ℕ) (hn : f^[n] x = o) :
    ∃ y, y ≠ o ∧ f y = o := by
  induction n with
  | zero => exact (hx hn).elim
  | succ n ih =>
    by_cases h : f^[n] x = o
    · exact ih h
    · exact ⟨_,h,by rwa [Function.iterate_succ_apply'] at hn⟩

variable (p : Nat.Primes) [CharP k p.val]

private def QuotExists (G : GS k) :=
  ∃ Q : GS k, Simple p Q ∧ ∃ i : G ⟶ Q, i ≠ 0

omit [G.FiniteFree] in
private lemma quot_of_ker {X Y : GS k} (f : X ⟶ Y) (hs : Simple p (ker f))
    (u : G ⟶ X) (hu : u ≠ 0) (h : u ≫ f = 0) : QuotExists p G :=
  ⟨_,hs,kerLift u h,fun e => hu (by rw [← kerLift_ι u h,e]; simp)⟩

omit [G.FiniteFree] in
private lemma quot_mult (u : G ⟶ Gm k) (hu : u ≠ 0) (n : ℕ)
    (hk : p.val^n • 𝟙 G = 0) : QuotExists p G := by
  have ht (m : ℕ) :
      (fun v : G ⟶ Gm k => p.val • v)^[m] u = (p.val^m • 𝟙 G) ≫ u := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]; simp
  obtain ⟨v,hv,e⟩ := survives _ u hu n (show _ from (ht n).trans (by rw [hk]; simp))
  exact quot_of_ker p (p.val • 𝟙 _) (.inr (.inr rfl)) v hv (by simpa using e)

private lemma quot_nil [IsAlgClosed k] (u : G ⟶ Ga k) (hu : u ≠ 0)
    (h : ∀ x, u.app (algebraMap k k) x = 0) : QuotExists p G := by
  let a : G.Func := u.app _ G.gpt
  have : IsNilpotent a := by
    apply nil_of_vanishes (k := k)
    intro i
    exact (u.naturality _ i.comp_algebraMap G.gpt).symm.trans (h _)
  obtain ⟨n,hn⟩ := this
  let t (v : G ⟶ Ga k) := v ≫ addFrob p k
  have ht (m : ℕ) : ((t^[m] u).app _ G.gpt : G.Func) = a^(p.val^m) := by
    induction m with
    | zero => simp [a]
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
      rfl
  have h0 : (t^[n] u).app _ G.gpt = 0 := (ht n).trans
    (pow_eq_zero_of_le (Nat.lt_pow_self p.property.one_lt).le hn)
  have h0' : t^[n] u = 0 := by
    ext S _ b x
    rw [← G.map_eval_gpt x, NatHom.naturality, h0, map_zero]
    rfl
  obtain ⟨v,hv,e⟩ := survives t u hu n h0'
  exact quot_of_ker p _ (.inl rfl) v hv e

private def gaScale (c : k) : Ga k ⟶ Ga k where
  app {S} _ a :=
    { toFun := fun x => a c * (x : S)
      map_zero' := mul_zero _
      map_add' := fun _ _ => mul_add .. }
  naturality := by
    intro S T _ _ a b i w x
    subst b
    exact (map_mul i _ _).symm

private lemma quot_add [IsAlgClosed k] (u : G ⟶ Ga k) (hu : u ≠ 0) :
    QuotExists p G := by
  let a := algebraMap k k
  let size (v : G ⟶ Ga k) := (Set.range (v.app a)).ncard
  obtain ⟨v,hv,min⟩ := WellFounded.has_min
    (measure size).wf {v | v ≠ 0} ⟨u,hu⟩
  by_cases h : ∀ x, v.app a x = 0
  · exact quot_nil p v hv h
  obtain ⟨x,hx⟩ := not_forall.mp h
  let s := gaScale (k := k) (v.app a x : k)⁻¹
  let f := addFrob p k - 𝟙 _
  have hs : (s.app a (v.app a x) : k) = 1 :=
    inv_mul_cancel₀ hx
  apply quot_of_ker p f (.inr (.inl rfl)) (v ≫ s)
  · intro hz
    have : (s.app a (v.app a x) : k) = 0 := congr($(hz).app a x)
    exact zero_ne_one (this.symm.trans hs)
  · rw [Category.assoc]
    by_contra h
    let q := s ≫ f
    have hle : size v ≤ size (v ≫ q) := le_of_not_gt (min _ h)
    have : Finite (G.pt a) := finite_pts
    have inj : Set.InjOn (q.app a) (Set.range (v.app a)) := by
      apply (Set.ncard_image_iff (Set.finite_range _)).mp
      refine le_antisymm (Set.ncard_image_le (Set.finite_range _)) ?_
      rw [← Set.range_comp]
      exact hle
    apply hx
    apply inj ⟨_,rfl⟩ ⟨0,map_zero _⟩
    rw [map_zero]
    change (s.app a (v.app a x) : k)^p.val - s.app a (v.app a x) = (0 : k)
    rw [hs, one_pow, sub_self]

lemma exists_simple_epi (G : GS k) [G.FiniteFree] [IsAlgClosed k]
    (n : ℕ) (hk : p.val^n • 𝟙 G = 0) (h : 1 < G.finOrder) :
    ∃ Q : GS k, Simple p Q ∧ ∃ f : G ⟶ Q, FpqcEpi f := by
  have hd : 𝟙 G ≠ 0 := by
    intro hz
    rw [finOrder_eq (((Limits.IsZero.iff_id_eq_zero _).mpr hz).iso
      (isZero_trivial k)), finOrder_trivial] at h
    exact lt_irrefl _ h
  have hq : QuotExists p G := by
    rcases exists_character G hd with ⟨u,hu⟩ | ⟨u,hu⟩
    · exact quot_add p u hu
    · exact quot_mult p u hu n hk
  obtain ⟨Q,s,f,hf⟩ := hq
  have := s.finiteFree
  exact ⟨Q,s,f,fpqc_of_prime_order f (s.finOrder.symm ▸ p.property) hf⟩

lemma killed_of_mono {R : Type} [CommRing R] {H G : GS R}
    (f : H ⟶ G) [Mono f] {n : ℕ} (h : n • 𝟙 G = 0) : n • 𝟙 H = 0 := by
  rw [← cancel_mono f]
  simpa using congrArg (f ≫ ·) h

lemma killed_of_epi {R : Type} [CommRing R] {H G : GS R}
    (f : G ⟶ H) [Epi f] {n : ℕ} (h : n • 𝟙 G = 0) : n • 𝟙 H = 0 := by
  rw [← cancel_epi f]
  simpa using congrArg (· ≫ f) h

lemma killed_bc {R S : Type} [CommRing R] [CommRing S] {G : GS R}
    {n : ℕ} (h : n • 𝟙 G = 0) (a : R →+* S) : n • 𝟙 (G.bc a) = 0 :=
  hom_ext fun b x => congr($(h).app (b.comp a) x)

/-- Devissage by the kernel of a simple quotient. -/
lemma simple_induction [IsAlgClosed k] (n : ℕ) (P : GS k → Prop)
    (zero : ∀ G : GS k, Limits.IsZero G → P G)
    (step : ∀ (G Q : GS k) [G.FiniteFree] (f : G ⟶ Q), FpqcEpi f → Simple p Q →
      p.val^n • 𝟙 G = 0 → P (ker f) → P G)
    (G : GS k) [hg : G.FiniteFree] (hk : p.val^n • 𝟙 G = 0) : P G := by
  induction G using (measure finOrder).wf.induction generalizing hg with
  | h G ih =>
    rcases le_or_gt G.finOrder 1 with h|h
    · exact zero G (isZero_of_finOrder_le h)
    obtain ⟨Q,s,f,hf⟩ := exists_simple_epi p G n hk h
    have := s.finiteFree
    have hlt : (ker f).finOrder < G.finOrder := by
      rw [← (FpqcExact.ker hf).finOrder, s.finOrder]
      exact lt_mul_of_one_lt_right (ker f).finOrder_pos p.property.one_lt
    exact step G Q f hf s hk (ih (ker f) hlt (killed_of_mono (kerι f) hk))

private lemma pow_ac [IsAlgClosed k] (n : ℕ) (hk : p.val^n • 𝟙 G = 0) :
    ∃ r : ℕ, G.finOrder = p.val ^ r := by
  refine simple_induction p n (fun G => ∃ r : ℕ, G.finOrder = p.val ^ r) ?_ ?_ G hk
  · intro G hz
    exact ⟨0,by rw [finOrder_eq (hz.iso (isZero_trivial k)), finOrder_trivial,pow_zero]⟩
  · rintro G Q _ f hf s _ ⟨r,hr⟩
    have := s.finiteFree
    exact ⟨r+1,by rw [← (FpqcExact.ker hf).finOrder, s.finOrder,hr,pow_succ]⟩

lemma finOrder_prime_pow (n : ℕ) (hk : p.val^n • 𝟙 G = 0) :
    ∃ r : ℕ, G.finOrder = p.val ^ r := by
  let a := algebraMap k (AlgebraicClosure k)
  have := (a.charP_iff a.injective p.val).mp inferInstance
  rw [← G.finOrder_bc a]
  exact pow_ac p n (killed_bc hk a)

end BSD.Common.GS

end
end

/-! # Obtaining sections via liftable finite-free extensions -/

public section
noncomputable section
open CategoryTheory Module
open scoped TensorProduct

namespace BSD.Common.GS

variable {k : Type} [Field k] {G H K : GS k}

/-- Points over S lift after replacing S by S ⊗[R] T, for T finite-free
faithfully flat over any given ring R surjecting onto S. -/
@[expose] def LiftsFree (f : G ⟶ H) : Prop :=
  ∀ (R : Type) [CommRing R] {S} [CommRing S] [Algebra R S]
    (_ : Function.Surjective (algebraMap R S))
    (a : k →+* S) (y : H.pt a),
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T),
      Module.Finite R T ∧ Module.Free R T ∧ FaithfullyFlat R T ∧
      ∃ x : G.pt ((algebraMap S (S ⊗[R] T)).comp a),
        f.app _ x = H.map (algebraMap S _) rfl y

lemma LiftsFree.comp {f : G ⟶ H} {g : H ⟶ K} (hf : LiftsFree f) (hg : LiftsFree g) :
    LiftsFree (f ≫ g) := by
  intro R _ S _ _ h a z
  obtain ⟨T,_,_,_,_,_,y,hy⟩ := hg R h a z
  let : Algebra T (S ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨U,_,_,_,_,_,x,hx⟩ := hf T
    (S := S ⊗[R] T) (Algebra.TensorProduct.includeRight_surjective T h) _ y
  let := ((algebraMap T U).comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T U := .of_algebraMap_eq' rfl
  refine ⟨U,inferInstance,inferInstance, .trans T _, .trans (S := T), .trans R T U, ?_⟩
  have sq := (CommRingCat.isPushout_tensorProduct R S T).paste_vert
    (CommRingCat.isPushout_tensorProduct T (S ⊗[R] T) U)
  obtain ⟨d,hd,_⟩ := sq.exists_desc _ _ (CommRingCat.isPushout_tensorProduct R S U).w
  have hd : d.hom.comp ((algebraMap (S ⊗[R] T) ((S ⊗[R] T) ⊗[T] U)).comp
      (algebraMap S (S ⊗[R] T))) = algebraMap S (S ⊗[R] U) :=
    congrArg CommRingCat.Hom.hom hd
  refine ⟨G.map d.hom (show _ from congrArg (·.comp a) hd) x, ?_⟩
  rw [comp_app, f.naturality, hx, g.naturality, g.naturality, hy,
    K.map_map (algebraMap S _) rfl, K.map_map]
  exact K.map_congr hd z

open Polynomial in
private lemma free_root {A R S : Type} [CommRing A] [CommRing R] [CommRing S] [Algebra R S]
    (p : A[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    (h : Function.Surjective (algebraMap R S)) (a : A →+* S) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T),
      Module.Finite R T ∧ Module.Free R T ∧ FaithfullyFlat R T ∧
      ∃ x : S ⊗[R] T, p.eval₂ ((algebraMap S _).comp a) x = 0 := by
  cases subsingleton_or_nontrivial S
  · exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      0,Subsingleton.elim _ _⟩
  obtain ⟨q,hq,hqd,hqm⟩ := lifts_and_natDegree_eq_and_monic
    (f := algebraMap R S) ((p.map a).lifts_iff_coeff_lifts.mpr (fun _ => h _))
    (hp.map a)
  let b := AdjoinRoot.powerBasis' hqm
  have := Module.Free.of_basis b.basis
  have := (algebraMap R S).domain_nontrivial
  have := b.finite
  have ht : 0 < finrank R (AdjoinRoot q) := by
    rw [b.finrank]
    change 0 < q.natDegree
    rwa [hqd,hp.natDegree_map]
  have := (finrank_pos_iff_of_free _ _).mp ht
  let i : AdjoinRoot q →+* S ⊗[R] AdjoinRoot q :=
    Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨_,inferInstance,inferInstance,b.finite,inferInstance,inferInstance,
    i (AdjoinRoot.root q),?_⟩
  have hi : (algebraMap S (S ⊗[R] AdjoinRoot q)).comp (algebraMap R S) =
      i.comp (AdjoinRoot.of q) :=
    congrArg CommRingCat.Hom.hom (CommRingCat.isPushout_tensorProduct R S (AdjoinRoot q)).w
  rw [← eval₂_map, ← hq, eval₂_map, hi, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

variable [IsAlgClosed k]

lemma liftsFree_of_powerBasis [G.FiniteFree] [H.FiniteFree]
    (f : G ⟶ H) (hf : FpqcEpi f) (b : PowerBasis k (ker f).Func) :
    LiftsFree f := by
  intro R _ S _ _ h a y
  let := f.pullAlgebra
  obtain ⟨p⟩ := pull_pow f (pull_injective_of_fpqc f hf) b
  have : Nontrivial G.Func := (G.eval (0 : G.pts k)).domain_nontrivial
  obtain ⟨T,_,_,hfin,hfr,hff,r,hr⟩ := free_root _ (minpoly.monic p.isIntegral_gen)
    (minpoly.natDegree_pos p.isIntegral_gen) h (H.eval y)
  let i := algebraMap S (S ⊗[R] T)
  let := (i.comp (H.eval y)).toAlgebra
  let l := (p.lift r hr).toRingHom
  have hl : l.comp f.pullFun = i.comp (H.eval y) := (p.lift r hr).comp_algebraMap
  have w : l.comp (algebraMap k _) = i.comp a := by
    rw [← f.pullFun.comp_algebraMap, ← RingHom.comp_assoc, hl, RingHom.comp_assoc, eval_over]
  refine ⟨T,inferInstance,inferInstance,hfin,hfr,hff,G.map l w G.gpt, ?_⟩
  apply H.eval_injective
  change _ = H.eval (H.map i _ y)
  ext z
  rw [← eval_pullFun, eval_map, eval_gpt, eval_map]
  exact DFunLike.congr_fun hl z

variable [G.FiniteFree] [H.FiniteFree]

lemma FpqcExact.liftsFree_of_pow {i : K ⟶ G} {f : G ⟶ H}
    (h : FpqcExact i f) (b : PowerBasis k K.Func) : LiftsFree f :=
  liftsFree_of_powerBasis f h.fpqcEpi
    (b.map (Sch.funcEquiv ((forgetSpace k).mapIso h.kerIso.symm)))

omit [IsAlgClosed k] in
private lemma pow_zero (hz : Limits.IsZero K) : Nonempty (PowerBasis k K.Func) := by
  let b : PowerBasis k k :=
    { gen := 1
      dim := 1
      basis := Basis.singleton (Fin 1) k
      basis_eq_pow := by simp }
  let e := (forgetSpace k).mapIso (hz.iso (isZero_trivial k))
  exact ⟨(b.map (Sch.trivial_univ k).algEquiv.symm).map (Sch.funcEquiv e)⟩

lemma liftsFree_p_kernel (p : Nat.Primes) [CharP k p.val] (n : ℕ)
    (f : G ⟶ H) (hf : FpqcEpi f) (hk : p.val^n • 𝟙 (ker f) = 0) :
    LiftsFree f := by
  refine simple_induction p n (fun K =>
    ∀ {G H : GS k} [G.FiniteFree] [H.FiniteFree]
      {i : K ⟶ G} {f : G ⟶ H}, FpqcExact i f → LiftsFree f)
    ?_ ?_ _ hk (FpqcExact.ker hf)
  · intro K hz G H _ _ i f h
    exact h.liftsFree_of_pow (pow_zero hz).some
  · intro K Q _ q hq s _ ih G H _ _ i f h
    have := s.finiteFree
    obtain ⟨Y,_,u,j,v,hu,hv,_,e⟩ := h.push_kernel q hq
    rw [← e]
    exact (ih hu).comp (hv.liftsFree_of_pow s.powerBasis.some)

end BSD.Common.GS

end
end
end OAI.NumberTheory.BirchSwinnertonDyer

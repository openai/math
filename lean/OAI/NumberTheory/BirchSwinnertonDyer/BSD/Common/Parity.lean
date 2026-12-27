module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.CasselsPairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ReducedComponent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-!
# Alternating pairings and parity consequences of Cassels–Tate

Working primary part by primary part; assuming only primary finiteness
where needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function _root_.CategoryTheory CategoryTheory

/-- Two copies of a group. -/
def Double (G : Type) [AddCommGroup G] : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M), Nonempty (G ≃+ M × M)

namespace Double

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

lemma card_square (h : Double G) : IsSquare (Nat.card G) := by
  obtain ⟨M, i, ⟨e⟩⟩ := h
  exact ⟨Nat.card M, (Nat.card_congr e.toEquiv).trans (Nat.card_prod _ _)⟩

lemma congr (h : Double G) (e : G ≃+ H) : Double H :=
  let ⟨M, i, ⟨f⟩⟩ := h
  ⟨M, i, ⟨e.symm.trans f⟩⟩

lemma prod (h : Double G) (k : Double H) : Double (G × H) := by
  obtain ⟨M, i, ⟨e⟩⟩ := h
  obtain ⟨N, j, ⟨f⟩⟩ := k
  refine ⟨M × N, inferInstance, ⟨(e.prodCongr f).trans ?_⟩⟩
  exact AddEquiv.prodProdProdComm M M N N

lemma subsingleton [IsAddCyclic G] (h : Double G) : Subsingleton G := by
  obtain ⟨M, i, ⟨e⟩⟩ := h
  have := e.isAddCyclic.mp inferInstance
  obtain ⟨⟨x,y⟩,h⟩ := IsAddCyclic.exists_generator (α := M × M)
  obtain ⟨b,hb⟩ := h (0,x)
  have (z : M) : z = 0 := by
    obtain ⟨a,ha⟩ := h (z,0)
    calc z = a • x := (congrArg Prod.fst ha).symm
         _ = 0 := by
           rw [← show b • y = x from congrArg Prod.snd hb, smul_comm,
               show a • y = 0 from congrArg Prod.snd ha, smul_zero]
  have : Subsingleton M := ⟨fun x y => (this x).trans (this y).symm⟩
  exact ⟨fun _ _ => e.injective (Subsingleton.elim ..)⟩

private def torsEq (e : G ≃+ H) (n : ℕ) : ntors G n ≃+ ntors H n where
  __ := ntors.map n e.toAddMonoidHom
  invFun := ntors.map n e.symm.toAddMonoidHom
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

lemma of_subsingleton [Subsingleton G] : Double G :=
  ⟨G, inferInstance,
    ⟨{ toFun := fun _ => 0
       invFun := fun _ => 0
       left_inv := fun _ => Subsingleton.elim ..
       right_inv := fun _ => Subsingleton.elim ..
       map_add' := fun _ _ => Subsingleton.elim .. }⟩⟩

lemma tors (h : Double G) (n : ℕ) : Double (ntors G n) := by
  obtain ⟨M, i, ⟨e⟩⟩ := h
  refine ⟨ntors M n, inferInstance, ⟨(torsEq e n).trans ?_⟩⟩
  exact
    { toFun := fun x =>
        (⟨_,congrArg Prod.fst (ntors.smul_val x)⟩, ⟨_,congrArg Prod.snd (ntors.smul_val x)⟩)
      invFun := fun (x,y) => ⟨(x.val,y.val), Prod.ext x.prop y.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

lemma tors_pow {p : Nat.Primes} (h : Double (PPrimary.part G p)) (k : ℕ) :
    Double (ntors G (p.val^k)) := by
  refine (h.tors (p.val^k)).congr ?_
  exact
    { __ := ntors.map _ (PPrimary.part G p).subtype
      invFun := fun x => ⟨⟨x.val,k,x.prop⟩, Subtype.ext x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable [Finite G]

open QModZ AddSubgroup

private lemma pair (b : G →+ G →+ QModZ) (h : ∀ y, (∀ x, b x y = 0) → y = 0)
    [Nontrivial G] :
    ∃ (n : ℕ) (x y : G), 1 < n ∧ addOrderOf x = n ∧ addOrderOf y = n ∧
      b x y = generator n := by
  obtain ⟨y,hy⟩ := Finite.exists_max addOrderOf (α := G)
  let n := addOrderOf y
  have hn : 1 < n := by
    obtain ⟨z,hz⟩ := exists_ne (0:G)
    refine lt_of_lt_of_le ?_ (hy z)
    have : addOrderOf z ≠ 1 := fun e => hz (by simpa [e] using addOrderOf_nsmul_eq_zero z)
    have := addOrderOf_pos z; omega
  have : NeZero n := ⟨by omega⟩
  let f : G →+ torsion n := AddMonoidHom.mk' (fun x => ⟨b x y, mem_torsion.mpr (by
    rw [← map_nsmul, show n • y = 0 from addOrderOf_nsmul_eq_zero _, map_zero])⟩)
      (fun x z => Subtype.ext (DFunLike.congr_fun (map_add b x z) y))

  have hn' : n ∣ Nat.card f.range := addOrderOf_dvd_iff_nsmul_eq_zero.mpr <|
    h _ fun x => (map_nsmul ..).trans (congrArg (fun z : f.range => z.val.val)
      (KilledBy.card f.range (f.rangeRestrict x)))
  have hb : Bijective f.range.subtype := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨f.range.subtype_injective, le_antisymm
      (Nat.card_le_card_of_injective _ f.range.subtype_injective) ?_⟩
    rw [card_torsion]
    exact Nat.le_of_dvd Nat.card_pos hn'
  have hm : generator n ∈ torsion n := by rw [torsion_eq]; exact mem_zmultiples _
  obtain ⟨⟨_,x,rfl⟩,hx⟩ := hb.2 ⟨_,hm⟩
  have hx' : b x y = generator n := congrArg Subtype.val hx
  refine ⟨n,x,y,hn, le_antisymm (hy x) (Nat.le_of_dvd (addOrderOf_pos x) ?_), rfl, hx'⟩
  rw [← order_generator (n := n), ← hx']
  exact addOrderOf_map_dvd ((torsion n).subtype.comp f) x

omit [Finite G] in
private lemma orth (b : G →+ G →+ QModZ) (ha : ∀ x, b x x = 0)
    {n : ℕ} [NeZero n] (x y : G) (hx : addOrderOf x = n) (hy : addOrderOf y = n)
    (e : b x y = generator n) :
    let K := (b x).ker ⊓ (b y).ker
    Bijective (fun p : (zmultiples x × zmultiples y) × K =>
      p.1.1.val + p.1.2.val + p.2.val) := by
  intro K
  let f := ((zmultiples x).subtype.coprod (zmultiples y).subtype).coprod K.subtype
  have e' : b y x = -generator n := by
    have h := ha (x + y)
    rw [map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply,ha,ha,zero_add,
      add_zero,e] at h
    exact eq_neg_of_add_eq_zero_left h
  change Bijective f
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨⟨_,m,rfl⟩,⟨_,l,rfl⟩⟩,⟨k,hkx,hky⟩⟩ h
    change b x k = 0 at hkx
    change b y k = 0 at hky
    change m • x + l • y + k = 0 at h

    have hx' : m • x = 0 := by
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hx, ← order_generator (n := n),
        addOrderOf_dvd_iff_zsmul_eq_zero]
      simpa [hky,ha,e'] using congrArg (b y) h
    have hy' : l • y = 0 := by
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hy, ← order_generator (n := n),
        addOrderOf_dvd_iff_zsmul_eq_zero]
      simpa [hkx,ha,e] using congrArg (b x) h
    rw [hx',hy',zero_add,zero_add] at h
    exact Prod.ext (Prod.ext (Subtype.ext hx') (Subtype.ext hy')) (Subtype.ext h)
  · intro z
    have (w : G) (hw : addOrderOf w = n) : b w z ∈ zmultiples (generator n) := by
      rw [← torsion_eq, mem_torsion]
      simpa [← hw] using DFunLike.congr_fun (map_nsmul b n w).symm z
    obtain ⟨l,hl⟩ := this x hx
    obtain ⟨m,hm⟩ := this y hy
    change l • generator n = _ at hl
    change m • generator n = _ at hm
    refine ⟨((⟨_, -m,rfl⟩, ⟨_,l,rfl⟩), ⟨z - (-m • x + l • y), ?_, ?_⟩),
      add_sub_cancel ..⟩
    · simp [e,ha,hl]
    · simp [e',ha,hm]

lemma alternating (b : G →+ G →+ QModZ) (ha : ∀ x, b x x = 0)
    (h : ∀ y, (∀ x, b x y = 0) → y = 0) : Double G := by
  induction k : Nat.card G using Nat.strong_induction_on generalizing G with
  | h k ih =>
    subst k
    cases subsingleton_or_nontrivial G
    · exact of_subsingleton
    obtain ⟨n,x,y,hn,hx,hy,e⟩ := pair b h
    have : NeZero n := ⟨by omega⟩
    let K := (b x).ker ⊓ (b y).ker
    let f := AddEquiv.ofBijective
      (((zmultiples x).subtype.coprod (zmultiples y).subtype).coprod K.subtype)
      (orth b ha x y hx hy e)
    have lt : Nat.card K < Nat.card G := by
      rw [← Nat.card_congr f.toEquiv, Nat.card_prod,Nat.card_prod,Nat.card_zmultiples,
        Nat.card_zmultiples,hx,hy]
      exact lt_mul_of_one_lt_left Nat.card_pos
        (hn.trans (lt_mul_of_one_lt_left (NeZero.pos n) hn))
    refine congr (prod ?_ ?_) f
    · refine ⟨zmultiples x, inferInstance, ⟨(AddEquiv.refl _).prodCongr
        (addEquivOfAddCyclicCardEq ?_)⟩⟩
      rw [Nat.card_zmultiples,Nat.card_zmultiples,hx,hy]
    · refine ih _ lt ((QModZ.dual K.subtype).comp (b.comp K.subtype))
        (fun x => ha x.val) (fun z hz => Subtype.ext (h _ fun g => ?_)) rfl
      obtain ⟨⟨⟨⟨_,m,rfl⟩,⟨_,l,rfl⟩⟩,w⟩,rfl⟩ := f.surjective g

      have hw : b w.val z.val = 0 := hz w
      have ex : b x z.val = 0 := z.prop.1
      have ey : b y z.val = 0 := z.prop.2
      change b (m • x + l • y + w.val) z.val = 0
      simp [ex,ey,hw]

end Double

namespace Biext

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {A B : AV K} {P : Biext A.toGS B.toGS}

lemma ct_zero_of_primary (p : Nat.Primes) (y : B.ShaPrimary p)
    (hy : ∀ x : A.ShaPrimary p, P.ct x.val y.val = 0) (x : A.Sha) :
    P.ct x y.val = 0 := by
  obtain ⟨k,hk,hx⟩ := A.sha_torsion x
  obtain ⟨n,l,hl,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p.val p.prop.ne_one
  apply congrArg Subtype.val (PPrimary.eq_zero_of_coprime _ p
    (PPrimary.map p (P.ct x) y) l hl _)
  refine Subtype.ext ?_
  have := hy ⟨l • x, n,(mul_smul ..).symm.trans hx⟩
  change P.ct (l • x) y.val = 0 at this
  rw [map_nsmul] at this
  exact this

lemma IsDuality.primary_separating (h : P.IsDuality) (p : Nat.Primes) [Finite (B.ShaPrimary p)]
    (y : B.ShaPrimary p) (hy : ∀ x : A.ShaPrimary p, P.ct x.val y.val = 0) :
    y = 0 := by
  obtain ⟨n,hn⟩ := (PPrimary.ntors_eq B.Sha p).exists
  obtain ⟨z,hz⟩ := h.divisible y.val (ct_zero_of_primary p y hy) (p.val^n)
  obtain ⟨m,hm⟩ := y.prop
  have : z ∈ ntors B.Sha (p.val^n) := by
    rw [hn]
    exact ⟨m+n, by rw [pow_add,mul_smul,hz,hm]⟩
  exact Subtype.ext (hz.symm.trans (ntors.mem_iff.mp this))

end Biext

namespace Biext.IsDuality

variable {K : Type} [Field K]
variable {A B : AV K} {P : Biext A.toGS B.toGS}

open GS

/-- Equal dimensions in a duality. -/
theorem dim_eq [CharZero K] (h : P.IsDuality) : A.dim = B.dim := by
  have e := Universal.compare A.poincare_isDuality.1 h.1
  obtain ⟨f,hf⟩ := A.isogenous_dual.trans (.of_iso e)
  have := A.integral_of_smooth_conn
  have := B.integral_of_smooth_conn
  exact (hf.finiteIsogeny .charZero .charZero).dim_eq

/-- Injectivity on geometric p-torsion gives an inverse up
to a prime-to-p multiple. -/
theorem quasi [CharZero K] (h : P.IsDuality) (p : Nat.Primes) (f : A.Hom B)
    (hf : Injective (ntors.map p.val (f.onPts (AlgebraicClosure K)))) :
    ∃ (m : ℕ) (g : B.Hom A), ¬ p.val ∣ m ∧
      f ≫ g = m • 𝟙 _ ∧ g ≫ f = m • 𝟙 _ := by
  let a := algebraMap K (AlgebraicClosure K)
  have h0 (x : A.pt a) (hx : p.val • x = 0) (he : f.app a x = 0) : x = 0 :=
    congrArg Subtype.val (hf (a₁ := ⟨x,hx⟩) (a₂ := 0) (by rw [map_zero]; exact Subtype.ext he))

  have no {X : GS K} (i : X ⟶ A.toGS) [Mono i] (he : i ≫ f = 0)
      (x : X.pt a) (hx : p.val • x = 0) : x = 0 := by
    apply (mono_iff_app i).mp inferInstance a
    rw [map_zero]
    exact h0 _ (by rw [← map_nsmul,hx,map_zero]) (by rw [← comp_app, he, zero_app])
  have fin : (ker f).FiniteFree := by
    apply finiteFree_ker_of_no_subgroup
    intro X _ _ _ i hi he
    have : Mono i := (mono_scheme_iff i).mp inferInstance
    have : AlgebraicGeometry.IsProper X.scheme.hom := by
      rw [← Over.w i.scheme]
      infer_instance
    have := X.isAV_of_proper
    have hh (x : ntors (X.pt a) p.val) : x = 0 := Subtype.ext (no i he x.val x.prop)
    have : Subsingleton (ntors (X.pt a) p.val) :=
      ⟨fun x y => (hh x).trans (hh y).symm⟩
    have hd := X.card_ntors a p.val
    rw [Nat.card_unique, ← pow_zero p.val] at hd
    have := (Nat.pow_le_pow_iff_right p.prop.one_lt).mp hd.ge
    exact (finiteFree_iff_isZero.mp (X.dim_zero_iff.mp (by omega))).eq_of_src _ _

  have hf' : f.IsFiniteIsogeny := .of_ker fin h.dim_eq.ge
  obtain ⟨g,hg,hg'⟩ := hf'.exact.quasi_inverse
  refine ⟨_, g, ?_, hg, hg'⟩
  have := A.integral_of_smooth_conn
  have := B.integral_of_smooth_conn
  obtain ⟨n,e⟩ := hf'.card_ker_mul a 1
  rw [← e,one_pow,mul_one]
  have := (ker f).pt_finite a
  intro hd
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' _ hd
  rw [no (kerι f) (by simp) x (hx ▸ addOrderOf_nsmul_eq_zero x), addOrderOf_zero] at hx
  exact p.prop.ne_one hx.symm

variable [NumberField K] [Places K]

private lemma inj (p : Nat.Primes) (f : A.Hom B) (g : B.Hom A) {m : ℕ}
    (hm : ¬ p.val ∣ m) (eqn : f ≫ g = m • 𝟙 _) :
    Injective (PPrimary.map p f.onSha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine PPrimary.eq_zero_of_coprime _ p x m hm (Subtype.ext ?_)
  have e : f.onSha x.val = 0 := congrArg Subtype.val hx
  let a : (A.toGS ⟶ A.toGS) →+ (A.Sha →+ A.Sha) := AddMonoidHom.mk' _ onSha_add
  have ha := DFunLike.congr_fun (map_nsmul a m (𝟙 _)) x.val
  change NatHom.onSha (m • 𝟙 A.toGS) x.val = (m • NatHom.onSha (𝟙 A.toGS)) x.val at ha
  rw [← eqn, onSha_comp, AddMonoidHom.comp_apply, e, map_zero, onSha_id] at ha
  exact ha.symm

/-- Double primary part from a suitable prime-to-p self-duality. -/
theorem double (h : P.IsDuality) (p : Nat.Primes) [Finite (A.ShaPrimary p)] (f : A.Hom B)
    (hf : Injective (ntors.map p.val (f.onPts (AlgebraicClosure K))))
    (ha : (p.val ≠ 2 ∧ P.IsAdjoint P.flip f f) ∨ ∀ x, P.ct x (f.onSha x) = 0) :
    Double (A.ShaPrimary p) := by
  let i := (PPrimary.part A.Sha p).subtype
  apply Double.alternating ((QModZ.dual (f.onSha.comp i)).comp (P.ct.comp i))

  · intro x
    rcases ha with ⟨hp,hh⟩ | ha
    · have h2 : ¬ p.val ∣ 2 := by
        intro hd
        exact hp (le_antisymm (Nat.le_of_dvd (by decide) hd) p.prop.two_le)
      refine congrArg Subtype.val (PPrimary.eq_zero_of_coprime _ p
        (PPrimary.map p ((P.ct x.val).comp f.onSha) x) 2 h2 (Subtype.ext ?_))
      change 2 • P.ct x.val (f.onSha x.val) = 0
      rw [two_smul]
      nth_rw 1 [hh.ct_eq]
      rw [ct_flip, neg_add_cancel]
    · exact ha x.val
  · intro y hy
    obtain ⟨m,g,hm,hg,hg'⟩ := h.quasi p f hf
    have : Finite (B.ShaPrimary p) := Finite.of_injective _ (inj p g f hm hg')
    apply inj p f g hm hg
    rw [map_zero]
    exact h.primary_separating p _ hy

end Biext.IsDuality
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

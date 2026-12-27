module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Ear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Pitch

/-! # Keys — unit representatives for Kummer behavior -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

variable {k : Type} [Field k] {B : Vista k}
variable {X Y : QP k} {f : X ⟶ Y}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {i : k →+* R} {x : Y.space.pt i}
variable {ρ : R →+* ℂ} {P : Canopy B Y} {N : ℕ} [NeZero N]
open ZMod (stdAddChar)
variable {t : B.Turn}

/-- Every turn fixing the image of R has trivial restriction. -/
structure Socket (B : Vista k) (i : k →+* R) (ρ : R →+* ℂ) : Prop where
  over : ρ.comp i = B.emb
  low {t : B.Turn} : t.ring.comp ρ = ρ → t.res = 1

namespace Socket

lemma of_closed {L : Type} [Field L] [IsAlgClosed L]
    (j : k →+* L) (η : L →+* R) (hi : η.comp j = i)
    (e : ρ.comp i = B.emb) : Socket B i ρ := by
  let := j.toAlgebra
  let := B.emb.toAlgebra
  let := B.inc.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) ℂ :=
    .of_algebraMap_eq' B.comp.symm
  let u : L →ₐ[k] ℂ := ⟨ρ.comp η, fun z => DFunLike.congr_fun
    (show (ρ.comp η).comp j = B.emb by rw [RingHom.comp_assoc, hi, e]) z⟩
  let v : AlgebraicClosure k →ₐ[k] L := IsAlgClosed.lift
  let a := Normal.algHomEquivAut k ℂ (AlgebraicClosure k)
  refine ⟨e,fun {t} ht => ?_⟩
  ext z
  apply B.inc.injective
  rw [t.inc_res]
  obtain ⟨z,rfl⟩ := (a (u.comp v)).surjective z
  have hz : B.inc ((a (u.comp v)) z) = ρ (η (v z)) :=
    DFunLike.congr_fun (a.symm_apply_apply (u.comp v)) _
  change _ = B.inc ((a (u.comp v)) z)
  rw [hz]
  exact DFunLike.congr_fun ht _

variable (S : Socket B i ρ)

abbrev spot (x : Y.space.pt i) : B.pt Y := Y.space.map ρ S.over x

lemma under (ht : t.ring.comp ρ = ρ) (x : Y.space.pt i) : Under t (S.spot x) :=
  ⟨S.low ht, (Sch.map_map ..).trans (Sch.map_congr _ ht _)⟩

/-- The Kummer character agrees with the ear after applying the standard additive
character (which encodes a twist). Test at ρ. -/
def Key (x : Y.space.pt i) (a : Y.B B.emb (ZMod N)) (v : Rˣ) : Prop :=
  ∀ (t : B.Turn), t.ring.comp ρ = ρ → ∀ z : ℂ, z ^ N = ρ v →
    t.ring z = stdAddChar (ear B t (S.spot x) a) * z

variable {a : Y.B B.emb (ZMod N)} {v : Rˣ}

lemma mk_key
    (h : ∀ (t : B.Turn), t.ring.comp ρ = ρ → ∃ z : ℂ, z ^ N = ρ v ∧
      t.ring z = stdAddChar (ear B t (S.spot x) a) * z) :
    S.Key x a v := by
  have := B.emb.charZero
  intro t ht y hy
  obtain ⟨z,hz,e⟩ := h t ht
  have nz : ρ v ≠ 0 := (v.isUnit.map ρ).ne_zero
  have z0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne _)] at hz
    exact nz hz.symm
  obtain ⟨m,hm⟩ := exists_stdAddChar
    (show (y/z)^N = 1 by rw [div_pow, hz, hy, div_self nz])
  rw [← (eq_div_iff z0).mp hm, map_mul, t.ring_stdAddChar, S.low ht, map_one, one_mul, e]
  ring

lemma key_of_pitch {w : Nibble B P.p (ZMod N)}
    (hw : P.Hears w a)
    {F : Func P.p x} (hn : Natural F) (hp : Power F N v) (h : Pitch F w ρ) :
    S.Key x a v := by
  apply mk_key
  obtain ⟨z,hz⟩ := P.surj (S.spot x)
  have l : At P.p x ρ z := ⟨S.over,hz⟩
  intro t ht
  have k : At P.p x ρ (t.on _ z) := ⟨S.over,(S.under ht x).cover hz⟩
  refine ⟨F ρ z l, hp _ _ _, ?_⟩
  rw [ear_hears (S.under ht x) hw hz, ← h _ _ l k]
  exact hn _ _ ht rfl

variable {S} {u : Rˣ}

lemma Key.ratio (hu : S.Key x a u) (hv : S.Key x a v)
    {z : ℂ} (hz : z ^ N = ρ (u / v : Rˣ)) (ht : t.ring.comp ρ = ρ) :
    t.ring z = z := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ v) (NeZero.pos N)
  have y0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne _)] at hy
    exact (v.isUnit.map ρ).ne_zero hy.symm
  apply mul_right_cancel₀ ((map_ne_zero t.ring).mpr y0)
  rw [← map_mul, hu t ht, hv t ht y hy, mul_left_comm]
  rw [mul_pow, hz, hy, ← map_mul, ← Units.val_mul, div_mul_cancel]

lemma Key.unique [IsDomain R] [IsIntegrallyClosed R]
    (hu : S.Key x a u) (hv : S.Key x a v) (inj : Function.Injective ρ) :
    ∃ z : Rˣ, u / v = z ^ N := by
  let L := FractionRing R
  let l : L →+* ℂ := IsFractionRing.lift inj
  let := l.toAlgebra
  let j : AlgebraicClosure L →ₐ[L] ℂ := IsAlgClosed.lift
  let C : Vista L := ⟨l,j.toRingHom,RingHom.ext j.commutes⟩
  have hl : l.comp (algebraMap R L) = ρ := RingHom.ext (IsFractionRing.lift_algebraMap inj)
  have := l.charZero
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap L (AlgebraicClosure L) (algebraMap R L (u / v : Rˣ))) (NeZero.pos N)
  obtain ⟨y,rfl⟩ : ∃ y, algebraMap L _ y = z := by
    apply IntermediateField.mem_bot.mp
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    intro g _
    obtain ⟨s,rfl⟩ := Vista.Turn.surjective_res (B := C) g
    have h : s.ring.comp ρ = ρ := by
      rw [← hl]
      exact RingHom.ext fun _ => s.ring_emb _
    have hb : s.ring.comp B.emb = B.emb := by
      rw [← S.over, ← RingHom.comp_assoc, h]
    let t : B.Turn := ⟨s.1,DFunLike.congr_fun hb⟩
    apply C.inc.injective
    rw [s.inc_res]
    apply hu.ratio hv (t := t) _ h
    rw [← map_pow, hz, C.inc_algebraMap]
    exact DFunLike.congr_fun hl _
  have hy : y ^ N = algebraMap R L (u / v : Rˣ) :=
    (algebraMap L (AlgebraicClosure L)).injective (by rw [map_pow, hz])
  obtain ⟨r,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral R y from IsIntegral.of_pow (NeZero.pos N)
      (by rw [hy]; exact isIntegral_algebraMap))
  have hr : r ^ N = (u / v : Rˣ) :=
    IsFractionRing.injective R L (by rw [map_pow, hy])
  have : IsUnit r := by
    rw [isUnit_iff_dvd_one]
    apply dvd_trans (dvd_pow_self _ (NeZero.ne N))
    rw [hr]
    exact (u / v).isUnit.dvd
  exact ⟨this.unit,Units.ext hr.symm⟩

variable {L : Type} [Field L] [IsAlgClosed L]

lemma exists_keys [IsDomain R] [IsPrincipalIdealRing R]
    (j : k →+* L) (η : L →+* R) (hi : η.comp j = i)
    (S : Socket B i ρ) (inj : Function.Injective ρ)
    (x : Y.space.pt i) (a : Y.B B.emb (ZMod N)) :
    ∃ v, ∀ (σ : R →+* ℂ) (T : Socket B i σ), σ.comp η = ρ.comp η →
      T.Key x a v := by
  obtain ⟨P,w,hw⟩ := exists_hears B a
  obtain ⟨F,v,h,n,p⟩ := exists_pitch P w x j (ρ.comp η)
    (by rw [RingHom.comp_assoc, hi, S.over]) η hi ⟨ρ,inj,rfl⟩
  exact ⟨v,fun _ T e => T.key_of_pitch hw h n (p _ e)⟩

lemma Key.adjust (hu : S.Key x a u) (e : ∃ z : Rˣ, v / u = z ^ N) : S.Key x a v := by
  obtain ⟨r,hr⟩ := e
  replace hr : v = r ^ N * u := by rw [← hr, div_mul_cancel]
  subst v
  apply mk_key
  intro t ht
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) (NeZero.pos N)
  refine ⟨ρ r * z, by rw [mul_pow, hz]; simp, ?_⟩
  have e : t.ring (ρ r) = ρ r := DFunLike.congr_fun ht _
  rw [map_mul, e, hu t ht z hz, mul_left_comm]

lemma Key.stretch [IsDomain R] [IsPrincipalIdealRing R]
    (hu : S.Key x a u) (inj : Function.Injective ρ)
    (j : k →+* L) (η : L →+* R) (hi : η.comp j = i)
    {σ : R →+* ℂ} (T : Socket B i σ) (e : σ.comp η = ρ.comp η) :
    T.Key x a u := by
  obtain ⟨v,hv⟩ := S.exists_keys j η hi inj x a
  exact (hv _ T e).adjust (hu.unique (hv _ S rfl) inj)

lemma key_one (S : Socket B i ρ) (x : Y.space.pt i) :
    S.Key x (0 : Y.B B.emb (ZMod N)) 1 :=
  mk_key _ fun t ht => ⟨1, by simp, by rw [ear_zero (S.under ht x)]; simp⟩

lemma Key.mul {b : Y.B B.emb (ZMod N)} (ha : S.Key x a u) (hb : S.Key x b v) :
    S.Key x (a+b) (u*v) := by
  apply mk_key
  intro t ht
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) (NeZero.pos N)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (ρ v) (NeZero.pos N)
  refine ⟨z*w, by rw [mul_pow, hz, hw, Units.val_mul, map_mul], ?_⟩
  rw [map_mul, ha t ht z hz, hb t ht w hw, ear_add (S.under ht x),
      AddChar.map_add_eq_mul, mul_mul_mul_comm]

lemma Key.pow (ha : S.Key x a u) (n : ℕ) : S.Key x (n • a) (u^n) := by
  induction n with
  | zero => simpa using S.key_one (N := N) x
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact ih.mul ha

lemma Key.pow_val (ha : S.Key x a u) (n : ZMod N) :
    S.Key x (n • a) (u ^ n.val) := by
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val] using ha.pow n.val

lemma Key.pull {y : X.space.pt i} (ha : S.Key (f.hom.app i y) a u) :
    S.Key y (f.B _ _ a) u := by
  intro t ht z hz
  rw [ear_pull (S.under ht y), ha t ht z hz]
  rw [show B.map f (S.spot y) = S.spot (f.hom.app _ y) from f.hom.naturality ..]

open Sing

lemma Key.cup (ha : S.Key x a u)
    {b : Y.B B.emb (ZMod N)} (hb : (Y.B ..).Deg 0 b) :
    S.Key x (bCup _ _ a b) (u ^ (bAtPt (S.spot x) b).val) := by
  intro t ht z hz
  rw [ha.pow_val _ t ht z hz, ear_smul (S.under ht x),
      ear_cup (S.under ht x) _ _ hb, mul_comm (bAtPt _ _)]

lemma Key.restrict (ha : S.Key x a u) {M : ℕ} [NeZero M] (d : M ∣ N) :
    S.Key x (bCoeff _ (ZMod.castHom d (ZMod M)).toAddMonoidHom a) u := by
  apply mk_key
  intro t ht
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) (NeZero.pos N)
  refine ⟨z ^ (N / M), by rw [← pow_mul, Nat.div_mul_cancel d, hz], ?_⟩
  rw [map_pow, ha t ht z hz, mul_pow, ear_coeff (S.under ht x)]
  exact congrArg (· * _) (stdAddChar_castHom d _).symm

lemma key_transfer (S : Socket B i ρ) (hf : f.IsEtCover)
    {I : Type} [Fintype I] (y : I → X.space.pt i)
    (l : Vet.Labels B f (S.spot x) (fun i => S.spot (y i)))
    (a : X.B B.emb (ZMod N)) (u : I → Rˣ) (h : ∀ i, S.Key (y i) a (u i)) :
    S.Key x ((hf.top B.emb).bTransfer _ a) (∏ i, u i) := by
  apply mk_key
  intro t ht
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (ρ (u i)) (NeZero.pos N)
  refine ⟨∏ i, z i, ?_, ?_⟩
  · rw [← Finset.prod_pow]
    simp [hz]
  · rw [map_prod, ear_transfer hf l (S.under ht x) (fun i => S.under ht _),
        stdAddChar_finsum, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => h i t ht _ (hz i))

lemma Key.bend [CharZero k] (ha : S.Key x a u)
    {j : k →+* T} {σ : T →+* ℂ} (U : Socket B j σ)
    (r : R →+* T) (e : r.comp i = j) (s : B.Turn)
    (hs : s.ring.comp ρ = σ.comp r) :
    U.Key (Y.space.map r e x) (cycTw k N s.res • B.act Y _ s.res a)
      (Units.map r.toMonoidHom u) := by
  apply mk_key
  intro t ht
  obtain ⟨b,rfl⟩ : ∃ b, s*b*s⁻¹ = t := ⟨s⁻¹*t*s, by group⟩
  have m (z : ℂ) : (s*b*s⁻¹).ring (s.ring z) = s.ring (b.ring z) := by simp
  have hb : b.ring.comp ρ = ρ := by
    refine RingHom.ext fun z => s.ring.injective ?_
    have q : s.ring (ρ z) = σ (r z) := DFunLike.congr_fun hs _
    rw [RingHom.comp_apply, ← m, q]
    exact DFunLike.congr_fun ht _
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) (NeZero.pos N)
  refine ⟨s.ring z, ?_, ?_⟩
  · rw [← map_pow, hz]
    exact DFunLike.congr_fun hs _
  · rw [m, ha b hb z hz, map_mul, s.ring_stdAddChar, ear_smul (U.under ht _)]
    have d : U.spot (Y.space.map r e x) = s.on Y (S.spot x) := by
      simp [spot, Vista.Turn.«on», Sch.map_map]
      exact Sch.map_congr _ hs.symm _
    rw [d, ear_act (S.under hb x)]

lemma Key.map (ha : S.Key x a u)
    {j : k →+* T} {σ : T →+* ℂ} (U : Socket B j σ)
    (r : R →+* T) (e : r.comp i = j) (hs : ρ = σ.comp r) :
    U.Key (Y.space.map r e x) a (Units.map r.toMonoidHom u) := by
  have := B.emb.charZero
  simpa [Vista.act_one] using ha.bend U r e 1 hs

lemma key_bc {l : Type} [Field l] {C : Vista l} (s : C.Step k)
    {j : l →+* R} (U : Socket C j ρ)
    (S : Socket s.src (j.comp s.map) ρ)
    (x : Y.space.pt (j.comp s.map)) (a : Y.B s.src.emb (ZMod N))
    (ha : S.Key x a u) :
    U.Key (Y := Y.bc s.map) x a u := by
  intro t ht z hz
  rw [ear_bc s (U.under ht _)]
  exact ha (s.unturn t) ht z hz

lemma joined (S : Socket B i ρ) (inj : Function.Injective ρ)
    (j : k →+* L) (η : L →+* R) (hi : η.comp j = i)
    {σ : R →+* ℂ} (T : Socket B i σ) (e : σ.comp η = ρ.comp η)
    (x : Y.space.pt i) : Joined (S.spot x) (T.spot x) := by
  classical
  let f : B.pt Y → ZMod 2 := fun y => if Joined (S.spot x) y then 0 else 1
  have hf : Steady f := by
    intro y z h
    simp only [f, show Joined (S.spot x) y ↔ Joined (S.spot x) z from
      ⟨(·.trans h),(·.trans h.symm)⟩]
  obtain ⟨v,hv⟩ := color_bc hf j (ρ.comp η) (by rw [RingHom.comp_assoc, hi, S.over])
    η i hi
  let X := Y.space.bc i
  let a := X.eval (show X.pt (.id R) from x) v
  have c (τ : R →+* ℂ) (T : Socket B i τ) (h : τ.comp η = ρ.comp η) :
      τ a = stdAddChar (f (T.spot x)) := by
    change (τ.comp (X.eval _)) v = _
    rw [← Sch.eval_map _ rfl, hv _ h _ T.over]
    refine congrArg _ (congrArg _ ?_)
    exact Y.space.map_map τ rfl _ T.over x
  have ha : a = 1 := inj (by rw [c _ S rfl]; simp [f, Joined.refl])
  have hz : f (T.spot x) = 0 := ZMod.injective_stdAddChar (by rw [← c _ T e, ha]; simp)
  by_contra h
  exact one_ne_zero ((_root_.ite_eq_right h).symm.trans hz)

lemma labels (S : Socket B i ρ) (inj : Function.Injective ρ)
    (hf : f.IsEtCover)
    {σ : R →+* ℂ} (T : Socket B i σ) (h : Joined (T.spot x) (S.spot x))
    {I : Type} {y : I → X.space.pt i}
    (e : ∀ a, f.hom.app i (y a) = x)
    (l : Vet.Labels B f (T.spot x) (fun a => T.spot (y a))) :
    Vet.Labels B f (S.spot x) (fun a => S.spot (y a)) := by
  have bij := ((hf.top B.emb).isCoveringMap.monodromy_bijective (.mk h.some)).comp l.bijective
  let φ (a : I) : B.map f ⁻¹' {S.spot x} :=
    ⟨_,(f.hom.naturality ρ S.over _).trans (congrArg _ (e a))⟩
  have hy : Function.Injective (fun a => S.spot (y a)) := by
    intro a b h
    exact l.inj (congrArg T.spot (X.space.map_injective_sep inj _ h))
  refine ⟨hy,fun z => ⟨fun hz => ?_,?_⟩⟩
  · have := l.finite hf
    have sur : Function.Surjective φ :=
      (Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective _ bij)).mp
        (fun _ _ e => hy (congrArg Subtype.val e))
    obtain ⟨a,ha⟩ := sur ⟨z,hz⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  · rintro ⟨a,rfl⟩
    exact (φ a).prop

end Socket
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

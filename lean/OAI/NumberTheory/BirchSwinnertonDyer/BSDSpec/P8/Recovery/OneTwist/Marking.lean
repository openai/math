module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.OneTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import Mathlib.FieldTheory.KummerExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor

/-!
# Choice of marking and characters
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
open scoped Classical
open Representation Module

open BSD BSD.Common Abelian Filter
open scoped Topology
/-! ## Transfer -/

section
open QuotientGroup

lemma transfer {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (U : OpenSubgroup H) (θ : U →* ℂ) (o : IsOpen (SetLike.coe θ.ker))
    (n : ℕ) (p : ∀ x, θ x ^ n = 1) :
    ∃ χ : H →* ℂ, IsOpen (SetLike.coe χ.ker) ∧ (∀ x, χ x ^ n = 1) ∧
      ∀ g : U, (∀ a, a⁻¹ * (g : H) * a ∈ U) →
        (∀ a ∉ U, ∀ h : U, a⁻¹ * (g : H) * a = h → θ h = 1) →
        χ g = θ g := by
  let Q := H ⧸ U.toSubgroup
  let : Fintype Q := Fintype.ofFinite _
  let u : Q := (↑(1 : H))
  have h (q : Q) : ∃ r : H, (r : Q) = q ∧ (q = u → r = 1) := by
    by_cases e : q = u
    · exact ⟨1,e.symm,fun _ => rfl⟩
    · exact ⟨_,Quotient.out_eq q, fun h => (e h).elim⟩
  choose r hr r1 using h

  let z (g : H) (q : Q) : U :=
    ⟨(r (g • q))⁻¹ * (g * r q), QuotientGroup.eq.mp
      ((hr _).trans (congrArg (g • ·) (hr q).symm))⟩
  have formula (g : H) (q : Q) (h : (r q)⁻¹ * g * r q ∈ U) :
      (r q)⁻¹ * g * r q = z g q := by
    rw [mul_assoc] at h
    have e := QuotientGroup.eq.mpr h
    change (r q : Q) = g • (r q : Q) at e
    rw [hr] at e
    change _ = (r (g • q))⁻¹ * (g * r q)
    rw [← e, mul_assoc]
  have step (g k q) : z (g*k) q = z g (k • q) * z k q := by
    refine Subtype.ext ?_
    simp [z, mul_smul, mul_assoc]
  let χ : H →* ℂ :=
    { toFun := fun g => ∏ q, θ (z g q)
      map_one' := Finset.prod_eq_one fun q _ => by
        rw [show z 1 q = 1 from Subtype.ext (by simp [z]), map_one]
      map_mul' g k := by
        simp only [step, map_mul, Finset.prod_mul_distrib]
        rw [show (∏ q, θ (z g (k • q))) = _ from Equiv.prod_comp (MulAction.toPerm k)
          (fun q => θ (z g q))] }

  refine ⟨χ, ?_, ?_, ?_⟩
  · have op := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ o
    have ev : ∀ᶠ g in 𝓝 (1:H), ∀ q, θ (z g q) = 1 := by
      refine eventually_all.mpr fun q => ?_
      have c : Continuous (fun g => (r q)⁻¹ * g * r q) := by fun_prop
      filter_upwards [(op.preimage c).mem_nhds
        (show _ from ⟨1, θ.ker.one_mem, by simp⟩)] with g hg
      obtain ⟨a,ha,e : (a:H) = (r q)⁻¹ * g * r q⟩ := hg
      rw [formula g q (by rw [← e]; exact a.property)] at e
      rw [← Subtype.ext e]; exact ha
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [ev] with g h
    exact Finset.prod_eq_one fun _ _ => h _
  · intro g
    simp [χ, ← Finset.prod_pow, p]
  · intro g hg triv
    change ∏ q, θ (z g q) = θ g
    rw [Finset.prod_eq_single_of_mem u (Finset.mem_univ u)]
    · congr 1
      exact Subtype.ext (by rw [← formula _ _ (hg _), r1 u rfl]; simp)
    · intro q _ ne
      refine triv (r q) (fun h => ne ?_) _ (formula _ _ (hg _))
      rw [← hr q]
      exact (QuotientGroup.eq.mpr (by simpa using h) : u = (r q : Q)).symm

end

/-! ## Splitting -/

variable {ℓ : Nat.Primes} {K L : Base} {w : Mark}

lemma nd (cong : w.p.val ≡ 1 [MOD ℓ.val]) : ¬ w.p.val ∣ ℓ.val := by
  intro d
  rw [(Nat.prime_dvd_prime_iff_eq w.p.prop ℓ.prop).mp d, Nat.ModEq,
    Nat.mod_self, Nat.mod_eq_of_lt ℓ.prop.one_lt] at cong
  contradiction

lemma trivial_cyc (v : FPlace ℚ) (cong : v.p.val ≡ 1 [MOD ℓ.val])
    (n : ¬ v.p.val ∣ ℓ.val) :
    v.decomp ≤ (cycMod ℚ ℓ).ker := by
  rintro _ ⟨σ,rfl⟩
  refine GalAbs.local_induction (P := fun g => v.loc g ∈ (cycMod ℚ ℓ).ker) σ ?_ ?_ ?_ ?_
  · intro g h
    exact cycMod_inertia v n ⟨_,h,rfl⟩
  · refine show cycMod ℚ ℓ v.arithFrob = 1 from Units.ext ?_
    rw [cycMod_arithFrob v n]
    have e := (ZMod.natCast_eq_natCast_iff ..).mpr cong
    exact e.trans (by rw [Nat.cast_one]; rfl)
  · intro g h a b
    rw [map_mul]
    exact Subgroup.mul_mem _ a b
  · exact (OpenSubgroup.isClosed ⟨_,cycMod_open_ker ℚ ℓ⟩).preimage v.loc.continuous

lemma enlarge (K : Base) [NumberField K] (ℓ : Nat.Primes) :
    ∃ (L : Base) (_ : NumberField L),
      L.fixingSubgroup = K.fixingSubgroup ⊓ (cycMod ℚ ℓ).ker := by
  let S : Subgroup G := K.fixingSubgroup ⊓ (cycMod ℚ ℓ).ker
  have o : IsOpen (S : Set G) :=
    K.fixingSubgroup_isOpen.inter (cycMod_open_ker ℚ ℓ)
  let L := IntermediateField.fixedField S
  have e : L.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S,S.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite L).mp (by rw [e]; exact o)
  exact ⟨L,NumberField.of_module_finite ℚ L,e⟩

lemma split_more (e : L.fixingSubgroup = K.fixingSubgroup ⊓ (cycMod ℚ ℓ).ker)
    (s : Split w K) (cong : w.p.val ≡ 1 [MOD ℓ.val]) : Split w L := by
  intro g τ ht
  rw [e]
  refine ⟨s g τ ht, ?_⟩
  have norm := (cycMod ℚ ℓ).normal_ker
  refine norm.conj_mem' _ ?_ _
  have n := nd cong
  obtain ⟨p,v,d,w⟩ := w
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
  have d' : p = v.p := (Prolong.dvd_q_iff v p).mp d
  subst p
  obtain ⟨σ,a⟩ := Prolong.conjugate v w
  have := norm.conj_mem' _ (trivial_cyc v cong n ((Prolong.decomposition_iff v w a _).mp ht)) σ
  simpa [mul_assoc] using this

lemma frequent_marks (K : Base) [NumberField K] (ℓ : Nat.Primes) :
    ∃ᶠ p in cofinite, Split (Mark.standard p) K ∧ p.val ≡ 1 [MOD ℓ.val] := by
  obtain ⟨L,n,e⟩ := enlarge K ℓ
  refine ((frequent_split L).and_eventually (eventually_cofinite_ne ℓ)).mono ?_
  rintro p ⟨s,ne⟩
  unfold Split at s
  rw [e] at s
  refine ⟨fun g τ h => (s g τ h).1, ?_⟩
  let v := ratPlace p
  have h := (s 1 v.arithFrob ((Mark.decomp_standard p _).mpr ⟨_,rfl⟩)).2
  rw [inv_one,one_mul,mul_one] at h
  have d := cycMod_arithFrob v (n := ℓ.val)
    ((Nat.prime_dvd_prime_iff_eq p.prop ℓ.prop).not.mpr (Subtype.coe_injective.ne ne))
  rw [show cycMod ℚ ℓ v.arithFrob = 1 from h] at d
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_one]
  exact d.symm

/-! ## Kummer control -/

lemma mu {g : G} (hg : g ∈ (cycMod ℚ ℓ).ker) {x : Ω} (hx : x ^ ℓ.val = 1) : g x = x := by
  rw [cycMod_spec g hx, show cycMod ℚ ℓ g = 1 from hg]
  simp [ZMod.val_one]

lemma pow_ratio {x : Ω} (ne : x ≠ 0) {g : G} (f : g (x ^ ℓ.val) = x ^ ℓ.val) :
    (g x / x) ^ ℓ.val = 1 := by
  rw [div_pow, ← map_pow, f, div_self (pow_ne_zero _ ne)]

def radius (w : Mark) (ℓ : Nat.Primes) : ℝ := w.w.abs (ℓ.val : Ω) / ℓ.val

lemma pos (w : Mark) (ℓ : Nat.Primes) : 0 < radius w ℓ :=
  div_pos (w.w.abs.pos (by exact_mod_cast ℓ.prop.ne_zero)) (by exact_mod_cast ℓ.prop.pos)

open Polynomial in
lemma fixed (x : Ω) (g : G) (d : w.D g)
    (h : g ∈ (cycMod ℚ ℓ).ker)
    (f : g (x ^ ℓ.val) = x ^ ℓ.val)
    (near : w.w.abs (1 - x ^ ℓ.val) < radius w ℓ ^ ℓ.val) : g x = x := by
  by_contra e
  have ne : x ≠ 0 := by rintro rfl; exact e (map_zero g)
  let z := g x / x
  have p := pow_ratio ne f
  have prim : IsPrimitiveRoot z ℓ.val := by
    rw [← orderOf_eq_prime p (mt (div_eq_one_iff_eq ne).mp e)]
    exact IsPrimitiveRoot.orderOf _
  have gx : g x = z * x := (div_mul_cancel₀ _ ne).symm
  have orbit (i : ℕ) : w.w.abs (1 - z ^ i * x) = w.w.abs (1 - x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← ih, ← d (1 - z ^ i * x), map_sub g, map_one, map_mul, map_pow,
        show g z = z from mu h p, pow_succ, mul_assoc, gx]

  have prod : 1 - x ^ ℓ.val = ∏ i ∈ Finset.range ℓ.val, (1 - z ^ i * x) := by
    simpa [eval_prod] using congrArg (Polynomial.eval 1)
      (X_pow_sub_C_eq_prod prim ℓ.prop.pos (α := x) rfl)
  have b := w.w.abs.sum_le (Finset.range ℓ.val) (fun i => 1 - z ^ i * x)
  have le : radius w ℓ ≤ w.w.abs (1 - x) := by
    apply (div_le_iff₀' (by exact_mod_cast ℓ.prop.pos : 0 < (ℓ.val : ℝ))).mpr
    simpa [Finset.sum_sub_distrib, ← Finset.sum_mul, prim.geom_sum_eq_zero ℓ.prop.one_lt,
      orbit] using b
  rw [prod, map_prod] at near
  simp only [orbit, Finset.prod_const, Finset.card_range] at near
  exact near.not_ge (pow_le_pow_left₀ (pos w ℓ).le le _)

open scoped LocalNorm in
lemma approx [NumberField L] (s : Split w L) (a : ℚ) (ne : a ≠ 0) (ε : ℝ) (pos : 0 < ε) :
    ∃ b : Ω, b ∈ L ∧ b ≠ 0 ∧ w.w.abs (1 - b / a) < ε ∧
      ∀ g ∉ L.fixingSubgroup, w.w.abs (1 - g b) < ε := by
  obtain ⟨v,hv⟩ := w.exists_above L 1
  let S : Set (FPlace L) := {z | z.p = w.p}
  have hs : S.Finite := by
    rw [← compl_compl S]
    exact FPlace.tendsto_p.eventually (eventually_cofinite_ne w.p)
  have := hs.fintype
  let y (z : FPlace L) : L := if z = v then a else 1
  let c (z : FPlace L) := algebraMap L z.Completion (y z)
  let U : Set (∀ z : S, z.val.Completion) :=
    ⋂ z : S, {x | ‖1 - x z / c z‖ < min ε 1}
  have op : IsOpen U := isOpen_iInter_of_finite fun z =>
    isOpen_lt (continuous_const.sub ((continuous_apply z).div_const _)).norm continuous_const
  have nu : U.Nonempty := by
    refine ⟨fun z => c z,Set.mem_iInter.mpr fun z => ?_⟩
    have h : c z ≠ 0 := by unfold c y; split <;> simp [ne]
    change ‖1 - c z / c z‖ < _
    rw [div_self h, sub_self, norm_zero]
    positivity
  obtain ⟨x,hx⟩ := (FPlace.denseRange_pi (Subtype.val : S → _) Subtype.val_injective).exists_mem_open op nu

  have step (g z) (hz : w.Above L g z) :
      w.w.abs (g (algebraMap L Ω (1 - x / y z))) < min ε 1 := by
    rw [hz]
    change ‖algebraMap L z.Completion _‖ < _
    rw [map_sub, map_one, map_div₀]
    exact Set.mem_iInter.mp hx ⟨z,hz.prime⟩
  have first := step 1 _ hv
  unfold y at first
  rw [AlgEquiv.one_apply, _root_.ite_eq_left rfl, map_sub, map_one, map_div₀, map_ratCast, lt_min_iff] at first
  refine ⟨_, x.property, ?_, first.1, ?_⟩
  · intro e
    rw [show algebraMap L Ω x = 0 from e, zero_div, sub_zero, map_one] at first
    exact lt_irrefl _ first.2
  · intro g ng
    obtain ⟨z,hz⟩ := w.exists_above L g
    have diff : z ≠ v := by rintro rfl; exact ng (hv.same hz (s.base w L))
    have h := step g z hz
    unfold y at h
    rw [_root_.ite_eq_right diff, div_one, map_sub (algebraMap L Ω), map_one, map_sub g, map_one,
      lt_min_iff] at h
    exact h.1

structure LocalTarget (K : Base) (ℓ : Nat.Primes) (w : Mark)
    (f : G → ℂ) (χ : ArtChar K) : Prop where
  pow (x) : χ.wt x ^ ℓ.val = 1
  here (d : K.fixingSubgroup) : w.D d → χ.wt d = f d
  away (g : G) : g ∉ K.fixingSubgroup →
    ∀ d : K.fixingSubgroup, w.D (g * d * g⁻¹) → χ.wt d = 1

lemma kumm [NumberField L] (s : Split w L) (μ : L.fixingSubgroup ≤ (cycMod ℚ ℓ).ker)
    (i : Ω →ₐ[ℚ] ℂ)
    (a : ℚ) (ne : a ≠ 0) (α : Ω) (ha : α ^ ℓ.val = a) :
    ∃ χ, LocalTarget L ℓ w (fun g => i (g α / α)) χ := by
  obtain ⟨b,hb,nb,near,others⟩ :=
    approx s a ne (radius w ℓ ^ ℓ.val) (pow_pos (pos w ℓ) _)
  obtain ⟨x,p⟩ := IsAlgClosed.exists_pow_nat_eq b ℓ.prop.pos
  have nx : x ≠ 0 := by rintro rfl; exact nb (p.symm.trans (zero_pow ℓ.prop.ne_zero))
  have fix (g : L.fixingSubgroup) : (g:G) b = b := g.property ⟨b,hb⟩
  have pw (g : L.fixingSubgroup) : ((g:G) x / x) ^ ℓ.val = 1 :=
    pow_ratio nx (by rw [p,fix])

  let θ : L.fixingSubgroup →* ℂ :=
    { toFun := fun g => i ((g:G) x / x)
      map_one' := by simp [nx]
      map_mul' g h := by
        have z := mu (μ g.property) (pw h)
        rw [map_div₀] at z
        rw [← map_mul, ← z, mul_comm, div_mul_div_cancel₀
          (show (g:G) x ≠ 0 by simpa using nx)]
        rfl }
  have o : IsOpen (SetLike.coe θ.ker) := by
    refine θ.ker.isOpen_of_mem_nhds (g := 1) ?_
    have st : IsOpen (MulAction.stabilizer G x : Set G) := stabilizer_isOpen_of_isIntegral x
    filter_upwards [(st.preimage continuous_subtype_val).mem_nhds (show _ from
      (MulAction.stabilizer G x).one_mem)] with g hg
    change i ((g:G) x / x) = 1
    rw [show (g:G) x = x from hg, div_self nx, map_one]
  refine ⟨⟨θ,o⟩, ?_, ?_, ?_⟩
  · intro g
    change i _ ^ _ = 1
    rw [← map_pow,pw,map_one]
  · intro d hd
    have t : (d:G) (x / α) = x / α :=
      fixed _ _ hd (μ d.property) (by rw [div_pow, p, ha, map_div₀, fix, map_ratCast])
        (by rw [div_pow, p, ha]; exact near)
    have na : α ≠ 0 := fun h => (Rat.cast_ne_zero (α := Ω)).mpr ne (by rw [← ha,h,zero_pow ℓ.prop.ne_zero])
    rw [map_div₀, div_eq_div_iff (by simpa using na) na] at t
    exact congrArg i ((div_eq_div_iff nx na).mpr (t.trans (mul_comm _ _)))
  · intro g ng d hd
    have t : (g * (d:G) * g⁻¹) (g x) = g x :=
      fixed _ _ hd ((cycMod ℚ ℓ).normal_ker.conj_mem _ (μ d.property) _)
        (by rw [← map_pow, p]; simp [fix])
        (by rw [← map_pow,p]; exact others g ng)
    have t' : (d:G) x = x := by simpa using t
    change i ((d:G) x / x) = 1
    rw [t',div_self nx,map_one]

lemma descend [NumberField K] [NumberField L]
    (le : L.fixingSubgroup ≤ K.fixingSubgroup) (s : Split w L)
    {f : G → ℂ} {θ} (t : LocalTarget L ℓ w f θ) : ∃ χ, LocalTarget K ℓ w f χ := by
  let U : OpenSubgroup K.fixingSubgroup :=
    ⟨L.fixingSubgroup.subgroupOf _, L.fixingSubgroup_isOpen.preimage continuous_subtype_val⟩
  let π : U →* L.fixingSubgroup :=
    { toFun := fun g => ⟨g.val.val,g.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have cont : Continuous π :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.mp
    (K.fixingSubgroup.isClosed_of_isOpen K.fixingSubgroup_isOpen).isCompact
  obtain ⟨χ,o,p,h⟩ := transfer U (θ.wt.comp π) (θ.finite.preimage cont) ℓ (fun _ => t.pow _)

  have lift (d : K.fixingSubgroup) (g : G)
      (n : ∀ a : K.fixingSubgroup, a ∉ U → g * a ∉ L.fixingSubgroup)
      (hd : w.D (g * d * g⁻¹)) :
      ∃ e : L.fixingSubgroup, (e : G) = d ∧ χ d = θ.wt e := by
    have all (a : G) : a⁻¹ * d * a ∈ L.fixingSubgroup := by
      convert s (g*a) _ hd using 1
      group
    let v : U := ⟨d, show (d:G) ∈ L.fixingSubgroup by simpa using all 1⟩

    refine ⟨π v, rfl, h v (fun a => all a) ?_⟩
    intro a na y hy
    have hy' : (π y : G) = (a : G)⁻¹ * d * a := congrArg Subtype.val hy.symm
    refine t.away _ (n a na) (π y) ?_
    rwa [hy', show g * (a:G) * (_ * d * a) * _ = g * d * g⁻¹ by group]

  refine ⟨⟨χ,o⟩,p,?_,?_⟩
  · intro d hd
    obtain ⟨e,he,H⟩ := lift d 1 (by intro a na; rw [one_mul]; exact na) (by simpa)
    exact H.trans (by rw [t.here e (by rwa [he]), he])
  · intro g ng d hd
    obtain ⟨e,he,H⟩ := lift d g
      (fun a _ h => ng ((K.fixingSubgroup.mul_mem_cancel_right a.property).mp (le h))) hd
    exact H.trans (t.away _ (fun h => ng (le h)) e (by rwa [he]))

theorem realize [NumberField K] (s : Split w K) (cong : w.p.val ≡ 1 [MOD ℓ.val])
    (i : Ω →ₐ[ℚ] ℂ)
    (a : ℚ) (ne : a ≠ 0) (α : Ω) (ha : α ^ ℓ.val = a) :
    ∃ χ, LocalTarget K ℓ w (fun g => i (g α / α)) χ := by
  obtain ⟨L,n,e⟩ := enlarge K ℓ
  have sl := split_more e s cong
  obtain ⟨θ,t⟩ := kumm sl (e.trans_le inf_le_right) i a ne α ha
  exact descend (e.trans_le inf_le_left) sl t

theorem prescribe [NumberField K] (s : Split w K) (cong : w.p.val ≡ 1 [MOD ℓ.val]) :
    ∃ χ : ArtChar K, Prescription ℓ w χ := by
  obtain ⟨α,ha⟩ := IsAlgClosed.exists_pow_nat_eq (w.p.val : Ω) ℓ.prop.pos
  have ne : α ≠ 0 := fun h => (Nat.cast_ne_zero.mpr w.p.prop.ne_zero : (w.p.val : Ω) ≠ 0)
    (by rw [← ha,h,zero_pow ℓ.prop.ne_zero])
  have p : w.w.abs α ^ ℓ.val = w.size := by rw [← map_pow,ha,w.abs_p]
  have lt : w.w.abs α < 1 := by
    by_contra! ge
    exact w.size_lt.not_ge (p ▸ one_le_pow₀ ge)
  have moved : ∃ τ : G, w.I τ ∧ τ α ≠ α := by
    by_contra! fix
    have x := w.gap α fix lt
    have y := pow_lt_pow_right_of_lt_one₀ (w.w.abs.pos ne) lt ℓ.prop.one_lt
    rw [p, pow_one] at y
    exact y.not_ge x
  obtain ⟨τ,t,act⟩ := moved
  let i : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨χ,h⟩ := realize s cong i w.p.val (Nat.cast_ne_zero.mpr w.p.prop.ne_zero) α
    (by rw [ha,Rat.cast_natCast])
  let d : K.fixingSubgroup := ⟨τ, by simpa using s 1 _ t.1⟩
  have active : χ.wt d ≠ 1 := by
    rw [h.here d t.1]
    exact fun e => act ((div_eq_one_iff_eq ne).mp (i.injective (e.trans (map_one _).symm)))

  refine ⟨χ, cong,s,?_,⟨d,t,active⟩,fun g n x hx => h.away g n x hx.1⟩
  exact orderOf_eq_prime (MonoidHom.ext fun x => (MonoidHom.pow_apply ..).trans (h.pow x))
    (fun e => active (DFunLike.congr_fun e d))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

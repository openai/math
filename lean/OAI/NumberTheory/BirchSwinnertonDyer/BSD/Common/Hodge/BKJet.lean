module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Boundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.FixedMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ReadsDual.ReadsDual

/-!
# Existence of the dual reading
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge.BDR

variable {p : Nat.Primes} (K : Base p)

@[expose] def Reads (c : GalAbs K → BDR p) (a : K) (b : BDR p) (j : ℤ) :=
  ∀ g, c g - logChi K g • algebraMap _ _ a -
    (K.iota g • b - b) ∈ fil p j

private def leading (j : ℤ) : BDR p →ₗ[ℚ_[p]] Cp p :=
  (residue.restrictScalars ℚ_[p]).comp (LinearMap.mulRight _ (t p ^ j)⁻¹)

variable {j : ℤ} {x : BDR p}

private lemma leading_def (j : ℤ) (x : BDR p) : leading j x = residue (x / t p ^ j) := by
  rw [div_eq_mul_inv]
  rfl

private lemma leading_ker (hx : x ∈ fil p j) :
    leading j x = 0 ↔ x ∈ fil p (j+1) := by
  rw [leading_def, residue_div_t_eq_zero_iff hx]

private lemma leading_surj (j : ℤ) (y : Cp p) : ∃ x ∈ fil p j, leading j x = y := by
  obtain ⟨z,ez⟩ := BDRPlus.θ_surjective p y
  refine ⟨algebraMap _ _ z * t p ^ j, ?_⟩
  rw [mem_fil, leading_def, mul_div_cancel_right₀ _ (zpow_ne_zero _ (t_ne_zero _)), residue_plus]
  exact ⟨(mem_plus p _).mpr ⟨z,rfl⟩,ez⟩

private lemma leading_gal (hx : x ∈ fil p j) (g : GalAbs K) :
    leading j (K.iota g • x) = tateChar K p ℚ_[p] j g • K.iota g • leading j x := by
  rw [leading_def, leading_def, smul_div_t, LinearMap.map_smul_of_tower,
    residue_smul _ ((mem_fil _ _).mp hx), chiQp_zpow, K.cyc_iota, tateChar_apply]

private lemma leading_constant (a : K) (ha : j ≠ 0 → a = 0) :
    algebraMap _ _ a ∈ fil p j ∧ leading j (algebraMap _ (BDR p) a) = algebraMap _ _ a := by
  obtain rfl | hn := eq_or_ne j 0
  · rw [Embedded.algebraMap_mem_fil_iff, leading_def, zpow_zero, div_one,
      Embedded.residue_algebraMap]
    exact ⟨Or.inl le_rfl, rfl⟩
  · simp [ha hn]

private lemma leading_continuous (c : GalAbs K → BDR p) (hc : Family c)
    (h : ∀ g, c g ∈ fil p j) :
    Continuous (fun g => leading j (c g)) := by
  apply (hc.mul (Family.const (t p ^ j)⁻¹)).continuous_residue
  intro g
  rw [← div_eq_mul_inv, ← mem_fil]
  exact h g

variable (hlog : CpLogTheorem p)
include hlog

private lemma reads_step (c : GalAbs K → BDR p) (hc : Family c)
    (cm : ∀ g h, c (g*h) = c g + K.iota g • c h)
    (h : ∀ g, c g ∈ fil p j) :
    ∃ (a : K), (j ≠ 0 → a = 0) ∧ ∃ b ∈ fil p j, Reads K c a b (j+1) := by
  obtain ⟨a, ⟨ha,y,hy⟩,-⟩ := hlog K j _ (leading_continuous K c hc h)
    (fun g k => by rw [cm, map_add, leading_gal K (h k)])
  obtain ⟨b,hb,rfl⟩ := leading_surj j y
  obtain ⟨h1,h2⟩ := leading_constant K a ha
  refine ⟨a,ha,b,hb,fun g =>
    (leading_ker ((fil p j).sub_mem ((fil p j).sub_mem (h g)
      ((fil p j).smul_of_tower_mem (logChi K g) h1))
      ((fil p j).sub_mem (smul_mem_fil _ hb) hb))).mp ?_⟩
  rw [map_sub, map_sub, map_smul, map_sub, leading_gal K hb, h2, hy,
    add_sub_cancel_left, sub_self]

private lemma reads_finite (c : GalAbs K → BDR p) (hc : Family c)
    (cm : ∀ g h, c (g*h) = c g + K.iota g • c h)
    (h : ∀ g, c g ∈ fil p j) (i : ℤ) (hi : j ≤ i) :
    ∃ (a : K), algebraMap _ _ a ∈ fil p j ∧
      ∃ b ∈ fil p j, Reads K c a b i := by
  induction i,hi using Int.leInduction with
  | base =>
    refine ⟨0,by simp,0,(fil p j).zero_mem,fun g => ?_⟩
    simpa using h g
  | succ i hi ih =>
    obtain ⟨a,ha,b,hb,e⟩ := ih
    let c' g := c g - logChi K g • algebraMap _ _ a - (K.iota g • b - b)
    have cm' g k : c' (g*k) = c' g + K.iota g • c' k := by
      unfold c'
      rw [cm, logChi_mul, add_smul, map_mul, mul_smul,
        smul_sub, smul_sub, smul_comm (K.iota g) (logChi K k),
        Kind.smul_coeff .dr K, smul_sub]
      abel
    obtain ⟨a',ha',b',hb',e'⟩ := reads_step K hlog c'
      ((hc.sub ((Family.const _).smul (continuous_logChi _))).sub
        (((Family.const b).gal K.iota.continuous).sub (Family.const b)))
      cm' e
    refine ⟨a+a', ?_, b+b', (fil p j).add_mem hb (fil_anti p hi hb'), fun g => ?_⟩
    · rw [map_add]
      exact (fil p j).add_mem ha (fil_anti p hi (leading_constant K a' ha').1)
    · rw [map_add, smul_add, smul_add]
      convert e' g using 1
      unfold c'
      abel

lemma zero_of_log (a : K) (b : BDR p)
    (h : ∀ g, logChi K g • algebraMap _ _ a + (K.iota g • b - b) ∈ fil p 1) :
    a = 0 := by
  have hb : b ∈ fil p 0 := by
    have hx g : K.iota g • b - b ∈ fil p 0 := by
      have ha : algebraMap _ _ a ∈ fil p 0 :=
        (Embedded.algebraMap_mem_fil_iff ..).mpr (Or.inl le_rfl)
      simpa using (fil p 0).sub_mem (fil_anti p zero_le_one (h g))
        ((fil p 0).smul_of_tower_mem (logChi K g) ha)
    obtain ⟨c,hc⟩ := fixed_mod_fil K hx
    have hu : algebraMap _ _ c ∈ fil p 0 :=
      (Embedded.algebraMap_mem_fil_iff ..).mpr (Or.inl le_rfl)
    simpa using (fil p 0).add_mem hc hu
  refine (hlog K 0 (fun _ => 0) continuous_const (by simp)).unique
    ⟨by simp, residue b, fun g => ?_⟩ ⟨by simp, 0, by simp⟩
  have e := residue_eq_zero (h g)
  rw [map_add, map_sub, residue_smul _ ((mem_fil_zero _).mp hb),
    LinearMap.map_smul_of_tower, Embedded.residue_algebraMap] at e
  rw [tateChar_zero, one_smul]
  exact e.symm

lemma Reads.unique {c : GalAbs K → BDR p} {a a' : K} {b b' : BDR p}
    {i i' : ℤ} (h : Reads K c a b i) (h' : Reads K c a' b' i')
    (hi : 1 ≤ i) (hi' : 1 ≤ i') : a = a' := by
  refine sub_eq_zero.mp (zero_of_log K hlog (a-a') (b-b') (fun g => ?_))
  rw [map_sub, smul_sub, smul_sub]
  convert (fil p 1).sub_mem (fil_anti p hi' (h' g)) (fil_anti p hi (h g)) using 1
  abel

open IsLocalRing
omit hlog

private lemma complete (x : ℕ → BDR p)
    (h : ∀ m n : ℕ, m ≤ n → x n - x m ∈ fil p m) :
    ∃ b : BDR p, ∀ n : ℕ, b - x n ∈ fil p n := by
  have hx n : x n - x 0 ∈ plus p := (mem_fil_zero _).mp (h 0 n (Nat.zero_le _))
  choose f hf using fun n => (mem_plus ..).mp (hx n)
  let I := maximalIdeal (BDRPlus p)
  have itop (J : Ideal (BDRPlus p)) : J • (⊤ : Ideal (BDRPlus p)) = J := J.mul_top
  have e (a b : BDRPlus p) (n : ℕ) :
      a ≡ b [SMOD I ^ n • (⊤ : Ideal (BDRPlus p))] ↔
      algebraMap _ _ a - algebraMap _ _ b ∈ fil p n := by
    rw [SModEq.sub_mem, itop, ← map_sub, mem_fil_nat]
    unfold I
    rw [← BDRPlus.span_t, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I := I) f (by
    intro m n le
    apply SModEq.symm
    rw [e, hf, hf, sub_sub_sub_cancel_right]
    exact h m n le)
  refine ⟨algebraMap _ _ y + x 0, fun n => ?_⟩
  have := (e ..).mp (hy n).symm
  rwa [hf, sub_sub_eq_add_sub] at this

variable {c : GalAbs K → BDR p} {a : K} {b b' : BDR p}

private lemma diff {j' : ℤ} (r : Reads K c a b j) (r' : Reads K c a b' j')
    (hle : j ≤ j') :
    ∃ u : K, b' - b - algebraMap _ _ u ∈ fil p j := by
  apply fixed_mod_fil K
  intro g
  rw [smul_sub]
  convert (fil p j).sub_mem (r g) (fil_anti p hle (r' g)) using 1
  abel

private lemma adjust (r : Reads K c a b j) (u : K) :
    Reads K c a (b - algebraMap _ _ u) j := by
  intro g
  rw [smul_sub, Kind.smul_coeff .dr K g u, sub_sub_sub_cancel_right]
  exact r g

private lemma agree {j' : ℤ} (r : Reads K c a b j) (r' : Reads K c a b' j')
    (hle : j ≤ j') (hj : 1 ≤ j) (h : b' - b ∈ fil p 1) :
    b' - b ∈ fil p j := by
  obtain ⟨u,hu⟩ := diff K r r' hle
  have := (fil p 1).sub_mem h (fil_anti p hj hu)
  rw [sub_sub_cancel, Embedded.algebraMap_mem_fil_iff] at this
  rwa [this.resolve_left (by decide), map_zero, sub_zero] at hu

include hlog

lemma reads_exists (c : GalAbs K → BDR p) (hc : Family c)
    (cm : ∀ g h, c (g*h) = c g + K.iota g • c h)
    (h : ∀ g, c g ∈ fil p j) :
    ∃ (a : K), algebraMap _ _ a ∈ fil p j ∧
      ∃ b ∈ fil p j, ∀ g, c g - logChi K g • algebraMap _ _ a -
        (K.iota g • b - b) = 0 := by
  obtain ⟨a,ha,d,hd,e⟩ := reads_finite K hlog c hc cm h (max j 1) (le_max_left ..)
  have approx (n : ℕ) :
      ∃ x : BDR p, Reads K c a x (max j 1 + n) ∧ x - d ∈ fil p (max j 1) := by
    obtain ⟨a',-,b,-,e'⟩ := reads_finite K hlog c hc cm h (max j 1 + n) (by omega)
    obtain rfl := e.unique K hlog e' (by omega) (by omega)
    obtain ⟨u,hu⟩ := diff K e e' (by omega)
    exact ⟨_, adjust K e' u, by rwa [sub_right_comm]⟩
  choose x hx he using approx
  obtain ⟨b,hb⟩ := complete x (by
    intro m n hle
    apply fil_anti p (show (m : ℤ) ≤ max j 1 + m by omega)
    apply agree K (hx m) (hx n) (by omega) (by omega)
    apply fil_anti p (le_max_right j 1)
    simpa only [sub_sub_sub_cancel_right] using (fil p _).sub_mem (he n) (he m))
  refine ⟨a,ha,b,?_,fun g => ?_⟩

  · have s := (fil p j).add_mem (fil_anti p (le_max_left j 1) (he j.toNat)) hd
    have t := (fil p j).add_mem (fil_anti p (Int.self_le_toNat j) (hb j.toNat)) s
    simpa using t
  · apply fil_sep
    intro i
    have t := fil_anti p (Int.self_le_toNat i) (hb i.toNat)
    have u := fil_anti p (show i ≤ max j 1 + i.toNat by omega) (hx i.toNat g)
    have v := (fil p i).sub_mem (stable_fil (K.iota g) t) t
    rw [smul_sub] at v
    convert (fil p i).sub_mem u v using 1
    abel

end BSD.Common.Hodge.BDR

namespace BSD.Common.Hodge
open Module CRep

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
  (hv : IsDR K V) {ι : Type*}
  (d : Basis ι K (DR K V)) {w : ι → ℤ}
  (ha : DR.Adapted d w)

private def c (i : ι) : Periods p V →ₗ[BDR p] BDR p :=
  (hv.comparison d).coord i

private lemma c_gal (i : ι) (g : GalAbs K) (x : Periods p V) :
    c hv d i (Periods.gal K V g x) = K.iota g • c hv d i x :=
  hv.comparison_repr_gal d g x i

private lemma c_val (i : ι) (x : DR K V) :
    c hv d i x.val = algebraMap _ _ (d.repr x i) :=
  hv.comparison_repr d x i

include ha

private lemma c_fil (x : Periods p V) (j : ℤ) :
    x ∈ Periods.fil p V j ↔ ∀ i, c hv d i x ∈ BDR.fil p (j + w i) :=
  ha.comparison_mem_fil hv j x

private lemma c_fil0 (x : Periods p V) :
    x ∈ Periods.fil p V 0 ↔ ∀ i, c hv d i x ∈ BDR.fil p (w i) := by
  simpa only [zero_add] using c_fil hv d ha x 0

variable (hlog : CpLogTheorem p)
include hlog hv

private lemma exists_with [Fintype ι] [IsModuleTopology ℚ_[p] V] (z : V.Z1) :
    ∃ y : DR.fil K V 0, ∃ b ∈ Periods.fil p V 0, ∀ g,
      Periods.pure p V (z g) = logChi K g • y.1.val + (Periods.gal K V g b - b) := by
  have := hv.finite
  let f i g := c hv d i (Periods.pure p V (z g))
  have fm i g h : f i (g*h) = f i g + K.iota g • f i h := by
    unfold f
    rw [z.mul, map_add, map_add, ← Periods.gal_pure, c_gal]
  have fc i : BDR.Family (f i) :=
    BDR.Family.linear (((c hv d i).restrictScalars ℚ_[p]).comp (Periods.pure p V)) z.continuous
  choose a h e using fun i => BDR.reads_exists K hlog _ (fc i) (fm i)
    (fun g => ha.comparison_pure hv (z g) i)
  obtain ⟨x,hx⟩ := d.equivFun.surjective a
  have hx' (i) : d.repr x i = a i := congrFun hx i
  choose u hu eu using e
  obtain ⟨b,hb⟩ := (hv.comparison d).equivFun.surjective u
  have hb' (i) : c hv d i b = u i := congrFun hb i
  refine ⟨⟨x, (c_fil0 hv d ha x.val).mpr (fun i => ?_)⟩,
    b, (c_fil0 hv d ha b).mpr (fun i => hb' i ▸ hu i), fun g => ?_⟩
  · rw [c_val, hx']
    exact h i
  · apply (hv.comparison d).ext_elem
    intro i
    change c hv d i _ = c hv d i (_ • x.val + _)
    rw [map_add, map_sub, c_gal, LinearMap.map_smul_of_tower, hb', c_val, hx']
    exact sub_eq_zero.mp (by rw [← sub_sub]; exact eu i g)

end BSD.Common.Hodge

namespace BSD.Common.Hodge
open CRep

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
    (hlog : CpLogTheorem p) (hv : IsDR K V)

include hlog hv

lemma dual_vanish_with (x : DR K V) (b : Periods p V) (j : ℤ)
    (h : ∀ g, logChi K g • x.val + (Periods.gal K V g b - b) ∈ Periods.fil p V j) :
    x ∈ DR.fil K V j := by
  have := hv.finite
  obtain ⟨d,w,ha⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  rw [DR.mem_fil, c_fil hv d ha]
  intro i
  rw [c_val, Embedded.algebraMap_mem_fil_iff]
  by_cases hw : j + w i ≤ 0
  · exact Or.inl hw
  · refine Or.inr (BDR.zero_of_log K hlog _ (c hv d i b) (fun g => ?_))
    have := (c_fil hv d ha _ _).mp (h g) i
    rw [map_add, map_sub, c_gal, LinearMap.map_smul_of_tower, c_val] at this
    exact BDR.fil_anti p (show 1 ≤ j + w i by omega) this

lemma dual_congr_with {z : GalAbs K → V} {x y : DR K V} {j : ℤ}
    (hx : ReadsDual K V z x j) (hy : ReadsDual K V z y j) :
    x-y ∈ DR.fil K V j := by
  obtain ⟨b,-,hb⟩ := hx
  obtain ⟨b',-,hb'⟩ := hy
  apply dual_vanish_with hlog hv _ (b-b')
  intro g
  rw [map_sub, D.val_sub, smul_sub]
  convert (Periods.fil p V j).sub_mem (hb' g) (hb g) using 1
  abel

private lemma unique_with {z : GalAbs K → V} {x y : DR K V}
    (hx : ∀ j, ReadsDual K V z x j) (hy : ∀ j, ReadsDual K V z y j) : x = y :=
  sub_eq_zero.mp (D.ext (Periods.ext (fun l =>
    BDR.fil_sep (fun j => dual_congr_with hlog hv (hx j) (hy j) l))))

variable [IsModuleTopology ℚ_[p] V]

lemma good_dual_with :
    GoodDual K V (bkDual K V) ∧
    ∀ z : V.Z1, ∃ b ∈ Periods.fil p V 0, ∀ g,
      Periods.pure p V (z g) = logChi K g • (bkDual K V (H1.mk z)).val.val +
        (Periods.gal K V g b - b) := by
  have := hv.finite
  obtain ⟨d,w,ha⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  choose y b hb he using exists_with hv d ha hlog
  have h (z : V.Z1) j : ReadsDual K V z (y z).val j :=
    ⟨b z, hb z, fun g => by
      rw [he, add_sub_cancel_left, sub_self]; exact Submodule.zero_mem _⟩
  let l : V.Z1 →ₗ[ℚ_[p]] DR.fil K V 0 :=
    { toFun := y
      map_add' z z' := Subtype.ext (unique_with hlog hv (h _) fun j => (h z j).add (h z' j))
      map_smul' a z := Subtype.ext (unique_with hlog hv (h _) fun j => (h z j).smul a) }
  have hl v : l (V.coboundary v) = 0 :=
    Subtype.ext (unique_with hlog hv (h _) (ReadsDual.coboundary v))
  suffices hg : GoodDual K V (bkDual K V) from
    ⟨hg, fun z => (hg z _).mpr (h z) ▸ ⟨_,hb z,he z⟩⟩
  apply goodDual_of_exists
  exact ⟨H1.desc l hl, fun z x =>
    ⟨fun e => e ▸ h z, fun hx => Subtype.ext (unique_with hlog hv (h z) hx)⟩⟩

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer

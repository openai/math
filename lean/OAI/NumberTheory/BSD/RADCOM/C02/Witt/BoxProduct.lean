module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxAPI
import OAI.LinearAlgebra.TensorProduct.Induction
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetLength

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open NumberField Length Real

variable {p : Nat.Primes} {F : Type} [Field F]
local notation "T" => Over F (Ainf p)

variable {σ : F →+* Cp p} {j : ℤ} {q : ℕ} {x : Over F (Ainf p)} {a : ℝ}

/-- An element evaluating to unit is a unit modulo every jet. -/
lemma spray_unit (hx : ‖W.branchEval σ j x‖ = 1) (q : ℕ) :
    spray σ j q x = ⊤ := by
  have h1 : (1 : T) ∈ spray σ j 1 x := by rw [mem_spray_one, hx, map_one, norm_one]
  rw [Ideal.eq_top_iff_one]
  have h := spray_pow_le (σ := σ) (j := j) x (le_refl (q+1))
    (Ideal.pow_mem_pow h1 q)
  rwa [pow_one, one_pow] at h

lemma sup_unit {I : Ideal T} (hx : ‖W.branchEval σ j x‖ = 1) (h : x ∈ I)
    (q : ℕ) (a : ℝ) :
    jetIdeal σ j q a ⊔ I = ⊤ := by
  apply eq_top_iff.mpr
  rw [← spray_unit hx q]
  exact sup_le_sup branch_pow_le_jet ((Ideal.span_singleton_le_iff_mem _).mpr h)

lemma unit_cancel {y : T} (hx : ‖W.branchEval σ j x‖ = 1)
    (h : x * y ∈ jetIdeal σ j q a) : y ∈ jetIdeal σ j q a := by
  have h1 : (1 : T) ∈ spray σ j q x := by rw [spray_unit hx]; trivial
  obtain ⟨z,hz⟩ := mem_spray.mp h1
  rw [show y = (1-x*z)*y + (x*y)*z by ring]
  exact add_mem (Ideal.mul_mem_right _ _ (branch_pow_le_jet hz)) (Ideal.mul_mem_right _ _ h)

/-- Additivity in jet order. -/
lemma jet_mul {q' : ℕ} {y : T}
    (hx : x ∈ jet σ j q a) (hy : y ∈ jet σ j q' a) :
    x * y ∈ jet σ j (q+q') a := by
  rw [mem_jet_all] at *
  intro b hb hba
  have hx := hx b hb hba
  have hy := hy b hb hba
  rw [mem_jet, jetIdeal_eq hb, mem_spray] at hx hy ⊢
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  let t := Over.ofL F (theta p b)
  refine ⟨u*y+x*v-t*u*v,?_⟩
  rw [show x*y-t*(u*y+x*v-t*u*v) = (x-t*u)*(y-t*v) by ring,
    pow_add (W.branch σ j (A := Cp p))]
  exact Ideal.mul_mem_mul hu hv

variable [NumberField F]

/-- Scalar with deep branch value in a jet; express the budget in
depth at the valued place (log normalization). -/
lemma deep_entry [PrismAPI] {r : 𝓞 F} {s : ℝ}
    (hr : ‖σ (r : F)‖ ≤ exp (-s))
    (ha : a ≤ (p.val : ℝ)^(-j) * (s - q * Real.log p.val)) :
    Over.ofR (Ainf p) r ∈ jet σ j q a := by
  rcases le_total s 0 with hs|hs
  · rw [jet_nonpos (ha.trans ?_)]
    · trivial
    · exact mul_nonpos_of_nonneg_of_nonpos (W.qpow_pos _ _).le
        (sub_nonpos.mpr (hs.trans (mul_nonneg (Nat.cast_nonneg _) (W.log_pos p).le)))
  let k := ⌊s / Real.log p.val⌋₊
  have hlo : (k:ℝ)*Real.log p.val ≤ s :=
    (le_div_iff₀ (W.log_pos p)).mp (Nat.floor_le (div_nonneg hs (W.log_pos p).le))
  have hhi : s < ((k:ℝ)+1) * Real.log p.val :=
    (div_lt_iff₀ (W.log_pos p)).mp (Nat.lt_floor_add_one _)
  have hz : ‖σ ((r : F) / (p.val : F)^k)‖ ≤ 1 := by
    rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, cp_norm_p,
      div_le_one (pow_pos (inv_pos.mpr (W.q_pos p)) _)]
    calc
      _ ≤ exp (-s) := hr
      _ ≤ exp (-((k:ℝ)*Real.log p.val)) := exp_le_exp.mpr (neg_le_neg hlo)
      _ = _ := by rw [← mul_neg, exp_nat_mul, exp_neg, exp_log (W.q_pos p)]
  obtain ⟨u,v,hu,he⟩ := PrismAPI.local_frac σ _ hz
  have he' : u*r = v*(p.val : 𝓞 F)^k := by
    have hp : (p.val : F) ≠ 0 := by exact_mod_cast p.property.ne_zero
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ hp)] at he
    ext
    simpa using he
  rw [mem_jet]
  apply unit_cancel (x := Over.ofR (Ainf p) u) (by rwa [ev_R])
  rw [← map_mul, he', map_mul, map_pow, map_natCast]
  apply Ideal.mul_mem_left
  rw [← mem_jet]
  apply p_pow_mem_jet
  rw [pitch, mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) (W.qpow_pos _ _).le)

variable {v : FinEmb F p}
open PrismRaw WPrism

lemma contact {J : ℤ} (P : WPrism v J) {i i' : Node F J} (hne : i ≠ i') :
    Value (color v i) i.1.val (P.overMap (Cp p) (P.β i')) (P.c i i' * P.μ) := by
  obtain ⟨u, hu, he⟩ := P.c_eq hne
  have hu' : ‖P.ζ i.1 u‖ = 1 :=
    (W.unit_ghost _ _).mp (hu.map P.map)
  rw [P.beta_dvd, map_sub, sub_eq_zero] at he
  rw [Value, P.color_eval, Algebra.algebraMap_self, RingHom.id_apply, he, map_mul,
    map_pow, eval_ofL, eval_ofL, norm_mul, norm_pow, hu', mul_one, P.ζ_u,
    ← Real.exp_nat_mul]
  congr 1
  ring

variable [IsGalois ℚ F] [PrismAPI]

/-- Period independence. -/
lemma jet_coprime (hu : Unram F p) (v : FinEmb F p) {g g' : Gal(F/ℚ)} (hne : g ≠ g') :
    jetIdeal (changeColor v g) j q a ⊔ jetIdeal (changeColor v g') j q a = ⊤ := by
  obtain ⟨P,-⟩ := PrismAPI.fine v j 1 one_pos
  let i : Node F j := (⟨j,le_rfl⟩,g)
  let i' : Node F j := (⟨j,le_rfl⟩,g')
  have hc := (contact P (show i ≠ i' from fun h => hne (congrArg Prod.snd h))).pow q
  rw [Value, show P.c i i' = 0 from P.c_unram hu _ _ _, Nat.cast_zero, zero_mul,
    zero_mul, mul_zero, neg_zero, exp_zero] at hc
  exact sup_unit hc (branch_pow_le_jet ((P.mem_branch_pow i' q _).mpr (dvd_refl _))) _ _

omit [IsGalois ℚ F] [PrismAPI] in
lemma c_unram_ne (hu : Unram F p) {J : ℤ} (P : WPrism v J)
    {j j' : Shift J} (hne : j.val ≠ j'.val) (g : Gal(F/ℚ))
    (k : ℤ) (hk : j'.val = j.val + k) :
    P.c (j,g) (j', frobeniusAt v ^ k * g) = P.e (max j j') := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right (show j ≤ j' from h.le)]
    have he : (k.toNat : ℤ) = k := by omega
    rw [← he, zpow_natCast]
    exact P.c_unram_lt hu h _ (by omega) g
  · rw [max_eq_left (show j' ≤ j from h.le), P.c_symm]
    have he : ((-k).toNat : ℤ) = -k := by omega
    have hc := P.c_unram_lt hu (show j' < j from h) (-k).toNat (by omega)
      (frobeniusAt v ^ k * g)
    rwa [← zpow_natCast, he, zpow_neg, inv_mul_cancel_left] at hc

lemma branch_cross (hu : Unram F p) (v : FinEmb F p) (g : Gal(F/ℚ)) (j k : ℤ) :
    W.branch (changeColor v (frobeniusAt v ^ k * g)) (j+k) ≤
      jetIdeal (changeColor v g) j 1 (pitch p (max j (j+k))) := by
  by_cases hk : k = 0
  · rw [hk, add_zero, zpow_zero, one_mul, ← pow_one (W.branch _ _ (A := Cp p))]
    exact branch_pow_le_jet
  let J := max j (j+k)
  obtain ⟨P,-⟩ := PrismAPI.fine v J 1 one_pos
  let i : Node F J := (⟨j, le_max_left _ _⟩,g)
  let i' : Node F J := (⟨j+k, le_max_right _ _⟩,frobeniusAt v ^ k * g)
  change W.branch (color v i') i'.1.val ≤ _
  rw [P.branch_eq, Ideal.span_singleton_le_iff_mem, mem_jet_one (attain_pitch ..)]
  have hne : i.1.val ≠ i'.1.val := show j ≠ j+k by omega
  have hc := contact P (show i ≠ i' by intro h; exact hne (by rw [h]))
  rw [show P.c i i' = P.e (max i.1 i'.1) from c_unram_ne hu P hne g k rfl,
    P.e_mul] at hc
  exact (show Value (changeColor v g) j _ (pitch p J) from hc).le

lemma jet_cross (hu : Unram F p) (v : FinEmb F p) (g : Gal(F/ℚ)) (j k : ℤ)
    (ha : Attain p a) {q' : ℕ} (hq : q ≤ q')
    (h : a ≤ pitch p (max j (j+k)) * ((q':ℝ)-q)) :
    jet (changeColor v (frobeniusAt v ^ k * g)) (j+k) q' a ≤
      jet (changeColor v g) j q a := by
  have hb := branch_cross hu v g j k
  rw [jet_eq ha]
  apply spray_le
  · refine (Ideal.pow_right_mono hb _).trans (jet_pow_le (attain_pitch ..) (n := q'-q)
      (by omega) ?_)
    rwa [Nat.cast_sub hq]
  · rw [jetIdeal_eq ha]
    exact spray_last _ _ _ _

lemma period_chain (hu : Unram F p) (v : FinEmb F p) (ha : Attain p a)
    (n : ℕ) (hk : ∀ g, LinearMap.ker (codeMap p F n) ≤ jet (changeColor v g) j q a) :
    Chain True (⨅ g, (jet (changeColor v g) j q a).map (codeMap p F n)) ⊤
      (Module.finrank ℚ F * (q*a)) := by
  classical
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  let K := fun g => (jet (changeColor v g) j q a).map (codeMap p F n)
  have he : Chain True (⨅ g, (K g).comap LinearMap.id) ⊤ (∑ _g : Gal(F/ℚ), q*a) := by
    refine Chain.independent (fun _ => LinearMap.id) (L := K) (a := fun _ => q*a)
      (fun g => (Link.mapSurj _ code_surj (hk g)).chain (jet_chain ha)) ?_
    intro g y
    obtain ⟨z,rfl⟩ := code_surj y
    obtain ⟨x,hx⟩ := Ideal.exists_forall_sub_mem_ideal
      (I := fun g' => jetIdeal (changeColor v g') j q a)
      (fun _ _ hne => Ideal.isCoprime_iff_sup_eq.mpr (jet_coprime hu v hne))
      (fun g' => if g' = g then z else 0)
    refine ⟨codeMap p F n x, ⟨z-x, ?_, map_sub _ _ _⟩, fun g' hne => ⟨x,?_,rfl⟩⟩
    · change z - x ∈ jetIdeal (changeColor v g) j q a
      rw [← neg_sub]
      exact neg_mem (by simpa using hx g)
    · change x ∈ jetIdeal (changeColor v g') j q a
      simpa [hne] using hx g'
  exact he

end OAI.NumberTheory.BSD.RADCOM.Witt

/-! ## Semilinear transport -/

namespace OAI.NumberTheory.BSD.RADCOM.Witt
open OAI.NumberTheory.RankCircuits NumberField
open scoped TensorProduct

variable {p : Nat.Primes} {F G : Type} [Field F] [Field G]
variable {j : ℤ} {q : ℕ} {a : ℝ}

lemma ambMap_mul (g : 𝓞 F →+ 𝓞 F) (r : 𝓞 F) (hg : ∀ x, g x = r*x)
    (x : Over F (Ainf p)) :
    ambMap p g x = Over.ofR _ r * x := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, hx, hy]
  | tmul x y => rw [ambMap_tmul, hg, Over.ofR_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]

variable (f : F →+* G)

def overField : Over F (Ainf p) →+* Over G (Ainf p) :=
  Over.lift (Over.ofL G) ((Over.ofR _).comp (RingOfIntegers.mapRingHom f))

lemma overField_tmul (x : Ainf p) (y : 𝓞 F) :
    overField f (x ⊗ₜ y) = x ⊗ₜ RingOfIntegers.mapRingHom f y := by
  rw [overField, Over.lift_tmul, RingHom.comp_apply, Over.ofL_apply, Over.ofR_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma overField_ev (τ : FinEmb G p) (x : Over F (Ainf p)) :
    W.branchEval τ j (overField f x) = W.branchEval (τ.comp f) j x := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x y => rw [overField_tmul, W.branchEval_tmul, W.branchEval_tmul]; rfl

lemma jet_semilinear (τ : FinEmb G p) (g : 𝓞 F →+ 𝓞 G)
    (hg : ∀ r x, g (r*x) = RingOfIntegers.mapRingHom f r * g x) (ha : Attain p a)
    {x : Over F (Ainf p)} (hx : x ∈ jet (τ.comp f) j q a) :
    ambMap p g x ∈ jet τ j q a := by
  have he (y : Over F (Ainf p)) :
      ambMap p g y = overField f y * Over.ofR _ (g 1) := by
    induction y using TensorProduct.inductionWithZero with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy]
    | tmul x y =>
      rw [ambMap_tmul, overField_tmul, Over.ofR_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← hg, mul_one]
  rw [he, mem_jet]
  apply Ideal.mul_mem_right
  exact jet_map_of _ (overField_ev f τ) ha ha (by rw [overField, Over.lift_ofL]) hx

end OAI.NumberTheory.BSD.RADCOM.Witt

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open Length Tape NumberField Filter Topology
open Digit.Pos (pull)
open PosLat (Same)

variable {p : Nat.Primes} {M : WeightPlan}

section
open scoped TensorProduct

variable {ι κ D E : Type} [AddCommGroup D] [AddCommGroup E]

abbrev proj (i : ι) : Amb p (ι → D) →ₗ[Ainf p] Amb p D :=
  ambMap p (Pi.evalAddMonoidHom _ i)

lemma proj_tmul (i : ι) (r : Ainf p) (x : ι → D) :
    proj i (r ⊗ₜ[ℤ] x) = r ⊗ₜ x i :=
  ambMap_tmul ..

lemma mem_product {L : ι → Lat p D} {x} :
    x ∈ product L ↔ ∀ i, proj i x ∈ L i := by
  simp only [product, Submodule.mem_iInf, Submodule.mem_comap, proj]

lemma product_mono {L K : ι → Lat p D} (h : ∀ i, L i ≤ K i) :
    product L ≤ product K :=
  iInf_mono fun i => Submodule.comap_mono (h i)

lemma product_top : product (fun _ : ι => (⊤ : Lat p D)) = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_product.mpr fun _ => trivial

lemma product_shift_le {L : ι → Lat p D} {a}
    (h : ∀ i, shift ⊤ a ≤ L i) : shift ⊤ a ≤ product L := by
  rw [shift_le_iff]
  intro x _
  refine mem_product.mpr fun i => h i ?_
  rw [map_smul]
  exact smul_mem_shift trivial

lemma product_suffix {L K : ι → Lat p D} {a}
    (h : ∀ i x, theta p a • x ∈ L i ↔ x ∈ K i) :
    product L ⊓ shift ⊤ a = shift (product K) a := by
  apply suffix_eq
  simp only [mem_product, map_smul, h, implies_true]

lemma product_comap (L : ι → Lat p D) (t : ℕ) :
    (product L).comap (t • LinearMap.id) =
      product (fun i => (L i).comap (t • LinearMap.id)) := by
  ext
  simp only [Submodule.mem_comap, mem_product, LinearMap.smul_apply, LinearMap.id_apply,
    map_nsmul]

section
variable [DecidableEq ι]

abbrev sing (i : ι) : Amb p D →ₗ[Ainf p] Amb p (ι → D) :=
  ambMap p (AddMonoidHom.single (fun _ => D) i)

lemma sing_tmul (i : ι) (r : Ainf p) (x : D) :
    sing i (r ⊗ₜ[ℤ] x) = r ⊗ₜ Pi.single i x :=
  ambMap_tmul ..

lemma proj_sing (i j : ι) (x : Amb p D) :
    proj i (sing j x) = if i = j then x else 0 := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; split <;> simp
  | tmul x y =>
    rw [sing_tmul, proj_tmul, Pi.single_apply]
    split <;> simp

lemma sum_sing [Fintype ι] (x : Amb p (ι → D)) :
    ∑ i, sing i (proj i x) = x := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | tmul x y =>
    have h : (∑ i, Pi.single i (y i)) = y := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [proj_tmul, sing_tmul, ← TensorProduct.tmul_sum, h]

/-- Single-coordinate block of an operation. -/
def block (g : (ι → D) →+ (κ → E)) (j : κ) (i : ι) : D →+ E :=
  (Pi.evalAddMonoidHom _ j).comp (g.comp (AddMonoidHom.single (fun _ => D) i))

lemma block_proj (g : (ι → D) →+ (κ → E)) (j : κ) (i : ι) (x : Amb p D) :
    ambMap p (block g j i) x = proj j (ambMap p g (sing i x)) := by
  rw [block, ambMap_comp_apply, ambMap_comp_apply]

lemma product_map [Finite ι] (g : (ι → D) →+ (κ → E))
    {L : ι → Lat p D} {K : κ → Lat p E}
    (h : ∀ j i, L i ≤ (K j).comap (ambMap p (block g j i))) :
    product L ≤ (product K).comap (ambMap p g) := by
  let := Fintype.ofFinite ι
  intro x hx
  rw [Submodule.mem_comap, mem_product]
  intro j
  rw [← sum_sing x, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← block_proj]
  exact h j i (mem_product.mp hx i)

end

lemma Length.Chain.product [Finite ι] (L : ι → Lat p D) {t : Prop} {a : ℝ}
    (h : ∀ i, Chain t (L i) ⊤ a) :
    Chain t (product L) ⊤ (Nat.card ι * a) := by
  classical
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Chain.independent proj h fun i y => ⟨sing i y, ?_, fun j hj => ?_⟩
  · rw [proj_sing, ite_eq_left rfl, sub_self]
    exact Submodule.zero_mem _
  · rw [proj_sing, ite_eq_right hj]
    exact Submodule.zero_mem _

lemma Tight.product {L : Lat p D} (h : Tight L ⊤) [Finite ι] :
    Tight (product fun _ : ι => L) ⊤ :=
  (Chain.product _ (fun _ => h.len_spec)).tight

lemma Sized.product_eq {L : Lat p D} (h : Sized L ⊤) [Finite ι] :
    colength (product fun _ : ι => L) = Nat.card ι * colength L :=
  (Chain.product _ (fun _ => h.len_spec)).len_eq

end

variable {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G]
variable {d e : Dim M} {N N' : Modulus} {i : ℕ}

open scoped Classical

/-- Product of the single-coordinate kernel reduced to a code. -/
abbrev packed (d : Dim M) (N : Modulus) (i : ℕ) (L : Lat p (𝓞 F)) :
    Lat p (Tape.Cell F d N i) :=
  product fun _ => L.map (codeMap p F (N.val i))

lemma packed_mono {L K : Lat p (𝓞 F)} (h : L ≤ K) :
    packed d N i L ≤ packed d N i K :=
  product_mono fun _ => Submodule.map_mono h

lemma packed_top : packed d N i (⊤ : Lat p (𝓞 F)) = ⊤ := by
  simp only [packed, amb_map_top _ code_surj, product_top]

lemma packed_tight {L : Lat p (𝓞 F)} (h : Tight L ⊤) : Tight (packed d N i L) ⊤ :=
  (h.code _).product

lemma packed_shift_le {L : Lat p (𝓞 F)} {a} (h : shift ⊤ a ≤ L) :
    shift ⊤ a ≤ packed d N i L := by
  refine product_shift_le fun _ => ?_
  rw [← map_shift_top _ (code_surj (F := F))]
  exact Submodule.map_mono h

lemma packed_suffix {L K : Lat p (𝓞 F)} {a} (h : ∀ x, theta p a • x ∈ L ↔ x ∈ K)
    (hk : LinearMap.ker (codeMap p F (N.val i)) ≤ L) :
    packed d N i L ⊓ shift ⊤ a = shift (packed d N i K) a :=
  product_suffix fun _ => map_smul_iff _ code_surj h hk

abbrev packMap (p : Nat.Primes) (F : Type) [Field F] [NumberField F]
    (d : Dim M) (N : Modulus) (i : ℕ) :=
  ambMap p (encode F d N i)

lemma pack_surj : Function.Surjective (packMap p F d N i) :=
  ambMap_surj _ _ (encode_surjective _)

lemma proj_pack (x : Amb p (Vec F d i)) (j : d.idx i) :
    proj j (packMap p F d N i x) = codeMap p F (N.val i) (proj j x) := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [packMap, codeMap, ambMap_tmul, proj_tmul, proj_tmul, ambMap_tmul]
    rfl

lemma pack_mem {L : Lat p (𝓞 F)} {x : Amb p (Vec F d i)}
    (hx : x ∈ product (fun _ => L)) :
    packMap p F d N i x ∈ packed d N i L := by
  rw [packed, mem_product]
  intro j
  rw [proj_pack]
  exact ⟨_, mem_product.mp hx j, rfl⟩

lemma packed_lift {L : Lat p (𝓞 F)} {x} (hx : x ∈ packed d N i L) :
    ∃ y ∈ product (fun _ => L), packMap p F d N i y = x := by
  choose z hz he using fun j => Submodule.mem_map.mp (mem_product.mp hx j)
  let y := ∑ j, sing j (z j)
  have hy (j) : proj j y = z j := by simp [y, map_sum, proj_sing]
  refine ⟨y, mem_product.mpr (fun j => (hy j).symm ▸ hz j), ?_⟩
  rw [← sum_sing x, ← sum_sing (packMap p F d N i y)]
  simp only [proj_pack, hy, he]

lemma packed_reduce (C : Op F d G e) (h : N'.val i ∣ N.val i) (x : Amb p (Vec F d i)) :
    ambMap p (C.reduce N N' i) (packMap p F d N i x) =
      packMap p G e N' i (ambMap p (C i) x) := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y => simp only [packMap, ambMap_tmul, C.reduce_encode h]

lemma packed_map (C : Op F d G e)
    {L : Lat p (𝓞 F)} {K : Lat p (𝓞 G)}
    (h : ∀ j k, L ≤ K.comap (ambMap p (block (C i) j k))) :
    packed d N i L ≤ (packed e N i K).comap (ambMap p (C.reduce N N i)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := packed_lift hx
  rw [Submodule.mem_comap, packed_reduce C dvd_rfl]
  exact pack_mem (product_map _ h hy)

lemma packed_change {L : Lat p (𝓞 F)} (h : N'.val i ∣ N.val i)
    (hk : LinearMap.ker (codeMap p F (N'.val i)) ≤ L) :
    (packed d N' i L).comap (ambMap p ((Op.id F d).reduce N N' i)) = packed d N i L := by
  have he : ambMap p (Op.id F d i) = LinearMap.id := ambMap_id _ _
  apply le_antisymm
  · intro x hx
    obtain ⟨y,rfl⟩ := pack_surj x
    rw [Submodule.mem_comap, packed_reduce _ h, he, LinearMap.id_apply, packed,
      mem_product] at hx
    apply pack_mem
    refine mem_product.mpr fun j => ?_
    rw [← comap_map_eq _ hk, Submodule.mem_comap, ← proj_pack]
    exact hx j
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := packed_lift hx
    rw [Submodule.mem_comap, packed_reduce _ h, he, LinearMap.id_apply]
    exact pack_mem hy

omit [NumberField F] in
lemma block_matrix (C : Mat F d e) (j : e.idx i) (k : d.idx i) (x : 𝓞 F) :
    block (Op.ofMatrix C i) j k x = C i j k * x := by
  change (C i).mulVec (Pi.single k x) j = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

omit [NumberField F] [NumberField G] in
lemma block_semilinear (C : Op F d G e) (f : F →+* G)
    (hC : ∀ i (a : 𝓞 F) x, C i (a • x) = RingOfIntegers.mapRingHom f a • C i x)
    (j : e.idx i) (k : d.idx i) (r x : 𝓞 F) :
    block (C i) j k (r*x) = RingOfIntegers.mapRingHom f r * block (C i) j k x := by
  change C i (Pi.single k (r • x)) j = _
  rw [Pi.single_smul, hC]
  rfl

lemma ambMap_scalar (p : Nat.Primes) (F : Type) [Field F] [NumberField F]
    (d : Dim M) (N : Modulus) (i : ℕ) (b : ℕ → ℕ) :
    ambMap p ((Op.scalar F d b).reduce N N i) = b i • LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    rw [ambMap_tmul, Op.reduce_scalar, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.tmul_smul]

lemma packed_scalar_kill {L : Lat p (𝓞 F)} (k : ℕ)
    (h : ∀ x, k • x ∈ L) :
    ⊤ ≤ (packed d N i L).comap (k • LinearMap.id) := by
  intro x _
  obtain ⟨y,rfl⟩ := pack_surj x
  rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, ← map_nsmul]
  apply pack_mem
  refine mem_product.mpr fun j => ?_
  rw [map_nsmul]
  exact h _

lemma packed_length {L : Lat p (𝓞 F)} (hL : Sized L ⊤)
    (hk : LinearMap.ker (codeMap p F (N.val i)) ≤ L) :
    colength (packed d N i L) = Fintype.card (d.idx i) * colength L := by
  let l := Link.mapSurj _ code_surj hk
  rw [packed, (l.sized hL).product_eq, Nat.card_eq_fintype_card, colength, ← l.len_eq hL]
  rfl

lemma packed_scalar_length {L : Lat p (𝓞 F)} (hL : Sized L ⊤)
    (hk : LinearMap.ker (codeMap p F (N.val i)) ≤ L) (k : ℕ) :
    colength ((packed d N i L).comap (k • LinearMap.id)) =
      Fintype.card (d.idx i) * colength (L.comap (k • LinearMap.id)) := by
  let K := L.map (codeMap p F (N.val i))
  have hc : (K.comap (k • LinearMap.id)).comap (codeMap p F (N.val i)) =
      L.comap (k • LinearMap.id) := by
    conv_rhs => rw [← comap_map_eq _ hk]
    ext x
    simp only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, map_nsmul, K]
  have h := ((Link.mapSurj _ code_surj hk).sized hL).comap (k • LinearMap.id)
  rw [packed, product_comap, h.product_eq, Nat.card_eq_fintype_card, ← hc,
    h.comap_eq _ code_surj]

lemma comap_other {D : Type} [AddCommGroup D] (L : Lat p D)
    {q : Nat.Primes} (hne : p ≠ q) (k : ℕ) :
    L.comap (q.val^k • LinearMap.id) = L := by
  have hu : IsUnit (q.val : Ainf p) := by
    rw [W.unit_ghost _ 0, map_natCast, cp_norm_nat_unit, Nat.prime_dvd_prime_iff_eq
      p.property q.property]
    exact fun h => hne (Subtype.ext h)
  ext x
  rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul (Ainf p), Nat.cast_pow]
  exact L.smul_mem_iff_of_isUnit (hu.pow k)

variable [PrismAPI] [IsGalois ℚ F]
open PrismRaw

lemma packed_period (hu : Unram F p) (v : FinEmb F p) {a : ℝ} (ha : Attain p a)
    {X : Lat p (Tape.Cell F d N i)} (hX : Sized X ⊤) {j : ℤ} {q : ℕ}
    (hk : ∀ g, LinearMap.ker (codeMap p F (N.val i)) ≤ jet (changeColor v g) j q a)
    (hx : ∀ g, X ≤ packed d N i (jet (changeColor v g) j q a)) :
    Fintype.card (d.idx i) * (Module.finrank ℚ F * (q*a)) ≤ colength X := by
  have h := Chain.product (ι := d.idx i) _ (fun _ => period_chain hu v ha _ hk)
  rw [Nat.card_eq_fintype_card] at h
  rw [← h.len_eq]
  apply hX.colength_le
  intro x hx'
  rw [mem_product]
  intro k
  rw [Submodule.mem_iInf]
  exact fun g => mem_product.mp (hx g hx') k

end OAI.NumberTheory.BSD.RADCOM.Witt

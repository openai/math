module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
import OAI.LinearAlgebra.TensorProduct.Induction
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetLength
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Equations

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open NumberField Length Topology Filter

variable {p : Nat.Primes} {a b c : ℝ}

section
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {K L : Lat p D}

/-- Pay for an inclusion after scalar shift by at most scalar grid length,
if the target kernel factors through a finite digit group. -/
lemma colength_gap (hK : Sized K ⊤) (hL : Sized L ⊤)
    (π : Amb p D →ₗ[Ainf p] Amb p E) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π ≤ K) [Finite E] (hE : Primary p E)
    (ha : 0 ≤ a) (h : ∀ c, Attain p c → a ≤ c → shift L c ≤ K) :
    colength K - colength L ≤ weight p E * a := by
  have key (c : ℝ) (hc : Attain p c) (hle : a ≤ c) :
      colength K - colength L ≤ weight p E * c := by
    let S := K ⊔ shift ⊤ c
    let t : Amb p D →ₗ[Ainf p] Amb p D := theta p c • LinearMap.id
    have hdiff : colength K - colength L ≤ colength S := by
      have hl : L ≤ K.comap t := Submodule.map_le_iff_le_comap.mp (h c hc hle)
      rw [sub_le_comm, show S = K ⊔ LinearMap.range t by rw [LinearMap.range_eq_map]; rfl,
        ← hK.colength_comap]
      exact hL.colength_le hl
    apply hdiff.trans
    have he : colength S = colength (S.map π) :=
      (Link.mapSurj π hπ (hker.trans le_sup_left)).len_eq (hK.up le_sup_left)
    rw [he]
    have he' : colength (shift (⊤ : Lat p E) c) = weight p E * c := by
      rw [(Sized.refl _).shift_eq hE hc, colength_top, zero_add]
    rw [← he']
    apply ((Tight.refl _).shift hE hc).sized.colength_le
    rw [← map_shift_top _ hπ]
    exact Submodule.map_mono le_sup_right
  obtain ⟨f,hf,hf'⟩ := Attain.tendsto_above p ha
  exact ge_of_tendsto' (hf.const_mul _) fun n => key _ (hf' n).1 (hf' n).2

lemma Row.pow_mem (r : Row p D) {q : ℕ} (hq : r.k ≤ q) (x : Amb p D) :
    p.val^q • x ∈ r.ker a := by
  rw [Row.ker, LinearMap.mem_ker, map_nsmul, nsmul_eq_mul]
  have h : Ideal.Quotient.mk (rect p r.k a) ((p.val : Ainf p)^q) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_rect]
    exact W.deep_of_p_pow_dvd (pow_dvd_pow _ hq)
  rw [map_pow, map_natCast] at h
  rw [Nat.cast_pow, h, zero_mul]

lemma Rows.uniform_max (rs : List (Row p D)) :
    (uniform rs (max a 0)).ker = (uniform rs a).ker := by
  rcases le_total 0 a with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h]
    ext x
    simp only [mem_uniform, Row.ker_nonpos _ h, Row.ker_nonpos _ (le_refl (0:ℝ))]

end

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [PrismAPI]
variable (σ : F →+* Cp p) (q : ℕ) (rs : List (Row p (𝓞 F)))
variable (hrs : ∀ r ∈ rs, r.k ≤ q)

local notation "J" => jet σ 0 q
local notation "R" => (fun u => Rows.ker (Rows.uniform rs u))
local notation "d" => (Module.finrank ℚ F : ℝ)

lemma jet_row_step (ha : Attain p a) (hab : a ≤ b) :
    colength (J b ⊓ R a) = colength (J a ⊓ R a) + q*(b-a) := by
  have hl : shift ⊤ a ≤ R a :=
    fun _ hx => (Rows.mem_uniform rs).mpr fun r _ => r.shift_le ha le_rfl hx
  have he : J a ⊔ R a = J b ⊔ R a := by
    rw [← jet_add_shift ha hab, sup_assoc, sup_eq_right.mpr hl]
  have hR : Sized (R a) ⊤ := Rows.sized _
  have ha' := (show Sized (J a) ⊤ from jet_sized).modular hR
  have hb' := (show Sized (J b) ⊤ from jet_sized).modular hR
  rw [he, jet_length, max_eq_left ha.nonneg] at ha'
  rw [jet_length, max_eq_left (ha.nonneg.trans hab)] at hb'
  linarith only [ha', hb']

include hrs

lemma jet_row_cost (ha : Attain p a) (hab : a ≤ b) (hb : b ≤ Real.log p.val) :
    colength (J b ⊓ R b) - colength (J a ⊓ R a) ≤ d*q*(b-a) := by
  have hn : p.val^q = p.val^q := rfl
  have := code_neZero hn
  rw [← code_weight hn]
  refine colength_gap (jet_sized.inf (Rows.sized _)) (jet_sized.inf (Rows.sized _))
    _ code_surj ?_ (code_primary hn) (sub_nonneg.mpr hab) ?_
  · refine le_inf (code_ker_le_jet hn (by simpa [pitch])) ?_
    rw [code_ker]
    rintro _ ⟨x,rfl⟩
    exact (Rows.mem_uniform rs).mpr fun r hr => r.pow_mem (hrs r hr) x
  · intro c hc hc'
    rw [shift_le_iff]
    intro x hx
    refine ⟨jet_anti _ _ _ (sub_le_iff_le_add.mp hc') ((smul_mem_jet hc ha).mpr hx.1), ?_⟩
    exact (Rows.uniform_smul rs hc x).mpr (Rows.uniform_anti rs (sub_le_comm.mp hc') hx.2)

lemma jet_increment_nonneg (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.log p.val) :
    colength (J b ⊓ R b) - colength (J b ⊓ R a) ≤ (d*q-q)*(b-a) := by
  obtain ⟨f,hf,hf'⟩ := Attain.tendsto_below p ha
  apply ge_of_tendsto' ((hf.const_sub b).const_mul _)
  intro n
  obtain ⟨hn,hna⟩ := hf' n
  have hlen : colength (J b ⊓ R (f n)) ≤ colength (J b ⊓ R a) :=
    (jet_sized.inf (Rows.sized _)).colength_le (inf_le_inf le_rfl (Rows.uniform_anti rs hna))
  rw [jet_row_step σ q rs hn (hna.trans hab)] at hlen
  have hcost := jet_row_cost σ q rs hrs hn (hna.trans hab) hb
  linarith only [hlen, hcost]

lemma jet_increment (hab : a ≤ b) (hb : b ≤ Real.log p.val) :
    colength (J b ⊓ R b) - colength (J b ⊓ R a) ≤ (d*q-q)*(max b 0 - max a 0) := by
  simpa only [jet_max, Rows.uniform_max] using
    jet_increment_nonneg σ q rs hrs (le_max_right a _)
      (max_le_max hab le_rfl) (max_le hb (W.log_pos p).le)

end OAI.NumberTheory.BSD.RADCOM.Witt

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open NumberField Length Real

variable {p : Nat.Primes} {F : Type} [Field F]
local notation "T" => Over F (Ainf p)

open OAI.NumberTheory.HeckeWeil.Tile (code)
open scoped TensorProduct

variable {σ : F →+* Cp p} {q : ℕ} {a b : ℝ} {x : Over F (Ainf p)}

def twist (j : ℤ) : T →+* T := Over.map (W.phi j).toRingHom

lemma twist_tmul (j : ℤ) (r : Ainf p) (y : 𝓞 F) :
    twist j (r ⊗ₜ[ℤ] y) = W.phi j r ⊗ₜ y :=
  Over.map_tmul ..

lemma twist_ev (σ : F →+* Cp p) (j k : ℤ) (x : T) :
    W.branchEval σ k (twist j x) = W.branchEval σ (k+j) x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y => simp [twist_tmul]
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma twist_neg (j : ℤ) (x : T) : twist (-j) (twist j x) = x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y => simp [twist_tmul, W.phi_phi]
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma twist_jet (j k : ℤ) (ha : Attain p a) (h : x ∈ jet σ (k+j) q a) :
    twist j x ∈ jet σ k q ((p.val:ℝ)^j*a) := by
  refine jet_map_of _ (twist_ev _ _ _) ha (ha.phi _) ?_ h
  rw [twist, Over.map_ofL]
  exact map_dvd _ (ha.assoc_phi j).dvd

lemma twist_jet_iff (j : ℤ) (ha : Attain p a) :
    twist j x ∈ jet σ 0 q ((p.val:ℝ)^j*a) ↔ x ∈ jet σ j q a := by
  constructor
  · intro hx
    rw [← add_neg_cancel j] at hx
    have := twist_jet (-j) j (ha.phi _) hx
    rwa [twist_neg, ← mul_assoc, zpow_neg, inv_mul_cancel₀ (W.qpow_pos _ _).ne', one_mul] at this
  · intro hx
    exact twist_jet _ _ ha (by simpa)

variable {D : Type} [AddCommGroup D]

lemma Row.twist_iff (r : Row p D) (j : ℤ) (f : 𝓞 F →+ D) :
    ambMap p f (twist j x) ∈ r.ker ((p.val:ℝ)^j*a) ↔
      ambMap p f x ∈ (r.phi (-j)).ker a := by
  obtain ⟨ι,inst,s,y,rfl⟩ := amb_sum x
  simp only [map_sum, twist_tmul, ambMap_tmul, mem_ker_sum, phi]
  rw [← W.deep_phi (h := a) j]
  simp [W.phi_phi]

variable (rs : List (Row p D)) (f : 𝓞 F →+ D)
variable [NumberField F] [IsGalois ℚ F] [PrismAPI]

lemma conversion_down (hb : Attain p b)
    (h : ∀ x, ambMap p f x ∈ (Rows.uniform rs b).ker ↔ x ∈ jet σ 0 q b)
    (ha : Attain p a) (hle : a ≤ b) :
    ambMap p f x ∈ (Rows.uniform rs a).ker ↔ x ∈ jet σ 0 q a := by
  have hd := hb.sub ha hle
  rw [← smul_mem_jet hd ha, sub_add_cancel, ← h, map_smul, Rows.uniform_smul rs hd,
    sub_sub_cancel]

lemma conversion_iff (hb : Attain p b)
    (h : ∀ x, ambMap p f x ∈ (Rows.uniform rs b).ker ↔ x ∈ jet σ 0 q b)
    (j : ℤ) (hle : (p.val:ℝ)^j*a ≤ b) :
    ambMap p f x ∈ (Rows.uniform (rs.map fun r => r.phi (-j)) a).ker ↔
      x ∈ jet σ j q a := by
  have hat (c : ℝ) (hc : Attain p c) (hca : c ≤ a) :
      ambMap p f x ∈ (Rows.uniform (rs.map fun r => r.phi (-j)) c).ker ↔
        x ∈ jet σ j q c := by
    have hcb := (mul_le_mul_of_nonneg_left hca (W.qpow_pos p j).le).trans hle
    rw [← twist_jet_iff j hc, ← conversion_down rs f hb h (hc.phi _) hcb]
    simp only [Rows.mem_uniform, List.mem_map, Row.twist_iff]
    simp
  rw [mem_jet_all]
  constructor
  · exact fun hx c hc hca => (hat c hc hca).mp (Rows.uniform_anti _ hca hx)
  · exact fun hx => Rows.uniform_of_lt _ fun c hc hca =>
      (hat c hc hca.le).mpr (hx c hc hca.le)

lemma converts_of_cap {n : ℕ} (l : List (Row p (OAI.NumberTheory.HeckeWeil.Tile.Box F n)))
    (hb : Attain p b)
    (h : ((Rows.uniform l b).ker).comap (codeMap p F n) = jet σ 0 q b) :
    Converts σ q b l := by
  intro j c hc l'
  have he : l'.ker.comap (codeMap p F n) = jet σ j q c := by
    refine Submodule.ext fun x => conversion_iff l (code F n) hb ?_ j hc
    intro y
    rw [← h]
    rfl
  rw [Rows.ker_comp, ← he, Submodule.map_comap_eq_of_surjective code_surj]
  exact ⟨rfl,rfl⟩

lemma conversion (σ : F →+* Cp p) {q k : ℕ} (hk : q ≤ k) {n : ℕ} (hn : n = p.val^k) :
    ∃ rs : List (Row p (OAI.NumberTheory.HeckeWeil.Tile.Box F n)),
      Converts σ q (((k : ℝ) - q + 1) * Real.log p.val) rs := by
  let b := ((k : ℝ) - q + 1) * Real.log p.val
  have hb : Attain p b := by
    have := (Attain.log p).mul_nat (k-q+1)
    rwa [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one, mul_comm] at this
  let K := jet σ 0 q b
  have hker : LinearMap.ker (codeMap p F n) ≤ K :=
    code_ker_le_jet hn (by simp [b, pitch, mul_comm])
  have := code_neZero hn
  have hs : shift ⊤ b ≤ K.map (codeMap p F n) := by
    rw [← map_shift_top (codeMap p F n) code_surj]
    exact Submodule.map_mono (shift_top_le_jet hb)
  obtain ⟨l, hl⟩ := equations (code_primary hn) _ ((jet_chain hb).tight.code n) hb hs
  refine ⟨l, converts_of_cap l hb ?_⟩
  rw [hl, comap_map_eq _ hker]

end OAI.NumberTheory.BSD.RADCOM.Witt

/-! ## Force and service providers -/

namespace OAI.NumberTheory.BSD.RADCOM.Witt
open OAI.NumberTheory.RankCircuits NumberField
open scoped TensorProduct

public theorem jetRowAPI [PrismAPI] : JetRowAPI where
  length := jet_length
  increment σ q rs hrs _ _ := jet_increment σ q rs hrs
  conversion := conversion

namespace Force

variable (p : Nat.Primes) (B : Type*) [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]

def window (k : ℕ) (a : ℝ) : Ideal (W p B) where
  carrier := {x | W.Deep k a x}
  zero_mem' := W.deep_zero
  add_mem' := W.Deep.add
  smul_mem' _ _ hx := W.Deep.mul_left hx _

lemma scalar (k : ℕ) (a : ℝ) :
    rect p k a ≤ (window p B k a).comap (W.scalar B) := by
  intro x hx
  rw [mem_rect] at hx
  refine hx.apply (W.scalar B).toAddMonoidHom ?_
  intro r y
  rw [W.scalar_self]
  exact map_mul (W.scalar B) r y

def scalarMap (k : ℕ) (a : ℝ) :
    (Ainf p ⧸ rect p k a) →+* (W p B ⧸ window p B k a) :=
  Ideal.quotientMap _ (W.scalar B) (scalar p B k a)

variable {p} {F : Type} [Field F] (r : Row p (𝓞 F)) (a : ℝ)

def read : Over F (W p B) →ₗ[W p B] (W p B ⧸ window p B r.k a) :=
  ((scalarMap p B r.k a).toAddMonoidHom.comp (r.read a)).toIntLinearMap.liftBaseChange _

lemma read_tmul (x : W p B) (y : 𝓞 F) :
    read B r a (x ⊗ₜ y) = Ideal.Quotient.mk _ (x * W.scalar B (r.val y)) := by
  rw [read, LinearMap.liftBaseChange_tmul, map_mul]
  rfl

lemma read_map (x : Over F (Ainf p)) :
    read B r a (Over.map (W.scalar B) x) = scalarMap p B r.k a (r.readLin a x) := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [Over.map_tmul, read_tmul, ← map_mul, r.read_tmul]
    rfl

variable [NumberField F] [IsGalois ℚ F] [PrismAPI]

lemma generator (σ : F →+* Cp p) (q : ℕ) :
    ∃ g ∈ (W.branch σ 0 ^ q : Ideal (Over F (Ainf p))),
      ∀ y ∈ W.branch σ 0 ^ q, Over.map (W.scalar B) g ∣ y := by
  obtain ⟨P,-⟩ := PrismAPI.fine σ 0 1 one_pos
  let i : WPrism.Node F 0 := (⟨0,le_rfl⟩,1)
  have he (x : P.T) :
      Over.map (W.scalar B) (P.overMap (Cp p) x) = P.overMap B x := by
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      simp only [WPrism.overMap, WPrism.wmap, Over.map_tmul, RingHom.comp_apply, W.scalar_self]
  refine ⟨_, (P.mem_branch_pow i q _).mpr (dvd_refl _), ?_⟩
  intro y hy
  rw [map_pow, he]
  exact (P.mem_branch_pow i q _).mp hy

variable {σ : F →+* Cp p} {q : ℕ}

lemma read_zero (hr : jet σ 0 q a ≤ r.ker a)
    {z : Over F (W p B)} (hz : z ∈ W.branch σ 0 ^ q) :
    read B r a z = 0 := by
  obtain ⟨g, hg, hd⟩ := generator B σ q
  obtain ⟨u,rfl⟩ := hd z hz
  clear hz
  induction u using TensorProduct.inductionWithZero with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | tmul x y =>
    have he : x ⊗ₜ[ℤ] y = x • Over.map (W.scalar B) (Over.ofR (Ainf p) y) := by
      rw [Over.ofR_apply, Over.map_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h0 : r.readLin a (g * Over.ofR (Ainf p) y) = 0 :=
      hr (branch_pow_le_jet (Ideal.mul_mem_right _ _ hg))
    rw [he, mul_smul_comm, ← map_mul, map_smul, read_map, h0, map_zero, smul_zero]

end Force

public theorem jetForceAPI [PrismAPI] : JetForceAPI where
  force x y h r a hr := by
    have h0 := Force.read_zero _ r a hr h
    simp only [map_sum, Force.read_tmul] at h0
    rw [← map_sum, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0

end OAI.NumberTheory.BSD.RADCOM.Witt

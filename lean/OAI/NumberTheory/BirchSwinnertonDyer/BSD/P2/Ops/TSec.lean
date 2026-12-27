module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

variable {K : Type} (pens : K → Pencil)

structure TSec where
  s : Sec pens
  weight : K → ℕ
  pure : s.Pure weight
  entire : s.Entire
  ne : s ≠ 0

namespace TSec

local notation "𝕂" => AlgebraicClosure ℚ

variable {pens} {σ τ : TSec pens}

@[ext] lemma ext (h : σ.s = τ.s) : σ = τ := by
  cases σ; cases τ; cases h
  congr
  exact Sec.Pure.unique (by assumption) (by assumption) (by assumption)

lemma s_injective : Function.Injective (s (pens:=pens)) := fun _ _ => ext

lemma weight_eq {d} (h : σ.s.Pure d) : σ.weight = d :=
  σ.pure.unique h σ.ne

def width (σ : TSec pens) (k : K) : ℕ := σ.weight k * (pens k).deg

lemma width_eq_iff : σ.width = τ.width ↔ σ.weight = τ.weight := by
  simp [funext_iff,width, (pens _).deg_pos.ne']

variable (pens)

def ofMon (m : MMon pens) : TSec pens :=
  ⟨_,_, Sec.pure_ofMon pens m, Sec.entire_ofMon pens m, Sec.ofMon_ne_zero pens m⟩

@[simp] lemma s_ofMon (m) : (ofMon pens m).s = Sec.ofMon pens m := rfl
@[simp] lemma weight_ofMon (m) : (ofMon pens m).weight = MMon.weight pens m := rfl

def gen (k : K) (g) := ofMon pens (MMon.solo pens k ((pens k).mGen g))
def X (k : K) := ofMon pens (MMon.solo pens k (pens k).mX)
def Y (k : K) := ofMon pens (MMon.solo pens k (pens k).mY)

@[simp] lemma s_gen (k g) : (gen pens k g).s = Sec.gen pens k g := rfl
@[simp] lemma s_X (k) : (X pens k).s = Sec.X pens k := rfl
@[simp] lemma s_Y (k) : (Y pens k).s = Sec.Y pens k := rfl

section
variable [DecidableEq K]

lemma weight_gen (k g) : (gen pens k g).weight = Pi.single k ((pens k).start g) :=
  weight_eq (Sec.pure_gen pens k g)
lemma weight_X (k) : (X pens k).weight = Pi.single k 1 := weight_eq (Sec.pure_X pens k)
lemma weight_Y (k) : (Y pens k).weight = Pi.single k 1 := weight_eq (Sec.pure_Y pens k)

lemma width_X (k) : (X pens k).width = Pi.single k (pens k).deg := by
  funext i; by_cases h : i = k <;> simp [width,weight_X,h]
lemma width_Y (k) : (Y pens k).width = Pi.single k (pens k).deg := by
  funext i; by_cases h : i = k <;> simp [width,weight_Y,h]
end

variable {pens}

instance : One (TSec pens) :=
  ⟨⟨1,0,Sec.pure_one _,Sec.entire_one _, Sec.ofMon_ne_zero pens _⟩⟩

@[simp] lemma s_one : (1 : TSec pens).s = 1 := rfl
@[simp] lemma weight_one : (1 : TSec pens).weight = 0 := rfl
@[simp] lemma width_one : (1 : TSec pens).width = 0 := by funext; simp [width]

instance : Neg (TSec pens) :=
  ⟨fun σ => ⟨-σ.s,σ.weight,σ.pure.neg,σ.entire.neg,neg_ne_zero.mpr σ.ne⟩⟩

@[simp] lemma s_neg : (-σ).s = -σ.s := rfl
@[simp] lemma weight_neg : (-σ).weight = σ.weight := rfl
@[simp] lemma width_neg : (-σ).width = σ.width := rfl

variable [Finite K]

instance : Mul (TSec pens) :=
  ⟨fun σ τ => ⟨_,_,σ.pure.mul τ.pure,σ.entire.mul τ.entire,mul_ne_zero σ.ne τ.ne⟩⟩

instance : Pow (TSec pens) ℕ :=
  ⟨fun σ n => ⟨_,_,σ.pure.pow n,σ.entire.pow n,pow_ne_zero n σ.ne⟩⟩

@[simp] lemma s_mul : (σ*τ).s = σ.s * τ.s := rfl
@[simp] lemma s_pow (n : ℕ) : (σ^n).s = σ.s ^ n := rfl
@[simp] lemma weight_mul : (σ*τ).weight = σ.weight + τ.weight := rfl
@[simp] lemma weight_pow (n : ℕ) : (σ^n).weight = n • σ.weight := rfl
@[simp] lemma width_mul : (σ*τ).width = σ.width + τ.width := by
  funext; simp [width,add_mul]
@[simp] lemma width_pow (n : ℕ) : (σ^n).width = n • σ.width := by
  funext; simp [width,mul_assoc]

instance : CommMonoid (TSec pens) :=
  s_injective.commMonoid s s_one (fun _ _ => s_mul) fun _ => s_pow

instance : IsCancelMul (TSec pens) where
  mul_left_cancel σ _ _ h := ext (mul_left_cancel₀ σ.ne (congrArg s h))
  mul_right_cancel σ _ _ h := ext (mul_right_cancel₀ σ.ne (congrArg s h))

def sHom : TSec pens →* Sec pens := ⟨⟨s,s_one⟩, fun _ _ => s_mul⟩

@[simp] lemma sHom_apply : sHom σ = σ.s := rfl

@[simp] lemma s_prod {ι : Type*} (t : Finset ι) (f : ι → TSec pens) :
    (∏ i ∈ t, f i).s = ∏ i ∈ t, (f i).s := map_prod sHom f t

@[simp] lemma weight_prod {ι : Type*} (t : Finset ι) (f : ι → TSec pens) :
    (∏ i ∈ t, f i).weight = ∑ i ∈ t, (f i).weight := by
  classical induction t using Finset.induction_on <;> simp_all

@[simp] lemma width_prod {ι : Type*} (t : Finset ι) (f : ι → TSec pens) :
    (∏ i ∈ t, f i).width = ∑ i ∈ t, (f i).width := by
  classical induction t using Finset.induction_on <;> simp_all

variable (pens)

lemma ofMon_factor [Fintype K] (m) :
    ofMon pens m = ∏ k, gen pens k (m k).gen * X pens k ^ (m k).x * Y pens k ^ (m k).y := by
  apply ext; simp [Sec.ofMon_factor]

def scalar {a : 𝕂} (h : IsIntegral ℤ a) (h0 : a ≠ 0) : TSec pens :=
  ⟨_, _, Sec.pure_algebraMap pens a, Sec.entire_algebraMap pens h, (map_ne_zero _).mpr h0⟩

@[simp] lemma s_scalar {a : 𝕂} (h : IsIntegral ℤ a) (h0 : a ≠ 0) :
    (scalar pens h h0).s = algebraMap 𝕂 (Sec pens) a := rfl

@[simp] lemma weight_scalar {a : 𝕂} (h : IsIntegral ℤ a) (h0 : a ≠ 0) :
    (scalar pens h h0).weight = 0 := rfl

@[simp] lemma width_scalar {a : 𝕂} (h : IsIntegral ℤ a) (h0 : a ≠ 0) :
    (scalar pens h h0).width = 0 := by funext; simp [width]

variable {pens}

/-- Nontrivial addition of pure sections has common weight. -/
lemma weight_eq_add {υ : TSec pens} (h : σ.s = τ.s + υ.s) :
    σ.weight = τ.weight ∧ σ.weight = υ.weight := by
  have e : τ.weight = υ.weight := by
    by_contra en
    obtain ⟨m, hm⟩ := Sec.exists_coeff_ne_zero τ.ne
    obtain ⟨n, hn⟩ := Sec.exists_coeff_ne_zero υ.ne
    have em := τ.pure m hm
    have en' := υ.pure n hn
    have hm' : σ.s.coeff m ≠ 0 := by
      simpa [h, Sec.pure_iff.mp υ.pure m (em ▸ en)] using hm
    have hn' : σ.s.coeff n ≠ 0 := by
      simpa [h, Sec.pure_iff.mp τ.pure n (en' ▸ Ne.symm en)] using hn
    exact en (em.symm.trans <| (σ.pure m hm').trans <| (σ.pure n hn').symm.trans en')
  suffices e' : σ.weight = τ.weight from ⟨e',e'.trans e⟩
  exact weight_eq (h ▸ τ.pure.add (e ▸ υ.pure))

/-- A part of a section, supported on a nonempty set of its support. -/
def partS (σ : TSec pens) (t : Finset (MMon pens)) : Sec pens :=
  ∑ m ∈ t, Sec.single pens m (σ.s.coeff m)

lemma coeff_partS [DecidableEq (MMon pens)] (σ : TSec pens) (t : Finset (MMon pens)) (m) :
    (σ.partS t).coeff m = if m ∈ t then σ.s.coeff m else 0 := by
  simp [partS,Finsupp.single_apply]

lemma support_partS {t} (ht : t ⊆ σ.s.support) : (σ.partS t).support = t := by
  classical
  ext m
  rw [Sec.mem_support, coeff_partS]
  by_cases h : m ∈ t
  · simp [h,(σ.s.mem_support m).mp (ht h)]
  · simp [h]

def part (σ : TSec pens) (t) (ht : t ⊆ σ.s.support) (hne : t.Nonempty) : TSec pens where
  s := σ.partS t
  weight := σ.weight
  pure := Sec.pure_sum fun m hm =>
    σ.pure m ((σ.s.mem_support m).mp (ht hm)) ▸ Sec.pure_single pens m _
  entire := Sec.entire_sum fun m _ => Sec.entire_single pens m (σ.entire m)
  ne h := by
    have e := support_partS ht
    obtain ⟨m,hm⟩ := hne
    rw [← e,h,Sec.mem_support] at hm
    simp at hm

@[simp] lemma support_part {t} (ht : t ⊆ σ.s.support) (hne : t.Nonempty) :
    (σ.part t ht hne).s.support = t := support_partS ht

omit [Finite K] in
lemma support_nonempty (σ : TSec pens) : σ.s.support.Nonempty :=
  let ⟨m, hm⟩ := Sec.exists_coeff_ne_zero σ.ne
  ⟨m,(σ.s.mem_support m).mpr hm⟩

omit [Finite K] in
lemma card_pos (σ : TSec pens) : 0 < σ.s.support.card :=
  Finset.card_pos.mpr σ.support_nonempty

omit [Finite K] in
lemma coeff_ne_zero {m} (hm : m ∈ σ.s.support) : σ.s.coeff m ≠ 0 :=
  (σ.s.mem_support m).mp hm

lemma support_singleton {m} (h : σ.s.support = {m}) :
    σ = scalar pens (σ.entire m) (coeff_ne_zero <| by simp [h]) * ofMon pens m := by
  apply ext
  simpa [h, Algebra.smul_def] using σ.s.sum_ofMon.symm

/-- Split a support of size ≥ 2 approximately in half. -/
lemma split (σ : TSec pens) (h : 1 < σ.s.support.card) :
    ∃ τ υ : TSec pens, σ.s = τ.s + υ.s ∧ Disjoint τ.s.support υ.s.support ∧
    τ.s.support.card = σ.s.support.card / 2 ∧
    υ.s.support.card = (σ.s.support.card + 1) / 2 := by
  classical
  obtain ⟨t,ht,he⟩ := Finset.exists_subset_card_eq
    (show σ.s.support.card / 2 ≤ σ.s.support.card by omega)
  let u := σ.s.support \ t
  have hu : u ⊆ σ.s.support := Finset.sdiff_subset
  have he' : u.card = (σ.s.support.card + 1) / 2 := by
    rw [Finset.card_sdiff_of_subset ht]
    omega

  refine ⟨σ.part t ht (Finset.card_pos.mp (by omega)),
    σ.part u hu (Finset.card_pos.mp (by omega)), ?_, by simp [he,he',u,Finset.disjoint_sdiff]⟩
  change σ.s = σ.partS t + σ.partS u
  rw [add_comm, partS, partS, Finset.sum_sdiff ht, Sec.sum_single]

end TSec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CapPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# Product formula for scored arrays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter Flat

variable {F : Type} [Field F] [NumberField F] [Places F]
    {I J : Type}

namespace PF

/-- Powered sector, i.e. finite rectangular cut with all margins fixed. -/
structure Face (G : Format Point I) (a : I → F) where
  N : Type
  [ft : Fintype N]
  [ne : Nonempty N]
  s : Set (N → I)
  [fin : Finite s]
  rect : (Format.pi fun _ => G).Rect s
  head : s
  fixed : ∀ v : I → ℝ, G.ASep v → ∀ j : s, ∑ n, v (j.val n) = ∑ n, v (head.val n)
  nonzero : (∏ n, a (head.val n)) ≠ 0

attribute [instance] Face.ft Face.ne Face.fin

namespace Face

variable {G : Format Point I} {a : I → F} (S : Face G a)

def tensor : Ten Point F :=
  .of ((Format.pi fun _ => G).sub S.rect) (fun j => ∏ n, a (j.val n))

omit [NumberField F] [Places F] in
theorem nz : S.tensor.NZ := fun e => S.nonzero (congrFun e S.head)

abbrev mass : ℝ := Fintype.card S.N

omit [NumberField F] [Places F] in
theorem mass_pos : 0 < S.mass := by unfold mass; positivity

def total (v : I → ℝ) := ∑ n, v (S.head.val n)

theorem basic {v} (ha : BasicAt v a) : S.tensor.BasicAt v :=
  fun j => BasicAt.pi (fun _ => ha) j.val

omit [NumberField F] [Places F] in
theorem upper {p : TF Point F} {L : Layout Point I} (hf : L.fmt = G)
    {x : ℝ} (h : p.price L a ≤ x) :
    p.real S.tensor + S.total L.score ≤ S.mass * x := by
  subst G
  rw [← EReal.coe_le_coe_iff, EReal.coe_add]
  rw [← wbIncl_coe (p.real _), p.coe_real S.nz]
  apply (p.sector_le L a S.rect (c := S.total L.score)
    (fun j hj => (S.fixed _ L.sep ⟨j,hj⟩).ge)).trans
  rw [show S.mass*x = _ from (nsmul_eq_mul (Fintype.card S.N) x).symm, EReal.coe_nsmul]
  exact nsmul_le_nsmul_right h _

end Face

omit [NumberField F] [Places F] in
theorem exists_face (p : TF Point F) (L : Layout Point I) (a : I → F)
    {x : ℝ} (h : (x:EReal) < p.price L a) :
    ∃ S : Face L.fmt a, S.mass * x < p.real S.tensor + S.total L.score := by
  obtain ⟨N,_,_,s,_,hr,i,hf,hn,h⟩ := p.exists_sector L a h
  let S : Face L.fmt a := ⟨N,s,hr,i,fun _ hv j => hf _ hv _ j.2,hn⟩
  use S
  rw [← WithBot.coe_lt_coe, WithBot.coe_add, p.coe_real S.nz]
  exact h

def here (v : FPlace F) (t : Temp) (i : (supply F).Ω v t) : TF Point F :=
  ((supply F).loc v t i).pullCoeff (CPlus.embed v)

theorem le_geo (L : Layout Point I) {v : FPlace F} {a : I → F} (ha : BasicAt v a)
    (t : Temp) (i : (supply F).Ω v t) :
    (here v t i).price L a ≤ (supply F).geo.price L a := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := EReal.exists_between_coe_real h
  obtain ⟨S,hS⟩ := exists_face _ L a hx'
  refine (S.upper rfl hx.le).not_gt (hS.trans_le ?_)
  apply add_le_add_left
  rw [← WithBot.coe_le_coe, TF.coe_real _ S.nz, TF.coe_real _ S.nz]
  exact (supply F).loc_le _ _ _ _ (S.basic ha)

/-! ### Archimedean budgets -/

/-- Bound on all finite ℓ¹ masses. -/
structure Total (f : I → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ f i
  bound : ∀ s : Finset I, ∑ i ∈ s, f i ≤ b

namespace Total
variable {f : I → ℝ} {g : J → ℝ} {b c : ℝ}

theorem nonneg_bound (h : Total f b) : 0 ≤ b := by simpa using h.bound ∅

theorem mono (h : Total f b) {f' : I → ℝ} (hn : ∀ i, 0 ≤ f' i) (hle : ∀ i, f' i ≤ f i) :
    Total f' b := ⟨hn, fun s => (Finset.sum_le_sum fun i _ => hle i).trans (h.bound s)⟩

theorem finite [Fintype I] (hn : ∀ i, 0 ≤ f i) (h : ∑ i, f i ≤ b) : Total f b :=
  ⟨hn, fun s => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => hn i)).trans h⟩

theorem prod (h : Total f b) (k : Total g c) :
    Total (fun r : I × J => f r.1 * g r.2) (b*c) := by
  classical
  refine ⟨fun _ => mul_nonneg (h.nonneg _) (k.nonneg _), fun s => ?_⟩
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun _ ha => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ ha⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    mul_nonneg (h.nonneg _) (k.nonneg _))).trans
  rw [Finset.sum_product, ← Finset.sum_mul_sum]
  exact mul_le_mul (h.bound _) (k.bound _) (Finset.sum_nonneg fun _ _ => k.nonneg _) h.nonneg_bound

theorem pi {N : Type} [Fintype N] {I : N → Type} {f : ∀ n, I n → ℝ}
    {b : N → ℝ} (h : ∀ n, Total (f n) (b n)) :
    Total (fun r : ∀ n, I n => ∏ n, f n (r n)) (∏ n, b n) := by
  classical
  have hn (r : ∀ n, I n) : 0 ≤ ∏ n, f n (r n) :=
    Finset.prod_nonneg fun _ _ => (h _).nonneg _
  refine ⟨hn,fun s => ?_⟩
  let t n := s.image (fun r => r n)
  have hs : s ⊆ Fintype.piFinset t :=
    fun _ ha => Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ ha
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hn _)).trans
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (h _).nonneg _)
    (fun _ _ => (h _).bound _)

end Total

def Fits (a : I → F) (g : I → IPlace F → ℝ) (b : ℝ) : Prop :=
  ∀ σ, Total (fun i => σ.abs (a i) * Real.exp (-g i σ)) b

theorem fit {a : I → F} {g : I → IPlace F → ℝ} {b : ℝ}
    (h : ∀ (σ : IPlace F) (s : Finset I), ∑ i ∈ s, σ.abs (a i) * Real.exp (-g i σ) ≤ b) :
    Fits a g b :=
  fun σ => ⟨fun _ => mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le,h σ⟩

namespace Fits

theorem prod {a : I → F} {g} {a' : J → F} {g'} (h : Fits a g 1) (k : Fits a' g' 1) :
    Fits (fun r : I × J => a r.1 * a' r.2) (fun r => g r.1 + g' r.2) 1 := by
  intro σ
  simpa [neg_add,Real.exp_add,mul_assoc,mul_left_comm,mul_comm] using (h σ).prod (k σ)

theorem sum {Λ : Type} [Finite Λ] {a : Λ → I → F} {g}
    (h : ∀ l, Fits (a l) g 1) :
    Fits (fun i => ∑ᶠ l, a l i) g (Nat.card Λ) := by
  let := Fintype.ofFinite Λ
  apply fit
  intro σ s
  calc
    _ ≤ ∑ i ∈ s, ∑ l, σ.abs (a l i) * Real.exp (-g i σ) := Finset.sum_le_sum fun i _ => by
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (AbsoluteValue.sum_le ..) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s:=Finset.univ)
        (fun l _ => (h l σ).bound s)

theorem pi {N : Type} [Fintype N] {I : N → Type} {a : ∀ n, I n → F}
    {g : ∀ n, I n → IPlace F → ℝ} {b : N → ℝ}
    (h : ∀ n, Fits (a n) (g n) (b n)) :
    Fits (fun r : ∀ n, I n => ∏ n, a n (r n)) (fun r => ∑ n, g n (r n)) (∏ n, b n) := by
  intro σ
  simpa [Finset.sum_apply, ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib] using
    Total.pi (fun n => h n σ)

end Fits

private theorem archNorm_le [Fintype I] (a : I → F) (σ : IPlace F) :
    archNorm σ a ≤ ∑ i, σ.abs (a i) := by
  rw [archNorm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg (fun _ _ => σ.abs.nonneg _), ?_⟩
  simp only [sq]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun _ _ => σ.abs.nonneg _) hi) (σ.abs.nonneg _)

theorem Face.height {G : Format Point I} {a : I → F} (S : Face G a)
    {g} {b : ℝ} (hb : 0 < b) (h : Fits a g b) (hg : ∀ σ, G.ASep (fun i => g i σ)) :
    S.tensor.logHeight ≤ S.total (fun i => arch (g i)) + S.mass * Real.log b := by
  let z := ∑ n, g (S.head.val n)
  rw [show _ + _ = arch (z + fun _ => S.mass * Real.log b) by
    rw [map_add, arch_const]
    change _ = arch (∑ n, _) + _
    rw [map_sum]; rfl]
  apply logHeight_le S.nz
  let := Fintype.ofFinite S.s
  intro σ
  have hpow := (Fits.pi (fun _ : S.N => h) σ).bound S.s.toFinset
  rw [Finset.prod_const, Finset.card_univ] at hpow
  have hh : (∑ j : S.s, σ.abs (∏ n, a (j.val n))) * Real.exp (-z σ) ≤ b ^ Fintype.card S.N := by
    rw [Finset.sum_mul]
    refine le_trans (le_of_eq (Finset.sum_bij (fun j _ => j.val)
      (fun j _ => Set.mem_toFinset.mpr j.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun r hr => ⟨⟨r,Set.mem_toFinset.mp hr⟩,Finset.mem_univ _,rfl⟩)
      (fun j _ => ?_))) hpow
    dsimp only [z]
    rw [Finset.sum_apply, Finset.sum_apply, S.fixed _ (hg σ) j]
  rw [Pi.add_apply, Real.exp_add, Face.mass, Real.exp_nat_mul, Real.exp_log hb]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' (Real.exp_pos _)] at hh
  exact (archNorm_le (fun j : S.s => ∏ n, a (j.val n)) σ).trans hh

/-- Aggregate sector/product formula bound on weighted deficits at one temperature.
`x` is (at most) global price, `y` local upper bounds. -/
theorem array (t : Temp) (s : Finset (FPlace F))
    {L L' : Layout Point I} {a : I → F}
    (ha : GoodOutside s a)
    {x : ℝ} {y : ∀ v, (supply F).Ω v t → ℝ}
    (hy : ∀ v, Dom (y v))
    (hx : x ≤ (supply F).geo.price L a)
    (hl : ∀ v i, (here v t i).price L a ≤ y v i)
    {g} {b : ℝ} (hb : 0 < b) (h : Fits a g b) (hg : ∀ σ, L.fmt.ASep (fun i => g i σ))
    {r B : ℝ} (hr : 0 < r)
    (hf : L'.fmt = L.fmt)
    (hs : ∀ i, L'.score i = L.score i + r * (arch (g i) / (t:ℝ)))
    (hbnd : (supply F).geo.price L' a ≤ ↑(x+r*B)) :
    ∑ v ∈ s, wf v * (x - (supply F).mean v t (y v)) ≤ B + Real.log b / t := by
  have weak (u : ℝ) (hu : u < x) :
      ∑ v ∈ s, wf v * (u - (supply F).mean v t (y v)) ≤
        (x-u)/r + (B + Real.log b / t) := by
    obtain ⟨S,hS⟩ := exists_face _ _ _ ((EReal.coe_lt_coe_iff.mpr hu).trans_le hx)
    apply le_of_mul_le_mul_left _ S.mass_pos
    apply le_trans _ (le_trans ((supply F).formula t S.tensor S.nz s
      (fun v hv => S.basic (ha v hv))) ?_) -- goal order
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (wf_pos v).le
      have hm := ((supply F).mean v t).mono
        (((supply F).loc_dom v t (S.tensor.mapCoeff _)).add (Dom.const (S.total L.score)))
        ((hy v).smul S.mass) (fun i => S.upper rfl (hl v i))
      rw [map_add, map_smul, Mean.const, smul_eq_mul] at hm
      linarith only [hm,hS]
    · apply (div_le_div_of_nonneg_right (S.height hb h hg) (by positivity)).trans
      have hle := S.upper hf hbnd
      let z := S.total (fun i => arch (g i))
      have he : S.total L'.score = S.total L.score + r * (z/t) := by
        simp [Face.total, z, hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [he, ← add_assoc] at hle
      have : z/(t:ℝ) ≤ S.mass * ((x-u)/r + B) := by
        apply le_of_mul_le_mul_left _ hr
        rw [mul_left_comm r S.mass, mul_add r, mul_div_cancel₀ _ hr.ne']
        linarith only [hle,hS]
      rw [add_div, ← add_assoc, mul_add, ← mul_div_assoc]
      exact add_le_add this le_rfl
  let M v := (supply F).mean v t (y v)
  have h1 : Continuous (fun u => ∑ v ∈ s, wf v * (u - M v)) := by fun_prop
  have h2 : Continuous (fun u => (x-u)/r + (B + Real.log b / t)) := by fun_prop
  simpa using le_of_tendsto_of_tendsto
    (h1.continuousWithinAt (x:=x) (s:=Set.Iio x))
    h2.continuousWithinAt (Filter.eventually_of_mem self_mem_nhdsWithin weak)

end PF

variable {Λ : Type}

namespace Factor

/-- Existence of an integral representative. -/
def At (v : FPlace F) (A : Factor Point F Λ) : Prop :=
  ∃ (I : Type) (L : Layout Point I) (a : Λ → I → F), A = of L a ∧ ∀ l, BasicAt v (a l)

namespace At
variable {v : FPlace F}

lemma mul {A B : Factor Point F Λ} (h : At v A) (k : At v B) : At v (A*B) := by
  obtain ⟨_, _, _, rfl, ha⟩ := h
  obtain ⟨_, _, _, rfl, hb⟩ := k
  exact ⟨_,_,_,of_mul ..,fun l => BasicAt.prod (ha l) (hb l)⟩

lemma one : At v (1 : Factor Point F Λ) :=
  ⟨_,_,_,one_def,fun _ _ => by simp⟩

lemma cash (x : ℝ) : At v (Factor.cash x : Factor Point F Λ) :=
  ⟨_,_,_,rfl,fun _ _ => by simp⟩

lemma prod {ι : Type*} {f : ι → Factor Point F Λ} (h : ∀ i, At v (f i)) (s : Finset ι) :
    At v (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

lemma record (f : Λ → I) (x : Point) : At v (Factor.record x f : Factor Point F Λ) := by
  classical
  exact ⟨_,_,_,record_def ..,fun _ _ => by split <;> simp⟩

end At
end Factor

variable {v : FPlace F}

lemma BasicAt.sum [Finite Λ] {a : Λ → I → F} (h : ∀ l, BasicAt v (a l)) :
    BasicAt v (fun i => ∑ᶠ l, a l i) := by
  intro i
  let := Fintype.ofFinite Λ
  simp only [finsum_eq_sum_of_fintype]
  classical
  generalize (Finset.univ : Finset Λ) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (v.isNonarchimedean_abs ..).trans (max_le (h l i) ih)

lemma Factor.At.le_geo [Finite Λ] {A : Factor Point F Λ} (h : A.At v)
    (t : Temp) (i : (supply F).Ω v t) :
    (Factor.mapCoeff (CPlus.embed v) A).price ((supply F).loc v t i) ≤ A.price (supply F).geo := by
  obtain ⟨_,_,_,rfl,h⟩ := h
  rw [price_mapCoeff, price_of, price_of]
  exact PF.le_geo _ (BasicAt.sum h) t i

open Polynomial in
lemma Band.entry_le {x : F} (hx : v.abs x ≤ 1) (r : ℕ × ℕ) :
    v.abs (Band.entry x r) ≤ 1 := by
  rcases r with ⟨m,n⟩
  dsimp only [Band.entry]
  induction m generalizing n with
  | zero => simp [coeff_one]; split <;> simp
  | succ m ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_C]
    apply (v.isNonarchimedean_abs ..).trans
    refine max_le ?_ (by rw [map_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (ih n)) hx)
    cases n with
    | zero => simp
    | succ n => rw [coeff_mul_X]; exact ih n

lemma Obs.integral (v : FPlace F) (o : Obs F Λ) (t : Temp) :
    Factor.At v (o.factor t) := by
  rcases o with ⟨⟨A,f,s|d⟩,u⟩
  · unfold Obs.factor Scheme.factor
    refine .mul (.record ..) (.prod (fun i => ?_) _)
    exact .mul ⟨_,_,_,rfl,fun _ r => Band.entry_le (s.integral i _ v) r⟩ (.cash _)
  · exact .mul ⟨_,_,_,rfl,fun _ _ => (d.data t).integral _ _ _ v⟩ (.cash _)

lemma Config.integral (v : FPlace F) (W : Config F Λ) (t : Temp) :
    Factor.At v (W.factor t) := by
  unfold Config.factor
  induction W using Multiset.induction_on with
  | empty => simpa using Factor.At.one
  | cons o W ih => simpa using (o.integral v t).mul ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

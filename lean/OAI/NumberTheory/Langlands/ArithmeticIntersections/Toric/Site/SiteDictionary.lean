module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo
public import Mathlib.NumberTheory.Height.NumberField
public import OAI.NumberTheory.Langlands.GField.Restrict
import OAI.NumberTheory.Langlands.FinPlace.RowSource

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Pick

/-!
# Site dictionary for the packet theorem

Absolute log projective height of a homogeneous coordinate pair, via Mathlib
`Height.logHeight` on the pair over a field of definition. Projective chordal
distance at a finite place, with unit norm vectors. Frobenius.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site
open DyadRoot _root_.NumberField
open scoped _root_.NumberField

variable {P Q : Site} {F : LField}

def columns (F : LField) (P : Site) : Fin 2 → F := ![P.num' F,P.den' F]

/-- Witnesses to the meaning of sites and functions on sites. -/
structure Dictionary : Prop where
  /-- Encodes distinct points. -/
  inj : Function.Injective value
  /-- Exactly zero, infinity and rational multiples of dyadic roots of unity. -/
  range (z) : z ∈ Set.range value ↔ z = some 0 ∨ z = none ∨ ∃ r : ℚ, r ≠ 0 ∧
    ∃ k : ℕ, ∃ ξ : AlgClosure ℚ, ξ ^ (2 ^ k : ℕ) = 1 ∧ z = some (r * ξ)
  /-- Markings used on the grid of all `(2^k)`-th roots. -/
  grid (k : ℕ) (ξ : AlgClosure ℚ) :
    ξ ^ (2 ^ k : ℕ) = 1 ↔ ∃ ζ : grid k, value (ofDyad ζ) = some ξ
  over (F : LField) (P : Site) :
    P.Over F ↔ ∀ x, P.value = some x → x ∈ F.subfield
  cols {F : LField} {P : Site} : P.Over F →
    let c := P.columns F
    c ≠ 0 ∧
    (c 1 = 0 → P.value = none) ∧
    (c 1 ≠ 0 → P.value = some (F.emb (c 0 / c 1))) ∧
    (∀ v : FinPlace F, max (v.toPlace.abv (c 0)) (v.toPlace.abv (c 1)) = 1) ∧
    P.height = Height.logHeight c / Module.finrank ℚ F
  /-- Chordal distance at a finite place, by the determinant and unit normalization. -/
  chordal {F : LField} (v : FinPlace F) {P Q : Site} :
    let c := P.columns F
    let d := Q.columns F
    dist v P Q = v.toPlace.abv (c 0 * d 1 - d 0 * c 1)
  integer {F : LField} (v : FinPlace F) {P Q : Site} :
    P.Over F → Q.Over F → v.p.val ≠ 2 → 0 < contact v P Q →
    ∃ m : ℤ, 1 ≤ m ∧ contact v P Q = m * Real.log v.p.val
  /-- Any Galois representative acting as arithmetic Frobenius on residues. -/
  frob {K : GField} (v : FinPlace K) (σ : AbsGal ℚ) {P : Site} :
    P.Over K.toLField → v.p.val ≠ 2 →
    (∀ x : 𝓞 K, K.proj σ • x - x ^ v.p.val ∈ v.asIdeal) →
    P.galois σ = P.frob v.p ∧
    (P.frob v.p).value = P.value.map σ
  frob_exists {K : GField} (v : FinPlace K) :
    ∃ σ : AbsGal ℚ, ∀ x : 𝓞 K, K.proj σ • x - x ^ v.p.val ∈ v.asIdeal
  frob_bij (p : Nat.Primes) : p.val ≠ 2 → Function.Bijective (Site.frob p)


private lemma Over.finite_unit (h : P.Over F) (v : AbsoluteValue F ℝ)
    (ultra : IsNonarchimedean v) (int : ∀ x : 𝓞 F, v x ≤ 1) :
    max (v (P.num' F)) (v (P.den' F)) = 1 := by
  apply le_antisymm (max_le (int _) (int _))
  obtain ⟨a,b,e⟩ := h.isCoprime
  have eq : (a : F) * P.num' F + (b : F) * P.den' F = 1 := by exact_mod_cast e
  rw [← map_one v, ← eq]
  refine (ultra _ _).trans (max_le_max ?_ ?_) <;>
    rw [map_mul] <;>
    exact mul_le_of_le_one_left (v.nonneg _) (int _)

private lemma Over.columns_ne (h : P.Over F) : P.columns F ≠ 0 := by
  let v : InfinitePlace F := Classical.ofNonempty
  intro e
  have x : max (v (P.columns F 0)) (v (P.columns F 1)) = Real.exp P.height := h.infinite _
  rw [e] at x
  exact (Real.exp_pos _).ne (by simpa using x)

private lemma cols_sup (f : F → ℝ) :
    (⨆ i, f (P.columns F i)) = max (f (P.num' F)) (f (P.den' F)) := by
  have bd := Set.finite_range (fun i => f (P.columns F i))
  refine le_antisymm (ciSup_le ?_) (max_le (le_ciSup bd.bddAbove 0) (le_ciSup bd.bddAbove 1))
  intro i
  fin_cases i
  · exact le_max_left ..
  exact le_max_right ..

private lemma Over.height_columns (h : P.Over F) :
    P.height = Height.logHeight (P.columns F) / Module.finrank ℚ F := by
  have fin (v : FinitePlace F) : (⨆ i, v (P.columns F i)) = 1 := by
    rw [cols_sup]
    refine h.finite_unit v.val v.add_le (fun x => ?_)
    change v (x:F) ≤ 1
    rw [← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one F _ x
  have r := Module.finrank_pos (R := ℚ) (M := F)
  rw [eq_div_iff (by positivity),Height.logHeight,NumberField.mulHeight_eq h.columns_ne]
  simp_rw [fin, cols_sup, h.infinite]
  rw [finprod_one,mul_one,Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.log_pow, Real.log_exp,mul_comm]

private lemma over_value_iff :
    P.Over F ↔ ∀ x, P.value = some x → x ∈ F.subfield := by
  by_cases h : P = infinity
  · simp [h,value]
  rw [value_eq h]
  have d : P.den ∈ F.subfield := by
    rw [← emb_den' (P:=P) (F:=F)]
    exact Subtype.property _
  constructor
  · rintro n _ hx
    rw [← Option.some.inj hx]
    exact F.subfield.div_mem n d
  · intro g
    rw [Over, ← div_mul_cancel₀ P.num (den_ne_zero h)]
    exact F.subfield.mul_mem (g _ rfl) d


private lemma Over.ct_incl {E : LField} (h : P.Over F) (g : Q.Over F) (e : F ≤ E) (w : FinPlace E) :
    contact (w.restrict (LField.incl e)) P Q = contact w P Q := by
  have d : LField.incl e (det' F P Q) = det' E P Q := by
    apply E.emb.injective
    rw [LField.emb_incl,h.emb_det' g,(h.mono e).emb_det' (g.mono e)]
  rw [contact, contact, dist, dist, FinPlace.abv_restrict, d]

private lemma contact_integer (v : FinPlace F)
    (h : P.Over F) (g : Q.Over F) (hp : v.p.val ≠ 2) (pos : 0 < contact v P Q) :
    ∃ m : ℤ, 1 ≤ m ∧ contact v P Q = m * Real.log v.p.val := by
  obtain ⟨a,ha⟩ := site_cyclo P
  obtain ⟨b,hb⟩ := site_cyclo Q
  let C := (cyclo (a ⊔ b)).toLField
  have H : P.Over C := ha.mono (cyclo_mono le_sup_left)
  have G : Q.Over C := hb.mono (cyclo_mono le_sup_right)
  let E := F ⊔ C
  have e : C ≤ E := le_sup_right
  obtain ⟨w,rfl⟩ := FinPlace.restrict_surjective (LField.incl (show F ≤ E from le_sup_left)) v
  dsimp only at hp pos ⊢
  rw [h.ct_incl g _ _, ← H.ct_incl G e] at pos ⊢
  rw [FinPlace.p_restrict,← w.p_restrict (LField.incl e)] at hp ⊢
  rw [← Apple.contact_site] at pos ⊢
  exact Apple.contact_discrete (ramIdx_cyclo _ hp) pos

private lemma grid_all (k : ℕ) (ξ : AlgClosure ℚ) (h : ξ ^ (2 ^ k : ℕ) = 1) :
    ∃ ζ : grid k, eval ζ = ξ := by
  let x := Units.mk0 ξ (by rintro rfl; rw [zero_pow (by positivity)] at h; exact zero_ne_one h)
  have hx : x ^ (2 ^ k : ℕ) = 1 := Units.ext (by simpa [x] using h)
  exact ⟨⟨⟨x,k,hx⟩,mem_grid_iff.mpr h⟩,rfl⟩

private lemma frob_bij (p : Nat.Primes) (hp : p.val ≠ 2) : Function.Bijective (Site.frob p) := by
  have perm (n : ℕ) : Function.Bijective (fun x : grid n => x ^ p.val) := by
    have cop : (Nat.card (grid n)).Coprime p.val := by
      rw [card_grid]
      exact (Nat.coprime_primes Nat.prime_two p.property |>.mpr (Ne.symm hp)).pow_left _
    exact (powCoprime cop).bijective
  constructor
  · rintro (_|_|⟨q,x⟩) (_|_|⟨r,y⟩) h <;> simp only [frob] at h <;> try contradiction
    all_goals try rfl
    obtain ⟨rfl,hxy⟩ := Site.unit.inj h
    congr 1
    obtain ⟨i,hi⟩ := exists_mem_grid x
    obtain ⟨j,hj⟩ := exists_mem_grid y
    let X : grid (i ⊔ j) := ⟨x,grid_mono le_sup_left hi⟩
    let Y : grid (i ⊔ j) := ⟨y,grid_mono le_sup_right hj⟩
    have : X = Y := (perm _).1 (Subtype.ext hxy)
    exact congrArg Subtype.val this
  · rintro (_|_|⟨q,y⟩)
    · exact ⟨origin,rfl⟩
    · exact ⟨infinity,rfl⟩
    obtain ⟨j,hj⟩ := exists_mem_grid y
    obtain ⟨x,h⟩ := (perm _).2 ⟨y,hj⟩
    exact ⟨.unit q x,congrArg (Site.unit q) (congrArg Subtype.val h)⟩


theorem dictionary : Dictionary where
  inj := value_injective
  range z := by
    constructor
    · rintro ⟨P,rfl⟩
      cases P with
      | origin => exact .inl rfl
      | infinity => exact .inr (.inl rfl)
      | unit r ζ =>
        obtain ⟨k,h⟩ := exists_mem_grid ζ
        exact .inr (.inr ⟨r,r.2.ne',k,_,mem_grid_iff.mp h,rfl⟩)
    · rintro (rfl|rfl|⟨r,-,k,ξ,h,rfl⟩)
      · exact ⟨origin,rfl⟩
      · exact ⟨infinity,rfl⟩
      obtain ⟨ζ,rfl⟩ := grid_all k ξ h
      exact ⟨(ofRat r).rotate ζ,by rw [value_rotate,value_ofRat,mul_comm]; rfl⟩
  grid k ξ := by
    simp only [value_ofDyad,Option.some.injEq]
    exact ⟨grid_all k ξ,by rintro ⟨ζ,rfl⟩; exact mem_grid_iff.mp ζ.2⟩
  over _ _ := over_value_iff
  cols {F P} h := by
    have e : F.emb (P.columns F 1) = P.den := emb_den'
    have z := (den_eq_zero P)
    rw [← e,map_eq_zero] at z
    exact ⟨h.columns_ne,fun a => by rw [z.mp a]; rfl, fun a => by
      rw [value_eq (mt z.mpr a), map_div₀,e,← h.emb_num']; rfl,
      fun v => h.finite_unit _ v.isNonarchimedean v.abv_int_le_one,h.height_columns⟩
  chordal _ := by intros; rfl
  integer v _ _ h g := contact_integer v h g
  frob {K} v σ {P} hp odd act := by
    suffices P.galois σ = P.frob v.p from ⟨this, this ▸ value_galois ..⟩
    cases P with
    | origin => rfl
    | infinity => rfl
    | unit q ζ =>
      have h := over_unit.mp hp
      obtain ⟨m,hm⟩ := exists_mem_grid ζ
      let x := eval' K ζ
      have pow : x ^ (2 ^ m : ℕ) = 1 := h.pow_eq_one hm
      have e : x ^ v.p.val = K.proj σ • x := by
        apply odd_eq_of_pow_two_pow (n:=m) v odd (h.isUnit.pow _)
        · rw [← smul_pow',pow,smul_one,← pow_mul,pow_mul',pow,one_pow]
        · exact Ideal.Quotient.eq.mp (Ideal.Quotient.eq.mpr (act x)).symm
      rw [Site.galois,frob]
      congr 1
      apply eval_injective
      rw [eval_galois,map_pow,← h.emb_eval',← K.emb_proj]
      change K.emb (K.proj σ • x : 𝓞 K) = _
      rw [← e, ← map_pow]; rfl
  frob_exists {K} v := by
    obtain ⟨σ,h⟩ := K.surjective_proj (v.arFrob ℚ)
    exact ⟨σ,fun x => by rw [← Ideal.Quotient.eq,h,v.mk_arFrob,map_pow]⟩
  frob_bij := frob_bij

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site

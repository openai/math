module
import OAI.NumberTheory.Langlands.BZ.ProductTwist
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.TwistBasic
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Slide
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Expansion
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI

/-!
# Multipliers in deformation
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open BZ

variable {q : ℕ}


lemma reflect_Laurent (t : ℂ) {f} (hf : f ∈ Laurent q) : Mer.reflect t f ∈ Laurent q := by
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    rcases h with rfl|h
    · rw [Q_reflect]
      exact mul_mem (const_Laurent q _) (Q_inv_Laurent q)
    obtain rfl := Set.mem_singleton_iff.mp h
    rw [map_inv₀,Q_reflect,mul_inv,inv_inv,← map_inv₀]
    exact mul_mem (const_Laurent q _) (Q_Laurent q)
  | algebraMap c => rw [AlgHom.commutes]; exact const_Laurent q c
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k

lemma Multiplier.const (q : ℕ) (c : ℂ) : Multiplier q (fun _ => Mer.const c) := by
  simpa using monomial q (fun _ => c) (by fun_prop) 0


private lemma translate_mult (t : ℂ → ℂ) (ht : Differentiable ℂ t)
    {f} (hf : f ∈ Laurent q) : Multiplier q (fun z => Mer.translate (t z) f) := by
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    have d : Differentiable ℂ (fun z => Q q (t z)) := by simp_rw [Q_apply_exp]; fun_prop
    have e z : Mer.translate (t z) (Q q) = Mer.const (Q q (t z)) * Q q := by
      ext; rw [Mer.translate_apply,Q_add,Mer.const_mul_apply,mul_comm]
    rcases h with rfl|h
    · simp_rw [e]
      simpa using Multiplier.monomial q _ d 1
    obtain rfl := Set.mem_singleton_iff.mp h
    simpa [e,mul_comm] using Multiplier.monomial q _ (d.fun_inv (fun _ => Q_ne_zero _ _)) (-1)
  | algebraMap c => simp_rw [AlgHom.commutes]; exact Multiplier.const _ _
  | add _ _ _ _ h k =>
    have a : Multiplier q 0 := by simpa using! Multiplier.const q 0
    simp_rw [map_add]
    simpa using! h.sub (a.sub k)
  | mul _ _ _ _ h k => simp_rw [map_mul]; exact h.mul k


lemma roots_Laurent (hq : 1 < q) (A : Multiset ℂ) :
    (MerUnits.ofRoots q A).val⁻¹ ∈ Laurent q := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp [eulerPoly_val hq]
    exact mul_mem ih (sub_mem (one_mem _) (mul_mem (const_Laurent _ _) (Q_Laurent q)))

lemma degree_Laurent {f : MerUnits} {d} (hf : f.HasDegree q d) : f.val ∈ Laurent q := by
  obtain ⟨c,rfl⟩ := hf
  apply mul_mem (const_Laurent _ _)
  convert Q_zpow_Laurent q d using 1
  ext z
  rw [Mer.zpow_apply,Q_apply_exp, ← Complex.exp_int_mul]
  change Complex.exp (-((Real.log q * d : ℝ) : ℂ) * z) = _
  push_cast
  ring_nf


variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private structure Moving (F : Irr K → Irr K → MerUnits) : Prop where
  sym x y : F x y = F y x
  add {x a b} (h : x.blocks = a.blocks + b.blocks) (y : Irr K) : F x y = F a y * F b y
  nu x y z : F (x.nu z) y = (F x y).translate z
  static x y : (F x y).val⁻¹ ∈ Laurent (resCard K)

variable [CrossingInput]

private lemma moving_mult {F : Irr K → Irr K → MerUnits} (h : Moving F)
    (l l' : List (Seg K)) :
    Multiplier (resCard K) (fun z => (F (path l z) (path l' z)).val⁻¹) := by
  let Good (x y : ℂ → Irr K) := Multiplier (resCard K) (fun z => (F (x z) (y z)).val⁻¹)
  have sym {x y} (g : Good x y) : Good y x := by simpa only [Good,h.sym] using g
  let leaf (s : Seg K) z := s.st.nu (shift s z)
  have all (l : List (Seg K)) (x) (hx : ∀ s, Good (leaf s) x) : Good (path l) x := by
    induction l with
    | nil =>
      have e z : F (path [] z) (x z) = 1 := by
        let y := path (K:=K) [] z
        simpa using h.add (show y.blocks = y.blocks + y.blocks by simp [y,path,Irr.blocks_ofBlocks]) (x z)
      simp [Good,e]
      exact Multiplier.one _

    | cons s l ih =>
      have e z : (path (s::l) z).blocks = (leaf s z).blocks + (path l z).blocks := by
        simp [path,Irr.blocks_ofBlocks,leaf,← slide_st,Seg.blocks_st]
      convert Multiplier.mul (hx s) ih using 1
      funext z
      simp_rw [h.add (e _)]
      simp [mul_comm]
  refine all l _ fun s => sym (all l' _ fun t => ?_)
  convert translate_mult (fun z => shift t z + shift s z)
    (by unfold shift; fun_prop) (h.static s.st t.st) using 1
  unfold leaf
  funext z
  rw [h.nu,h.sym,h.nu,MerUnits.translate_translate,map_inv₀]; rfl


omit [CrossingInput] in
lemma L_add {x a b : Irr K} (h : x.blocks = a.blocks + b.blocks) (y) :
    pairL x y = pairL a y * pairL b y := by
  simp [pairL,pairRoots,h]

variable [PairTheory]

omit [CrossingInput] in
lemma L_sym (x y : Irr K) : pairL x y = pairL y x := by rw [pairL,PairRoots.symm]; rfl

omit [CrossingInput] in
private lemma moving_L : Moving (K:=K) pairL where
  sym := L_sym
  add := L_add
  nu x y z := by rw [pairL,PairRoots.nu,pairL,MerUnits.translate_ofRoots (one_lt_resCard K)]
  static _ _ := roots_Laurent (one_lt_resCard K) _

lemma mult_L (l l' : List (Seg K)) :
    Multiplier (resCard K) (fun z => (pairL (path l z) (path l' z)).val⁻¹) :=
  moving_mult moving_L l l'

abbrev starL (x y : Irr K) := (pairL x.dual y.dual).reflect 1

lemma mult_star (l l' : List (Seg K)) :
    Multiplier (resCard K) (fun z => (starL (path l z) (path l' z)).val⁻¹) := by
  refine moving_mult (F:=starL) ⟨?_,?_,?_,?_⟩ l l'
  · intro x y; rw [starL,L_sym]
  · intro x a b h y
    have e : x.dual.blocks = a.dual.blocks + b.dual.blocks := by simp [Irr.blocks_dual,h]
    rw [starL,L_add e,map_mul]
  · intro x y z
    rw [starL,Irr.dual_nu,moving_L.nu,starL,MerUnits.translate_reflect,
      MerUnits.reflect_translate,sub_eq_add_neg]
  · intro x y
    have h := reflect_Laurent 1 (moving_L.static x.dual y.dual)
    rw [map_inv₀] at h
    exact h

variable {ψ : AddCharacter K}

lemma mult_eps (hψ : ψ ≠ 1) (l l' : List (Seg K)) :
    Multiplier (resCard K) (fun z => (pairEpsilon ψ (path l z) (path l' z)).val⁻¹) := by
  refine moving_mult (F:=pairEpsilon ψ) ⟨PairFactors.symm hψ, ?_, PairFactors.nu hψ, ?_⟩ l l'
  · intro x a b h y
    simpa using PairFactors.blocks hψ (b:=a ::ₘ {b}) (π:=x) (by simpa) y
  · intro x y
    simpa using degree_Laurent (PairFactors.degree hψ x y).inv


omit [PairTheory] in
private lemma quot_center {n} {π : SmRep (MGL n K)} {x χ} (hx : Standard π x)
    (h : HasCentral π χ) : x.central = χ := by
  obtain ⟨r,f,hf⟩ := (hx.quot x).mpr rfl
  subst n
  exact x.central_eq (h.of_surjective f hf)

omit [PairTheory] in
lemma path_sign {l : List (Seg K)} (hl : Descending l) {z : ℂ} (hz : z.re = 0) :
    (path l z).central (-1) = (Irr.ofBlocks (K:=K) ↑l).central (-1) := by
  rw [path, quot_center (list_standard _ (descending_slide l hz)) (hasCentral_induce _),
    quot_center (list_standard _ hl) (hasCentral_induce _)]
  clear hl
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons,List.prod_cons]
    have e : LocalChar.normPow K (shift s z) (-1) = 1 := by
      ext
      rw [LocalChar.coe_normPow]
      simp [modulus_apply]
    simp [-List.map_map,slide_st,ih,e]

end OAI.NumberTheory.Langlands.FiniteRS.GCD

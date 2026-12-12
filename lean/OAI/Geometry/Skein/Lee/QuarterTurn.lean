import OAI.Geometry.Skein.Khovanov.LeeDeformation
import OAI.Geometry.Skein.Lee.BoundarySign

/-!
The quarter turn detects degree modulo four. Projection onto a character preserves the filtration,
and disjoint saddle maps are homogeneous.
-/

namespace OAI.Geometry.Skein.Lee

open Function Matrix Finset
open scoped Matrix BigOperators
noncomputable section

namespace ModFour
open Complexes Complexes.Matching ColoringSystem
open _root_.OAI.Geometry.Skein.Lee.ModFour.Orientation ClosedColoring
open Classical

private theorem leeRoot_not (a : Color) : leeRoot (!a) = Complex.I * sign a * leeRoot a := by
 cases a
 · simp only [leeRoot, Bool.not_false, sign_false, mul_neg, mul_one]; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
 simp only [leeRoot, Bool.not_true, sign_true, mul_one]

private theorem factor_not (a : Color) :
    ∀b : Color, factor a (!b) = Complex.I^(dotDegree a) * sign b * factor a b := by
 intro b
 cases a <;> simp [dotDegree, leeRoot_not, ← mul_assoc]
 all_goals field_simp
 all_goals norm_num [pow_two, sign_sq, ← mul_assoc, Complex.I_mul_I]

variable {A B : Type} [Fintype A] [Finite B] [DecidableEq A]
variable {M N O : Matching A B} (P : Decomposition M) (Q : Decomposition N) (R : Decomposition O)

def flipColoring (M : Matching A B) (x : M.State) : M.State := x.recolor Bool.not

omit [Fintype A] [Finite B] [DecidableEq A] in
lemma flip_involutive (x : M.State) : flipColoring M (flipColoring M x) = x := by
  ext <;> apply Bool.not_not

def quarterTurn : M.StateMatrix N→ₗ[ℂ] M.StateMatrix N where
 toFun m y x := correctionSign P x * correctionSign Q y * m (flipColoring _ y) (flipColoring _ x)
 map_add' m n:=by ext; simp only [Matrix.add_apply,mul_add]; rfl
 map_smul' m n:=by ext; simp [mul_assoc,mul_comm]; rfl

lemma quarterTurn_mul (f : M.StateMatrix N) (g : N.StateMatrix O) :
    quarterTurn P R (g*f) = quarterTurn Q R g * quarterTurn P Q f := by
 let e : N.State≃N.State := ⟨flipColoring _, flipColoring _, flip_involutive, flip_involutive⟩
 ext t u
 change correctionSign P u * correctionSign R t * (∑ x, _) = ∑ y, _
 rw [← e.sum_comp, Finset.mul_sum]
 refine Finset.sum_congr rfl fun v _ => ?_
 change _ = (correctionSign Q v*correctionSign R t*g _ _)*(correctionSign P u*correctionSign Q v*f _
     _)

 rw [show e v = flipColoring N v from rfl]
 symm
 calc
  _ = correctionSign P u * correctionSign R t * (correctionSign Q v * correctionSign Q v) * (g _ _ * f _ _) := by ring
  _ = _ := by rw [correctionSign_sq, mul_one]

omit [Fintype A] [Finite B] [DecidableEq A] in
private theorem flip_compatible {x y} (u : SameEnds (M := M) (N := N) (flipColoring M x)
      (flipColoring N y)) :
    SameEnds x y := by
 obtain ⟨v, w⟩ := u
 exact ⟨funext fun i => Bool.not_inj (congrFun v i), funext fun i => Bool.not_inj (congrFun w i)⟩

omit [Finite B] in
lemma quarterTurn_weighted {f : M.StateMatrix N} (h : f ∈ supportedMaps M N) :
    quarterTurn P Q f ∈ supportedMaps M N := by
 intro t u v
 change correctionSign P t * correctionSign Q u * f _ _ = 0
 rw [h _ _ (fun e => v (flip_compatible e)), mul_zero]

variable {K : Type} [Fintype K] [DecidableEq K]

def signProduct (p : Colors K) := ∏ i, sign (p i)

omit [DecidableEq K] in
lemma signProduct_sq (p : Colors K) : ModFour.signProduct p*ModFour.signProduct p = 1 := by
  unfold ModFour.signProduct; rw [← Finset.prod_mul_distrib]; simp

omit [DecidableEq K] in
lemma monomial_flip (a p : Colors K) :
    monomial a (Bool.not ∘ p) = Complex.I ^ degree a * ModFour.signProduct p * monomial a p := by
 rw [monomial, degree, ModFour.signProduct]
 calc
  _ = ∏i, (Complex.I ^ dotDegree (a i)*sign (p i)*factor (a i) (p i)) := Finset.prod_congr rfl fun i _ => factor_not ..
  _= _ := by rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
             congr 2
             refine acc Finset.univ
where
 acc (s : Finset K) : (∏ x ∈ s, Complex.I ^ dotDegree (a x)) = Complex.I ^ ∑ x ∈ s, dotDegree (a x) := by
   classical
   induction s using Finset.induction with
   | empty => simp
   | insert k s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ Complex.I_ne_zero]
omit [DecidableEq A] in
lemma boundaryFactor_flip (a : Colors A) :
    boundaryFactor (Bool.not ∘ a) = Complex.I ^ (Fintype.card A)*ModFour.signProduct
      a *boundaryFactor a := by
 unfold boundaryFactor ModFour.signProduct
 calc
  _ = ∏i, (Complex.I * sign (a i) * leeRoot (a i)) := Finset.prod_congr rfl fun i _ => leeRoot_not _
  _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]; simp

abbrev Colorings := Colors (ClosedComponents P Q)

abbrev normalizedValues (f : M.StateMatrix N) : Amplitude (Colorings P Q) :=
  (componentCoordinates P Q).pull (Matching.normalizedEntry f)

def valueMap : M.StateMatrix N →ₗ[ℂ] Amplitude (Colorings P Q) where
 toFun := normalizedValues P Q
 map_add' f g := by ext x; exact add_div ..
 map_smul' c f := by ext x; exact mul_div_assoc ..

def ofValues (g : Amplitude (Colorings P Q)) : M.StateMatrix N :=
  extendByZero M N fun x => boundaryFactor x.source.L *
    g ((componentCoordinates P Q).equiv Bool |>.symm x)

omit [Finite B] [DecidableEq A] in
@[simp] lemma quarterTurn_entry (f : Amplitude (Colorings P Q)) (p : Colorings P Q) :
 let d := fromComponents P Q p
 ofValues P Q f d.target d.source = boundaryFactor d.source.L*f p := by
  dsimp only; rw [ofValues, extendByZero_apply ⟨(fromComponents P Q p).left_eq, (fromComponents P Q p).right_eq⟩]
  have i : ClosedColoring.toComponents P Q (fromComponents P Q p) = p := ClosedColoring.to_from ..

  exact congrArg (fun q => boundaryFactor (fromComponents P Q p).source.L * f q) i

omit [Finite B] [DecidableEq A] in
lemma normalizedValues_ofValues (f : Amplitude (Colorings P Q)) :
    normalizedValues P Q (ofValues P Q f) = f := by
 ext p; change ofValues P Q f (fromComponents P Q p).target (fromComponents P Q p).source / _ = _
 rw [quarterTurn_entry]
 change boundaryFactor (fromComponents P Q p).source.L * f p / boundaryFactor (fromComponents P Q p).source.L = f p; field_simp

omit [Finite B] [DecidableEq A] in
lemma monomial_filtered (a : Colorings P Q) :
    ofValues P Q (monomial a) ∈ Matching.filteredMaps M N (degree a + Fintype.card A) := by
 apply mem_filteredMaps_iff.mpr
 refine ⟨supported_extendByZero _, ?_⟩
 rw [ColoringSystem.knownFiltration (componentCoordinates P Q)]
 apply (ColoringSystem.Coordinates.filtration_eq_pullback _).mpr
 change normalizedValues P Q _ ∈ _
 rw [normalizedValues_ofValues, add_sub_cancel_right]
 exact monomial_mem_filtration _ _ le_rfl

omit [Finite B] [DecidableEq A] in
lemma restore_entry {f : StateMatrix M N} (p : Colorings P Q) (z : CompatiblePair M N Bool)
    (e : fromComponents P Q p = z) :
     f z.target z.source = boundaryFactor z.source.L * normalizedValues P Q f p := by
  subst z; change _ = boundaryFactor _ * (f _ _ / boundaryFactor _)
  erw [mul_div_cancel₀ _ (boundaryFactor_ne_zero _)]; rfl

omit [Finite B] [DecidableEq A] in
lemma ext_of_compatible (P : Decomposition M) (Q : Decomposition N) {f g : StateMatrix M N}
    (a : f ∈ supportedMaps M N) (b : g ∈ supportedMaps M N)
    (h : valueMap P Q f = valueMap P Q g) : f = g := by
 ext x y
 by_cases d : SameEnds y x
 · let z : CompatiblePair M N Bool := ⟨_, _, d.1, d.2⟩
   change f z.target z.source = g z.target z.source
   obtain ⟨p, v⟩ := ((componentCoordinates P Q).equiv Bool).surjective z
   rw [restore_entry P Q (f := f) p z v, restore_entry P Q (f := g) p z v]
   congr 1; exact congrFun h p
 rw [a y x d, b y x d]

def phase (p : ℤ) := Complex.I ^ p

omit [Finite B] in
lemma quarterTurn_monomial (a : Colorings P Q) :
    quarterTurn P Q (ofValues P Q (monomial a)) = phase (degree a+ Fintype.card A) • ofValues P Q
      (monomial a) := by
 let f := ofValues P Q (monomial a)
 have v : f ∈ supportedMaps M N := supported_extendByZero _
 let g := phase (degree a+Fintype.card A)
 change quarterTurn P Q f = g • f
 apply ext_of_compatible P Q (quarterTurn_weighted P Q v) ((supportedMaps _ _).smul_mem _ v)
 ext p
 let d := fromComponents P Q p
 let e := Bool.not ∘ p
 have toggled : fromComponents P Q e = d.recolor Bool.not :=
   ColoringSystem.NaturalEquiv.natural (componentCoordinates P Q) Bool.not (show (ColoringSystem.freeSystem _).Colorings
       Bool from p)
 change quarterTurn P Q f d.target d.source / boundaryFactor d.source.L = _
 have lit (x) :
     f (fromComponents P Q x).target (fromComponents P Q x).source = boundaryFactor
       (fromComponents P Q x).source.L * monomial a x :=
   quarterTurn_entry ..
 suffices correctionSign P d.source*correctionSign Q d.target*f (flipColoring _ d.target)
     (flipColoring _ d.source) = g*f d.target d.source from by
   change (correctionSign P d.source*correctionSign Q d.target*f _ _) / boundaryFactor _ = (g*f _ _) / _; rw [this]; rfl
 rw [show flipColoring _ d.target = (fromComponents P Q e).target from congrArg
     CompatiblePair.target toggled.symm, show flipColoring _ d.source =
     (fromComponents P Q e).source from congrArg CompatiblePair.source toggled.symm, lit, lit p]
 change _ = g *(boundaryFactor d.source.L*_)
 rw [show (fromComponents P Q e).source.L = Bool.not∘d.source.L from congrArg
     (fun d => d.source.L) toggled,
      monomial_flip, boundaryFactor_flip]
 have t : phase (degree a+Fintype.card A) = Complex.I^(degree a) * Complex.I^(Fintype.card A) := by simp [phase, zpow_add₀]
 rw [show g = _ from t]
 rw [show correctionSign P d.source*correctionSign Q d.target = ModFour.signProduct p *
     ModFour.signProduct d.source.L from compensate ..]
 calc
  _ = ModFour.signProduct p * ModFour.signProduct p * (ModFour.signProduct d.source.L * ModFour.signProduct d.source.L) * (Complex.I^(degree a) * Complex.I^(Fintype.card A) * (boundaryFactor d.source.L * monomial a p)) := by ring
  _ = _ := by rw [signProduct_sq,signProduct_sq,one_mul,one_mul]

-- Linear sum induction.

variable {f g : M.StateMatrix N} {h b : ℤ}

omit [Finite B] [DecidableEq A] in
lemma weight_iff_filtration :
    f ∈ filteredMaps M N h ↔ f ∈ supportedMaps M N ∧ valueMap P Q f ∈ Lee.filtration
      (ClosedComponents P Q) (h-Fintype.card A) := by
 rw [mem_filteredMaps_iff, ColoringSystem.knownFiltration (componentCoordinates P Q)];rfl

omit [Finite B] [DecidableEq A] in
lemma monomialBasis (z : f ∈ supportedMaps M N) :
 ∑ i, coeff i (valueMap P Q f) • ofValues P Q (monomial i) = f := by
 apply ext_of_compatible P Q _ z
 · rw [map_sum]; simp_rw [map_smul]
   have i (a : Colorings P Q) : valueMap P Q (ofValues P Q (monomial a)) = monomial a :=
     normalizedValues_ofValues ..
   simp only [i, monomial_expansion]
 refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (supported_extendByZero _))

omit [Finite B] in
lemma coeff_quarterTurn (z : f ∈ supportedMaps M N) (a : Colorings P Q) :
    coeff a (valueMap P Q (quarterTurn P Q f)) = phase (degree a+Fintype.card A) *
      coeff a (valueMap P Q f) := by
 rw [← monomialBasis P Q z]
 simp_rw [map_sum, map_smul, quarterTurn_monomial]
 have i (a : Colorings P Q) : valueMap P Q (ofValues P Q (monomial a)) = monomial a :=
   normalizedValues_ofValues ..
 simp [i, mul_comm]

def Homogeneous (p : ℤ) (f : Matching.StateMatrix M N) := quarterTurn P Q f = phase p • f

lemma Homogeneous.mul {g : StateMatrix N O} (u : Homogeneous P Q b f) (v : Homogeneous Q R h g) :
    Homogeneous P R (h+b) (g*f) := by
 rw [Homogeneous, quarterTurn_mul P Q R, u, v, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
 dsimp [phase]; rw [zpow_add₀ (by simp)]

omit [Finite B] in
lemma quarterTurn_one (M : Matching A B) (P : Decomposition M) [DecidableEq M.State] :
    quarterTurn P P 1 = 1 := by
 ext i j
 by_cases h : j = i
 · subst j; change correctionSign P i * _ * (1 : Matching.StateMatrix M M) _ _ = _; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, correctionSign_sq, mul_one]
 have t : flipColoring M i ≠ flipColoring M j :=
   fun i' => h (by rw [← flip_involutive j, ← i', flip_involutive])
 change correctionSign P j * correctionSign P i * _ = _
 rw [Matrix.one_apply_ne (Ne.symm h)]; erw [Matrix.one_apply_ne t, mul_zero]

lemma imaginary_pow_four (_z : Complex.I ≠ 0 := by simp) : Complex.I ^ (4 : ℤ) = 1 := by
 norm_num [pow_succ, mul_assoc]

lemma phase_mod (i : ℤ) : phase i = phase (i%4) := by
 have d : i=i%4+4*(i/4):= by omega
 unfold phase
 conv_lhs => rw [d];
 rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, imaginary_pow_four]; simp

lemma phase_zero : phase 0 = 1 := zpow_zero _

lemma phase_one : phase 1 = Complex.I := zpow_one _

lemma phase_two : phase 2 = -1 := by
 unfold phase
 rw [show (2 : ℤ) = 1+1 from rfl, zpow_add₀ Complex.I_ne_zero]; simp [Complex.I_mul_I]

lemma phase_three : phase 3 = -Complex.I := by
 unfold phase
 rw [show (3 : ℤ) = 2+1 from rfl, zpow_add₀ Complex.I_ne_zero, show Complex.I^(2 : ℤ)=-1 from phase_two]; simp

lemma phase_eq_iff {p q : ℤ} : phase p = phase q ↔ p%4 = q%4 := by
 rw [phase_mod p, phase_mod q]
 refine ⟨fun e => ?_, congrArg phase⟩
 set i := p%4
 set j := q%4
 have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by dsimp [i]; omega
 have z : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by dsimp [j]; omega
 rcases v with y|y|y|y <;> rcases z with d|d|d|d
 all_goals rw [d, y] at e ⊢
 all_goals first| rfl | norm_num [phase_one,phase_zero,phase_two,phase_three,Complex.ext_iff] at e

omit [Finite B] in
lemma homogeneous_monomial_iff {a : Colorings P Q} :
    Homogeneous P Q h (ofValues P Q (monomial a)) ↔ (degree a + Fintype.card A)%4 = h%4 := by
 rw [Homogeneous, quarterTurn_monomial]
 refine ⟨fun k => ?_, fun k => congrArg (· • _) (phase_eq_iff.mpr k)⟩
 apply phase_eq_iff.mp
 replace k := congrArg (fun M => coeff a (valueMap P Q M)) k
 simp only [map_smul] at k
 erw [show valueMap P Q (ofValues P Q (monomial a)) = _ from normalizedValues_ofValues P Q _] at k
 simpa using k

omit [Finite B] in
lemma homogeneous_iff_coeff (z : f ∈ supportedMaps M N) :
    Homogeneous P Q h f ↔ ∀ (a : Colorings P Q), coeff a (valueMap P Q f) ≠ 0 →
      (degree a + Fintype.card A)%4 = h%4 := by
 refine ⟨?_, ?_⟩
 · intro w a k
   have e := (coeff_quarterTurn P Q z a).symm
   rw [show quarterTurn P Q f = _ from w, map_smul, map_smul] at e
   exact phase_eq_iff.mp (mul_right_cancel₀ k e)
 intro t
 unfold Homogeneous
 rw [← monomialBasis P Q z, map_sum, Finset.smul_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 by_cases v : coeff i (valueMap P Q f) = 0
 · simp [v]
 rw [map_smul, show quarterTurn P Q (ofValues P Q (monomial i)) =
     _ from (homogeneous_monomial_iff P Q).mpr (t i v)]
 exact smul_comm ..

omit [Finite B] in
theorem homogeneous_filtered_iff {h : ℤ} : f ∈ filteredMaps M N h ∧ Homogeneous P Q h f ↔
 f ∈ supportedMaps M N ∧ ∀ (a : Colorings P Q), coeff a (normalizedValues P Q f) ≠ 0 → ∃i : ℕ,
   h-Fintype.card A = degree a+4 * (i : ℤ) := by
 rw [weight_iff_filtration P Q, filtration_iff]
 constructor
 · rintro ⟨⟨v, w⟩, q⟩; refine ⟨v, fun a e => ?_⟩
   change coeff a (valueMap P Q f) ≠ 0 at e; have g := (homogeneous_iff_coeff P Q v).mp q a e
   have m : degree a ≤ h- ↑(Fintype.card A) := by_contra (fun x => e (w a (by omega)))
   exact ⟨((h - Fintype.card A - degree a)/4).toNat, by omega⟩
 rintro ⟨w, v⟩
 exact ⟨⟨w, fun a k => by
      by_contra e; obtain ⟨i,g⟩:=v a e; omega⟩,(homogeneous_iff_coeff P Q w).mpr (fun a e => by obtain ⟨i,g⟩:=v a e; omega)⟩

end ModFour

end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee.ModFour

noncomputable section
open Function Matrix Finset Equiv Fintype
open scoped Matrix BigOperators

open Complexes Complexes.Matching Complexes.GradedSum ColoringSystem _root_.OAI.Geometry.Skein.Lee.Khovanov
open Classical
variable {A B : Type} [Fintype A] [Finite B] [DecidableEq A]
variable {M N O : Matching A B} (P : Decomposition M) (Q : Decomposition N) (R : Decomposition O)
variable {f : M.StateMatrix N} {g : N.StateMatrix O} {q b : ℤ}

lemma phase_add (a b : ℤ) : phase (a+b) = phase a * phase b := zpow_add₀ Complex.I_ne_zero ..

lemma phase_ne_zero (a : ℤ) : phase a ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero

lemma phase_pow_four (a : ℤ) : phase a ^ 4 = 1 := by
 unfold phase
 rw [← zpow_natCast, ← zpow_mul _, Int.cast_ofNat_Int]
 rw [mul_comm a, zpow_mul, imaginary_pow_four]; simp

def twistByGrade (q : ℤ) := phase (-q) • quarterTurn P Q

omit [Finite B] in
@[simp] lemma twistByGrade_apply (q : ℤ) (f : M.StateMatrix N) :
    twistByGrade P Q q f = phase (-q) • quarterTurn P Q f := rfl

omit [Finite B] in
lemma homogeneous_iff_fixed : Homogeneous P Q q f ↔ twistByGrade P Q q f = f := by
 rw [Homogeneous, twistByGrade_apply]
 constructor
 · intro e; rw [e, smul_smul, ←phase_add, neg_add_cancel, phase_zero, one_smul]
 intro e
 rw (occs := .pos [2]) [← e]
 rw [smul_smul, ←phase_add, add_neg_cancel, phase_zero, one_smul]

lemma twistByGrade_mul :
    twistByGrade P R (q+b) (g*f) = twistByGrade Q R q g * twistByGrade P Q b f := by
 simp only [twistByGrade_apply, quarterTurn_mul P Q R]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_add, phase_add, mul_comm (phase _)]

omit [Finite B] in
lemma quarterTurn_filtered {q} (m : f ∈ Matching.filteredMaps M N q) :
    quarterTurn P Q f ∈ Matching.filteredMaps M N q := by
 obtain ⟨k, v⟩ := (weight_iff_filtration P Q).mp m
 refine (weight_iff_filtration P Q).mpr ⟨quarterTurn_weighted P Q k, ?_⟩
 rw [filtration_iff] at v ⊢; intro a h; rw [coeff_quarterTurn P Q k, v a h, mul_zero]

omit [Finite B] in
lemma quarterTurn_pow_four (f : M.StateMatrix N) (w : f ∈ supportedMaps M N) :
    (quarterTurn P Q ^4) f = f := by
 rw [← monomialBasis P Q w]
 simp only [map_sum, map_smul]
 refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
 change quarterTurn P Q (quarterTurn P Q (quarterTurn P Q (quarterTurn P Q _))) = _
 simp only [quarterTurn_monomial, map_smul, smul_smul]
 rw [show ∀a : ℤ, phase a*phase a*phase a*phase a = 1 from fun a => by
    rw [← phase_pow_four a]; ring, one_smul]

omit [Finite B] in
lemma twistByGrade_pow_four (q) {f : M.StateMatrix N} (w : f ∈ supportedMaps M N) :
    (twistByGrade P Q q ^ 4) f = f := by
 change twistByGrade P Q q (twistByGrade P Q q (twistByGrade P Q q (twistByGrade P Q q f))) = _
 simp only [twistByGrade_apply, map_smul, smul_smul]
 rw [show ∀a : ℤ, phase a*phase a*phase a*phase a = 1 from fun a => by rw [← phase_pow_four a]; ring, one_smul]
 exact quarterTurn_pow_four _ _ f w

def project (q : ℤ) : M.StateMatrix N→ₗ[ℂ] M.StateMatrix N :=
 let f := twistByGrade P Q q
 (4 : ℂ)⁻¹ • (LinearMap.id+f+ f*f+(f*f)*f)

omit [Finite B] in
lemma project_apply (q) (f : M.StateMatrix N) :
    project P Q q f = (4 : ℂ)⁻¹ • (f+twistByGrade P Q q f + twistByGrade P Q q
        (twistByGrade P Q q f)+twistByGrade P Q q (twistByGrade P Q q (twistByGrade P Q q f))) :=
      rfl

omit [Finite B] in
lemma project_eq_self (e : Homogeneous P Q q f) : project P Q q f = f := by
 have x := (homogeneous_iff_fixed P Q).mp e
 rw [project_apply, x, x, x, show f+f+f+f = (4 : ℂ) • f from ?_]; exact inv_smul_smul₀ (by norm_num) _
 ext; simp; ring

omit [Finite B] in
lemma homogeneous_project (u : f ∈ supportedMaps M N) : Homogeneous P Q q (project P Q q f) :=
  (homogeneous_iff_fixed P Q).mpr (by
 rw [project_apply, map_smul, map_add, map_add, map_add, show twistByGrade P Q q
     (twistByGrade P Q q (twistByGrade P Q q (twistByGrade P Q q f))) =
     f from twistByGrade_pow_four P Q q u]
 abel_nf)

omit [Finite B] in
lemma project_filtered {p} (u : f ∈ Matching.filteredMaps M N p) :
    project P Q q f ∈ Matching.filteredMaps M N p := by
 let K := Matching.filteredMaps M N p
 have h (g : StateMatrix M N) (u : g ∈ K) : twistByGrade P Q q g ∈ K :=
   K.smul_mem _ (quarterTurn_filtered P Q u)
 rw [project_apply]; exact K.smul_mem _ (K.add_mem (K.add_mem (K.add_mem u (h _ u)) (h _ (h _ u))) (h _ (h _ (h _ u))))

lemma project_mul_right (z : Homogeneous Q R b g) :
    project P R (b+q) (g*f) = g*project P Q q f := by
 have t (u : M.StateMatrix N) : twistByGrade P R (b+q) (g*u)=g*twistByGrade P Q q u := by rw [twistByGrade_mul P Q R,(homogeneous_iff_fixed Q R).mp z]
 simp only [project_apply, t, Matrix.mul_add, Matrix.mul_smul]

lemma project_mul_left (z : Homogeneous P Q b f) :
    project P R (q+b) (g*f) = project Q R q g*f := by
 have t (u : N.StateMatrix O) : twistByGrade P R (q+b) (u*f)=twistByGrade Q R q u*f := by rw [twistByGrade_mul P Q R,(homogeneous_iff_fixed P Q).mp z]
 simp only [project_apply, t, Matrix.add_mul, Matrix.smul_mul]

omit [Finite B] [DecidableEq A] in
lemma monotone_filtration (M N : Matching A B) : Monotone (Matching.filteredMaps M N) := by
 intro p q k f x
 rw [weight_iff_filtration (Decomposition.choose _) (Decomposition.choose _)] at x ⊢
 exact ⟨x.1, filtration_mono _ (by omega) x.2⟩

omit [Finite B] in
lemma sub_project_filtered (w : f ∈ Matching.filteredMaps M N q) :
    f-project P Q q f ∈ Matching.filteredMaps M N (q-1) := by
 rw [← monomialBasis P Q (Matching.mem_filteredMaps_iff.mp w).1]
 rw [map_sum, ← Finset.sum_sub_distrib]
 refine Submodule.sum_mem _ fun i _ => ?_
 by_cases e : degree i + Fintype.card A < q
 · rw [map_smul, ← smul_sub]
   exact Submodule.smul_mem _ _ <| (monotone_filtration _ _ (by omega : degree i+Fintype.card A≤q-1))
     (Submodule.sub_mem _ (monomial_filtered P Q _) (project_filtered P Q (monomial_filtered P Q _)))
 by_cases k : degree i+Fintype.card A = q
 · rw [map_smul, project_eq_self P Q ((homogeneous_monomial_iff P Q).mpr (by omega)), sub_self]; exact Submodule.zero_mem _
 rw [filtration_iff.mp ((weight_iff_filtration P Q).mp w).2 i (by omega), zero_smul, map_zero, sub_zero]; exact Submodule.zero_mem _

namespace GradedSum
variable {M N U : Complexes.GradedSum A B}

abbrev decomposition {T : Matching A B} := Decomposition.choose T

def projectBlocks (a : ℤ) (m : GradedSum.Maps M N) : M.Maps N :=
  Matrix.of fun x y => project (decomposition (T := M.resolution y.1))
    (decomposition (T := N.resolution x.1)) (a+M.q y.1-N.q x.1) (GradedSum.row m x.1 y.1) x.2 y.2

def BlockHomogeneous (a : ℤ) (m : GradedSum.Maps M N) :=
  ∀ j i, Homogeneous (Decomposition.choose (M.resolution i)) (Decomposition.choose (N.resolution j))
    (a+M.q i-N.q j) (GradedSum.row m j i)

omit [Finite B] in
lemma block_projectBlocks (a) (m : GradedSum.Maps M N) (j i) :
    GradedSum.row (projectBlocks a m) j i = project (Decomposition.choose _)
      (Decomposition.choose _) (a+M.q i-N.q j) (GradedSum.row m j i) := rfl

omit [Finite B] in
lemma projectBlocks_filtered {b a : ℤ} {m : M.Maps N} (t : m ∈ GradedSum.filteredMaps M N b a) (i) :
    projectBlocks i m ∈ GradedSum.filteredMaps M N b a := by
 obtain ⟨r, g⟩ := GradedSum.mem_filteredMaps_iff.mp t; apply GradedSum.mem_filteredMaps_iff.mpr; constructor
 · intro x y p
   rw [block_projectBlocks, r x y p, map_zero]
 intro x y; rw [block_projectBlocks]; exact project_filtered _ _ (g x y)

omit [Finite B] in
lemma homogeneous_projectBlocks {b a : ℤ} {m : M.Maps N} (t : m ∈ GradedSum.filteredMaps M N b a)
    (i) :
    BlockHomogeneous i (projectBlocks i m) := by
 intro j k; rw [block_projectBlocks]; exact homogeneous_project _ _ (Matching.mem_filteredMaps_iff.mp ((GradedSum.mem_filteredMaps_iff.mp t).2 j k)).1

omit [Finite B] in
lemma projectBlocks_eq_self {b : ℤ} {m : M.Maps N} (u : BlockHomogeneous b m) :
    projectBlocks b m = m :=
  GradedSum.by_row M N (fun j i => by rw [block_projectBlocks, project_eq_self _ _ (u j i)])

omit [Finite B] in
lemma BlockHomogeneous.add {b : ℤ} {m n : M.Maps N} (i : BlockHomogeneous b m)
    (j : BlockHomogeneous b n) :
    BlockHomogeneous b (m+n) := by
 intro k l
 rw [GradedSum.row_add, Homogeneous, map_add, i k l, j k l, smul_add]

omit [Finite B] in
lemma BlockHomogeneous.smul {b : ℤ} {m : M.Maps N} (i : BlockHomogeneous b m) (u : ℂ) :
    BlockHomogeneous b (u•m) := by
 intro k l; rw [GradedSum.row_smul, Homogeneous, map_smul, i k l]; exact smul_comm ..

omit [Finite B] in
lemma BlockHomogeneous.sub {b : ℤ} {m n : M.Maps N} (i : BlockHomogeneous b m)
    (j : BlockHomogeneous b n) :
    BlockHomogeneous b (m-n) := by
 simpa [sub_eq_add_neg] using i.add (j.smul (-1))

omit [Finite B] in
lemma BlockHomogeneous.zero (M N : Complexes.GradedSum A B) (b : ℤ) :
    BlockHomogeneous b (0 : M.Maps N) := by
  intro _ _; rw [row_zero, Homogeneous, map_zero, smul_zero]

omit [Finite B] in
lemma BlockHomogeneous.one (M : Complexes.GradedSum A B) [DecidableEq M.State] :
    BlockHomogeneous 0 (1 : M.Maps M) := by
 intro i j; by_cases h : i = j
 · subst j; rw [row_one, zero_add, sub_self, Homogeneous, quarterTurn_one, phase_zero, one_smul]
 rw [row_off h, Homogeneous, map_zero, smul_zero]

lemma BlockHomogeneous.mul {b a : ℤ} {m : M.Maps N} {n : N.Maps U} (i : BlockHomogeneous b m)
    (j : BlockHomogeneous a n) :
    BlockHomogeneous (a+b) (n*m) := by
 intro k l; rw [row_mul]; unfold Homogeneous; rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
 have h : a+b+M.q l-U.q k = (a+N.q r-U.q k)+(b+M.q l-N.q r) := by abel
 rw [h]; exact Homogeneous.mul _ _ _ (i r l) (j k r)

omit [Finite B] in
lemma sub_projectBlocks_filtered {b a : ℤ} {m : M.Maps N} (t : m ∈ GradedSum.filteredMaps M N b a) :
    m-projectBlocks a m ∈ GradedSum.filteredMaps M N b (a-1) := by
 obtain ⟨i, j⟩ := GradedSum.mem_filteredMaps_iff.mp t
 apply GradedSum.mem_filteredMaps_iff.mpr; constructor
 · exact (GradedSum.mem_filteredMaps_iff.mp (Submodule.sub_mem _ t (projectBlocks_filtered t _))).1
 intro k l; change GradedSum.row m k l - GradedSum.row (projectBlocks a m) k l ∈ _
 rw [block_projectBlocks, show a-1+_ - _ = (a+M.q l-N.q k)-1 from by abel]
 exact sub_project_filtered _ _ (j k l)

omit [Finite B] in
lemma projectBlocks_add (a : ℤ) (m n : M.Maps N) :
    projectBlocks a (m+n) = projectBlocks a m + projectBlocks a n := by
 apply GradedSum.by_row; intro j i; rw [GradedSum.row_add, block_projectBlocks, GradedSum.row_add, map_add, block_projectBlocks, block_projectBlocks]

omit [Finite B] in
lemma projectBlocks_smul (a : ℤ) (m : M.Maps N) (z : ℂ) :
    projectBlocks a (z • m) = z • projectBlocks a m := by
 apply GradedSum.by_row; intro j i; rw [GradedSum.row_smul, block_projectBlocks, GradedSum.row_smul, map_smul, block_projectBlocks]

omit [Finite B] in
lemma projectBlocks_sub (a : ℤ) (m n : M.Maps N) :
    projectBlocks a (m-n) = projectBlocks a m - projectBlocks a n := by
 simpa [sub_eq_add_neg] using Eq.trans (projectBlocks_add a m ((-1 : ℂ)•n))
   (congrArg (projectBlocks a m +·) (projectBlocks_smul a n (-1)))

lemma projectBlocks_left {a b : ℤ} {m : M.Maps N} {n : N.Maps U} (i : BlockHomogeneous b m) :
    projectBlocks (a+b) (n*m) = projectBlocks a n * m := by
 apply GradedSum.by_row; intro j k
 rw [block_projectBlocks, GradedSum.row_mul, GradedSum.row_mul, map_sum]
 refine Finset.sum_congr rfl (fun v _ => ?_)
 rw [block_projectBlocks, show a+b+M.q k-U.q j = (a+N.q v-U.q j)+(b+M.q k-N.q v) from by abel]
 exact project_mul_left _ _ _ (i v k)

lemma projectBlocks_right {a b : ℤ} {m : M.Maps N} {n : N.Maps U} (j : BlockHomogeneous a n) :
    projectBlocks (a+b) (n*m) = n * projectBlocks b m := by
 apply GradedSum.by_row; intro k l
 rw [block_projectBlocks, GradedSum.row_mul, GradedSum.row_mul, map_sum]
 refine Finset.sum_congr rfl (fun v _ => ?_)
 rw [block_projectBlocks, show a+b+M.q l-U.q k = (a+N.q v-U.q k)+(b+M.q l-N.q v) from by abel]
 exact project_mul_right _ _ _ (j k v)

omit [DecidableEq A] in
lemma monotone_filteredMaps (M N : Complexes.GradedSum A B) (h : ℤ) :
    Monotone (GradedSum.filteredMaps M N h) :=
  @Khovanov.Filtration.slot_lo _ _ _ _ _ _ _

end GradedSum

end

end OAI.Geometry.Skein.Lee.ModFour

/-! ## Arc character condition, intrinsic on `ColoringSystem` -/

namespace OAI.Geometry.Skein.Lee.ModFour

open Function Finset Equiv Equiv.Perm Matrix Fintype
open scoped Matrix BigOperators
noncomputable section

open Complexes Complexes.Matching Complexes.GradedSum ColoringSystem _root_.OAI.Geometry.Skein.Lee.Khovanov
open Complexes ClosedColoring _root_.OAI.Geometry.Skein.Lee.ModFour.Orientation
open Classical

variable {A B U : Type} [Fintype A] [Fintype B]
variable {C D : ColoringSystem}

namespace ColorReversal

def ReversalLaw (q : ℤ) (p : C.Coordinates A)
    (f : Amplitude (C.Colorings Bool)) :=
    ∀ c, p.pull f (Bool.not ∘ c) = ModFour.signProduct c * phase q * p.pull f c

lemma reversalLaw_change_coordinates (P : C.Coordinates A) (p : C.Coordinates B) {q f} (u : ReversalLaw q p f) :
    ReversalLaw q P f := by
 intro c
 have h := u (c∘P.coordinateEquiv p)
 calc
  _ = p.pull f (Bool.not∘c∘P.coordinateEquiv p) := congrArg f (ColoringSystem.Coordinates.natural P p (Bool.not∘c)).symm
  _ = ModFour.signProduct (c ∘ P.coordinateEquiv p)*phase q*p.pull f (c ∘ P.coordinateEquiv p) := h
  _ = _ := by
    rw [show p.pull f (c ∘ P.coordinateEquiv p) = P.pull f c from congrArg f
        (ColoringSystem.Coordinates.natural P p c), show ModFour.signProduct
        (c ∘ P.coordinateEquiv p) = ModFour.signProduct c from (P.coordinateEquiv p).prod_comp
        (sign ∘ c)]

lemma pullback_iff (k : C.NaturalEquiv D) {f : Amplitude (D.Colorings Bool)}
    (p : C.Coordinates A) (q) : ReversalLaw q p (f ∘ k.equiv Bool) ↔ ReversalLaw q (p.trans k) f :=
      Iff.rfl

end ColorReversal
namespace ColorReversal
variable {A B : Type} [Fintype A] [Finite B]
variable {M N : Matching A B}

variable [DecidableEq A] (P : Decomposition M) (Q : Decomposition N) {f : StateMatrix M N} {χ : ℤ}

omit [Finite B] in
lemma normalizedValues_flip (p : Colorings P Q) :
 normalizedValues P Q f (Bool.not ∘ p) = ModFour.signProduct p *
   phase (χ-Fintype.card A)* normalizedValues P Q f p ↔
   (quarterTurn P Q f) (fromComponents P Q p).target (fromComponents P Q p).source =
     (phase χ • f) (fromComponents P Q p).target (fromComponents P Q p).source := by
 let d := fromComponents P Q p
 let e := Bool.not ∘ p
 have t : fromComponents P Q e = d.recolor Bool.not :=
   ColoringSystem.NaturalEquiv.natural (componentCoordinates P Q) Bool.not (show (ColoringSystem.freeSystem _).Colorings
       Bool from p)
 let z := ModFour.signProduct d.source.L
 have g : ModFour.signProduct d.source.L * ModFour.signProduct d.source.L = 1 := signProduct_sq _
 have i : f (fromComponents P Q e).target (fromComponents P Q e).source = _ :=
   restore_entry P Q (f := f) e _ rfl
 have h := restore_entry P Q (f := f) p _ rfl
 change _ ↔ correctionSign P d.source * correctionSign Q d.target * f (flipColoring N d.target)
   (flipColoring M d.source) = phase χ * f d.target d.source
 rw [show flipColoring N d.target = (fromComponents P Q e).target from congrArg
     CompatiblePair.target t.symm,
     show flipColoring M d.source = (fromComponents P Q e).source from congrArg CompatiblePair.source t.symm]
 conv_rhs => rw [show f _ _ = _ from i, h]
 rw [show correctionSign P d.source * correctionSign Q d.target = ModFour.signProduct p *
     ModFour.signProduct d.source.L from compensate ..,
     show (fromComponents P Q e).source.L = Bool.not ∘ d.source.L from congrArg (fun x => x.source.L) t, boundaryFactor_flip]
 have w : Complex.I^(Fintype.card A) * phase (χ - Fintype.card A) = phase χ := by
   rw [←zpow_natCast]; change phase (Fintype.card A)*_ = _; rw [←phase_add, add_sub_cancel]
 let c := phase χ * f d.target d.source
 let k := ModFour.signProduct p * ModFour.signProduct d.source.L *
         (Complex.I ^ Fintype.card A * ModFour.signProduct d.source.L * boundaryFactor d.source.L)
 have y :
     k * (ModFour.signProduct p*phase (χ-Fintype.card A)*normalizedValues P Q f p) =
       phase χ*(boundaryFactor (fromComponents P Q p).source.L * normalizedValues P Q f p) := by
    unfold k
    calc
     _ = ModFour.signProduct d.source.L*ModFour.signProduct d.source.L*(ModFour.signProduct p*ModFour.signProduct p)*((Complex.I^(Fintype.card A))*phase (χ-Fintype.card A))*(boundaryFactor d.source.L* normalizedValues P Q f p) := by ring
     _= _ := by rw [g,signProduct_sq,w, one_mul,one_mul]
 have z : k ≠ 0 := mul_ne_zero (mul_ne_zero
    (left_ne_zero_of_mul ((show ModFour.signProduct p*ModFour.signProduct p ≠ 0 from (signProduct_sq p).symm ▸ one_ne_zero)))
    (left_ne_zero_of_mul (g.symm ▸ one_ne_zero))) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (left_ne_zero_of_mul (g.symm ▸ one_ne_zero))) (boundaryFactor_ne_zero _))
 rw [← y, ← mul_assoc]; exact ⟨fun x => congrArg (k * ·) x, fun x => mul_left_cancel₀ z x⟩

omit [Finite B] in
lemma reversalLaw_of_grade (d : f ∈ supportedMaps M N) :
    ReversalLaw (χ-Fintype.card A) (componentCoordinates P Q) (Matching.normalizedEntry f) ↔
 Homogeneous P Q χ f := by
 constructor
 · intro e
   unfold Homogeneous
   ext i j
   by_cases h : SameEnds j i
   · let d : CompatiblePair M N Bool := ⟨_, _, h.1, h.2⟩
     obtain ⟨p, i⟩ := ((componentCoordinates P Q).equiv Bool).surjective d
     change (quarterTurn P Q f) d.target d.source = (phase _ • f) d.target d.source
     erw [← i]
     exact (normalizedValues_flip P Q p).mp (e p)
   change _ = phase χ * f i j
   rw [d _ _ h, mul_zero]; exact quarterTurn_weighted P Q d _ _ h
 intro e p
 change normalizedValues P Q f _ = _
 exact (normalizedValues_flip P Q p).mpr (congrFun (congrFun e _) _)

end ColorReversal

lemma leeRoot_not' (a : Color) : leeRoot (!a) = Complex.I * sign a * leeRoot a := by
 cases a
 · simp only [leeRoot, Bool.not_false, sign_false, mul_neg, mul_one]; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
 simp only [leeRoot, Bool.not_true, sign_true, mul_one]

open Option Complexes.OrbitColoring ColorReversal
section
variable {A B : Type} [Finite A] [DecidableEq A]
variable {p r : Perm A} {x y : A}
variable (h : ¬ p.SameCycle x y)
local notation "V" => OtherOrbits p y
variable (e : r = swap x y * p)
variable {f : Amplitude (InvariantFunctions p Bool)} {g : Amplitude (InvariantFunctions r Bool)}
  {q : ℤ}

lemma merge_homogeneous (d : x ≠ y) (s : SaddleMap p r x y f g)
    (m : ReversalLaw q (splitCoordinates p y) f) :
    ReversalLaw (q+1) (mergedCoordinates h e d) g := by

  have hh (c) :=
    s.same (Complexes.extendColoring h c) (mergedColoring h e c) (OrbitColoring.const _
        (same_orbit h e d)) rfl
  have H (c : Colors V) :
      (mergedCoordinates h e d).pull g c = merge (otherOrbit h) ((splitCoordinates p y).pull f)
        c := by
    change g (mergedColoring h e c) = _; rw [hh]; unfold merge; change leeRoot (((splitCoordinates p y).equiv _ _).val x)*_ = _*f _
    rw [both_x h]; rfl
  intro c
  let D : Colors (Option V) := extendOne c (c (otherOrbit h))
  have t : extendOne (Bool.not∘c) ((Bool.not∘c) (otherOrbit h))=Bool.not∘D := by ext b; cases b <;> rfl
  rw [H, H]; simp only [t, merge]; simp only [Function.comp_apply, leeRoot_not']
  change _ = _ * (leeRoot (c _)* ((splitCoordinates p y).pull f D))
  rw [m D, phase_add, phase_one, show ModFour.signProduct D =
      sign (c (otherOrbit h))*ModFour.signProduct c from ?_]
  · generalize σ_ : sign (c (otherOrbit h)) = z
    calc
     _ = z*z *(ModFour.signProduct c * (phase q * Complex.I * (leeRoot (c (otherOrbit h)) * (splitCoordinates p y).pull f D))) := by ring
     _ = _ := by rw [show z*z=1 from σ_ ▸ sign_sq _]; ring
  exact Fintype.prod_option (sign ∘ D)

lemma split_homogeneous (d : x ≠ y) (s : SaddleMap r p x y g f)
    (m : ReversalLaw q (mergedCoordinates h e d) g) :
    ReversalLaw (q+1) (splitCoordinates p y) f := by
  let F := fun c : Colors (Option V) => (splitCoordinates p y).equiv Bool c
  have H (c : Colors (Option V)) :
      (splitCoordinates p y).pull f c = split (otherOrbit h) ((mergedCoordinates h e d).pull g)
        c := by
    unfold split; split
    · rename_i i
      have j : c (some (otherOrbit h)) = c none := i.symm
      let t := mergedColoring h e (c∘ some)
      change f (F c) = _*g t
      have g₁ : (F c).val x = c none := (both_x h c).trans j
      have g₂ : Complexes.extendColoring h (c ∘ some)=F c := congrArg ((splitCoordinates p y).equiv _) (funext <| by rintro (_|_); exacts [j,rfl])
      rw [s.same t (F c) (g₁.trans (both_y c).symm) (congrArg Subtype.val g₂), g₁]
    rename_i i; exact s.miss (F c) fun k => i ((both_y c).symm.trans (k.symm.trans (both_x h c)))
  intro c
  rw [H, H]; unfold split; by_cases v : c none = c (some (otherOrbit h))
  · rw [ite_eq_left v]; simp only [Function.comp_apply]; rw [ite_eq_left (congrArg Bool.not v)]
    rw [Function.comp_assoc, m, phase_add, phase_one]
    rw [leeRoot_not']
    unfold ModFour.signProduct; rw [Fintype.prod_option]; simp only [Function.comp_apply]; ring
  rw [ite_eq_right v]; simp only [Function.comp_apply]; rw [ite_eq_right (fun e => v (Bool.not_inj e)), mul_zero]

lemma saddle_homogeneous {d : x ≠ y} (k : r = swap x y * p) (s : SaddleMap p r x y f g)
    (m : ReversalLaw q (OrbitColoring.orbitCoordinates p) f) :
    ReversalLaw (q+1) (OrbitColoring.orbitCoordinates r) g := by
 classical
 by_cases j : p.SameCycle x y
 · exact reversalLaw_change_coordinates _ _ (split_homogeneous ((parity k d).mp j) (backflow k) d s (reversalLaw_change_coordinates _ _ m))
 exact reversalLaw_change_coordinates _ _ (merge_homogeneous j k d s (reversalLaw_change_coordinates _ _ m))

end

variable {A G : Type} [Finite A] [DecidableEq A] {p r : Equiv.Perm A} {w : Finset G} {x y : G → A}
variable {f : Amplitude (OrbitColoring.InvariantFunctions p Bool)}
  {g : Amplitude (OrbitColoring.InvariantFunctions r Bool)} {q : ℤ}
open Equiv.Perm Classical

lemma multiSaddle_homogeneous (d : Injective (Sum.elim x y)) (h : DisjointSwaps p r w x y)
    (m : MultiSaddleMap p r w x y f g) (e : ReversalLaw q (OrbitColoring.orbitCoordinates p) f) :
    ReversalLaw (q+w.card) (OrbitColoring.orbitCoordinates r) g := by
  classical
  induction w using Finset.induction generalizing g r with
  | empty =>
    have j : r=p := Equiv.ext fun a => by simpa using h.stay (p a) (by simp)
    subst r; have k : g=f := funext fun b=>by simpa using m.same b b (by simp) rfl
    simpa [k] using e
  | insert i w k ih =>
    have vk : x i≠y i := fun h=> by cases d (a₁:=Sum.inl i) (a₂:=Sum.inr i) (by exact h)
    let l := swap (x i) (y i)*r
    have v (j) (u : j ∈ w) := h.move j (by simp [u])
    have ξ (j) (u : j ∈ w) : swap (x i) (y i) (x j) = x j := swap_apply_of_ne_of_ne
      (fun e => k ((Sum.inl.inj (d (a₁ := Sum.inl j) (a₂ := Sum.inl i) e)) ▸ u)) (fun e => by cases d (a₁ := Sum.inl j) (a₂ := Sum.inr i) e)
    have η (j) (u : j ∈ w) : swap (x i) (y i) (y j) = y j := swap_apply_of_ne_of_ne
      (fun e => by cases d (a₁ := Sum.inr j) (a₂ := Sum.inl i) e) (fun e => k ((Sum.inr.inj (d (a₁ := Sum.inr j) (a₂ := Sum.inr i) e)) ▸ u))
    have t : DisjointSwaps p l w x y := {
      move j u := by change (swap (x i) (y i) * r) _ =_; rw [mul_apply,v j u, η j u]
      return_ j u := by change (swap (x i) (y i) * r) _ =_; rw [mul_apply,h.return_ j (by simp [u]),ξ j u]
      stay a u := by
        change (swap (x i) (y i)* r) _ = _; rw [mul_apply]
        by_cases e : a = x i; · rw [e, h.move i (by simp), swap_apply_right]
        by_cases f : a = y i; · rw [f, h.return_ i (by simp), swap_apply_left]
        rw [h.stay a (by intro j b; cases Finset.mem_insert.mp b with | inl t => subst j; exact ⟨e,f⟩ | inr t => exact u _ t),swap_apply_of_ne_of_ne e f] }
    have w₂ : SaddleMap l r (x i) (y i) (t.transform f) g := {
      miss b k := m.miss _ ⟨_, Finset.mem_insert_self .., k⟩
      same a b u z := by
        by_cases r : ∀ j ∈ w, a.val (x j) = a.val (y j)
        · let b₀ : OrbitColoring.InvariantFunctions p Bool := ⟨a.val, t.previous a.prop r⟩
          rw [(t.isMultiSaddleMap f).same b₀ a r rfl, m.same b₀ b (by replace r : ∀ j ∈ w, b.val (x j) = b.val (y j) := z ▸ r; simpa [u] using r) z, Finset.prod_insert k, mul_assoc, z]
        simp only [not_forall] at r; obtain ⟨j, k', s'⟩ := r; rw [z] at s'
        rw [m.miss b ⟨_, by simp [k'],s'⟩, (t.isMultiSaddleMap f).miss a ⟨_,k',by rw [z]; exact s'⟩,mul_zero] }
    rw [Finset.card_insert_of_notMem k, Nat.cast_add, Nat.cast_one, ←add_assoc]
    exact saddle_homogeneous (d := vk) (backflow (p := r) rfl) w₂ (ih t (t.isMultiSaddleMap f))

end

end OAI.Geometry.Skein.Lee.ModFour

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldCharacter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Tensors and section integration

* Elementary operations like pinning.
* Unconditional linearity identities (the integral extends linearly).
* Profile fields have a price.
* Strict positivity of the section pairing on profiles.
* Width-free identities: invariance under translation of sections,
  zero integral of derivatives, holomorphic dependence on parameters.
* An angular localization lemma (`exactPrice_pocketDen`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section
noncomputable section

section
open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom] {l l' : Label} {a : Fin 4}

/-! ## Symmetry and pinning -/

section
variable {A B : Type} {f g : K4 → Matrix (Fin 4) (Fin 4) A}

namespace SymF

theorem iff : SymF f ↔ ∀ X i j, f X j i = f X i j :=
  forall_congr' fun _ => Matrix.IsSymm.ext_iff

theorem apply (hf : SymF f) : ∀ X i j, f X j i = f X i j := iff.mp hf

theorem zero [Zero A] : SymF (0 : K4 → Matrix (Fin 4) (Fin 4) A) :=
  iff.mpr fun _ _ _ => rfl

theorem pre (hf : SymF f) (u : K4 → K4) : SymF (fun X => f (u X)) := fun _ => hf _

theorem map (hf : SymF f) (p : A → B) : SymF (fun X => (f X).map p) :=
  iff.mpr fun X i j => congrArg p (hf.apply X i j)

theorem smul {R : Type*} [SMul R A] (hf : SymF f) (c : K4 → R) :
    SymF (fun X => c X • f X) :=
  iff.mpr fun X i j => congrArg (c X • ·) (hf.apply X i j)

theorem const_smul {R : Type*} [SMul R A] (hf : SymF f) (c : R) : SymF (c • f) :=
  hf.smul _

variable [AddCommGroup A]

theorem add (hf : SymF f) (hg : SymF g) : SymF (f+g) :=
  fun X => (hf X).add (hg X)

theorem neg (hf : SymF f) : SymF (-f) :=
  hf.map (- ·)

theorem sub (hf : SymF f) (hg : SymF g) : SymF (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K4 → Matrix (Fin 4) (Fin 4) A}
    (hf : ∀ i ∈ s, SymF (f i)) : SymF (∑ i ∈ s, f i) :=
  Finset.sum_induction _ SymF (fun _ _ => add) zero hf

end SymF

namespace Pinned

section
variable [Zero A]

theorem col (hf : Pinned a f) (X : K4) (i : Fin 4) : f X i a = 0 :=
  (hf.sym.apply X a i).trans (hf.row ..)

theorem zero : Pinned a (0 : K4 → Matrix (Fin 4) (Fin 4) A) :=
  ⟨.zero, fun _ _ => rfl⟩

theorem pre (hf : Pinned a f) (u : K4 → K4) : Pinned a (fun X => f (u X)) :=
  ⟨hf.sym.pre u, fun _ _ => hf.row ..⟩

theorem map [Zero B] (hf : Pinned a f) (p : A → B) (hp : p 0 = 0) :
    Pinned a (fun X => (f X).map p) :=
  ⟨hf.sym.map p, fun X i => (congrArg p (hf.row X i)).trans hp⟩

theorem smul {R : Type*} [SMulZeroClass R A] (hf : Pinned a f) (c : K4 → R) :
    Pinned a (fun X => c X • f X) :=
  ⟨hf.sym.smul c, fun X i => by rw [Matrix.smul_apply, hf.row, smul_zero]⟩

theorem const_smul {R : Type*} [SMulZeroClass R A] (hf : Pinned a f) (c : R) :
    Pinned a (c • f) :=
  hf.smul _

end

variable [AddCommGroup A]

theorem add (hf : Pinned a f) (hg : Pinned a g) : Pinned a (f+g) :=
  ⟨hf.sym.add hg.sym, fun X i => by
    rw [Pi.add_apply, Matrix.add_apply, hf.row, hg.row, add_zero]⟩

theorem neg (hf : Pinned a f) : Pinned a (-f) :=
  hf.map (- ·) neg_zero

theorem sub (hf : Pinned a f) (hg : Pinned a g) : Pinned a (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K4 → Matrix (Fin 4) (Fin 4) A}
    (hf : ∀ i ∈ s, Pinned a (f i)) : Pinned a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Pinned a) (fun _ _ => add) zero hf

end Pinned

end

variable {f g : MF} {p q : ℝ}

/-! ## Projection -/

theorem keepOff_apply (a) (f : MF) (X i j) :
    keepOff a f X i j = if i = a ∨ j = a then 0 else f X i j :=
  rfl

theorem SymF.keepOff (hf : SymF f) (a) : Pinned a (keepOff a f) where
  sym := iff.mpr fun X i j => by simp only [keepOff_apply, or_comm, hf.apply X i j]
  row X i := ite_eq_left (.inl rfl)

theorem Pinned.keepOff (hf : Pinned a f) : keepOff a f = f := by
  ext X i j : 2
  rw [keepOff_apply]
  split
  · next h =>
      rcases h with rfl | rfl
      · exact (hf.row ..).symm
      · exact (hf.col ..).symm
  · rfl

theorem keepOff_zero (a) : keepOff a 0 = 0 := Pinned.zero.keepOff

theorem keepOff_idem (a) (f : MF) : keepOff a (keepOff a f) = keepOff a f := by
  ext X i j : 2
  rw [keepOff_apply, keepOff_apply]
  split <;> rfl

theorem keepOff_eq_iff :
    keepOff a f = keepOff a g ↔ ∀ X i j, i ≠ a → j ≠ a → f X i j = g X i j := by
  constructor
  · intro h X i j hi hj
    simpa only [keepOff_apply, ite_eq_right (not_or.mpr ⟨hi,hj⟩)] using
      Matrix.ext_iff.mpr (congrFun h X) i j
  · intro h
    ext X i j : 2
    rw [keepOff_apply, keepOff_apply]
    split
    · rfl
    · next hn =>
        obtain ⟨hi,hj⟩ := not_or.mp hn
        exact h X i j hi hj

theorem keepOff_add (a) (f g : MF) :
    keepOff a (f+g) = keepOff a f + keepOff a g := by
  ext X i j : 2
  simp only [keepOff_apply, Pi.add_apply, Matrix.add_apply]
  split
  · rw [add_zero]
  · rfl

theorem keepOff_smul {R : Type*} [SMulZeroClass R KC] (a) (c : R) (f : MF) :
    keepOff a (c • f) = c • keepOff a f := by
  ext X i j : 2
  simp only [keepOff_apply, Pi.smul_apply, Matrix.smul_apply]
  split
  · rw [smul_zero]
  · rfl

theorem keepOff_neg (a) (f : MF) : keepOff a (-f) = -keepOff a f := by
  rw [← neg_one_smul KC f, keepOff_smul, neg_one_smul]

theorem keepOff_sub (a) (f g : MF) :
    keepOff a (f-g) = keepOff a f - keepOff a g := by
  rw [sub_eq_add_neg, keepOff_add, keepOff_neg, sub_eq_add_neg]

theorem Reg.keepOff (hf : Reg f) (a) : Reg (keepOff a f) := by
  refine .matrix fun i j => ?_
  by_cases h : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left h]
    exact .zero
  · simp only [keepOff_apply, ite_eq_right h]
    exact hf.entry i j

theorem Flo.keepOff (hf : Flo l f) (a) : Flo l (keepOff a f) := by
  refine .matrix fun i j => ?_
  by_cases h : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left h]
    exact .zero
  · simp only [keepOff_apply, ite_eq_right h]
    exact hf.entry i j

theorem Short.keepOff (hf : Short f) (a) : Short (keepOff a f) := by
  refine .matrix fun i j => ?_
  by_cases h : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left h]
    exact .zero
  · simp only [keepOff_apply, ite_eq_right h]
    exact hf.entry i j

theorem Still.keepOff (hf : Still f) (a) : Still (keepOff a f) := by
  refine .matrix fun i j => ?_
  by_cases h : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left h]
    exact .const 0
  · simp only [keepOff_apply, ite_eq_right h]
    exact hf.entry i j

theorem Profile.keepOff (hf : Profile l f) (a) : Profile l (keepOff a f) := by
  refine .matrix fun i j => ?_
  by_cases h : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left h]
    exact .zero
  · simp only [keepOff_apply, ite_eq_right h]
    exact hf.entry i j

theorem price_keepOff (hf : Price p f) (a) : Price p (keepOff a f) := by
  refine price_pi_iff.mpr fun X => price_matrix_iff.mpr fun i j => ?_
  rw [keepOff_apply]
  split
  · exact .zero
  · exact (hf.apply X).entry i j

/-! ## Conjugation -/

theorem bar_apply (f : MF) (X i j) : bar f X i j = conj (f X i j) := rfl

theorem bar_bar (f : MF) : bar (bar f) = f := by
  ext X i j : 2
  rw [bar_apply, bar_apply, starRingEnd_self_apply]

theorem bar_zero : bar 0 = 0 := by
  ext X i j : 2
  exact map_zero (starRingEnd KC)

theorem bar_add (f g : MF) : bar (f+g) = bar f + bar g := by
  ext X i j : 2
  exact map_add (starRingEnd KC) _ _

theorem bar_neg (f : MF) : bar (-f) = -bar f := by
  ext X i j : 2
  exact map_neg (starRingEnd KC) _

theorem bar_sub (f g : MF) : bar (f-g) = bar f - bar g := by
  ext X i j : 2
  exact map_sub (starRingEnd KC) _ _

theorem bar_smul (c : KC) (f : MF) : bar (c • f) = conj c • bar f := by
  ext X i j : 2
  exact map_mul (starRingEnd KC) _ _

theorem bar_smul_K (c : K) (f : MF) : bar (c • f) = c • bar f := by
  have h : ∀ g : MF, c • g = (c : KC) • g :=
    fun g => (IsScalarTower.algebraMap_smul KC c g).symm
  rw [h, bar_smul, KC.conj_ofK, h]

theorem bar_keepOff (a) (f : MF) : bar (keepOff a f) = keepOff a (bar f) := by
  ext X i j : 2
  rw [bar_apply, keepOff_apply, keepOff_apply]
  split
  · rw [map_zero]
  · rfl

theorem SymF.bar (hf : SymF f) : SymF (bar f) := hf.map conj

theorem Pinned.bar (hf : Pinned a f) : Pinned a (bar f) := hf.map conj (map_zero _)

theorem Reg.bar (hf : Reg f) : Reg (bar f) :=
  .matrix fun i j => (hf.entry i j).conjKC

theorem Still.bar (hf : Still f) : Still (bar f) :=
  hf.post (fun t => t.map conj)

theorem Flo.bar (hf : Flo l f) : Flo (-l) (bar f) :=
  .matrix fun i j => (hf.entry i j).conjKC

theorem Short.bar (hf : Short f) : Short (bar f) :=
  hf.mono fun X h => by ext i j : 1; rw [bar_apply, h, Matrix.zero_apply, map_zero]

theorem Profile.bar (hf : Profile l f) : Profile (-l) (bar f) :=
  ⟨hf.reg.bar, hf.short.bar, hf.flo.bar⟩

theorem price_bar_iff : Price p (bar f) ↔ Price p f := by
  simp only [price_pi_iff, price_matrix_iff, bar_apply, price_conj_iff]

/-! ## Pairing -/

theorem pair_keepOff_swap (a) (f g : MF) (X) :
    EE.pair (keepOff a f X) (g X) = EE.pair (f X) (keepOff a g X) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [keepOff_apply, keepOff_apply]
  split
  · rw [mul_zero, zero_mul]
  · rfl

theorem Pinned.pair_keepOff (hf : Pinned a f) (g : MF) (X) :
    EE.pair (f X) (J.keepOff a g X) = EE.pair (f X) (g X) := by
  rw [← pair_keepOff_swap, hf.keepOff]

theorem conj_pair (f g : MF) (X) :
    conj (EE.pair (f X) (g X)) = EE.pair (bar f X) (bar g X) := by
  simp only [EE.pair, map_sum, map_mul, bar_apply]

theorem Reg.eePair (hf : Reg f) (hg : Reg g) : Reg (fun X => EE.pair (f X) (g X)) :=
  .fun_sum fun i _ => .fun_sum fun j _ => (hf.entry i j).fun_mul (hg.entry i j)

theorem Profile.eePair (hf : Profile l f) (hg : Profile l' g) :
    Profile (l+l') (fun X => EE.pair (f X) (g X)) :=
  .fun_sum fun i _ => .fun_sum fun j _ => (hf.entry i j).fun_mul (hg.entry i j)

theorem Profile.eePair_flo (hf : Profile l f) (hg : Flo l' g) (hr : Reg g) :
    Profile (l+l') (fun X => EE.pair (f X) (g X)) :=
  .fun_sum fun i _ => .fun_sum fun j _ =>
    (hf.entry i j).mul_flo (hg.entry i j) (hr.entry i j)

theorem Short.eePair_left (hf : Short f) (g : MF) : Short (fun X => EE.pair (f X) (g X)) :=
  hf.mono fun X h => by
    rw [h]
    simp only [EE.pair, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

theorem Short.eePair_right (hg : Short g) (f : MF) : Short (fun X => EE.pair (f X) (g X)) :=
  hg.mono fun X h => by
    rw [h]
    simp only [EE.pair, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

theorem price_pair {a b : KM} (ha : Price p a) (hb : Price q b) :
    Price (p+q) (EE.pair a b) :=
  .sum fun i _ => .sum fun j _ => (ha.entry i j).mul (hb.entry i j)

end

section
open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Section integral -/

section
variable {A B : Type}
         [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
         (f g : K4 → A)

theorem pave_map (L : A →ₗ[K] B) : pave (fun X => L (f X)) = L (pave f) := by
  simp only [pave, map_integralZ]

theorem pave_zero : pave (fun _ => (0:A)) = 0 := by
  simp only [pave, integralZ_zero]

theorem pave_add : pave (fun X => f X + g X) = pave f + pave g := by
  simp only [pave, integralZ_add]

theorem pave_neg : pave (fun X => -f X) = -pave f := by
  simp only [pave, integralZ_neg]

theorem pave_sub : pave (fun X => f X - g X) = pave f - pave g := by
  simp only [pave, integralZ_sub]

theorem pave_smul {R : Type*} [Monoid R] [DistribMulAction R A] [SMulCommClass K R A]
    (c : R) : pave (fun X => c • f X) = c • pave f :=
  pave_map f {
    toFun := (c • ·)
    map_add' := smul_add c
    map_smul' := fun _ _ => (smul_comm _ _ _).symm
  }

@[expose] def paveLinear : (K4 → A) →ₗ[K] A where
  toFun := pave
  map_add' := pave_add
  map_smul' := fun _ _ => pave_smul ..

theorem pave_sum {ι : Type*} (s : Finset ι) (f : K4 → ι → A) :
    pave (fun X => ∑ i ∈ s, f X i) = ∑ i ∈ s, pave (fun X => f X i) := by
  have : (fun X => ∑ i ∈ s, f X i) = ∑ i ∈ s, fun X => f X i :=
    funext fun x => (Finset.sum_apply x s (fun i X => f X i)).symm
  rw [this]
  exact map_sum paveLinear _ _

end

theorem pave_conj (f : K4 → KC) : pave (fun X => conj (f X)) = conj (pave f) :=
  pave_map f {
    toFun := conj
    map_add' := map_add _
    map_smul' := fun a b => by
      rw [KC.smul_def, map_mul, KC.conj_ofK, KC.smul_def]; rfl
  }

theorem pave_ofK (f : K4 → K) : pave (fun X => (f X : KC)) = ((pave f : K) : KC) :=
  pave_map f (Algebra.linearMap K KC)

theorem pave_const_mul (c : KC) (f : K4 → KC) :
    pave (fun X => c * f X) = c * pave f :=
  pave_smul f c

/-! ## Bilinear pairing -/

section
variable (f g h : MF)

theorem couple_comm : couple f g = couple g f :=
  congrArg pave (funext fun _ => EE.pair_comm ..)

theorem couple_add_right : couple f (g+h) = couple f g + couple f h := by
  simp only [couple, Pi.add_apply, EE.pair_add, pave_add]

theorem couple_smul_right (c : KC) : couple f (c • g) = c * couple f g := by
  simp only [couple, Pi.smul_apply, EE.pair_smul, pave_const_mul]

@[expose] def coupleRight : MF →ₗ[KC] KC where
  toFun := couple f
  map_add' := couple_add_right f
  map_smul' := fun _ _ => couple_smul_right ..

theorem couple_zero_right : couple f 0 = 0 := map_zero (coupleRight f)

theorem couple_neg_right : couple f (-g) = -couple f g := map_neg (coupleRight f) _

theorem couple_sub_right : couple f (g-h) = couple f g - couple f h :=
  map_sub (coupleRight f) _ _

theorem couple_zero_left : couple 0 f = 0 := by rw [couple_comm, couple_zero_right]

theorem couple_neg_left : couple (-f) g = -couple f g := by
  rw [couple_comm, couple_neg_right, couple_comm]

theorem couple_add_left : couple (f+g) h = couple f h + couple g h := by
  rw [couple_comm, couple_add_right, couple_comm h f, couple_comm h g]

theorem couple_smul_left (c : KC) : couple (c • f) g = c * couple f g := by
  rw [couple_comm, couple_smul_right, couple_comm]

theorem couple_sub_left : couple (f-g) h = couple f h - couple g h := by
  rw [couple_comm, couple_sub_right, couple_comm h f, couple_comm h g]

theorem conj_couple : conj (couple f g) = couple (bar f) (bar g) := by
  simp only [couple, ← pave_conj, conj_pair]

theorem couple_keepOff_swap (a) :
    couple (keepOff a f) g = couple f (keepOff a g) :=
  congrArg pave (funext fun _ => pair_keepOff_swap ..)

end

/-! ## Hermitian pairing -/

section
variable (f g h : MF)

theorem conj_listen : conj (listen f g) = listen g f := by
  rw [listen, listen, conj_couple, bar_bar, couple_comm]

theorem listen_bar_left : listen (bar f) g = couple f g := by
  rw [listen, bar_bar]

theorem listen_bar_bar : listen (bar f) (bar g) = conj (listen f g) := by
  rw [conj_listen, listen_bar_left, couple_comm]
  rfl

theorem listen_zero_right : listen f 0 = 0 := couple_zero_right _

theorem listen_zero_left : listen 0 f = 0 := by rw [listen, bar_zero, couple_zero_left]

theorem listen_neg_right : listen f (-g) = -listen f g := couple_neg_right ..

theorem listen_neg_left : listen (-f) g = -listen f g := by
  rw [listen, listen, bar_neg, couple_neg_left]

theorem listen_add_right : listen f (g+h) = listen f g + listen f h :=
  couple_add_right ..

theorem listen_add_left : listen (f+g) h = listen f h + listen g h := by
  simp only [listen, bar_add, couple_add_left]

theorem listen_sub_right : listen f (g-h) = listen f g - listen f h :=
  couple_sub_right ..

theorem listen_sub_left : listen (f-g) h = listen f h - listen g h := by
  simp only [listen, bar_sub, couple_sub_left]

theorem listen_smul_right (c : KC) : listen f (c • g) = c * listen f g :=
  couple_smul_right ..

theorem listen_smul_left (c : KC) : listen (c • f) g = conj c * listen f g := by
  simp only [listen, bar_smul, couple_smul_left]

theorem listen_keepOff_swap (a) :
    listen (keepOff a f) g = listen f (keepOff a g) := by
  rw [listen, listen, bar_keepOff, couple_keepOff_swap]

end

namespace Pinned

variable {f : MF} {a : Fin 4}

theorem couple_keepOff_right (hf : Pinned a f) (g : MF) :
    couple f (J.keepOff a g) = couple f g := by
  rw [← couple_keepOff_swap, hf.keepOff]

theorem couple_keepOff_left (hf : Pinned a f) (g : MF) :
    couple (J.keepOff a g) f = couple g f := by
  rw [couple_keepOff_swap, hf.keepOff]

theorem listen_keepOff_right (hf : Pinned a f) (g : MF) :
    listen f (J.keepOff a g) = listen f g := by
  rw [← listen_keepOff_swap, hf.keepOff]

theorem listen_keepOff_left (hf : Pinned a f) (g : MF) :
    listen (J.keepOff a g) f = listen g f := by
  rw [listen_keepOff_swap, hf.keepOff]

end Pinned

end

section
open ZoomCalc Filter Set
open scoped ComplexConjugate

variable [Zoom]
variable {A S : Type} {l : Label} {f : K4 → A}

/-! ## The linear section -/

theorem section4_add (x s y t) :
    section4 (x+y) (s+t) = section4 x s + section4 y t := by
  ext i
  fin_cases i <;> simp [section4]

theorem section4_smul (x s) (c : K) :
    section4 (c*x) (c*s) = c • section4 x s := by
  ext i
  fin_cases i <;> simp [section4]

@[expose] def secLin : (K × K) →ₗ[K] K4 where
  toFun z := section4 z.1 z.2
  map_add' _ _ := section4_add ..
  map_smul' _ _ := section4_smul ..

theorem liftsOn_section {B T : Type} [Reps B T] {s : Set B} {x t : B → K}
    (hx : LiftsOn x s) (ht : LiftsOn t s) :
    LiftsOn (fun z => section4 (x z) (t z)) s :=
  (hx.pair ht).linear secLin

theorem Reg.sec [Arcs A] [Reps A S] (hf : Reg f) :
    Reg (fun z : K × K => f (section4 z.1 z.2)) :=
  hf.pre_linear secLin

/-! ## Full angular average -/

/-- Normal integral on the section, at fixed angle. -/
@[expose] def nint [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K4 → A) (s : K) : A :=
  ∫ᶻ x, f (section4 x s)

theorem Still.sec_periodic (hf : Still f) (x : K) :
    PeriodicZ (fun s => f (section4 x (2*K.pi*s))) := by
  intro s k hk
  have : section4 x (2*K.pi*(s+k)) = section4 x (2*K.pi*s) + shift4 0 0 k := by
    ext i; fin_cases i <;> simp [section4, shift4, mul_add]
  beta_reduce
  rw [this, hf _ _ _ _ (cartInt_k.mp hk)]

theorem Still.nint_periodic [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (hf : Still f) : PeriodicZ (fun s => nint f (2*K.pi*s)) :=
  fun s k hk => integralZ_congr fun x _ => hf.sec_periodic x s k hk

variable [IntegrationTheory]

section
variable [Zero A]

theorem Short.compact (hf : Short f) :
    ∃ u : Set K, CompactZ u ∧ ∀ X, f X ≠ 0 → X 2 ∈ u := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := exists_lt p
  refine ⟨_, (boxZ (-(mon q)) (mon q)).compact_set, fun X hX => ?_⟩
  rw [boxZ_set_k, uIcc_of_le ((neg_nonpos.mpr (mon_pos _).le).trans (mon_pos _).le)]
  exact abs_le.mp (price_mon_all_iff.mp (hp X hX) q hq).le

variable [Reps A S]

theorem integrable_normal (hl : Lifts f) (hs : Short f) (s : K) :
    IntegrableZ (fun x => f (section4 x s)) volumeZ :=
  integrableZ_volumeZ.mpr
    ⟨(liftsOn_section .id (.const s)).post hl,
      let ⟨_,p⟩ := hs; ⟨_, fun _ h => p _ h⟩⟩

end

section
variable [GenericTheory]
         [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem lifts_nint (hl : Lifts f) (hs : Short f) : Lifts (nint f) := by
  refine LiftsOn.integralZ (f := fun s x => f (section4 x s)) (μ := volumeZ) ?_ ?_
  · exact (liftsOn_section (.snd .id) (.fst .id)).post hl
  · obtain ⟨u,hc,h⟩ := hs.compact
    exact ⟨u,hc,subset_univ _,fun s _ x _ hx => h _ hx⟩

theorem lifts_nint_turn (hl : Lifts f) (hs : Short f) :
    Lifts (fun s => nint f (2*K.pi*s)) :=
  ((LiftsOn.const _).mul .id).post (lifts_nint hl hs)

theorem pave_swap (hl : Lifts f) (hs : Short f) :
    pave f = ∫ᶻ x, (∫ᶻ s, f (section4 x (2*K.pi*s)) ∂unitZ) := by
  unfold pave
  refine integralZ_swap
    (f := fun s x => f (section4 x (2*K.pi*s))) ?_ ?_
  · exact (liftsOn_section (.snd .id) (.mul (.const _) (.fst .id))).post hl
  · obtain ⟨u,hc,h⟩ := hs.compact
    exact SupportFamilyZ.uncurry_of_compact
      ⟨u,hc,subset_univ _,fun s _ x _ hx => h _ hx⟩
      unitZ.compact_set

/-! ## Prices -/

omit [GenericTheory] in
theorem price_nint {p r : ℝ} (hl : Lifts f) (hf : Price p f)
    (hs : ∀ X, f X ≠ 0 → Price r (X 2)) (s : K) :
    Price (p+r) (nint f s) := by
  have h : p+r = p + Nat.card (Cart.Index K)*r := by
    change _ = p + Nat.card Unit * r
    simp
  rw [h]
  exact price_volumeZ ((liftsOn_section .id (.const s)).post hl)
    (fun x => hf.apply _) (fun x => hs _)

theorem price_pave {p r : ℝ} (hl : Lifts f) (hf : Price p f)
    (hs : ∀ X, f X ≠ 0 → Price r (X 2)) : Price (p+r) (pave f) := by
  rw [← zero_add (p+r)]
  exact price_integralZ_finite (μ := unitZ)
    (by rw [unitZ_mass]; exact .one)
    ((lifts_nint_turn hl ⟨r,hs⟩).restrict _)
    (fun _ _ => price_nint hl hf hs _)

section
variable [SMul KC A] [PriceSMul KC A]

theorem Flo.exists_price (hf : Flo l f) (hl : Lifts f) (hs : Short f) :
    ∃ p, Price p f := by
  obtain ⟨u,hc,h⟩ := hs.compact
  have hc' : CompactZ (Icc (0:K) (2*K.pi)) := by
    rw [← uIcc_of_le (mul_pos zero_lt_two K.pi_pos).le, ← boxZ_set_k]
    exact MeasureZ.compact_set _
  obtain ⟨p,hp⟩ := (hc.prod hc').exists_price_image
    ((liftsOn_section (.fst .id) (.snd .id)).post hl)
  refine ⟨p,price_pi_iff.mpr fun X => ?_⟩
  by_cases e : f X = 0
  · rw [e]
    exact .zero
  · exact hf.price_of_section X (fun s hs => hp (X 2,s) ⟨h X e, hs⟩)

theorem Profile.exists_price (hf : Profile l f) : ∃ p, Price p f :=
  hf.flo.exists_price hf.reg.lifts hf.short

end
end

/-! ## Positivity -/

section
variable [GenericTheory] {f : K4 → K}

theorem pave_nonneg (hl : Lifts f) (hs : Short f) (hn : ∀ X, 0 ≤ f X) :
    0 ≤ pave f :=
  integralZ_nonneg ((lifts_nint_turn hl hs).integrableZ unitZ) fun _ _ =>
    volumeZ_nonneg (integrable_normal hl hs _) (fun _ => hn _)

theorem pave_pos_sec {x s : K}
    (hl : Lifts f) (hs : Short f) (hn : ∀ X, 0 ≤ f X)
    (hs' : s ∈ Icc 0 (2*K.pi)) (hp : 0 < f (section4 x s)) :
    0 < pave f := by
  have hπ := mul_pos zero_lt_two K.pi_pos
  refine unitZ_pos ((lifts_nint_turn hl hs).restrict _)
    (fun _ _ => volumeZ_nonneg (integrable_normal hl hs _) (fun _ => hn _))
    (x := s / (2*K.pi)) ?_ ?_
  · rw [unitZ_set_k]
    exact ⟨div_nonneg hs'.1 hπ.le, (div_le_one hπ).mpr hs'.2⟩
  · rw [mul_div_cancel₀ s hπ.ne']
    exact volumeZ_pos (integrable_normal hl hs s) (fun _ => hn _) hp

theorem pave_pos {X : K4}
    (hl : Lifts f) (hs : Short f) (hf : Still f)
    (hn : ∀ Y, 0 ≤ f Y) (hp : 0 < f X) : 0 < pave f := by
  obtain ⟨s,hs',k,hk,e⟩ := exists_section X
  rw [← e, hf _ _ _ _ hk] at hp
  exact pave_pos_sec hl hs hn hs' hp

end

section
omit [IntegrationTheory]

theorem re_pave (f : K4 → KC) :
    (pave f).re = pave (fun X => (f X).re) :=
  (pave_map f {
    toFun := KC.re
    map_add' := KC.add_re
    map_smul' := fun r z => KC.smul_re z r
  }).symm

theorem im_pave (f : K4 → KC) :
    (pave f).im = pave (fun X => (f X).im) :=
  (pave_map f {
    toFun := KC.im
    map_add' := KC.add_im
    map_smul' := fun r z => KC.smul_im z r
  }).symm

theorem re_pair_self (f : MF) (X) :
    (EE.pair (bar f X) (f X)).re = ∑ i, ∑ j, (f X i j).normSq := by
  simp only [EE.pair, KC.re_sum, bar_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm, KC.mul_conj, KC.ofK_re]

theorem listen_self_im (f : MF) : (listen f f).im = 0 := by
  have e := congrArg KC.im (conj_listen f f)
  rw [KC.conj_im, neg_eq_self] at e
  exact e

end

section
variable [GenericTheory] {f : MF}

theorem Profile.listen_self_pos (hf : Profile l f) (hne : f ≠ 0) :
    0 < (listen f f).re := by
  obtain ⟨X,i,j,h⟩ : ∃ X i j, f X i j ≠ 0 := by
    by_contra! e
    exact hne (funext fun X => Matrix.ext (e X))
  have hp := hf.bar.eePair hf
  rw [neg_add_cancel] at hp
  rw [listen, couple, re_pave]
  refine pave_pos (X := X) hp.reg.lifts.re (hp.short.mono fun Y h => by rw [h, KC.zero_re])
    (hp.flo.still.post KC.re) (fun Y => ?_) ?_
  · rw [re_pair_self]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => KC.normSq_nonneg _
  · rw [re_pair_self]
    exact Finset.sum_pos'
      (fun _ _ => Finset.sum_nonneg fun _ _ => KC.normSq_nonneg _)
      ⟨i, Finset.mem_univ _,
       Finset.sum_pos' (fun _ _ => KC.normSq_nonneg _)
        ⟨j, Finset.mem_univ _, KC.normSq_pos h⟩⟩

theorem Profile.listen_self_eq_zero (hf : Profile l f) :
    listen f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra e
    exact (hf.listen_self_pos e).ne' (by rw [h, KC.zero_re])
  · rintro rfl
    exact listen_zero_left _

end

/-! ## Changing section -/

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem nint_shift (hl : Lifts f) (hs : Short f) (hf : Still f)
    (φ : K4 → K4) (s t r : K)
    (hx : ∀ x, φ (section4 x s) 2 = x + r)
    (ht : ∀ x, φ (section4 x s) 3 = t) :
    nint (fun X => f (φ X)) s = nint f t :=
  Eq.trans (integralZ_congr (fun x _ => by
    beta_reduce
    rw [← hf.section_eq (φ _), hx, ht]))
    (volumeZ_translate r (integrable_normal hl hs t))

theorem pave_dil (hl : Lifts f) (hs : Short f) {c : K} (hc : c ≠ 0) :
    |c| • pave (fun X => f (dil c X)) = pave f := by
  unfold pave
  rw [← integralZ_smul]
  refine integralZ_congr fun s _ => ?_
  have e (x t : K) : dil c (section4 x t) = section4 (c • x) t := by
    ext i; fin_cases i <;> simp [section4, dil, dilWeight]
  have h := volumeZ_scale (integrable_normal hl hs (2*K.pi*s)) hc
  rw [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = 1; simp, pow_one] at h
  simpa only [e] using h

variable [GenericTheory]

theorem pave_rev (hl : Lifts f) (hs : Short f) (hf : Still f) :
    pave (fun X => f (rev X)) = pave f :=
  Eq.trans (integralZ_congr (μ := unitZ) (fun s _ => nint_shift hl hs hf rev
    (2*K.pi*s) (2*K.pi*(-s)) 0
    (fun _ => (add_zero _).symm)
    (fun _ => (mul_neg _ _).symm)))
    (unitZ_neg hf.nint_periodic (lifts_nint_turn hl hs))

theorem pave_translate (hl : Lifts f) (hs : Short f) (hf : Still f) (v : K4) :
    pave (fun X => f (X+v)) = pave f := by
  let t := v 3 / (2*K.pi)
  refine Eq.trans ?_ (unitZ_translate t hf.nint_periodic (lifts_nint_turn hl hs))
  refine integralZ_congr (μ := unitZ) fun s _ =>
    nint_shift hl hs hf (· + v) (2*K.pi*s) (2*K.pi*(s+t)) (v 2) (fun _ => rfl) (fun _ => ?_)
  change 2*K.pi*s + v 3 = _
  rw [mul_add, show 2*K.pi*t = v 3 from mul_div_cancel₀ _ (mul_pos zero_lt_two K.pi_pos).ne']

end

/-! ## Varying a section integral -/

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

section
variable {F : K → K4 → A}
         (ha : ∀ X, Arc (fun t => F t X))
         (hl : ∀ t ∈ delta, Lifts (F t))
         (hs : ∀ t ∈ delta, Short (F t))
include ha hl hs

theorem arc_nint (s) : Arc (fun t => nint (F t) s) :=
  arc_integralZ (fun _ _ => ha _) (fun _ ht => integrable_normal (hl _ ht) (hs _ ht) _)

theorem hasDifZ_nint_arc (s) {t} (ht : t ∈ delta) (v) :
    HasDifZ (fun t => nint (F t) s) t v
      (nint (fun X => difZ (fun a => F a X) t v) s) :=
  hasDifZ_integralZ_arc v (fun _ _ => ha _)
    (fun _ ht => integrable_normal (hl _ ht) (hs _ ht) _) ht

variable [GenericTheory]

theorem arc_pave : Arc (fun t => pave (F t)) :=
  arc_integralZ_finite
    (f := fun t s => nint (F t) (2*K.pi*s)) (μ := unitZ)
    (fun _ _ => arc_nint ha hl hs _)
    (fun _ ht => (lifts_nint_turn (hl _ ht) (hs _ ht)).restrict _)

theorem hasDifZ_pave_arc {t} (ht : t ∈ delta) (v) :
    HasDifZ (fun t => pave (F t)) t v
      (pave (fun X => difZ (fun a => F a X) t v)) := by
  have h := hasDifZ_integralZ_arc
    (f := fun t s => nint (F t) (2*K.pi*s)) (μ := unitZ)
    v (fun _ _ => arc_nint ha hl hs _)
    (fun _ hx => (lifts_nint_turn (hl _ hx) (hs _ hx)).integrableZ _) ht
  simp only [(hasDifZ_nint_arc ha hl hs _ ht v).difZ] at h
  exact h

end

variable [GenericTheory]

theorem hol_pave {B : Type} [Arcs B] {F : B → K4 → A} {s : Set B}
    (ha : ∀ X, Hol (fun t => F t X) s)
    (hl : ∀ t ∈ s, Lifts (F t))
    (hs : ∀ t ∈ s, Short (F t)) :
    Hol (fun t => pave (F t)) s := by
  intro g hg hgs
  exact arc_pave (F := fun t => F (g t)) (fun X => ha X hg hgs)
    (fun _ ht => hl _ (hgs ht)) (fun _ ht => hs _ (hgs ht))

end

/-! ## Stokes -/

omit [IntegrationTheory] in
theorem Short.translate [Zero A] (hf : Short f) (v : K4) : Short (fun X => f (X+v)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := exists_price (v 2)
  refine ⟨min p q,fun X h => ?_⟩
  have h := ((hp _ h).mono (min_le_left p q)).sub (hq.mono (min_le_right p q))
  rwa [Pi.add_apply, add_sub_cancel_right] at h

section
variable [GenericTheory]
         [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem pave_difZ (hr : Reg f) (hs : Short f) (hf : Still f) (v : K4) :
    pave (fun X => difZ f X v) = 0 := by
  obtain ⟨p,hp⟩ := hr
  obtain ⟨q,hq⟩ := exists_price v
  let c := mon (p-q)
  let u := c • v
  have hu : Price p u := sub_add_cancel p q ▸ (Price.mon (p-q)).smul hq
  let F (t : K) (X) := f (X+t • u)
  have ha (X) : Arc (fun t => F t X) := by
    refine hp.hol X ((Arc.const X).add (Arc.id.smul (.const u))) (fun t ht => ?_)
    rw [mem_disc, add_sub_cancel_left]
    simpa only [zero_add] using (show High 0 t from ht).smul_price hu

  have h := (hasDifZ_pave_arc ha (fun t _ => (hp.translate _).lifts)
    (fun t _ => hs.translate _) zero_mem_delta c⁻¹).difZ
  have hv : c⁻¹ • u = v := inv_smul_smul₀ (mon_pos _).ne' v
  have hline (X) : difZ (fun t => F t X) 0 c⁻¹ = difZ f X v :=
    difZ_congr_line (.of_forall fun t => by
      dsimp only [F]
      rw [zero_add, smul_assoc, hv])
  have hc : (fun t => pave (F t)) = fun _ => pave f :=
    funext (fun _ => pave_translate hp.lifts hs hf _)
  rw [hc, difZ_const] at h
  simpa only [hline] using h.symm

theorem pave_D (hr : Reg f) (hs : Short f) (hf : Still f) (i) :
    pave (Cal.D i f) = 0 :=
  pave_difZ hr hs hf _

theorem Profile.pave_D [MulAction KC A] (hf : Profile 0 f) (i) :
    pave (Cal.D i f) = 0 :=
  J.pave_D hf.reg hf.short hf.flo.still i

end

end

/-!
## Angular control pocket

Localize an observation form to a small angular pocket and normalize as
a unit source, given an angular meter estimate for pairing with the slot
column. This is for loading through apertures (ADS jbelt).
-/

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

@[expose] def pocketDen (X Y : MF) (χ : K → K) : KC :=
  listen X (fun x => χ (x 3) • Y x)

@[expose] def pocketSource (X Y : MF) (χ : K → K) : MF :=
  (pocketDen X Y χ)⁻¹ • (fun x => χ (x 3) • Y x)

theorem listen_pocketSource {X Y : MF} {χ : K → K} (h : pocketDen X Y χ ≠ 0) :
    listen X (pocketSource X Y χ) = 1 := by
  rw [pocketSource, listen_smul_right]
  exact inv_mul_cancel₀ h

theorem price_pocketSource {X Y : MF} {χ : K → K} {p q : ℝ}
    (h : Low 0 (pocketDen X Y χ)) (hχ : Price p χ) (hY : Price q Y) :
    Price (p+q) (pocketSource X Y χ) := by
  rw [← zero_add (p+q), pocketSource]
  refine Price.smul (by simpa only [neg_zero] using h.inv) ?_
  exact price_pi_iff.mpr fun x => (hχ.apply _).smul (hY.apply x)

theorem conj_pocketDen (X Y : MF) (χ : K → K) :
    conj (pocketDen X Y χ) =
      ∫ᶻ t, χ (2*K.pi*t) •
        nint (fun x => EE.pair (bar Y x) (X x)) (2*K.pi*t) ∂unitZ := by
  rw [pocketDen, conj_listen, listen, couple, pave]
  refine integralZ_congr' fun t _ => ?_
  rw [nint, ← integralZ_smul]
  refine integralZ_congr' fun x _ => ?_
  change EE.pair (bar (χ (2*K.pi*t) • Y) _) _ = _
  rw [bar_smul_K, Pi.smul_apply]
  simp only [EE.pair, Finset.smul_sum, Matrix.smul_apply, smul_mul_assoc]

variable [IntegrationTheory] [GenericTheory]

private theorem sample {f : K → KC} {w : K → K} (hl : Lifts w) (hw : ∀ t, 0 ≤ w t)
    (ha : integralZ unitZ w = 1) (hf : Lifts f) (d : KC →ₗ[K] K) :
    ∃ t, d (∫ᶻ s, w s • f s ∂unitZ) = d (f t) := by
  let g := fun x => d (f x)
  have gl : Lifts g := hf.linear d
  have hc : CompactZ (unitZ : MeasureZ K).set := unitZ.compact_set
  have hne : (unitZ : MeasureZ K).set.Nonempty := by rw [unitZ_set_k]; exact ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨a,-,lo⟩ := hc.exists_isMinOn hne (gl.restrict _)
  obtain ⟨b,-,hi⟩ := hc.exists_isMaxOn hne (gl.restrict _)
  simp only [map_integralZ, map_smul, smul_eq_mul]
  have hm : 0 ≤ (unitZ : MeasureZ K).mass := by rw [unitZ_mass]; exact zero_le_one
  have lg := gl.restrict unitZ.set
  have lw := hl.restrict unitZ.set
  have H : (∫ᶻ s, w s * g s ∂unitZ) ∈ uIcc (g a) (g b) := by
    refine Icc_subset_uIcc ⟨?_,?_⟩
    · simpa only [integralZ_mul_const, ha, one_mul] using
        integralZ_mono_finite hm (lw.mul (.const (g a))) (lw.mul lg)
          (fun t ht => mul_le_mul_of_nonneg_left (lo ht) (hw t))
    · simpa only [integralZ_mul_const, ha, one_mul] using
        integralZ_mono_finite hm (lw.mul lg) (lw.mul (.const (g b)))
          (fun t ht => mul_le_mul_of_nonneg_left (hi ht) (hw t))
  obtain ⟨t,-,ht⟩ := intermediate_valueZ (gl.restrict _) H
  exact ⟨t, ht.symm⟩

/-- Unit denominator for the normalized pocket. Here `X` is the slot
column, `Y` its pin, `r` can be the leading clock rate. There is no
price requirement on the cutoff. -/
theorem exactPrice_pocketDen {l : Label} {X Y : MF} (hx : Profile l X) (hy : Profile l Y)
    {r : K → K} (hr : ∀ s, ExactPrice 0 (r s))
    (hm : ∀ s, High 0 (nint (fun x => EE.pair (bar Y x) (X x)) s - (r s : KC)))
    {χ : K → K} (hl : Lifts χ) (hχ : ∀ s, 0 ≤ χ s)
    (ha : (∫ᶻ t, χ (2*K.pi*t) ∂unitZ) = 1) :
    ExactPrice 0 (pocketDen X Y χ) := by
  suffices h : ExactPrice 0 (conj (pocketDen X Y χ)) by
    simpa only [starRingEnd_self_apply] using h.conj
  let f x := EE.pair (bar Y x) (X x)
  have sampleCoord (d : KC →ₗ[K] K) : ∃ s, d (conj (pocketDen X Y χ)) = d (nint f s) := by
    rw [conj_pocketDen]
    have hw : Lifts _ := ((LiftsOn.const (2*K.pi)).mul .id).post hl
    have hf : Profile _ f := hy.bar.eePair hx
    obtain ⟨t,ht⟩ := sample hw (fun _ => hχ _) ha (lifts_nint_turn hf.reg.lifts hf.short) d
    exact ⟨_, ht⟩
  obtain ⟨s,sr⟩ := sampleCoord KC.reₗ
  have hr : ExactPrice 0 (conj (pocketDen X Y χ)).re := by
    rw [← KC.reₗ_apply, sr]
    simpa using (hr s).add (hm s).re
  refine ⟨price_kc_iff.mpr ⟨hr.price, ?_⟩, fun h => hr.low h.re⟩
  obtain ⟨t,ti⟩ := sampleCoord KC.imₗ
  rw [← KC.imₗ_apply, ti]
  simpa using (hm t).im.price

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

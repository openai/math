module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Grade

/-!
# Neumann argument with support

We use the filtration of fields supported in W, working up to equality on W
(or equivalently on the desk, for supported fields). A typical claim will be
that some equation `Returns`: we can solve it in this filtration at bounded
cost, with a matching a priori estimate for any solution. We show how such
claims survive a smaller perturbation. The proof uses contraction and
completeness. This setup allows us to carry along e.g. boundary conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc AxK
open scoped FastAdd

-- This file is internal to the proof of Mono.Theory. As we are working
-- with the same setting throughout (e.g., Cartesian zoom vector spaces),
-- we carry along assumptions internally even for lemmas not needing them.

set_option linter.unusedSectionVars false

variable [Zoom] {I I₀ X X₀ : Type} [Reps I I₀] [Reps X X₀] [Arcs X]
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
variable {p q r s : ℝ}

namespace Desk
variable (D : Desk I X)

/-- Agreement on W. -/
def Same (f g : I → X → Y) : Prop :=
  ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, (i, x) ∈ D.W → f i x = g i x

/-- Price of difference on W. -/
def Close (p : ℝ) (f g : I → X → Y) : Prop :=
  ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, (i, x) ∈ D.W → Price p (f i x - g i x)

/-- Supported field of some finite price. -/
def Runner (f : I → X → Y) : Prop :=
  ∃ p, D.Runs p f

variable {D} {f f' g g' : I → X → Y}

theorem Same.refl : D.Same f f :=
  fun _ _ _ _ _ => rfl

theorem Same.symm (e : D.Same f g) : D.Same g f :=
  fun i hi x hx hw => (e i hi x hx hw).symm

theorem Same.trans (e : D.Same f g) (h : D.Same g f') : D.Same f f' :=
  fun i hi x hx hw => (e i hi x hx hw).trans (h i hi x hx hw)

theorem Same.close (e : D.Same f g) (p : ℝ) : D.Close p f g :=
  fun i hi x hx hw => by rw [e i hi x hx hw, sub_self]; exact .zero

theorem same (h : ∀ p, D.Close p f g) : D.Same f g :=
  fun i hi x hx hw => eq_of_price fun p => h p i hi x hx hw

namespace Close

theorem mono (h : D.Close p f g) (e : q ≤ p) : D.Close q f g :=
  fun i hi x hx hw => (h i hi x hx hw).mono e

theorem refl : D.Close p f f := Same.refl.close _

theorem symm (h : D.Close p f g) : D.Close p g f :=
  fun i hi x hx hw => (h i hi x hx hw).sub_symm

theorem trans (h : D.Close p f g) (h' : D.Close p g f') : D.Close p f f' :=
  fun i hi x hx hw => (h i hi x hx hw).sub_trans (h' i hi x hx hw)

theorem sub (h : D.Close p f f') (k : D.Close p g g') : D.Close p (f - g) (f' - g') :=
  fun i hi x hx hw => by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
    exact (h i hi x hx hw).sub (k i hi x hx hw)

end Close

namespace Runs

theorem zero : D.Runs p (0 : I → X → Y) := Hem.zero

theorem mono (h : D.Runs p f) (e : q ≤ p) : D.Runs q f := Hem.mono h e

theorem sub (h : D.Runs p f) (k : D.Runs p g) : D.Runs p (f-g) := Hem.sub h k

theorem neg (h : D.Runs p f) : D.Runs p (-f) := Hem.neg h

theorem add (h : D.Runs p f) (k : D.Runs p g) : D.Runs p (f+g) := Hem.add h k

theorem runner (h : D.Runs p f) : D.Runner f := ⟨_,h⟩

theorem slice (h : D.Runs p f) {i} (hi : i ∈ D.P.s) : D.Run i p (f i) :=
  h.fixLeft hi

theorem close (h : D.Runs p (f - g)) : D.Close p f g :=
  fun _ hi _ hx _ => (h.slice hi).price hx

theorem small (h : D.Runs p f) : D.Close p f 0 :=
  close (by rwa [sub_zero])

end Runs

namespace Runner

theorem zero : D.Runner (0 : I → X → Y) := ⟨0,.zero⟩

theorem sub (h : D.Runner f) (k : D.Runner g) : D.Runner (f - g) :=
  let ⟨p,h⟩ := h
  let ⟨q,k⟩ := k
  ⟨min p q,(h.mono (min_le_left ..)).sub (k.mono (min_le_right ..))⟩

theorem vanish (h : D.Runner f) {i x} (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∉ D.W) :
    f i x = 0 :=
  (h.choose_spec.slice hi).vanish hx hw

theorem runs (h : D.Runner f) (c : D.Close p f 0) : D.Runs p f := by
  refine h.choose_spec.reprice ?_
  rintro ⟨i,x⟩ ⟨hi,hx⟩
  change Price _ (f i x)
  by_cases w : (i,x) ∈ D.W
  · simpa only [Pi.zero_apply, sub_zero] using c i hi x hx w
  · rw [h.vanish hi hx w]
    exact .zero

theorem both (h : D.Runner f) (k : D.Runner g) : ∃ p, D.Close p f g :=
  let ⟨_,s⟩ := h.sub k
  ⟨_,s.close⟩

end Runner

theorem Close.runs (c : D.Close p f g) (h : D.Runner f) (k : D.Runner g) : D.Runs p (f-g) :=
  (h.sub k).runs fun i hi x hx hw => by
    rw [Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact c i hi x hx hw

variable (D)

def grade : Grade (I → X → Y) where
  fits := D.Runs
  zero := .zero
  sub := Runs.sub
  mono := Runs.mono

theorem complete : (D.grade (Y := Y)).Complete := by
  apply Grade.complete_fields (D.P.s ×ˢ D.M.s) Function.uncurry (fun _ _ _ => rfl)
  · exact fun _ => ⟨_, Function.uncurry_curry _⟩
  · exact fun _ _ (h : D.Runs _ _) _ hx => h.price hx
  · exact fun _ _ h => Hem.limit fun q =>
      let ⟨b,u,v⟩ := h q
      ⟨Function.uncurry b,u,v⟩

variable {D}

/-- Fixed point using completeness. The relation need only determine
an update up to agreement on W; we also get the fixed point in this
sense. -/
theorem fixed
    (T : (I → X → Y) → (I → X → Y) → Prop) (gain : 0 < r)
    (step : ∀ ⦃f⦄, D.Runs p f → ∃ g, D.Runs p g ∧ T f g)
    (improve : ∀ ⦃f f' g g' q⦄, D.Runs p f → D.Runs p f' → D.Runs p g → D.Runs p g' →
      T f g → T f' g' → p ≤ q → D.Close q f f' → D.Close (q+r) g g') :
    ∃ f g, D.Runs p f ∧ D.Runs p g ∧ T f g ∧ D.Same f g := by
  choose! φ bound move using step
  have pull : Pulls D.grade φ p r := by
    intro q le f f' h k c
    exact (improve h k (bound h) (bound k) (move h) (move k) le (Runs.close c)).runs
      (bound h).runner (bound k).runner
  obtain ⟨f,h,e⟩ := pull.fix gain D.complete (bound Runs.zero)
  exact ⟨_,_,h,bound h,move h,same (fun q => Runs.close (e q))⟩

/-- Iterate a price improvement by r until reaching price p. -/
theorem bootstrap (h : D.Runner f) (k : D.Runner g) (gain : 0 < r)
    (step : ∀ ⦃q q'⦄, D.Close q f g → q' ≤ p → q' ≤ q+r → D.Close q' f g) : D.Close p f g := by
  obtain ⟨a,c⟩ := h.both k
  have down (n : ℕ) (s : ℝ) (hs : s ≤ p) (hs' : s ≤ a + n*r) : D.Close s f g := by
    induction n generalizing s with
    | zero => exact c.mono (by simpa using hs')
    | succ n ih =>
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at hs'
      exact step (ih (s-r) ((sub_le_self _ gain.le).trans hs) (sub_le_iff_le_add.mpr hs'))
        hs (by rw [sub_add_cancel])
  obtain ⟨n,hn⟩ := Archimedean.arch (p-a) gain
  rw [nsmul_eq_mul, sub_le_iff_le_add'] at hn
  exact down n p le_rfl hn

end Desk

/-! ## Forward and inverse estimates -/

variable (D : Desk I X)

/-- The map is additive on runners (modulo agreement), with
the stated forward gain. -/
structure Bounded (p : ℝ) (A : (I → X → Y) → I → X → Z) : Prop where
  runs {q f} : D.Runs q f → D.Runs (q+p) (A f)
  map_sub {f g} : D.Runner f → D.Runner g → D.Same (A (f-g)) (A f - A g)

/-- The equation is solvable (first input = right hand side,
second = solution) with the stated gain. No right hand side
regularity required in the a priori estimate. -/
structure Returns (p : ℝ) (E : (I → X → Y) → (I → X → Z) → Prop) : Prop where
  solve {q f} : D.Runs q f → ∃ h, D.Runs (q+p) h ∧ E f h
  compare {q f f' h h'} :
    D.Runner h → D.Runner h' → E f h → E f' h' → D.Close q f f' → D.Close (q+p) h h'

/-- Special case of Returns where we're inverting a given map on W. -/
abbrev Invertible (p : ℝ) (A : (I → X → Z) → I → X → Y) : Prop :=
  Returns D p fun f h => D.Same (A h) f

variable {D}

namespace Bounded
variable {A : (I → X → Y) → I → X → Z}

theorem close (a : Bounded D p A) {f g} (hf : D.Runner f) (hg : D.Runner g)
    (c : D.Close q f g) : D.Close (q+p) (A f) (A g) := by
  have e := a.runs (c.runs hf hg)
  intro i hi x hx hw
  have t := a.map_sub hf hg i hi x hx hw
  simp only [Pi.sub_apply] at t
  rw [← t]
  exact (e.slice hi).price hx

theorem mono (b : Bounded D p A) (h : q ≤ p) : Bounded D q A where
  runs f := (b.runs f).mono (by gcongr)
  map_sub := b.map_sub

theorem runner (b : Bounded D p A) {f} (h : D.Runner f) : D.Runner (A f) :=
  (b.runs h.choose_spec).runner

theorem same (b : Bounded D p A) {f g} (hf : D.Runner f) (hg : D.Runner g) (e : D.Same f g) :
    D.Same (A f) (A g) :=
  Desk.same fun q => by simpa only [sub_add_cancel] using b.close hf hg (e.close (q-p))

/-- Improve gain by a pointwise price estimate on W. -/
theorem reprice (b : Bounded D p A)
    (new : ∀ ⦃r f⦄, D.Runs r f → D.On fun i x => Price (r+q) (A f i x)) :
    Bounded D q A where
  runs f := (b.runner f.runner).runs fun i hi x hx hw => by
    rw [Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact new f i hi x hx hw
  map_sub := b.map_sub

end Bounded

namespace Returns
variable {E : (I → X → Y) → (I → X → Z) → Prop}

theorem mono (a : Returns D p E) (h : q ≤ p) : Returns D q E where
  solve f :=
    let ⟨_,u,e⟩ := a.solve f
    ⟨_,u.mono (by gcongr),e⟩
  compare h₁ h₂ e e' c := (a.compare h₁ h₂ e e' c).mono (by gcongr)

theorem unique (a : Returns D p E) {f f' h h'}
    (u : D.Runner h) (v : D.Runner h') (e : E f h) (e' : E f' h') (s : D.Same f f') :
    D.Same h h' :=
  Desk.same fun q => by simpa only [sub_add_cancel] using a.compare u v e e' (s.close (q-p))

theorem estimate (a : Returns D p E) {f h}
    (u : D.Runner h) (e : E f h) (s : D.Close q f 0) :
    D.Runs (q+p) h := by
  obtain ⟨_,v,e'⟩ := a.solve (q := q) .zero
  exact u.runs ((a.compare u v.runner e e' s).trans v.small)

/-- Neumann argument: perturb the equation. -/
theorem perturb (a : Returns D p E)
    {B : (I → X → Z) → I → X → Y} (b : Bounded D q B) (gap : 0 < q+p)
    {E' : (I → X → Y) → (I → X → Z) → Prop}
    (imp : ∀ ⦃f g h⦄, D.Runner f → D.Runner h → D.Same (f - B h) g → E g h → E' f h)
    (back : ∀ ⦃f h⦄, D.Runner h → E' f h → E (f - B h) h) :
    Returns D p E' where
  compare u v e e' c := by
    refine Desk.bootstrap u v gap ?_
    intro r r' d le rise
    have t := a.compare (q := r'-p) u v (back u e) (back v e')
    rw [sub_add_cancel] at t
    exact t ((c.mono (by linarith)).sub ((b.close u v d).mono (by linarith)))
  solve {r f} hf := by
    obtain ⟨h,h',u,v,e,s⟩ := Desk.fixed (D := D) (p := r+p)
      (fun h h' => E (f - B h) h') gap
      (fun _ k => a.solve (hf.sub ((b.runs k).mono (by linarith only [gap])))) (by
        intro h₀ h₁ h₀' h₁' t k₀ k₁ k₀' k₁' e₀ e₁ _ c
        rw [← add_assoc]
        exact a.compare k₀'.runner k₁'.runner e₀ e₁
          (Desk.Close.refl.sub (b.close k₀.runner k₁.runner c)))
    refine ⟨h',v,imp hf.runner v.runner ?_ e⟩
    intro i hi x hx hw
    simp only [Pi.sub_apply, b.same u.runner v.runner s i hi x hx hw]

end Returns

namespace Invertible

theorem perturb {A A' B : (I → X → Z) → I → X → Y}
    (a : Invertible D p A) (b : Bounded D q B) (gap : 0 < q+p)
    (e : ∀ ⦃h⦄, D.Runner h → D.Same (A' h) (A h + B h)) :
    Invertible D p A' :=
  Returns.perturb a b gap
    (fun _ _ _ _ k s t i hi x hx hw =>
      (e k i hi x hx hw).trans (eq_sub_iff_add_eq.mp ((t.trans s.symm) i hi x hx hw)))
    (fun _ _ k t i hi x hx hw =>
      eq_sub_iff_add_eq.mpr (((e k).symm.trans t) i hi x hx hw))

theorem explicit {A : (I → X → Z) → I → X → Y} {B : (I → X → Y) → I → X → Z}
    (a : Bounded D q A) (b : Bounded D p B)
    (right : ∀ ⦃f⦄, D.Runner f → D.Same (A (B f)) f)
    (left : ∀ ⦃h⦄, D.Runner h → D.Same (B (A h)) h) :
    Invertible D p A where
  solve k := ⟨_, b.runs k, right k.runner⟩
  compare u v e e' c :=
    have d := b.close (a.runner u) (a.runner v) ((e.close _).trans (c.trans (e'.symm.close _)))
    ((left u).symm.close _).trans (d.trans ((left v).close _))

theorem scalar [Module KC Y] [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]
    (lined : D.Lined) {a b : I → X → KC} (hb : D.Has p b)
    (e : D.On fun i x => a i x * b i x = 1) :
    Invertible D p (fun (h : I → X → Y) i x => a i x • h i x) where
  solve {q f} k := by
    rw [add_comm q]
    refine ⟨fun i x => b i x • f i x,hb.smul_cut k lined.still,?_⟩
    intro i hi x hx hw
    change a i x • b i x • f i x = _
    rw [smul_smul, e i hi x hx hw, one_smul]
  compare {q f f' h h'} _ _ u v c := by
    intro i hi x hx hw
    have d : Price q (a i x • (h i x - h' i x)) := by
      have u' : a i x • h i x = _ := u i hi x hx hw
      have v' : a i x • h' i x = _ := v i hi x hx hw
      rw [smul_sub, u', v']
      exact c i hi x hx hw
    have t := (show Price p (b i x) from hb.price (x := (i,x)) ⟨⟨hi,hx⟩,hw⟩).smul d
    rwa [smul_smul, mul_comm, e i hi x hx hw, one_smul, add_comm] at t

end Invertible

/-! ## Shrinking the parameter set -/

namespace Desk

variable (D) (P : Pad I)

def narrow : Desk I X := { D with P := P }

variable {D P}

theorem pull_narrow (s : P ≤ D.P) : (D.narrow P).Pull D id :=
  ⟨.of_le s,le_rfl,fun _ _ _ _ hw => hw,fun _ hi => ⟨Pad.subset s hi.1,hi.2⟩⟩

theorem Lined.narrow (lined : D.Lined) (s : P ≤ D.P) : (D.narrow P).Lined :=
  lined.mono le_rfl s

theorem Runs.narrow {f : I → X → Y} (h : D.Runs p f) (s : P ≤ D.P) :
    (D.narrow P).Runs p f :=
  h.restrict (Pad.prod_mono s le_rfl)

theorem Runner.narrow {f : I → X → Y} (h : D.Runner f) (s : P ≤ D.P) :
    (D.narrow P).Runner f :=
  (h.choose_spec.narrow s).runner

variable (D)

/-- The family is one regular fiber. -/
structure Single : Prop where
  reg : D.P.s ⊆ D.Reg
  eq : ∃ i, D.P.s = {i}

variable {D}

theorem single_cut {i} (hi : i ∈ D.Reg) :
    (D.narrow (D.P.cut {i})).Single where
  reg := by
    rintro j ⟨hj, (eq : j = i)⟩
    subst j
    exact ⟨⟨hj,rfl⟩,hi.2⟩
  eq := ⟨i, Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hi.1)⟩

theorem Run.cut {i} {f : X → Y} (h : D.Run i p f) :
    (D.narrow (D.P.cut {i})).Runs p (fun _ => f) :=
  ⟨h.toFringe.right, by
    rintro ⟨j,x⟩ ⟨⟨_,(e : j = i)⟩,hx⟩ hw
    subst j
    exact h.vanish hx hw⟩

end Desk

/-! ## Building a Key -/

variable (D)

/-- Like Returns, except we only verify the equations at regular fibers,
and the comparison estimate is for families reduced to one regular fiber. -/
structure ReturnsRaw (E : I → (X → Y) → (X → Z) → Prop) : Prop where
  solve {p f} : D.Runs p f →
    ∃ h, D.Runs (p - 10) h ∧ ∀ i ∈ D.Reg, E i (f i) (h i)
  compare (one : D.Single) {p f f' h h'} :
    D.Runner h → D.Runner h' →
    (∀ i ∈ D.P.s, E i (f i) (h i)) →
    (∀ i ∈ D.P.s, E i (f' i) (h' i)) →
    D.Close p f f' → D.Close (p - 10) h h'

variable {D} {E : I → (X → Y) → (X → Z) → Prop}

theorem ReturnsRaw.single (a : ReturnsRaw D E) (one : D.Single) :
    Returns D (-10) (fun f h => ∀ i ∈ D.P.s, E i (f i) (h i)) where
  solve k :=
    let ⟨_,u,e⟩ := a.solve k
    ⟨_,u,fun i hi => e i (one.reg hi)⟩
  compare := a.compare one

/-- Stability under constant complex scalings. -/
def Scales [SMul KC Y] [SMul KC Z] (D : Desk I X)
    (E : I → (X → Y) → (X → Z) → Prop) : Prop :=
  ∀ ⦃i⦄, i ∈ D.Reg → ∀ ⦃f q h⦄, D.Run i q h → E i f h → ∀ c : KC, E i (c • f) (c • h)

theorem Key.of_narrow [SMul KC Y] [Module KC Z] [IsScalarTower K KC Z]
    [SMulCommClass K KC Z] [PriceSMul KC Z]
    (lin : Scales D E)
    (a : ∀ P, P ≤ D.P → ReturnsRaw (D.narrow P) E) :
    Key D E where
  solve k := (a _ le_rfl).solve k
  price {i} hi {p f} _ _ cf u e x hx :=
    have r := (a _ Pad.cut_le).single (Desk.single_cut hi)
    have k := r.estimate (q := p) (f := fun _ => f) u.cut.runner
      (fun _ hj => (show _ = i from hj.2) ▸ e)
      (fun _ _ _ ht _ => by simpa only [Pi.zero_apply, sub_zero] using cf _ ht)
    (k.slice (i := i) ⟨hi.1,rfl⟩).price hx
  unique {i} hi {f} _ _ _ _ u v e t x hx := by
    by_cases hw : (i,x) ∈ D.W
    · have r := (a _ Pad.cut_le).single (Desk.single_cut hi)
      exact r.unique (f := fun _ => f) u.cut.runner v.cut.runner
        (fun _ hj => (show _ = i from hj.2) ▸ e)
        (fun _ hj => (show _ = i from hj.2) ▸ t) .refl i ⟨hi.1,rfl⟩ x hx hw
    · exact (u.vanish hx hw).trans (v.vanish hx hw).symm
  scaled {i} hi {f} _ _ {f'} _ _ u v e t c eq x hx := by
    obtain ⟨q,hq⟩ := exists_price c
    have uc : D.Run i _ _ := (Fringe.const hq).smul_hem u
    by_cases hw : (i,x) ∈ D.W
    · have r := (a _ Pad.cut_le).single (Desk.single_cut hi)
      exact r.unique (f := fun _ => f') (f' := fun _ => c • f) v.cut.runner uc.cut.runner
        (fun _ hj => (show _ = i from hj.2) ▸ t)
        (fun _ hj => (show _ = i from hj.2) ▸ lin hi u e c)
        (fun _ _ _ hy _ => eq hy) i ⟨hi.1,rfl⟩ x hx hw
    · exact (v.vanish hx hw).trans (uc.vanish hx hw).symm

/-- Transfer through a scaling of the right hand side. -/
theorem Returns.raw {N : (I → X → Y) → (I → X → Z) → Prop}
    (a : Returns D p N) (gain : -10 ≤ p)
    (S : (I → X → Y) → I → X → Y)
    (runs : ∀ ⦃q f⦄, D.Runs q f → D.Runs q (S f))
    (close : ∀ ⦃q f g⦄, D.Close q f g → D.Close q (S f) (S g))
    (imp : ∀ ⦃f h⦄, D.Runner f → D.Runner h →
      N (S f) h → ∀ i ∈ D.Reg, E i (f i) (h i))
    (back : ∀ ⦃f h⦄, D.Runner h → D.Single →
      (∀ i ∈ D.P.s, E i (f i) (h i)) → N (S f) h) :
    ReturnsRaw D E where
  solve k :=
    let ⟨_,u,t⟩ := (a.mono gain).solve (runs k)
    ⟨_,u,imp k.runner u.runner t⟩
  compare one _ _ _ _ _ u v e t c :=
    (a.mono gain).compare u v (back u one e) (back v one t) (close c)

/-! ## Some conveniences -/

namespace Desk

variable {f : I → X → Y}

theorem Has.mono (h : D.Has p f) (e : q ≤ p) : D.Has q f := Fringe.mono h e

theorem Has.on (h : D.Has p f) {i x} (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∈ D.W) :
    Price p (f i x) :=
  h.price (x := (i,x)) ⟨⟨hi,hx⟩,hw⟩

theorem Has.ofK {g : I → X → K} (h : D.Has p g) : D.Has p (fun i x => KC.ofK (g i x)) :=
  Fringe.ofK h

section
variable [Module KC Y] [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]
variable {g : I → X → Y} {a : I → X → KC}

theorem Runs.smul (k : D.Runs p f) (h : D.Has q a) (l : D.Lined) :
    D.Runs (p+q) (fun i x => a i x • f i x) := by
  rw [add_comm]
  exact h.smul_cut k l.still

theorem Close.smul (k : D.Close p f g) (h : D.Has q a) :
    D.Close (p+q) (fun i x => a i x • f i x) (fun i x => a i x • g i x) := by
  rw [add_comm]
  intro i hi x hx hw
  change Price _ (a i x • f i x - a i x • g i x)
  rw [← smul_sub]
  exact (h.on hi hx hw).smul (k i hi x hx hw)

end

variable [Sub X] [Prices X]

structure Ready (D : Desk I X) : Prop where
  lined : D.Lined
  cozy : D.M.Cozy

theorem Ready.narrow (d : D.Ready) {P} (s : P ≤ D.P) : (D.narrow P).Ready :=
  ⟨d.lined.narrow s,d.cozy⟩

variable {i : I} {x : X}

theorem Has.holAt (h : D.Has p f) (d : D.Ready)
    (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∈ D.W) : HolAt (f i) x :=
  h.holAt_right_cut d.cozy d.lined (a := i) ⟨⟨hi,hx⟩,hw⟩

theorem Runner.holAt (h : D.Runner f) (d : D.Ready)
    (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) : HolAt (f i) x :=
  (h.choose_spec.slice hi).holAt d.cozy hx

open Filter

theorem Ready.nhds (d : D.Ready)
    (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) :
    ∀ᶠ y in nhdsZ x, y ∈ D.M.s ∧ ((i,y) ∈ D.W ↔ (i,x) ∈ D.W) :=
  mem_of_superset (disc_mem_nhdsZ _) fun _ hy =>
    ⟨d.cozy.sub hx (d.cozy.disc hx hy), d.lined.hood hi hx (d.cozy.disc hx hy)⟩

theorem Runner.out (h : D.Runner f) (d : D.Ready)
    (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∉ D.W) : f i =ᶠ[nhdsZ x] 0 :=
  (d.nhds hi hx).mono fun _ hy => h.vanish hi hy.1 (hw ∘ hy.2.mp)

theorem Run.out {g : X → Y} (h : D.Run i p g) (d : D.Ready)
    (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∉ D.W) : g =ᶠ[nhdsZ x] 0 :=
  (d.nhds hi hx).mono fun _ hy => h.vanish hy.1 (hw ∘ hy.2.mp)

end Desk

/-! ## Normalization for a single phased equation -/

section
variable [Module KC Z]

def modulate (φ : I → X → K) (h : I → X → Z) (i : I) (x : X) :=
  KC.wave (φ i x) • h i x

variable [Prices X] [Sub X]

open Filter in
theorem Desk.Runner.mod_out {i x} {f : I → X → Z}
    (h : D.Runner f) (d : D.Ready) (φ : I → X → K)
    (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∉ D.W) :
    modulate φ f i =ᶠ[nhdsZ x] 0 :=
  (h.out d hi hx hw).mono fun _ hy => by rw [modulate, hy, Pi.zero_apply, smul_zero]

variable [Module KC Y] [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]

/-- Transfer via a conjugation identity on W, with scaling b. -/
theorem Invertible.phased {A : (I → X → Z) → I → X → Y}
    {L : I → (X → Z) → X → Y} {φ : I → X → K} {b : I → X → KC}
    (a : Invertible D p A) (gain : -10 ≤ p)
    (d : D.Ready) (hb : D.Has 0 b) (nz : D.Live fun i x => b i x ≠ 0)
    (rot : ∀ ⦃h⦄, D.Runner h → D.Live fun i x =>
      b i x • L i (modulate φ h i) x = KC.wave (φ i x) • A h i x)
    (off : ∀ i h x, Filter.EventuallyEq (nhdsZ x) h 0 → L i h x = 0) :
    ReturnsRaw D (fun i => Phased D.M.s (φ i) (L i)) := by
  apply a.raw gain (fun f i x => b i x • f i x)
  · intro q f k
    simpa only [add_zero] using k.smul hb d.lined
  · intro q f g k
    simpa only [add_zero] using k.smul hb
  · intro f h u v e i hi x hx
    change L i (modulate φ h i) x = KC.wave (φ i x) • f i x
    by_cases hw : (i,x) ∈ D.W
    · apply (smul_right_inj (nz i hi x hx hw)).mp
      rw [rot v i hi x hx hw, e i hi.1 x hx hw]
      exact smul_comm ..
    · rw [off _ _ _ (v.mod_out d φ hi.1 hx hw), u.vanish hi.1 hx hw, smul_zero]
  · intro f h v one e i hi x hx hw
    have u : L i (modulate φ h i) x = _ := e i hi x hx
    apply (smul_right_inj (KC.wave_ne_zero (φ i x))).mp
    rw [← rot v i (one.reg hi) x hx hw,u]
    exact smul_comm ..

end

section
variable [AddCommGroup X] [Module K X] [Prices X] [Cart X] [ElemTheory] [ArcTheory]

theorem hol_wave_at {f : X → K} {x} (h : HolAt f x) : HolAt (fun y => KC.wave (f y)) x :=
  HolAt.comp ⟨_,hol_wave _⟩ h

theorem dif_wave_at {f : X → K} {x} (h : HolAt f x) (v : X) :
    difZ (fun y => KC.wave (f y)) x v =
      KC.wave (f x) * KC.I * KC.ofK (2 * K.pi * difZ f x v) := by
  rw [(h.hasDifZ v).wave.difZ, KC.ofK_mul, KC.ofK_mul, KC.ofK_ofNat, mul_assoc]

variable [Module KC Y] [Module KC Z] [IsScalarTower K KC Z]
variable [SMulCommClass K KC Z]

theorem commute (c : KC) (φ : X → K) (h : X → Z) :
    (fun x => KC.wave (φ x) • (c • h) x) = c • (fun x => KC.wave (φ x) • h x) :=
  funext fun _ => smul_comm ..

open Filter in
theorem Scales.phased {L : I → (X → Z) → X → Y} {φ μ}
    (d : D.Ready) (t : Tone D φ μ)
    (lin : D.Live fun i x => ∀ ⦃h⦄, HolAt h x → ∀ c : KC,
      L i (c • h) x = c • L i h x)
    (off : ∀ i h x, h =ᶠ[nhdsZ x] 0 → L i h x = 0) :
    Scales D (fun i => Phased D.M.s (φ i) (L i)) := by
  intro i hi f q h r e c x hx
  rw [commute, Pi.smul_apply, smul_comm _ c, ← e x hx]
  by_cases w : (i,x) ∈ D.W
  · exact lin i hi x hx w
      ((hol_wave_at (t.valid i hi x hx w).2).smul' (r.holAt d.cozy hx)) c
  · have z := r.out d hi.1 hx w
    rw [off,off,smul_zero]
    all_goals exact z.mono fun _ hz => by simp [hz]

end

/-! ## Optical problem

After multiplication by inverse frequency the principal part
is multiplication by the symbol and the remaining derivative
term is small.
-/

section
variable [ArcTheory] [ElemTheory] {D : Desk I (TS K)}

open Filter in
private theorem off_opt (V : TS K → TS K) (h : TS K → KC) (x : TS K)
    (e : h =ᶠ[nhdsZ x] 0) : Opt V h x = 0 := by
  change h =ᶠ[nhdsZ x] fun _ => 0 at e
  simp only [Opt,difZ_congr e,difZ_const,smul_zero,Finset.sum_const_zero,add_zero]

private theorem returns_optical
    (desk : D.Ready) (cost : D.M.cost ≤ wallFee) {V φ μ d} (t : Optical D V φ μ d) :
    ReturnsRaw D (fun i => Phased D.M.s (φ i) (Opt (V i))) := by
  let A (h : I → TS K → KC) (i : I) (x : TS K) := (KC.I * KC.ofK (d i x)) • h i x
  let B (h : I → TS K → KC) (i : I) (x : TS K) := KC.ofK (μ i) • difZ (h i) x (V i x)
  have a : Invertible D (-0.005) A := by
    apply Invertible.scalar desk.lined (b := fun i x => -KC.I * KC.ofK ((d i x)⁻¹))
    · exact ((Fringe.const Price.I.neg).mul t.inverse.has.ofK).mono (by rw [zero_add])
    · intro i hi x hx hw
      rw [mul_mul_mul_comm, mul_neg, KC.I_mul_I,neg_neg,one_mul,← KC.ofK_mul,
        mul_inv_cancel₀ (t.inverse.nonzero i hi x hx hw), KC.ofK_one]
  have b : Bounded D 0.08 B := by
    constructor
    · intro p h k
      have db : D.Runs (p + (-100*σG) - D.M.cost) (fun i x => difZ (h i) x (V i x)) :=
        k.diff_right_var desk.cozy desk.lined t.velocity
      exact (db.smul t.scale.ofK desk.lined).mono (by unfold wallFee at cost; linarith only [cost])
    · intro f g h k i hi x hx _
      change _ • difZ (fun y => f i y - g i y) x _ = _
      rw [(h.holAt desk hi hx).difZ_sub (k.holAt desk hi hx), smul_sub]
      rfl
  have u : Invertible D (-0.005) (fun h => A h + B h) :=
    a.perturb b (by norm_num) (fun _ _ => .refl)
  apply u.phased (by norm_num) desk (t.scale.ofK.mono (by norm_num))
  · exact fun i hi x hx hw => (KC.ofK_eq_zero _).not.mpr (t.valid i hi x hx hw).1
  · intro h k i hi x hx hw
    have wh := k.holAt desk hi.1 hx
    have wf := (t.valid i hi x hx hw).2
    have ww := hol_wave_at wf
    change _ • Opt (V i) (fun y => KC.wave (φ i y) * h i y) x =
      _ • ((KC.I * KC.ofK (d i x)) • h i x + KC.ofK (μ i) • difZ (h i) x (V i x))
    rw [opt_eq (ww.mul wh), ww.difZ_mul wh, dif_wave_at wf, t.exact_symbol i hi x hx hw]
    simp only [smul_eq_mul, KC.ofK_mul]
    ring
  · exact fun i => off_opt (V i)

theorem key_optical (lined : D.Lined) (cozy : D.M.Cozy) (cost : D.M.cost ≤ wallFee)
    {V φ μ d} (t : Optical D V φ μ d) :
    Key D (fun i => Phased D.M.s (φ i) (Opt (V i))) := by
  refine Key.of_narrow ?_ fun _ s =>
    returns_optical ⟨lined.narrow s,cozy⟩ cost (t.pull (Desk.pull_narrow s))
  apply Scales.phased ⟨lined,cozy⟩ t.toTone _ (fun i => off_opt (V i))
  intro i _ x _ _ h r c
  change Opt _ (fun x => c * h x) _ = c * Opt (V i) h _
  rw [opt_eq ((HolAt.const _).mul r), opt_eq r, (HolAt.const _).difZ_mul r,
    difZ_const, zero_mul, zero_add]

end

/-! ## More estimates: products and scalar multiplication -/

namespace Desk

variable {f g : I → X → Y × Z}

theorem Runs.fst (h : D.Runs p f) : D.Runs p fun i x => (f i x).1 := Hem.fst h

theorem Runs.snd (h : D.Runs p f) : D.Runs p fun i x => (f i x).2 := Hem.snd h

theorem Runs.pair {u : I → X → Y} {v : I → X → Z}
    (h : D.Runs p u) (k : D.Runs p v) :
    D.Runs p (fun i x => (u i x,v i x)) := Hem.pair h k

theorem Runner.fst (h : D.Runner f) : D.Runner fun i x => (f i x).1 :=
  h.choose_spec.fst.runner

theorem Runner.snd (h : D.Runner f) : D.Runner fun i x => (f i x).2 :=
  h.choose_spec.snd.runner

theorem Close.fst (h : D.Close p f g) : D.Close p (fun i x => (f i x).1) (fun i x => (g i x).1) :=
  fun i hi x hx hw => (h i hi x hx hw).fst

theorem Close.snd (h : D.Close p f g) : D.Close p (fun i x => (f i x).2) (fun i x => (g i x).2) :=
  fun i hi x hx hw => (h i hi x hx hw).snd

theorem Close.pair
    (h : D.Close p (fun i x => (f i x).1) (fun i x => (g i x).1))
    (k : D.Close p (fun i x => (f i x).2) (fun i x => (g i x).2)) :
    D.Close p f g :=
  fun i hi x hx hw => (h i hi x hx hw).pair (k i hi x hx hw)

section
variable {J : Type} [Finite J] {u v : I → X → J → Y}

theorem Runs.apply (h : D.Runs p u) (j : J) : D.Runs p fun i x => u i x j := Hem.apply h j

theorem Runner.apply (h : D.Runner u) (j : J) : D.Runner fun i x => u i x j :=
  (h.choose_spec.apply j).runner

theorem Runs.pi (h : ∀ j, D.Runs p fun i x => u i x j) : D.Runs p u := Hem.pi h

theorem Close.apply (h : D.Close p u v) (j : J) :
    D.Close p (fun i x => u i x j) (fun i x => v i x j) :=
  fun i hi x hx hw => price_pi_iff.mp (h i hi x hx hw) j

theorem Close.pi (h : ∀ j, D.Close p (fun i x => u i x j) (fun i x => v i x j)) :
    D.Close p u v :=
  fun i hi x hx hw => price_pi_iff.mpr fun j => h j i hi x hx hw

end

section
variable [Module KC Y] [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]
variable {u v : I → X → Y} {a : I → X → KC}

theorem Runs.smul_zero (k : D.Runs p u) (h : D.Has 0 a) (l : D.Lined) :
    D.Runs p (fun i x => a i x • u i x) :=
  add_zero p ▸ k.smul h l

theorem Close.smul_zero (k : D.Close p u v) (h : D.Has 0 a) :
    D.Close p (fun i x => a i x • u i x) (fun i x => a i x • v i x) :=
  add_zero p ▸ k.smul h

end
end Desk

namespace Bounded

variable {A B : (I → X → Y) → I → X → Z}

theorem input : Bounded D 0 (fun f : I → X → Y => f) :=
  ⟨fun h => by rwa [add_zero], fun _ _ => .refl⟩

theorem zero : Bounded D p (fun _ : I → X → Y => (0 : I → X → Z)) :=
  ⟨fun _ => .zero, fun _ _ => by rw [sub_self]; exact .refl⟩

theorem add (a : Bounded D p A) (b : Bounded D p B) :
    Bounded D p (fun f => A f + B f) where
  runs h := (a.runs h).add (b.runs h)
  map_sub h k i hi x hx hw := by
    simp only [Pi.add_apply,Pi.sub_apply,a.map_sub h k i hi x hx hw,b.map_sub h k i hi x hx hw]
    exact sub_add_sub_comm ..

theorem sub (a : Bounded D p A) (b : Bounded D p B) :
    Bounded D p (fun f => A f - B f) where
  runs h := (a.runs h).sub (b.runs h)
  map_sub h k i hi x hx hw := by
    simp only [Pi.sub_apply,a.map_sub h k i hi x hx hw,b.map_sub h k i hi x hx hw]
    exact sub_sub_sub_comm ..

theorem smul [Module KC Z] [IsScalarTower K KC Z] [SMulCommClass K KC Z] [PriceSMul KC Z]
    {c : I → X → KC} (a : Bounded D p A) (hc : D.Has q c) (l : D.Lined) :
    Bounded D (p+q) (fun f i x => c i x • A f i x) where
  runs h := by rw [← add_assoc]; exact (a.runs h).smul hc l
  map_sub h k i hi x hx hw := by
    simp only [Pi.sub_apply,a.map_sub h k i hi x hx hw,smul_sub]

theorem pi {J : Type} [Finite J] {H : (I → X → Y) → I → X → J → Z}
    (a : ∀ j, Bounded D p (fun f i x => H f i x j)) :
    Bounded D p H :=
  ⟨fun h => .pi fun j => (a j).runs h,
   fun h k i hi x hx hw => funext fun j => (a j).map_sub h k i hi x hx hw⟩

theorem on_pi {J : Type} [Finite J] (a : Bounded D p A) (j : J) :
    Bounded D p (fun f : I → X → J → Y => A (fun i x => f i x j)) :=
  ⟨fun h => a.runs (h.apply j),
   fun h k => a.map_sub (h.apply j) (k.apply j)⟩

variable {R R₀ : Type} [AddCommGroup R] [Module K R] [Prices R] [Arcs R] [Cart R]
  [Reps R R₀] [AddCommGroup R₀] [Module ℝ R₀] [RepsCart R R₀]

theorem pair {H : (I → X → Y) → I → X → R} (a : Bounded D p A) (b : Bounded D p H) :
    Bounded D p (fun f i x => (A f i x,H f i x)) :=
  ⟨fun h => .pair (a.runs h) (b.runs h),
   fun h k i hi x hx hw =>
     Prod.ext (a.map_sub h k i hi x hx hw) (b.map_sub h k i hi x hx hw)⟩

theorem comp {H : (I → X → Z) → I → X → R} (b : Bounded D q H) (a : Bounded D p A) :
    Bounded D (p+q) (fun f => H (A f)) where
  runs h := by rw [← add_assoc]; exact b.runs (a.runs h)
  map_sub h k :=
    (b.same (a.runner (h.sub k)) ((a.runner h).sub (a.runner k)) (a.map_sub h k)).trans
      (b.map_sub (a.runner h) (a.runner k))

end Bounded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic

/-!
# Products at high regularity

Here we prepare tools for differentiating through arbitrary standard
orders. Unlike in many of our scale-based derivative estimates, at
the top order there can be a genuine cutoff. For example: stability of
a regularity threshold involving derivatives through some fixed order.

To estimate a derivative of a product, it suffices to check such-and-such
individual terms are in our class. Similarly if we want a commutator.

* `pdsBi_mem`: differentiating a product
* `pdsBi_comm_mem`: the commutator
* `pdsPost_mem`: a smooth function, in a graded algebra

These use additivity (`Gather`) of the membership condition on
the fields. The target can e.g. be an L² estimate, or even a condition
about pairing well in some trilinear interaction estimate.

For working at high regularity, we also provide:

* `Ply`: a linear type of estimate uniform across target spaces. For
  example: bounded in sup, or some quantitative L² bound.
* `Ply.jets`: a scale of such estimates through some order; `jets_mul`
  shows how product laws lift to derivative estimates here.
* `tollq`: like `toll` but for qualitative checks. See below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

open scoped Toll.Tactic

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll

open Ultra
open scoped ContDiff FastInstances FastInstances.Normed Fleet

variable {E F G : Type}

/-- Additive closure of a field estimate. -/
structure Gather [Add E] [Zero E] (P : HF E → Prop) : Prop where
  zero : P 0
  add {f g : HF E} : P f → P g → P (f+g)
  congr {f g : HF E} : P f → Ev (f = g) → P g

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Some commuting lemmas, at the field level -/

namespace Fine
open Size.Extensions

variable {f g : Fld E}

lemma pdsAdd (hf : Fine f) (hg : Fine g) (l : Word) :
    pds l (f + g) = pds l f + pds l g :=
  funext fun _ => pds_add hf.low hg.low

lemma pdsSub (hf : Fine f) (hg : Fine g) (l : Word) :
    pds l (f - g) = pds l f - pds l g :=
  funext fun _ => pds_sub hf.low hg.low

lemma pdsPd (hf : Fine f) (l : Word) (i : Fin 4) :
    pds l (pd i f) = pd i (pds l f) :=
  funext fun _ => pds_pd_comm (hf.cd.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)) i

lemma pdsPi {ι : Type} [Fintype ι] {u : ι → Fld E} (hu : ∀ j, Fine (u j)) (l : Word) :
    pds l (fun x j => u j x) = fun x j => pds l (u j) x :=
  funext fun _ => pds_pi fun j => (hu j).low

lemma pdsParts (hf : Fine f) (l : Word) :
    pds l (CEFE.parts f) = CEFE.parts (pds l f) :=
  (pdsPi hf.pd l).trans <| funext fun _ => funext fun i => congrFun (hf.pdsPd l i) _

lemma pdsPair {h : Fld F} (hf : Fine f) (hh : Fine h) (l : Word) :
    pds l (fun x => (f x, h x)) = fun x => (pds l f x, pds l h x) :=
  funext fun _ => pds_prodMk hf.low hh.low

variable [FiniteDimensional ℝ E]

lemma pdsMap (hf : Fine f) {L : E → F} (hL : IsLinearMap ℝ L) (l : Word) :
    pds l (fun x => L (f x)) = fun x => L (pds l f x) :=
  funext fun _ => pds_clm_comp hL.tubeCL hf.low

lemma pdMap (hf : Fine f) {L : E → F} (hL : IsLinearMap ℝ L) (i : Fin 4) :
    pd i (fun x => L (f x)) = fun x => L (pd i f x) :=
  hf.pdsMap hL [i]

variable [FiniteDimensional ℝ F]
  {B : E → F → G} {u : Fld F}

lemma pdBi (hf : Fine f) (hu : Fine u) (hB : IsBilinearMap ℝ B) (i : Fin 4) :
    pd i (fun x => B (f x) (u x)) =
      (fun x => B (pd i f x) (u x)) + (fun x => B (f x) (pd i u x)) :=
  funext fun x => pd_bilinear hB.toContinuousBilinearMap (hf.diff x) (hu.diff x)

lemma pdsBiLast (hf : Fine f) (hu : Fine u) (hB : IsBilinearMap ℝ B)
    (l : Word) (i : Fin 4) :
    pds (l ++ [i]) (fun x => B (f x) (u x)) =
      pds l (fun x => B (pd i f x) (u x)) +
      pds l (fun x => B (f x) (pd i u x)) := by
  rw [pds_append, pds_cons, pds_nil, hf.pdBi hu hB]
  exact pdsAdd (bi hB (hf.pd i) hu) (bi hB hf (hu.pd i)) l

end Fine

/-! ## Bilinear membership -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

section
variable {B : E → F → G} {f : HF E} {g : HF F} {P : HF G → Prop}

theorem pdsBi_mem (hB : IsBilinearMap ℝ B) (hf : Ev (Fine f)) (hg : Ev (Fine g))
    (hP : Gather P) (l : Word)
    (h : ∀ j k : Word, j.length + k.length = l.length →
      P (fun x => B (pds j f x) (pds k g x))) :
    P (pds l (fun x => B (f x) (g x))) := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => exact h [] [] rfl
  | append_singleton l i ih =>
    refine hP.congr (hP.add
      (ih (f := pd i f) (filter_all _ => (¡hf).pd i) hg ?_)
      (ih (g := pd i g) hf (filter_all _ => (¡hg).pd i) ?_))
      (filter_all _ => ((¡hf).pdsBiLast ¡hg hB l i).symm)
    · intro j k hlen
      simpa only [pds_append, pds_cons, pds_nil] using
        h (j ++ [i]) k (by rw [List.length_append, List.length_append]; omega)
    · intro j k hlen
      simpa only [pds_append, pds_cons, pds_nil] using
        h j (k ++ [i]) (by rw [List.length_append, List.length_append]; omega)

theorem pdsBi_comm_mem (hB : IsBilinearMap ℝ B) (hf : Ev (Fine f)) (hg : Ev (Fine g))
    (hP : Gather P) (l : Word)
    (h : ∀ j k : Word, j.length + k.length = l.length → 0 < j.length →
      P (fun x => B (pds j f x) (pds k g x))) :
    P (pds l (fun x => B (f x) (g x)) - (fun x => B (f x) (pds l g x))) := by
  induction l using List.reverseRecOn generalizing g with
  | nil => simpa only [pds_nil, sub_self] using hP.zero
  | append_singleton l i ih =>
    refine hP.congr (hP.add
      (pdsBi_mem (f := pd i f) hB (filter_all _ => (¡hf).pd i) hg hP l ?_)
      (ih (g := pd i g) (filter_all _ => (¡hg).pd i) ?_)) ?_
    · intro j k hlen
      simpa only [pds_append, pds_cons, pds_nil] using
        h (j ++ [i]) k (by rw [List.length_append, List.length_append]; omega)
          (by simp)
    · intro j k hlen hj
      simpa only [pds_append, pds_cons, pds_nil] using
        h j (k ++ [i]) (by rw [List.length_append, List.length_append]; omega) hj
    · filter_upwards [hf, hg] with _ hf hg
      rw [hf.pdsBiLast hg hB, add_sub_assoc]
      simp only [pds_append, pds_cons, pds_nil]

end

/-! ## Type-uniform field estimates -/

set_option genSizeOf false
set_option genInjectivity false

/-- An estimate on hyperfields with values in any finite-dimensional
vector space, compatible with linear maps. -/
structure Ply where
  fits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HF E → Prop
  gather {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Gather (fits (E := E))
  map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : E → F} {f : HF E} :
    IsLinearMap ℝ L → fits f → fits (fun x => L (f x))

namespace Ply

def To (P Q : Ply) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : HF E}, P.fits f → Q.fits f

def MulTo (P Q R : Ply) : Prop :=
  ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {B : E → F → G} {f : HF E} {g : HF F},
    IsBilinearMap ℝ B → P.fits f → Q.fits g → R.fits (fun x => B (f x) (g x))

variable {P Q R : Ply} {f g : HF E}

namespace fits

lemma zero : P.fits (E := E) 0 := P.gather.zero

lemma add (hf : P.fits f) (hg : P.fits g) : P.fits (f+g) :=
  P.gather.add hf hg

lemma congr (hf : P.fits f) (e : Ev (f=g)) : P.fits g :=
  P.gather.congr hf e

lemma map {L : E → F} (h : IsLinearMap ℝ L) (hf : P.fits f) :
    P.fits (fun x => L (f x)) :=
  P.map h hf

lemma lin (L : E →ₗ[ℝ] F) (hf : P.fits f) :
    P.fits (fun x => L (f x)) :=
  hf.map L.isLinear

lemma neg (hf : P.fits f) : P.fits (-f) :=
  hf.lin (-LinearMap.id)

lemma sub (hf : P.fits f) (hg : P.fits g) : P.fits (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pair {u : HF F} (hf : P.fits f) (hu : P.fits u) :
    P.fits (fun x => (f x, u x)) :=
  ((hf.lin (LinearMap.inl ℝ E F)).add (hu.lin (LinearMap.inr ℝ E F))).congr
    (.of_forall (funext fun _ => Prod.ext (add_zero _) (zero_add _)))

variable {ι : Type}
lemma sum {s : Finset ι} {a : Hy (ι → Fld E)} (ha : ∀ i ∈ s, P.fits (a i)) :
    P.fits (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (by simp [hj]))

lemma pi [Fintype ι] {a : Hy (ι → Fld E)} (ha : ∀ i, P.fits (a i)) :
    P.fits (fun x i => a i x) := by
  classical
  let L := LinearMap.single ℝ (fun _ : ι => E)
  exact (sum (s := Finset.univ) (a := fun i x => L i (a i x))
    (fun i _ => (ha i).lin (L i))).congr (.of_forall (by
      intro _
      ext x i
      simp [L, Pi.single_apply]))

end fits

lemma MulTo.flip (h : P.MulTo Q R) : Q.MulTo P R :=
  fun {_ _ _} _ _ _ _ _ _ _ _ _ {B _ _} hB hf hg =>
    h (B := fun x y => B y x)
      ⟨fun _ _ _ => hB.add_right .., fun _ _ _ => hB.smul_right ..,
       fun _ _ _ => hB.add_left .., fun _ _ _ => hB.smul_left ..⟩ hg hf

def both (P Q : Ply) : Ply where
  fits f := P.fits f ∧ Q.fits f
  gather := {
    zero := ⟨.zero, .zero⟩
    add hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
    congr hf e := ⟨hf.1.congr e, hf.2.congr e⟩ }
  map h hf := ⟨hf.1.map h, hf.2.map h⟩

def every {ι : Sort*} (p : ι → Ply) : Ply where
  fits f := ∀ i, (p i).fits f
  gather := {
    zero _ := .zero
    add hf hg i := (hf i).add (hg i)
    congr hf e i := (hf i).congr e }
  map h hf i := (hf i).map h

/-! ### Derivative scale -/

structure ThroughOrders (k : ℕ) (p : ℕ → Ply) (f : HF E) : Prop where
  fine : Ev (Fine f)
  est (l : Word) : l.length ≤ k → (p l.length).fits (pds l f)

/-- Estimate all derivatives through k on a prescribed scale. -/
def jets (k : ℕ) (p : ℕ → Ply) : Ply where
  fits := ThroughOrders k p
  gather := {
    zero := ⟨.of_forall Fine.zero, fun l _ =>
      fits.zero.congr (.of_forall (funext fun _ => pds_zero.symm))⟩
    add hf hg := ⟨filter_all _ => (¡hf.fine).add ¡hg.fine, fun l hl =>
      ((hf.est l hl).add (hg.est l hl)).congr
        (filter_all _ => ((¡hf.fine).pdsAdd ¡hg.fine l).symm)⟩
    congr hf e := ⟨filter_all _ => ¡e ▸ ¡hf.fine, fun l hl =>
      (hf.est l hl).congr (filter_all _ => by rw [¡e])⟩ }
  map h hf := ⟨filter_all _ => (¡hf.fine).map h, fun l hl =>
    ((hf.est l hl).map h).congr (filter_all _ => ((¡hf.fine).pdsMap h l).symm)⟩

variable {p s t : ℕ → Ply} {k : ℕ}

lemma fits.self (hf : (jets k p).fits f) : (p 0).fits f :=
  hf.est [] (Nat.zero_le _)

lemma jets_to {k' : ℕ} (hk : k' ≤ k) (h : ∀ i ≤ k', (p i).To (s i)) :
    (jets k p).To (jets k' s) :=
  fun hf => ⟨hf.fine, fun l hl => h _ hl (hf.est l (hl.trans hk))⟩

lemma jets_mul
    (h : ∀ i j : ℕ, i+j ≤ k → (p i).MulTo (s j) (t (i+j))) :
    (jets k p).MulTo (jets k s) (jets k t) :=
  fun hB hf hg =>
    ⟨filter_all _ => Fine.bi hB ¡hf.fine ¡hg.fine, fun l hl =>
     pdsBi_mem hB hf.fine hg.fine (t _).gather l fun j m e => by
      rw [← e]
      exact h _ _ (by omega) hB (hf.est j (by omega)) (hg.est m (by omega))⟩

lemma fits.diff (hf : (jets k p).fits f) (m : Word) {k' : ℕ} (hk : k' + m.length ≤ k) :
    (jets k' (fun i => p (i+m.length))).fits (pds m f) :=
  ⟨filter_all _ => (¡hf.fine).pds m, fun l hl => by
    simpa only [List.length_append, pds_append] using
      hf.est (l ++ m) (by rw [List.length_append]; omega)⟩

end Ply

/-! ### Smooth postcomposition -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma bi_eval : IsBilinearMap ℝ (fun (L : E →L[ℝ] F) x => L x) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => map_add .., fun _ _ _ => map_smul ..⟩

variable {k : ℕ} {p : ℕ → Ply} {f : HF E}

theorem Ply.jets_start (hf : Ev (Fine f)) (h : (p 0).fits f) :
    (jets 0 p).fits f :=
  ⟨hf, fun l hl => by
    have e : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [e]; exact h⟩

theorem Ply.jets_step (hf : Ev (Fine f)) (h : (p 0).fits f)
    (hd : ∀ i, (jets k (fun j => p (j+1))).fits (pd i f)) :
    (jets (k+1) p).fits f := by
  refine ⟨hf, fun l hl => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l i =>
    simp only [List.length_append, List.length_singleton, pds_append,
      pds_cons, pds_nil] at hl ⊢
    exact (hd i).est l (by omega)

open Ply

/-- If smooth functions of f are bounded at level 0, and f is controlled
at the scale of derivatives through k, then the same holds for smooth
functions of f. -/
theorem pdsPost_mem
    (mul : ∀ i j : ℕ, i+j ≤ k → (p i).MulTo (p j) (p (i+j)))
    (base : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      {g : E → G}, ContDiff ℝ ∞ g → (p 0).fits (g ∘ f))
    (hf : (jets k p).fits f)
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    (jets k p).fits (φ ∘ f) := by
  induction k generalizing F with
  | zero =>
    exact jets_start (filter_all _ => (¡hf.fine).post fun _ => hφ.contDiffAt) (base hφ)
  | succ k ih =>
    refine jets_step (filter_all _ => (¡hf.fine).post fun _ => hφ.contDiffAt)
      (base hφ) fun i => ?_
    let s j := p (j+1)
    have dφ : (jets k p).fits (fderiv ℝ φ ∘ f) :=
      ih (fun a b h => mul a b (by omega)) ⟨hf.fine, fun _ hl => hf.est _ (by omega)⟩
        (hφ.fderiv_right (by simp))
    have df : (jets k s).fits (pd i f) :=
      hf.diff [i] le_rfl
    have prod : (jets k p).MulTo (jets k s) (jets k s) :=
      jets_mul fun a b h => mul a (b+1) (by omega)
    exact (prod bi_eval dφ df).congr (filter_all _ => funext fun _ =>
      (pd_comp (hφ.differentiable (by simp) _) ((¡hf.fine).diff _)).symm)

/-! ## `tollq` for qualitative bounds -/

open Toll

/-- Ignore exponent (for the qualitative version of `toll`). -/
def FreeRate {X : Type} (P : X → Prop) (_ : ℝ) : X → Prop := P

theorem FreeRate.enter {X : Type} (P : X → Prop) (x : X) (h : P x) :
    Ghost (FreeRate P) x :=
  fun _ => h

theorem FreeRate.exit {X : Type} (P : X → Prop) (x : X)
    (h : Ghost (FreeRate P) x) : P x :=
  h 0

def fineBasket : Basket (V 4) where
  test _ := Fine
  mono _ hx := hx
  zero _ := Fine.zero
  add := Fine.add
  map := Fine.map

@[toll_rule]
theorem fineRule : SyntaxFor (FreeRate Fine) fineBasket (fiber E) id :=
  fun _ _ => Iff.rfl

@[toll_rule]
theorem fineTimes : Times fineBasket fineBasket fineBasket :=
  fun h => Fine.bi h

section
variable [Setup]

def familyBasket : Basket (Par × V 4) where
  test _ x := Family (fun a i => x (a,i))
  mono _ hx := hx
  zero _ := Family.zero
  add hx hy := hx.add hy
  map h hx := hx.map h

@[toll_rule]
theorem familyRule :
    SyntaxFor (FreeRate Family) familyBasket (fiber E) (fun x d => x d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
theorem familyTimes : Times familyBasket familyBasket familyBasket :=
  fun h hx hy => Family.bi h hx hy

end

namespace Ply

variable {P Q R : Ply}

def basket (P : Ply) : Basket Site where
  test _ x := P.fits (fun i => x (inferInstance,i))
  mono _ hx := hx
  zero _ := .zero
  add hx hy := hx.add hy
  map h hx := hx.map h

@[toll_rule]
theorem tollRule :
    SyntaxFor (FreeRate P.fits) P.basket (fiber E) (fun x d => @x d.1 d.2) :=
  fun _ _ => Iff.rfl

theorem To.rule (h : P.To Q) : Weaker P.basket Q.basket :=
  fun hx => h hx

theorem MulTo.rule (h : P.MulTo Q R) : Times P.basket Q.basket R.basket :=
  fun hB hx hy => h hB hx hy

end Ply

/-! There is also a conversion from a family of Ply to a graded
basket, for use with ordinary `toll`. -/

def Ply.scale (s : ℝ → Ply) (h : ∀ a b, b ≤ a → (s a).To (s b)) :
    Basket Site where
  test a x := (s a).fits (fun i => x (inferInstance,i))
  mono hle hx := h _ _ hle hx
  zero _ := .zero
  add hx hy := hx.add hy
  map h hx := hx.map h

end
end

public meta section

namespace Toll.Tactic

open Lean Meta

def readTest (t : Expr) : MetaM (Array Expr) := do
  let .app p x := t.headBeta.consumeMData
    | throwError "Not an estimate:{indentExpr t}"
  return #[← inferType x, p, x]

def qualitative (goal : Expr) (hints : Array Expr) : MetaM Expr := do
  let hints ← hints.mapM fun h => do
    let t ← instantiateMVars (← inferType h)
    if isArithmetic t || (keys? t.getForallBody).isSome then
      pure h
    else
      pure <| mkApp (call ``FreeRate.enter (← readTest t)) h
  let e := call ``FreeRate.exit (← readTest goal)
  let pf ← prove (← inferType e).bindingDomain! hints
  return mkApp e pf

open Lean.Elab Toll.Tactic Lean.Elab.Tactic Lean.Meta.Tactic Lean.Tactic

/-- Qualitative version of `toll`. Same behavior and rule system,
but no exponent on the estimates. To register a syntax, put
`FreeRate` on the predicate (see `fineRule`).

Supports out of the box:

* `Fine`
* `Family`
* `P.fits` (pass product/conversion rules `@h.rule` as hints,
  or register as usual). -/
scoped elab &"tollq" " [" hs:term,* "]" : tactic =>
  closeMainGoalUsing `tollq fun goal _ => do
    let hints ← hs.getElems.mapM (fun h => elabTerm h none)
    qualitative (← instantiateMVars goal) (← hints.mapM instantiateMVars)

end Toll.Tactic
end

open scoped FastInstances FastInstances.Normed Fleet

example {f g : Fld ℝ} (hf : Fine f) (hg : Fine g) :
    Fine (fun x => (f x, f x * g x)) := by
  tollq [hf, hg]

example [Setup] {f g : Par → Fld ℝ} (hf : Family f) (hg : Family g) :
    Family (f + fun a x => g a x * g a x) := by
  tollq [hf, hg]

example {P Q : Ply} (h : P.MulTo Q Q)
    {f g : HF ℝ} (hf : P.fits f) (hg : Q.fits g) :
    Q.fits ((fun x => f x * g x) - g) := by
  tollq [@h.rule, hf, hg]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

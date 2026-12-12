import OAI.CategoryTheory.DG.GroupoidColimit
import OAI.CategoryTheory.FilteredDG.Convolution

/-!
The associated graded is the direct sum of successive filtration quotients. Multiplication of
leading terms gives the tensor comparison.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open DG.DGCat DG.DGCat.Subcomplexes

variable {V X Y Z : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration V)

/-- Filtration strictly below n (bottom at zero). -/
abbrev below : ℕ → Subcomplex V
  | 0 => bot V
  | n+1 => P.stage n

lemma below_of_lt {m n : ℕ} (h : m < n) : P.F m ≤ (P.below n).σ := by
  cases n with
  | zero => omega
  | succ n => exact P.F_mono (by omega : m ≤ n)

abbrev lower (n : ℕ) : Subcomplex (P.stage n).S where
  σ := Submodule.comap (P.stage n).inclusion.map (P.below n).σ
  graded i x h := (P.below n).graded i x.val h
  d_mem := fun {x} h => (P.below n).d_mem (x := x.val) h

abbrev layer (n : ℕ) := (P.lower n).Q

def gr : Cochain := ∐ P.layer

/-- Leading coefficients at n. -/
abbrev lead (n : ℕ) : (P.stage n).S ⟶ P.gr :=
  (show _ ⟶ P.layer n from (P.lower n).projection) ≫ Sigma.ι P.layer n

def leadingTerm (n : ℕ) (x : V) (h : x ∈ P.F n) : P.gr := P.lead n ⟨x, h⟩

lemma leadingTerm_congr {m n : ℕ} (e : m = n) {x y : V} (h : x = y)
    (hx : x ∈ P.F m) (hy : y ∈ P.F n) :
    P.leadingTerm m x hx = P.leadingTerm n y hy := by cases e; cases h; rfl

lemma leadingTerm_zero {n : ℕ} {x : V} (hx : x ∈ P.F n) :
    P.leadingTerm n x hx = 0 ↔ x ∈ (P.below n).σ := by
  let z : (P.stage n).S := ⟨x, hx⟩
  let y := (P.lower n).projection z
  have h : Sigma.ι P.layer n ≫ Sigma.π P.layer n = 𝟙 _ := by
    rw [Sigma.ι_π, dite_eq_left rfl]; rfl
  refine Iff.trans (b := y = 0) ?_ (P.lower n).projection_eq_zero
  change Sigma.ι P.layer n y = 0 ↔ _
  constructor
  · intro e
    change (𝟙 (P.layer n)) y = 0
    rw [← h, Chains.comp_apply, e, map_zero]
  · intro e; rw [e, map_zero]

lemma gr_induction {motive : P.gr → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (lc : ∀ n x hx, motive (P.leadingTerm n x hx)) (x) : motive x := by
  refine sigma_induction P.layer (motive := motive) zero add ?_ x
  intro n y
  obtain ⟨⟨y, hy⟩, rfl⟩ := (P.lower n).range y
  exact lc n y hy

lemma gr_weight_induction {motive : P.gr → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (lc : ∀ n w x hx, x ∈ P.weightSpace w → motive (P.leadingTerm n x hx)) (x) : motive x := by
  refine P.gr_induction (motive := motive) zero add ?_ x
  intro n y hy
  refine P.stage_induction n (motive := fun z => motive (P.lead n z)) ?_ ?_
    (fun w z hz => lc n w z.val z.property hz) ⟨y, hy⟩
  · rw [map_zero]
    exact zero
  · intro a b ha hb
    rw [map_add]
    exact add _ _ ha hb

section
variable (f : ∀ n, (P.stage n).S ⟶ X)
  (h : ∀ n (x : (P.stage n).S), x.val ∈ (P.below n).σ → f n x = 0)

abbrev grDesc : P.gr ⟶ X :=
  Sigma.desc fun n => fromQuot (P.lower n) (f n) (h n)

lemma grDesc_leadingTerm (n x hx) :
    P.grDesc f h (P.leadingTerm n x hx) = f n ⟨x, hx⟩ :=
  DFunLike.congr_fun (Sigma.ι_comp_desc (f := P.layer)
    (fun n => fromQuot (P.lower n) (f n) (h n)) n)
      ((P.lower n).projection ⟨x, hx⟩)

end

section
variable (Q : WeightFiltration X) (f : ℕ → (V ⟶ X))
  (h : ∀ n m x, x ∈ P.F m → f n x ∈ Q.F m)

abbrev grTo_aux (n) : (P.stage n).S ⟶ Q.gr :=
  submap (P.stage n) (Q.stage n) (f n) (h n n) ≫ Q.lead n

lemma grTo_vanish (n) (x : (P.stage n).S) (hx : x.val ∈ (P.below n).σ) :
    P.grTo_aux Q f h n x = 0 := by
  apply (Q.leadingTerm_zero (h n n x.val x.property)).mpr
  cases n with
  | zero => rw [show x.val = 0 from hx,map_zero]; exact zero_mem _
  | succ n => exact h _ n _ hx

abbrev grTo : P.gr ⟶ Q.gr :=
  P.grDesc (P.grTo_aux Q f h) (P.grTo_vanish Q f h)

lemma grTo_leadingTerm (n x hx) :
    P.grTo Q f h (P.leadingTerm n x hx) = Q.leadingTerm n (f n x) (h n n x hx) :=
  P.grDesc_leadingTerm (P.grTo_aux Q f h) _ _ _ _

end

variable (Q : WeightFiltration X) (R : WeightFiltration Y)
  (p : Pairing V X Y) (h : ∀ m n x y, x ∈ P.F m → y ∈ Q.F n → p.e x y ∈ R.F (m+n))

abbrev pair_aux (m n) :
    Pairing (P.stage m).S (Q.stage n).S R.gr :=
  (subpair (P.stage m) (Q.stage n) (R.stage (m+n)) p (h m n)).post (R.lead _)

lemma vanishL (m n) (x : (P.stage m).S) (y : (Q.stage n).S)
    (hx : x ∈ (P.lower m).σ) :
    (P.pair_aux Q R p h m n).e x y = 0 := by
  apply (R.leadingTerm_zero (h m n _ _ x.property y.property)).mpr
  cases m with
  | zero =>
    rw [show x.val = 0 from hx, map_zero, LinearMap.zero_apply]; exact zero_mem _
  | succ m =>
    exact R.below_of_lt (by omega : m+n < m+1+n)
      (h m n x.val y.val hx y.property)

lemma vanishR (m n) (x : (P.stage m).S) (y : (Q.stage n).S)
    (hy : y ∈ (Q.lower n).σ) :
    (P.pair_aux Q R p h m n).e x y = 0 := by
  apply (R.leadingTerm_zero (h m n _ _ x.property y.property)).mpr
  cases n with
  | zero =>
    rw [show y.val = 0 from hy, map_zero]; exact zero_mem _
  | succ n =>
    exact R.below_of_lt (by omega : m+n < m+(n+1))
      (h m n x.val y.val x.property hy)

def grPair : Pairing P.gr Q.gr R.gr :=
  pairSigma P.layer Q.layer fun m n =>
    pairQuot (P.lower m) (Q.lower n) (P.pair_aux Q R p h m n)
      (P.vanishL Q R p h m n) (P.vanishR Q R p h m n)

lemma grPair_leadingTerm (m n x y hx hy) :
    (P.grPair Q R p h).e (P.leadingTerm m x hx) (Q.leadingTerm n y hy) =
      R.leadingTerm (m+n) (p.e x y) (h m n x y hx hy) := by
  change (P.grPair Q R p h).e
    (Sigma.ι P.layer m ((P.lower m).projection ⟨x, hx⟩))
    (Sigma.ι Q.layer n ((Q.lower n).projection ⟨y, hy⟩)) = _
  erw [grPair, pairSigma_ι, pairQuot_emit]
  rfl

end WeightFiltration

namespace PreservesFiltration

variable {P : WeightFiltration V} {Q : WeightFiltration X} {f : V ⟶ X}
  (h : PreservesFiltration P Q f)

def gr : P.gr ⟶ Q.gr :=
  P.grTo Q (fun _ => f) (fun _ _ _ hx => h.mem hx)

lemma gr_leadingTerm (n x hx) :
    h.gr (P.leadingTerm n x hx) = Q.leadingTerm n (f x) (h.mem hx) :=
  P.grTo_leadingTerm Q (fun _ => f) _ _ _ _

end PreservesFiltration

namespace WeightFiltration

variable (P : WeightFiltration V) (u : Weight)

abbrev twist (n : ℕ) : V ⟶ V where
  map := eigenvalue (n • u) • P.weightOperator.map
  preservesDegree := fun _ _ hx => Submodule.smul_mem _ _ (P.weightOperator.preservesDegree hx)
  comm := by
    intro x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, P.weightOperator.comm, map_smul]

lemma twist_mem (n m x) (hx : x ∈ P.F m) : P.twist u n x ∈ P.F m :=
  Submodule.smul_mem _ _ (P.weightOperator_mem hx)

def gradedOperator : P.gr ⟶ P.gr :=
  P.grTo P (P.twist u) (P.twist_mem u)

lemma gradedOperator_leadingTerm (n x hx) :
    P.gradedOperator u (P.leadingTerm n x hx) = eigenvalue (n • u) • P.leadingTerm n
      (P.weightOperator x) (P.weightOperator_mem hx) :=
  (P.grTo_leadingTerm P (P.twist u) (P.twist_mem u) n x hx).trans
    (map_smul (P.lead n) (eigenvalue (n • u)) ⟨P.weightOperator x, P.weightOperator_mem hx⟩)

lemma leadingTerm_weight_aux (n x hx) (w : Weight) (hw : x ∈ P.weightSpace w) :
    P.leadingTerm n x hx ∈ eigenspace (P.gradedOperator u) (w + n • u) := by
  rw [mem_eigenspace, gradedOperator_leadingTerm]
  have e :
      P.leadingTerm n (P.weightOperator x) (P.weightOperator_mem hx) =
        eigenvalue w • P.leadingTerm n x hx :=
    (P.leadingTerm_congr rfl (mem_eigenspace.mp hw) _ ((P.F n).smul_mem _ hx)).trans
      (map_smul (P.lead n) _ ⟨x, hx⟩)
  rw [e, smul_smul, mul_comm, eigenvalue_add]

abbrev grading : WeightFiltration P.gr where
  weightOperator := P.gradedOperator u
  span := by
    apply top_unique
    intro x hx; clear hx
    induction x using P.gr_weight_induction with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | lc n w x hx hw =>
      exact le_iSup (eigenspace _) (w + n • u) (P.leadingTerm_weight_aux u n x hx w hw)
  F := fun _ => ⊤
  F_mono := fun _ _ _ => le_rfl
  exhaustive := fun _ => ⟨0, trivial⟩
  stable := by intros _ _ _ _; trivial
  diff_mem := fun _ _ _ => trivial
  weightOperator_mem := fun _ _ _ => trivial

lemma leadingTerm_weight (n x hx) (w : Weight) (hw : x ∈ P.weightSpace w) :
    P.leadingTerm n x hx ∈ (P.grading u).weightSpace (w + n • u) :=
  P.leadingTerm_weight_aux u n x hx w hw

lemma grading_fits {c d : GradingBounds} (h : P.Fits c)
    (mask : ∀ w ∈ c.weights, ∀ n : ℕ, w + n • u ∈ d.weights) :
    (P.grading u).Fits d := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro v hv
  apply eigenspace_bot
  intro x
  induction x using P.gr_weight_induction with
  | zero => exact map_zero _
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | lc n w x hx hw =>
    by_cases e : w ∈ c.weights
    · exact component_complementWeight _ (P.leadingTerm_weight u n x hx w hw)
        (fun he => hv (he ▸ mask w e n))
    · rw [h.mask w e] at hw
      rw [(P.leadingTerm_zero hx).mpr (by rw [show x = 0 from hw]; exact zero_mem _), map_zero]

end WeightFiltration

namespace PreservesFiltration

variable {P : WeightFiltration V} {Q : WeightFiltration X} {f : V ⟶ X}
  (h : PreservesFiltration P Q f)

lemma grading (u : Weight) : PreservesFiltration (P.grading u) (Q.grading u) h.gr := by
  refine ⟨?_, fun _ _ _ => trivial⟩
  intro x
  change h.gr (P.gradedOperator u x) = Q.gradedOperator u (h.gr x)
  induction x using P.gr_induction with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | lc n x hx =>
    rw [WeightFiltration.gradedOperator_leadingTerm, map_smul, gr_leadingTerm, gr_leadingTerm,
        WeightFiltration.gradedOperator_leadingTerm]
    exact congrArg _ (Q.leadingTerm_congr rfl (h.weightOperator x) _ _)

end PreservesFiltration

end

end OAI.CategoryTheory.FilteredDG

/-! ## Leading coefficients and products -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration X) (Q : WeightFiltration Y)

lemma leadingTerm_smul_congr {m n : ℕ} (e : m = n) {x y} {c : ℂ}
    (h : x = c • y) (hx : x ∈ P.F m) (hy : y ∈ P.F n) :
    P.leadingTerm m x hx = c • P.leadingTerm n y hy := by
  cases e; cases h
  exact map_smul (P.lead m) c ⟨y, hy⟩

lemma leadingTerm_in_G {n d x} (hx : x ∈ P.F n) (dx : x ∈ X.G d) :
    P.leadingTerm n x hx ∈ P.gr.G d :=
  (P.lead n).preservesDegree ((X.cx.mem_restrict _).mpr dx)

theorem gr_induction_deg {motive : P.gr → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (lc : ∀ n d x hx, x ∈ X.G d → motive (P.leadingTerm n x hx))
    (x) : motive x := by
  refine P.gr_induction zero add ?_ x
  intro n y hy
  exact (P.stage n).S.cx.toGrading.induction ⟨y, hy⟩
    (p := fun z => motive (P.lead n z))
    (fun d z dz => lc n d _ z.property ((P.stage n).inclusion.preservesDegree dz))
    (fun a b ha hb => by rw [map_add]; exact add _ _ ha hb)

/-- Generation by products of homogeneous leading coefficients. -/
theorem tensor_gr_induction {motive : tensor P.gr Q.gr → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (pair : ∀ m n d e x y hx hy, x ∈ X.G d → y ∈ Y.G e →
      motive ((product P.gr Q.gr).e (P.leadingTerm m x hx) (Q.leadingTerm n y hy)))
    (z) : motive z := by
  induction z using Tensor.induction with
  | _zero => exact zero
  | _add x y a b => exact add _ _ a b
  | _prod x y =>
    induction x using P.gr_induction_deg with
    | zero => simpa using zero
    | add x y a b => rw [map_add,LinearMap.add_apply]; exact add _ _ a b
    | lc m d x hx dx =>
      induction y using Q.gr_induction_deg with
      | zero => simpa using zero
      | add x y a b => rw [map_add]; exact add _ _ a b
      | lc n e y hy dy => exact pair _ _ _ _ _ _ _ _ dx dy

def grMul : P.gr ⊗ Q.gr ⟶ (P.convolution Q).gr :=
  Tensor.lift (P.grPair Q (P.convolution Q) (product X Y)
    (fun _ _ _ _ hx hy => P.product_mem_convolution Q le_rfl hx hy))

theorem grMul_leadingTerm (m n x y hx hy) :
    P.grMul Q ((product _ _).e (P.leadingTerm m x hx) (Q.leadingTerm n y hy)) =
      (P.convolution Q).leadingTerm (m+n) ((product X Y).e x y)
        (P.product_mem_convolution Q le_rfl hx hy) :=
  P.grPair_leadingTerm Q (P.convolution Q) (product X Y)
    (fun _ _ _ _ h k => P.product_mem_convolution Q le_rfl h k) m n x y hx hy

theorem grMul_surj : Function.Surjective (P.grMul Q) := by
  let S := LinearMap.range (P.grMul Q).map
  refine (P.convolution Q).gr_induction (motive := fun x => x ∈ S)
    (zero_mem _) (fun _ _ => add_mem) ?_
  intro n z hz
  suffices ∃ k, (P.convolution Q).leadingTerm n z k ∈ S from this.choose_spec
  refine P.tensorStage_ind Q n (motive := fun z => ∃ k, (P.convolution Q).leadingTerm n z k ∈ S)
    ?_ ?_ ?_ z hz
  · refine ⟨zero_mem _, ?_⟩
    rw [((P.convolution Q).leadingTerm_zero _).mpr (zero_mem _)]
    exact zero_mem _
  · rintro x y ⟨hx, a⟩ ⟨hy, b⟩
    refine ⟨add_mem hx hy, ?_⟩
    change (P.convolution Q).lead n (⟨x, hx⟩ + ⟨y, hy⟩) ∈ S
    rw [map_add]
    exact add_mem a b
  intro i j h x y hx hy
  have k := P.product_mem_convolution Q h hx hy
  refine ⟨k, ?_⟩
  rcases h.eq_or_lt with rfl|lt
  · exact ⟨_, P.grMul_leadingTerm Q i j x y hx hy⟩
  · rw [((P.convolution Q).leadingTerm_zero k).mpr
      ((P.convolution Q).below_of_lt lt (P.product_mem_convolution Q le_rfl hx hy))]
    exact zero_mem _

def leadingTermPlain (V : Cochain) : V ⟶ (plain V).gr :=
  let inc : V ⟶ ((plain V).stage 0).S :=
    DGCat.Subcomplexes.into ((plain V).stage 0) (𝟙 _) (fun _ => trivial)
  inc ≫ (plain V).lead 0

theorem leadingTermPlain_apply (V : Cochain) (x : V) :
    leadingTermPlain V x = (plain V).leadingTerm 0 x trivial :=
  rfl

instance (V : Cochain) : IsIso (leadingTermPlain V) := by
  refine (Chains.iso_iff _).mpr ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · exact fun x h => ((plain V).leadingTerm_zero (n := 0) (x := x) trivial).mp h
  · let S := LinearMap.range (leadingTermPlain V).map
    refine (plain V).gr_induction (motive := fun x => x ∈ S)
      (zero_mem _) (fun _ _ => add_mem) ?_
    intro n x hx
    cases n with
    | zero => exact ⟨x,rfl⟩
    | succ n =>
      rw [((plain V).leadingTerm_zero hx).mpr trivial]
      exact zero_mem _

lemma leadingTermPlain_filteredMap (V : Cochain) (u : Weight) :
    PreservesFiltration (plain V) ((plain V).grading u) (leadingTermPlain V) where
  weightOperator x := by
    change leadingTermPlain V _ = (plain V).gradedOperator u _
    rw [leadingTermPlain_apply, leadingTermPlain_apply, gradedOperator_leadingTerm, zero_smul,
        eigenvalue_zero, one_smul]
  mem := by intros; trivial

abbrev grUnit : 𝟙_ Cochain ⟶ unitFiltration.gr := leadingTermPlain _

end WeightFiltration

end

end OAI.CategoryTheory.FilteredDG

/-! ## Coherence diagrams on associated gradings -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}
namespace WeightFiltration

attribute [local irreducible] gr leadingTerm grMul PreservesFiltration.gr

variable (P : WeightFiltration X) (Q : WeightFiltration Y) (R : WeightFiltration Z)

lemma grMul_filteredMap (u : Weight) :
    PreservesFiltration ((P.grading u).convolution (Q.grading u)) ((P.convolution Q).grading u)
      (P.grMul Q) := by
  refine ⟨?_, fun _ _ _ => trivial⟩
  intro z
  induction z using P.tensor_gr_induction Q with
  | zero => simp
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  | pair m n d e x y hx hy _ _ =>
    rw [convolution_weightOperator]
    change P.grMul Q ((product _ _).e (P.gradedOperator u _) (Q.gradedOperator u _)) =
      (P.convolution Q).gradedOperator u _
    rw [gradedOperator_leadingTerm, gradedOperator_leadingTerm, map_smul (product _ _).e,
        LinearMap.smul_apply, map_smul,
      map_smul, map_smul, smul_smul, grMul_leadingTerm]
    erw [grMul_leadingTerm, gradedOperator_leadingTerm, add_smul, eigenvalue_add]
    rfl

lemma grMul_natural {P' : WeightFiltration U} {Q' : WeightFiltration V} {f : X ⟶ U} {g : Y ⟶ V}
    (p : PreservesFiltration P P' f) (q : PreservesFiltration Q Q' g) :
    (p.gr ⊗ₘ q.gr) ≫ P'.grMul Q' = P.grMul Q ≫ (p.convolution q).gr := by
  apply DFunLike.ext
  intro z
  induction z using P.tensor_gr_induction Q with
  | zero => simp
  | add x y a b => rw [map_add,map_add,a,b]
  | pair m n d e x y hx hy _ _ =>
    change P'.grMul Q' ((product _ _).e (p.gr _) (q.gr _)) =
      (p.convolution q).gr (P.grMul Q _)
    rw [PreservesFiltration.gr_leadingTerm, PreservesFiltration.gr_leadingTerm, grMul_leadingTerm,
        grMul_leadingTerm, PreservesFiltration.gr_leadingTerm]
    rfl

lemma grMul_braid :
    P.grMul Q ≫ (P.braid_convolution Q).gr =
      (β_ P.gr Q.gr).hom ≫ Q.grMul P := by
  apply DFunLike.ext
  intro z
  induction z using P.tensor_gr_induction Q with
  | zero => simp
  | add x y a b => rw [map_add,map_add,a,b]
  | pair m n d e x y hx hy dx dy =>
    rw [Chains.comp_apply, grMul_leadingTerm, PreservesFiltration.gr_leadingTerm]
    change _ = Q.grMul P (Tensor.symmH P.gr Q.gr
      ((product _ _).e (P.leadingTerm m x hx) (Q.leadingTerm n y hy)))
    rw [Tensor.symmH_eq _ _ (P.leadingTerm_in_G hx dx) (Q.leadingTerm_in_G hy dy), map_smul,
        grMul_leadingTerm]
    exact (Q.convolution P).leadingTerm_smul_congr (add_comm ..) (Tensor.symmH_eq X Y dx dy) _ _

lemma grMul_left :
    (λ_ P.gr).hom =
      whiskerRight grUnit P.gr ≫ unitFiltration.grMul P ≫ P.left_convolution.gr := by
  apply DFunLike.ext
  intro z
  induction z using Tensor.induction with
  | _zero => simp
  | _add x y a b => rw [map_add,map_add,a,b]
  | _prod c x =>
    induction x using P.gr_induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,map_add,a,b]
    | lc m x hx =>
      symm
      change P.left_convolution.gr (unitFiltration.grMul P
        ((product _ _).e (leadingTermPlain _ c) (P.leadingTerm m x hx))) =
          (TensorUnit.leftUnitorIso P.gr).hom _
      refine Eq.trans ?_ (TensorUnit.leftUnitor_hom P.gr _ _).symm
      rw [leadingTermPlain_apply, grMul_leadingTerm, PreservesFiltration.gr_leadingTerm]
      exact P.leadingTerm_smul_congr (zero_add _) (TensorUnit.leftUnitor_hom ..) _ _

lemma grMul_right :
    (ρ_ P.gr).hom =
      whiskerLeft P.gr grUnit ≫ P.grMul unitFiltration ≫ P.right_convolution.gr := by
  apply DFunLike.ext
  intro z
  induction z using Tensor.induction with
  | _zero => simp
  | _add x y a b => rw [map_add,map_add,a,b]
  | _prod x c =>
    induction x using P.gr_induction with
    | zero => simp
    | add x y a b => rw [map_add,LinearMap.add_apply,map_add,map_add,a,b]
    | lc m x hx =>
      symm
      change P.right_convolution.gr (P.grMul unitFiltration
        ((product _ _).e (P.leadingTerm m x hx) (leadingTermPlain _ c))) =
          (TensorUnit.rightUnitorIso P.gr).hom _
      refine Eq.trans ?_ (TensorUnit.rightUnitor_hom P.gr _ _).symm
      rw [leadingTermPlain_apply, grMul_leadingTerm, PreservesFiltration.gr_leadingTerm]
      exact P.leadingTerm_smul_congr (add_zero _) (TensorUnit.rightUnitor_hom ..) _ _

lemma grMul_assoc :
    whiskerRight (P.grMul Q) R.gr ≫ (P.convolution Q).grMul R ≫ (P.assoc_convolution Q R).gr =
      (α_ P.gr Q.gr R.gr).hom ≫ whiskerLeft P.gr (Q.grMul R) ≫
        P.grMul (Q.convolution R) := by
  apply DFunLike.ext
  intro t
  induction t using Tensor.induction with
  | _zero => simp
  | _add x y a b => rw [map_add,map_add,a,b]
  | _prod t z =>
    induction t using P.tensor_gr_induction Q with
    | zero => simp
    | add x y a b => rw [map_add,LinearMap.add_apply,map_add,map_add,a,b]
    | pair i j _ _ x y hx hy _ _ =>
      induction z using R.gr_induction with
      | zero => simp
      | add x y a b => rw [map_add,map_add,map_add,a,b]
      | lc k z hz =>
        let a := P.leadingTerm i x hx
        let b := Q.leadingTerm j y hy
        let c := R.leadingTerm k z hz
        change (P.assoc_convolution Q R).gr
          ((P.convolution Q).grMul R ((product _ _).e (P.grMul Q ((product _ _).e a b)) c)) =
          P.grMul (Q.convolution R) ((product _ _).e a (Q.grMul R ((product _ _).e b c)))
        dsimp only [a, b, c]
        erw [P.grMul_leadingTerm Q, Q.grMul_leadingTerm R, grMul_leadingTerm, grMul_leadingTerm,
            PreservesFiltration.gr_leadingTerm]
        exact leadingTerm_congr _ (add_assoc ..) rfl _ _

end WeightFiltration

end

end OAI.CategoryTheory.FilteredDG

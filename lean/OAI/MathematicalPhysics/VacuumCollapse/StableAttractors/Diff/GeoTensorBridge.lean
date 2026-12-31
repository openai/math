module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorBridgeBase

/-!
# Matching differential geometry of field jets

Bridge between the abstract differential ring identities and the
real-domain operators. If the inputs match to sufficiently high
orders, get matching for the outputs to requested order `k`. Supply
matches for the inverse metric separately; no need here for the jets
to form an exact inverse pair.

Each proof just follows the formula (composing proofs e.g. via infix
`*ₘ`, `Jet.Matches.mul`). See `Identities` for usage.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false
open scoped Accelerate

variable {d : ℕ}
local notation "Δ" => jet (Fin d) ℝ

variable {k : ℕ∞} {x : X d} {g h T : X d → Mat d} {Γ H : X d → Arr3 d}
  {R : X d → Arr4 d} {V ω : X d → X d} {f : X d → ℝ}
  {g' gi' h' T' : Fin d → Fin d → Jet (Fin d) ℝ}
  {Γ' H' : Fin d → Fin d → Fin d → Jet (Fin d) ℝ}
  {R' : Fin d → Fin d → Fin d → Fin d → Jet (Fin d) ℝ}
  {V' ω' : Fin d → Jet (Fin d) ℝ} {f' : Jet (Fin d) ℝ}

private theorem J2.step (hg : J2 (k+2) x g' g) : J2 (k+1+1) x g' g := by
  rw [add_assoc]
  exact hg

private theorem sumM {j : Fin d → Jet (Fin d) ℝ} {f : Fin d → X d → ℝ}
    (h : ∀ i, Jet.Matches k x (j i) (f i)) :
    Jet.Matches k x (∑ i, j i) (fun y => ∑ i, f i y) :=
  Jet.Matches.sum _ (fun i _ => h i)

private theorem halfM (h : Jet.Matches k x f' f) :
    Jet.Matches k x (f' * algebraMap ℚ _ (1/2)) (fun y => f y / 2) := by
  rw [Jet.algebraMap_eq, show algebraMap ℚ ℝ (1/2) = 2⁻¹ by norm_num]
  simpa only [div_eq_mul_inv] using h.mul (Jet.Matches.const (2 : ℝ)⁻¹)

local infixl:65 " +ₘ " => Jet.Matches.add
local infixl:65 " -ₘ " => Jet.Matches.sub
local infixl:70 " *ₘ " => Jet.Matches.mul

theorem J2.add (hg : J2 k x g' g) (hh : J2 k x h' h) :
    J2 k x (g' + h') (g + h) :=
  fun i j => hg i j +ₘ hh i j

theorem J2.smul (hg : J2 k x g' g) (hf : Jet.Matches k x f' f) :
    J2 k x (f' • g') (fun y => f y • g y) :=
  fun i j => hf *ₘ hg i j

theorem J2.const_smul (hg : J2 k x g' g) (c : ℝ) :
    J2 k x ((Jet.const c : Jet (Fin d) ℝ) • g') (c • g) :=
  hg.smul (Jet.Matches.const c)

variable (k)

theorem matches_mv (hg : J2 k x g' g) (hV : J1 k x V' V) :
    J1 k x (mv g' V') (fun y => (g y).mv (V y)) :=
  fun i => sumM fun j => hg i j *ₘ hV j

theorem matches_bil (hg : J2 k x g' g) (hV : J1 k x V' V) (hω : J1 k x ω' ω) :
    Jet.Matches k x (bil g' V' ω') (fun y => (g y).bil (V y) (ω y)) :=
  sumM fun i => sumM fun j => hg i j *ₘ hV i *ₘ hω j

theorem matches_trace (hgi : J2 k x gi' (fun y => (g y).inv)) (hh : J2 k x h' h) :
    Jet.Matches k x (trace gi' h') (fun y => (g y).trace (h y)) :=
  sumM fun i => sumM fun j => hgi i j *ₘ hh i j

theorem matches_pair (hgi : J2 k x gi' (fun y => (g y).inv))
    (hh : J2 k x h' h) (hT : J2 k x T' T) :
    Jet.Matches k x (pair gi' h' T') (fun y => (g y).pair (h y) (T y)) :=
  sumM fun i => sumM fun j => sumM fun a => sumM fun b =>
    hgi i a *ₘ hgi j b *ₘ hh i j *ₘ hT a b

theorem matches_dInv (hgi : J2 k x gi' (fun y => (g y).inv)) (hh : J2 k x h' h) :
    J2 k x (dInv gi' h') (fun y => (g y).dInv (h y)) := by
  intro i j
  have hm := (sumM fun a => sumM fun b => hgi i a *ₘ hh a b *ₘ hgi b j).neg
  refine hm.congr (.of_forall ?_)
  intro y
  change -(∑ a, _ * ∑ b, _ * _) = -(∑ a, ∑ b, _ * _ * _)
  simp only [Finset.mul_sum, mul_assoc]

private theorem twiceLower
    (hg : J2 (k+1) x g' g) (i j l : Fin d) :
    Jet.Matches k x (Δ i (g' j l) + Δ j (g' i l) - Δ l (g' i j))
      (fun y => pd i g y j l + pd j g y i l - pd l g y i j) :=
  hg.pd i le_rfl j l +ₘ hg.pd j le_rfl i l -ₘ hg.pd l le_rfl i j

theorem matches_christ (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv)) :
    J3 k x ((Δ).christ g' gi') (StableAttractors.christ g) :=
  fun a i j => sumM fun l => halfM (hgi a l *ₘ twiceLower k hg i j l)

theorem matches_curvature (hΓ : J3 (k+1) x Γ' Γ) :
    J4 k x ((Δ).curvature Γ') (StableAttractors.curvature Γ) := by
  have c := hΓ.lower (l := k) le_self_add
  exact fun a b i j => hΓ.pd i le_rfl a j b -ₘ hΓ.pd j le_rfl a i b +ₘ
    sumM fun l => c a i l *ₘ c l j b -ₘ c a j l *ₘ c l i b

theorem matches_riem (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv)) :
    J4 k x ((Δ).riem g' gi') (StableAttractors.riem g) :=
  fun a b i j => sumM fun l =>
    hg.lower le_self_add a l *ₘ matches_curvature k (matches_christ (k+1) hg.step hgi) l b i j

theorem matches_ric (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv)) :
    J2 k x ((Δ).ric g' gi') (StableAttractors.ric g) :=
  fun i j => sumM fun a => matches_curvature k (matches_christ (k+1) hg.step hgi) a i a j

theorem matches_scal (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv)) :
    Jet.Matches k x ((Δ).scal g' gi') (StableAttractors.scal g) :=
  matches_trace k (hgi.lower le_self_add) (matches_ric k hg hgi)

theorem matches_ein (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv)) :
    J2 k x ((Δ).ein g' gi') (StableAttractors.ein g) :=
  fun i j => matches_ric k hg hgi i j -ₘ
    halfM (matches_scal k hg hgi) *ₘ hg.lower le_self_add i j

theorem matches_lie (hV : J1 (k+1) x V' V) (hg : J2 (k+1) x g' g) :
    J2 k x ((Δ).lie V' g') (StableAttractors.lie V g) :=
  fun i j => sumM fun a =>
    hV.lower le_self_add a *ₘ hg.pd a le_rfl i j +ₘ
    hV.pd i le_rfl a *ₘ hg.lower le_self_add a j +ₘ
    hV.pd j le_rfl a *ₘ hg.lower le_self_add i a

theorem matches_gradCov (hf : Jet.Matches (k+1) x f' f) :
    J1 k x (fun i => Δ i f') (StableAttractors.gradCov f) :=
  fun i => hf.pd i le_rfl

theorem matches_gradVec (hgi : J2 k x gi' (fun y => (g y).inv)) (hf : Jet.Matches (k+1) x f' f) :
    J1 k x ((Δ).gradVec gi' f') (StableAttractors.gradVec g f) :=
  matches_mv k hgi (matches_gradCov k hf)

theorem matches_nablaV (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hV : J1 (k+1) x V' V) :
    J2 k x ((Δ).nablaV g' gi' V') (StableAttractors.nablaV g V) :=
  fun i j => hV.pd i le_rfl j +ₘ
    sumM fun l => matches_christ k hg hgi j i l *ₘ hV.lower le_self_add l

theorem matches_divV (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hV : J1 (k+1) x V' V) :
    Jet.Matches k x ((Δ).divV g' gi' V') (StableAttractors.divV g V) :=
  sumM fun i => matches_nablaV k hg hgi hV i i

theorem matches_nabla1 (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hω : J1 (k+1) x ω' ω) :
    J2 k x ((Δ).nabla1 g' gi' ω') (StableAttractors.nabla1 g ω) :=
  fun i j => hω.pd i le_rfl j -ₘ
    sumM fun l => matches_christ k hg hgi l i j *ₘ hω.lower le_self_add l

theorem matches_hess (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hf : Jet.Matches (k+2) x f' f) :
    J2 k x ((Δ).hess g' gi' f') (StableAttractors.hess g f) := by
  have hf2 : Jet.Matches (k+1+1) x f' f := by rw [add_assoc]; exact hf
  exact fun i j => (hf2.pd j le_rfl).pd i le_rfl -ₘ
    sumM fun l => matches_christ k hg hgi l i j *ₘ hf2.pd l le_self_add

theorem matches_box (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hf : Jet.Matches (k+2) x f' f) :
    Jet.Matches k x ((Δ).box g' gi' f') (StableAttractors.box g f) :=
  matches_trace k hgi (matches_hess k hg hgi hf)

theorem matches_nabla2 (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hT : J2 (k+1) x T' T) :
    J3 k x ((Δ).nabla2 g' gi' T') (StableAttractors.nabla2 g T) := by
  have c := matches_christ k hg hgi
  have t := hT.lower (l := k) le_self_add
  exact fun i j l => hT.pd i le_rfl j l -ₘ sumM fun a =>
    c a i j *ₘ t a l +ₘ c a i l *ₘ t j a

theorem matches_nabla3 (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hΓ : J3 (k+1) x Γ' Γ) :
    J4 k x ((Δ).nabla3 g' gi' Γ') (StableAttractors.nabla3 g Γ) := by
  have c := matches_christ k hg hgi
  have t := hΓ.lower (l := k) le_self_add
  exact fun i j l m => hΓ.pd i le_rfl j l m -ₘ sumM fun a =>
    c a i j *ₘ t a l m +ₘ c a i l *ₘ t j a m +ₘ c a i m *ₘ t j l a

theorem matches_nabla4 (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hR : J4 (k+1) x R' R) :
    J5 k x ((Δ).nabla4 g' gi' R') (StableAttractors.nabla4 g R) := by
  have c := matches_christ k hg hgi
  have t := hR.lower (l := k) le_self_add
  exact fun i j l m n => hR.pd i le_rfl j l m n -ₘ sumM fun a =>
    c a i j *ₘ t a l m n +ₘ c a i l *ₘ t j a m n +ₘ
    c a i m *ₘ t j l a n +ₘ c a i n *ₘ t j l m a

theorem matches_div2 (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hT : J2 (k+1) x T' T) :
    J1 k x ((Δ).div2 g' gi' T') (StableAttractors.div2 g T) :=
  fun l => sumM fun i => sumM fun j =>
    hgi i j *ₘ matches_nabla2 k hg hgi hT i j l

theorem matches_box2 (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv))
    (hT : J2 (k+2) x T' T) :
    J2 k x ((Δ).box2 g' gi' T') (StableAttractors.box2 g T) :=
  fun l m => sumM fun i => sumM fun j =>
    hgi.lower le_self_add i j *ₘ
      matches_nabla3 k (hg.step.lower le_self_add) (hgi.lower le_self_add)
        (matches_nabla2 (k+1) hg.step hgi hT.step) i j l m

theorem matches_dChrist (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hh : J2 (k+1) x h' h) :
    J3 k x ((Δ).dChrist g' gi' h') (StableAttractors.dChrist g h) := by
  intro a i j
  unfold dChrist christ
  rw [add_comm, ← Finset.sum_add_distrib]
  exact sumM fun l =>
    halfM (matches_dInv k hgi (hh.lower le_self_add) a l *ₘ twiceLower k hg i j l) +ₘ
    halfM (hgi a l *ₘ twiceLower k hh i j l)

theorem matches_dCurvature (hΓ : J3 k x Γ' Γ) (hH : J3 (k+1) x H' H) :
    J4 k x ((Δ).dCurvature Γ' H') (StableAttractors.dCurvature Γ H) := by
  have h := hH.lower (l := k) le_self_add
  exact fun a b i j => hH.pd i le_rfl a j b -ₘ hH.pd j le_rfl a i b +ₘ sumM fun c =>
    hΓ a i c *ₘ h c j b +ₘ h a i c *ₘ hΓ c j b -ₘ
    hΓ a j c *ₘ h c i b -ₘ h a j c *ₘ hΓ c i b

theorem matches_dRic (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv))
    (hh : J2 (k+2) x h' h) :
    J2 k x ((Δ).dRic g' gi' h') (StableAttractors.dRic g h) :=
  fun i j => sumM fun a => matches_dCurvature k
    ((matches_christ (k+1) hg.step hgi).lower le_self_add)
    (matches_dChrist (k+1) hg.step hgi hh.step) a i a j

theorem matches_dScal (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv))
    (hh : J2 (k+2) x h' h) :
    Jet.Matches k x ((Δ).dScal g' gi' h') (StableAttractors.dScal g h) := by
  have hinv := matches_dInv k (hgi.lower le_self_add) (hh.lower le_self_add)
  exact (sumM fun i => sumM fun j => hinv i j *ₘ matches_ric k hg hgi i j) +ₘ
    matches_trace k (hgi.lower le_self_add) (matches_dRic k hg hgi hh)

theorem matches_dEin (hg : J2 (k+2) x g' g) (hgi : J2 (k+1) x gi' (fun y => (g y).inv))
    (hh : J2 (k+2) x h' h) :
    J2 k x ((Δ).dEin g' gi' h') (StableAttractors.dEin g h) :=
  fun i j => matches_dRic k hg hgi hh i j -ₘ
    halfM (matches_dScal k hg hgi hh) *ₘ hg.lower le_self_add i j -ₘ
    halfM (matches_scal k hg hgi) *ₘ hh.lower le_self_add i j

theorem matches_dDiv2 (hg : J2 (k+1) x g' g) (hgi : J2 k x gi' (fun y => (g y).inv))
    (hh : J2 (k+1) x h' h) (hT : J2 (k+1) x T' T) :
    J1 k x ((Δ).dDiv2 g' gi' h' T') (StableAttractors.dDiv2 g h T) := by
  have dc := matches_dChrist k hg hgi hh
  have t := hT.lower (l := k) le_self_add
  exact fun l => sumM fun i => sumM fun j =>
    matches_dInv k hgi (hh.lower le_self_add) i j *ₘ matches_nabla2 k hg hgi hT i j l -ₘ
    hgi i j *ₘ sumM fun a => dc a i j *ₘ t a l +ₘ dc a i l *ₘ t j a

/-! ## Evaluating identities -/

variable {ι A : Type} [CommRing A]

theorem coeff_nil_natCast (n : ℕ) : (n : Jet ι A).coeff [] = n :=
  map_natCast (Jet.eval₀ (ι := ι) (S := A)) n

theorem coeff_nil_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Jet ι A).coeff [] = ofNat(n) :=
  coeff_nil_natCast n

/-- Helper for transferring scalar differential ring identities here
(jets over ℝ). First rewrite the goal using `.val` of the matches;
then give the instantiated jet identity to `take_jet_value`. Tries
taking constant coefficients and simplifying through sums and arithmetic
(also simplifies `Fintype.card (Fin d)` and multiplication by 1/2). -/
scoped macro "take_jet_value " h:term : tactic =>
  `(tactic|
    simpa only [Jet.coeff_zero, Jet.coeff_add, Jet.coeff_sub, Jet.coeff_neg,
      Jet.coeff_mul_nil, Jet.coeff_one_nil, Jet.coeff_sum, coeff_nil_natCast, coeff_nil_ofNat,
      Jet.algebraMap_eq, Jet.coeff_const_nil, map_div₀, map_one, map_ofNat, mul_one_div,
      Fintype.card_fin] using! congrArg (fun z => Jet.coeff z []) $h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

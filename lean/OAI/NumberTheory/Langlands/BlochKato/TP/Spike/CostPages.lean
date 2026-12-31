module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Realized
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Felt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Volume
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Pages

/-!
# Realized bounds from PP bounds

Given a PP profile for a Point pair with specified lines acting on wires by
theta evaluations, obtain the width-(4, 4) mixed image estimate. The actual
matrix applied to the pair source lies in a Pattern span; use equivariant
entropy comparison with the PP length.

Sharp slot itself is recovered using literal intersections in the Point carpet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Catalog Script Edges ED

variable {R D V P : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] {l r : Lens V} {neg : Bool}

/-- Inputs on width-four theta functions. -/
structure PagesAPI : Prop where
  test (neg : Bool) : Nonempty (MTest neg)
  col (b : Bool) : (Edges.col b)^2 ∈ Torsion.unary 4

private lemma find_lens (api : PagesAPI) (v : V) {I : Type} [Fintype I]
    (f : I → Torsion.P → K0) (hf : ∀ i, f i ∈ Torsion.unary 4) :
    ∃ (l : Lens V) (i : I → l.Index),
      l.v = v ∧ l.double ∧ l.Valid ∧ (∀ j, l.theta (i j) = f j) := by
  let e := Fintype.equivFin I
  let l : Lens V := ⟨v, true, _, fun j => f (e.symm j)⟩
  refine ⟨l, fun j => .inr (e j), rfl, rfl, ?_, fun j => congrArg f (e.symm_apply_apply j)⟩
  rintro (_|_)
  · rename_i b
    cases b
    · exact api.col false
    · exact api.col true
  · exact hf _

private lemma pattern (api : PagesAPI) (neg : Bool) (v w : V) :
    ∃ (l r : Lens V) (m : Pattern l r),
      l.v = v ∧ r.v = w ∧ l.Valid ∧ r.Valid ∧ m.Expands neg := by
  obtain ⟨t⟩ := api.test neg
  obtain ⟨l, x, rfl, ld, hl, hx⟩ := find_lens api v (Function.uncurry t.left)
    (fun _ => t.left_mem _ _)
  obtain ⟨r, y, rfl, rd, hr, hy⟩ := find_lens api w (Function.uncurry t.right)
    (fun _ => t.right_mem _ _)
  refine ⟨l, r, ⟨t.J, Function.curry x, Function.curry y⟩, rfl, rfl, hl, hr, ld, rd, ?_⟩
  intro i j p q
  dsimp [Function.curry]
  simp_rw [hx, hy, Function.uncurry_apply_pair, t.sum_eq]
  cases i <;> cases j <;> rfl

def eval (x : Mark R) (l : Lens V) (i : l.Index) : R :=
  x.eval l.width (l.theta i)

private lemma mm_eq (x y : Mark R) {m : Pattern l r} (h : m.Expands neg) (i j) :
    ∑ k, eval x l (m.left j k) * eval y r (m.right i k) = mmActor x y neg i j := by
  simp_rw [eval, Lens.width, h.left, h.right, ite_true, ←Mark.double_apply]
  rw [←map_sum, mmActor]
  congr 1
  funext p q
  simp_rw [Finset.sum_apply, h.sum_eq]
  cases i <;> cases j <;> rfl

variable {E : Point} [Module E.R R]
variable [AddCommGroup P] [Module ℝ P]

structure Runs (H : P) (h : V → ℝ) (x : Bool → V → Mark R)
    (W : (Bool → P) → AddSubgroup R)
    (Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → R)) : Prop where
  action {p i} {l : Lens V} {z} : l.Valid → z ∈ W p →
    (fun j => eval (x i l.v) l j * z) ∈ Γ i l (p + Pi.single i (l.cost h • H))
  bound {p i} {l : Lens V} {z} : l.Valid → z ∈ Γ i l p → ∀ j, z j ∈ W p

private def two (z : R × R) : Bool → R
  | false => z.1
  | true => z.2

variable {H : P} {h : V → ℝ} {x : Bool → V → Mark R}
    {W : (Bool → P) → AddSubgroup R}
    {Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → R)}

private lemma spans {m : Pattern l r} (hrun : Runs H h x W Γ)
    (hl : l.Valid) (hr : r.Valid) (he : m.Expands neg)
    {p q : Bool → P}
    (h₁ : q false = p false + (4 * h l.v) • H)
    (h₂ : q true = p true + (4 * h r.v) • H)
    {z : R × R} (ha : z.1 ∈ W p) (hb : z.2 ∈ W p) :
    m.spans (Γ false l q) (Γ true r q)
      (two (mmFn (x false l.v) (x true r.v) neg z)) := by
  have hz (j) : two z j ∈ W p := by cases j <;> assumption
  have eq : q = p + Pi.single false (l.cost h • H) + Pi.single true (r.cost h • H) := by
    funext i
    cases i <;> simp [h₁, h₂, Lens.cost, Lens.width, he.left, he.right]
  subst q
  let u := eval (x false l.v) l
  let v := eval (x true r.v) r
  refine ⟨fun j a b => u a * v b * two z j, ?_, ?_, ?_⟩
  · intro j b
    simp_rw [mul_assoc]
    rw [add_right_comm]
    exact hrun.action hl (hrun.bound hr (hrun.action hr (hz j)) b)
  · intro j a
    simp_rw [mul_comm (u a), mul_assoc]
    exact hrun.action hr (hrun.bound hl (hrun.action hl (hz j)) a)
  · funext i
    simp_rw [Pattern.apply, u, v, ←Finset.sum_mul, mm_eq _ _ he, Fintype.sum_bool]
    cases i <;> exact add_comm _ _

omit [Division] [TorsionData] in
private lemma cost_upTo (hf : Soft E K0 R) {m : Pattern l r}
    {L : Set (l.Index → R)} {N : Set (r.Index → R)} {Z : AddSubgroup R} {b : ℝ}
    (hz : hf.felt.Nice Z) (hl : hf.felt.Good L) (hr : hf.felt.Good N)
    (hb : m.Within hf.felt.rank Z L N b)
    {s : Set (R × R)} (hs : ∀ z ∈ s, m.spans L N (two z)) :
    ∃ r : ℝ, 0 ≤ r ∧ E.h s ((Z : Set R) ×ˢ (Z : Set R)) = ENNReal.ofReal r ∧ r ≤ b := by
  let T := {y | m.upTo Z L N y}
  let B := {y : Bool → R | ∀ i : Bool, y i ∈ Z}
  have ht : Light E T := by
    change hf.felt.Good T
    unfold T
    rw [Pages.upTo K0]
    apply Carpet.Good.image
    apply Carpet.Good.kernel
    apply Carpet.bundle
    rintro ⟨_, _|_|_⟩
    · exact hz
    · exact hl
    · exact hr
  have hk : Light E B := by
    change hf.felt.Good {y | ∀ i, y i ∈ (Z : Set R)}
    rw [pi_repr K0 (fun _ => (Z : Set R))]
    exact (hf.felt.bundle (fun _ => hz)).image _
  have hi : B ⊆ T := fun y hy =>
    ⟨0, ⟨0, (fun _ _ => hl.zero_mem), (fun _ _ => hr.zero_mem),
      by funext i; simp [Pattern.apply]⟩, fun i => by simpa using hy i⟩
  have hh : E.h T B + mass E B = mass E T := by
    simpa only [←mass_module] using!
      E.h_add_length (show hk.module ≤ ht.module from hi)
  have hc : E.h T B ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (hh.symm ▸ ht.fin)).1
  have htwo : E.Equivar (two (R:=R)) := fun _ _ => funext fun i => by cases i <;> rfl
  have e : (Z : Set R) ×ˢ (Z : Set R) = two ⁻¹' B := by
    ext
    exact ⟨fun h i => by cases i; exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩
  rw [e, htwo.h_preimage]
  have hm : E.h (two '' s) B ≤ E.h T B := by
    refine E.h_mono ?_ le_rfl
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hs _ hz, fun i => by simp⟩
  refine ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hc hm)).symm,
    (ENNReal.toReal_mono hc hm).trans ?_⟩
  rw [←add_le_add_iff_right (mass E B).toReal, ←ENNReal.toReal_add hc hk.fin, hh, add_comm b]
  exact hb

variable {c : Catalog D P}

omit [Division] [TorsionData] [Module ℝ P] in
theorem arrives_felt (hf : Soft E K0 R) (hw : ∀ p, hf.felt.Nice (W p)) :
    c.Arrives hf.felt W (c.z W) := by
  classical
  have lem d p := hf.nice_iInf (A := c.sieve W d p) (by
    intro u
    unfold sieve
    generalize c.tests d u = s
    induction s using Finset.induction_on with
    | empty => simpa using hw p
    | @insert i s _ ih =>
      rw [Finset.inf_insert, inf_left_comm]
      exact ((hw _).sup (hw _)).inf ih) (c.sieve_anti W d p)
  simp_rw [←z_sieves] at lem
  exact ⟨fun _ p => (lem _ p).1, fun _ => c.z_le_sieve W _, fun _ p => (lem _ p).2⟩

theorem realized [Preorder P] (api : PagesAPI) (hf : Soft E K0 R)
    (hrun : Runs H h x W Γ) {μ : MixedRate D V} {f : ℝ}
    (good : ∀ i (l : Lens V), l.Valid → ∀ p, hf.felt.Good (Γ i l p))
    (hv : c.Volume μ hf.felt W (c.z W) Γ f) :
    c.Realized μ E H h x W f := by
  constructor
  · have he : hf.felt.size = fun A : AddSubgroup R => (E.h (A : Set R) {0}).toReal :=
      funext fun A => hf.size A
    rw [←he]
    exact hv.sharp
  intro d p q v w neg L hd h₁ h₂ hμ
  obtain ⟨l, r, m, rfl, rfl, hl, hr, he⟩ := pattern api neg v w
  have ht : c.MixTest μ d q m neg L := ⟨hd, hl, hr, he, hμ⟩
  unfold through
  apply cost_upTo hf (hv.arrives.nice hd q) (good _ _ hl _) (good _ _ hr _) (hv.mixed ht)
  rintro _ ⟨_, hz, rfl⟩
  exact spans hrun hl hr he h₁ h₂ hz.1 hz.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike

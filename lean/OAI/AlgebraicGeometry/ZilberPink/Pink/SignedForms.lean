module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PositiveForms
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealDensity

/-!
# A positive rational bilinear form with sign,
invariant along a Q-group, from a compact real form in
its image. Compare OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Repolarize for a related
rational approximation of symplectic similitude forms.
Matrix convention B gives positive H = B J (J Weil operator).
Letter j is integral weight.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PositiveForms

open scoped ComplexOrder
variable {n : Type} [Fintype n]

/-- Isometry. -/
def Paired (B A : Matrix n n ℂ) : Prop := Aᵀ * B * A = B

omit [Fintype n] in
lemma herm_cc (M : Matrix n n ℂ) : Mᴴ = (twist cc M)ᵀ := rfl

omit [Fintype n] in
lemma herm_real {M : Matrix n n ℂ} (h : twist cc M = M) : Mᴴ = Mᵀ := by rw [herm_cc,h]

lemma Paired.galois {B A : Matrix n n ℂ} (h : Paired B A) (σ) :
    Paired (twist σ B) (twist σ A) := by
  have e := congrArg (twist σ) h
  rw [twist_matrix_mul,twist_matrix_mul] at e
  exact e

def sign (j : ℤ) : ℂ := (-1) ^ j
lemma sign_mul (j) : sign j * sign j = 1 := by
  unfold sign
  rw [← mul_zpow,neg_mul_neg,one_mul,_root_.one_zpow]

variable [DecidableEq n]

/-- Correct sign and reality of a Weil operator. -/
structure WeilSquare (j : ℤ) (J : Matrix n n ℂ) : Prop where
  real : twist cc J = J
  sq : J * J = sign j • 1

/-- Polarization. Sign property is then automatic. -/
structure SignedForm (j : ℤ) (J B : Matrix n n ℂ) : Prop where
  cog : WeilSquare j J
  rat : IsRationalPoint ℚ B
  paired : Paired B J
  pos : (B * J).PosDef

variable {j : ℤ} {J B : Matrix n n ℂ}

lemma WeilSquare.herm_iff (c : WeilSquare j J) (r : twist cc B = B) (p : Paired B J) :
    (B * J).IsHermitian ↔ Bᵀ = sign j • B := by
  rw [IsHermitian, conjTranspose_mul,herm_real c.real,herm_real r]
  have e : Jᵀ * Bᵀ * J = Bᵀ := by
    simpa [mul_assoc] using congrArg transpose p
  constructor
  · intro h
    rw [← e,h,mul_assoc,c.sq,mul_smul_comm,mul_one]
  · intro h
    calc Jᵀ * Bᵀ = sign j • (Jᵀ * B) := by rw [h,mul_smul_comm]
         _ = Jᵀ * B * J * J := by rw [mul_assoc,c.sq,mul_smul_comm,mul_one]
         _ = B * J := congrArg (· * J) p

lemma SignedForm.real (f : SignedForm j J B) : twist cc B = B := f.rat cc (.rat _)

lemma SignedForm.parity (f : SignedForm j J B) : Bᵀ = sign j • B :=
  (f.cog.herm_iff f.real f.paired).mp f.pos.isHermitian

lemma SignedForm.unit (f : SignedForm j J B) : IsUnit B :=
  isUnit_of_mul_isUnit_left f.pos.isUnit

def forms (j : ℤ) (S : Set (GL n ℂ)) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {M | Mᵀ = sign j • M ∧ ∀ g ∈ S, Paired M g.val}
  zero_mem' := by simp [Paired]
  add_mem' := by
    rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
    refine ⟨by rw [transpose_add,ha,hb,smul_add],fun g hg => ?_⟩
    rw [Paired,mul_add,add_mul,pa g hg,pb g hg]
  smul_mem' := by
    rintro t a ⟨ha,pa⟩
    refine ⟨by rw [transpose_smul,ha,smul_comm],fun g hg => ?_⟩
    rw [Paired,mul_smul_comm,smul_mul_assoc,pa g hg]

variable {S : Set (GL n ℂ)}

lemma twist_pair (d : DefinedOver ℚ S) (b : ∀ g ∈ S, Paired B g.val) (σ) :
    ∀ g ∈ S, Paired (twist σ B) g.val := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := (d.image_twist (Fixes.rat σ)).ge hg
  exact (b x hx).galois σ

lemma defined_forms (j) (d : DefinedOver ℚ S) :
    DefinedOver ℚ (SetLike.coe (forms j S)) := by
  rintro σ - M ⟨p,b⟩
  refine ⟨?_, twist_pair d b σ⟩
  change twist σ Mᵀ = _
  rw [p,twist_smul,twist_complex, sign,map_zpow₀,map_neg,map_one]

lemma rationalize {J : GL n ℂ} (c : WeilSquare j J.val) (d : DefinedOver ℚ S) (hj : J ∈ S)
    (b : ∀ g ∈ S, Paired B g.val) (p : (B * J.val).PosDef) :
    ∃ M, SignedForm j J.val M ∧ ∀ g ∈ S, Paired M g.val := by
  have p' : (twist cc (B * J.val)).PosDef := by
    rw [← transpose_transpose (twist cc _), ← herm_cc, p.isHermitian.eq]
    exact p.transpose
  let T := B + twist cc B
  have pt : (T * J.val).PosDef := by
    rw [twist_matrix_mul, c.real] at p'
    rw [show T = _ + _ from rfl, add_mul]
    exact p.add p'
  have bt (g) (hg : g ∈ S) : Paired T g.val := by
    unfold Paired T
    rw [mul_add,add_mul,b g hg,twist_pair d b cc g hg]
  have r : twist cc T = T := by unfold T; rw [twist_add,twist_cc_invol,add_comm]
  have t : T ∈ forms j S := ⟨(c.herm_iff r (bt _ hj)).mp pt.isHermitian,bt⟩
  obtain ⟨M,⟨⟨m,bi⟩,q⟩,o⟩ := ((mem_closure_iff_frequently.mp
    (RealApproximation.matrix_approx _ (defined_forms _ d) t r)).and_eventually
      (((continuous_mul_const J.val).tendsto T).eventually (open_pos pt))).exists
  exact ⟨M,⟨c,q,bi _ hj,o ((c.herm_iff (q cc (.rat _)) (bi _ hj)).mpr m)⟩,bi⟩

lemma of_twisted {J : GL n ℂ} (c : WeilSquare j J.val) (d : DefinedOver ℚ S) (hj : J ∈ S)
    (K : Subgroup (GL n ℂ)) (k : IsCompact (closure (SetLike.coe K)))
    (e : ∀ g ∈ K, J * twist cc g = g * J) (h : S ⊆ zClosure (SetLike.coe K)) :
    ∃ M, SignedForm j J.val M ∧ ∀ g ∈ S, Paired M g.val := by
  obtain ⟨H,p,q⟩ := average K.topologicalClosure k
  apply rationalize c d hj (B := Hᵀ * J⁻¹.val)
  · have z : ZClosed {g : GL n ℂ | Paired (Hᵀ * J⁻¹.val) g.val} :=
      ((regular_units_val.matrix_transpose.mul regular_const).mul
        regular_units_val).zClosed_eq regular_const
    refine fun g hg => zClosure_minimal ?_ z (h hg)
    intro x hx
    have a := congrArg transpose (q x (subset_closure hx))
    rw [transpose_mul,transpose_mul,herm_cc,transpose_transpose,← mul_assoc] at a
    have eq : J⁻¹ * x = twist cc x * J⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,e x hx,mul_inv_cancel_right]
    show _ * (_ * _) * _ = _
    rw [← mul_assoc,mul_assoc,← Units.val_mul,eq,Units.val_mul,
        ← mul_assoc, show (twist cc x).val = twist cc x.val from rfl,a]
  · rw [mul_assoc,← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    exact p.transpose

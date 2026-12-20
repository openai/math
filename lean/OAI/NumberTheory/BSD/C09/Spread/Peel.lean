module
public import OAI.NumberTheory.BSD.C09.Spread.Thin
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Quaternion.SchurDet

/-!
# Reduction of the thin limit to scalar spreading

Peel off one label. Its entire fiber forms a rank-one spreading
problem with base given by the transfer for the remaining labels.
The scalar update commutes with transfer. Therefore at a positive
pivot we can go on by induction, and at a nonpositive pivot
the scalar limit is already zero. This way we also avoid treating
non-PD boundary/background regimes separately in the induction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C09.Sprinkle

open Filter Sum Function QHerm

variable {ι κ η : Type}

/-- Spread a single label with excess diagonal `k`. -/
def fan (a : ℕ) (D : QHerm ι) (p : QCol ι) (k : ℝ) (w : η → ℝ) : QHerm (ι ⊕ η) :=
  (D.aug p (k+1)).transfer (fun _ => ()) w (fun _ => (a : ℝ)⁻¹)

def mass [Fintype η] (w : η → ℝ) : ℝ := ∑ i, w i ^ 2

def g (k s : ℝ) := 1 + k*s

def zeta (k s : ℝ) := s / g k s

def sink (D : QHerm ι) (p : QCol ι) (k s : ℝ) :=
  D + (-zeta k s) • rankOne p

class ScalarLimit (N : Numerics) : Prop where
  single (N) {α : Type} {l : Filter α}
    {I J : α → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (P : ∀ i, WGraph (I i)) (D : ∀ i, QHerm (I i)) (p : ∀ i, QCol (I i))
    (k : α → ℝ) (w : ∀ i, J i → ℝ)
    {m₀ norm₀ k₀ s val : ℝ}
    (hD : Tendsto (fun i => N.M (D i)) l (𝓝 m₀))
    (hp : Tendsto (fun i => ‖p i‖) l (𝓝 norm₀))
    (hk : Tendsto k l (𝓝 k₀))
    (tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j, 0 < w i j ∧ w i j ≤ ε)
    (hs : Tendsto (fun i => mass (w i)) l (𝓝 s))
    (hpos : 0 < g k₀ s → Tendsto (fun i =>
      g (k i) (mass (w i)) ^ N.a * N.V (P i) (sink (D i) (p i) (k i) (mass (w i)))) l (𝓝 val))
    (hneg : g k₀ s ≤ 0 → val = 0) :
    Tendsto (fun i => N.V ((P i).join 0) (fan N.a (D i) (p i) (k i) (w i))) l (𝓝 val)

section Fan
variable (a : ℕ) (D : QHerm ι) (p : QCol ι) (k : ℝ) (w : η → ℝ)

theorem fan_ll (i j : ι) : fan a D p k w (inl i) (inl j) = D i j := by
  rw [fan, transfer_ll]; rfl

theorem fan_lr (i j) : fan a D p k w (inl i) (inr j) = w j • p i () := by
  rw [fan, transfer_lr]; rfl

theorem fan_rl (i j) : fan a D p k w (inr i) (inl j) = w i • star (p j ()) := by
  rw [fan, transfer_rl]; rfl

theorem fan_rr [DecidableEq η] (i j) :
    fan a D p k w (inr i) (inr j) =
      (w i * w j) • (k : ℍ) + if i = j then (((a : ℝ)⁻¹ : ℝ) : ℍ) else 0 := by
  simp [fan, transfer_rr, aug]

end Fan

variable {α : Type} {l : Filter α}

theorem tendsto_g {k s : α → ℝ} {k₀ s₀ : ℝ}
    (hk : Tendsto k l (𝓝 k₀)) (hs : Tendsto s l (𝓝 s₀)) :
    Tendsto (fun i => g (k i) (s i)) l (𝓝 (g k₀ s₀)) :=
  (hk.mul hs).const_add _

theorem tendsto_sink [Fintype ι]
    {D : α → QHerm ι} {p : α → QCol ι} {k s : α → ℝ} {D₀ p₀ k₀ s₀}
    (hD : Tendsto D l (𝓝 D₀)) (hp : Tendsto p l (𝓝 p₀))
    (hk : Tendsto k l (𝓝 k₀)) (hs : Tendsto s l (𝓝 s₀)) (hg : g k₀ s₀ ≠ 0) :
    Tendsto (fun i => sink (D i) (p i) (k i) (s i)) l (𝓝 (sink D₀ p₀ k₀ s₀)) :=
  hD.add ((hs.div (tendsto_g hk hs) hg).neg.smul ((continuous_rankOne.tendsto _).comp hp))

theorem sink_transfer (D : QHerm (ι ⊕ κ)) (p : QCol (ι ⊕ κ))
    (k s : ℝ) (f : η → κ) (w c : η → ℝ) :
    sink (D.transfer f w c) (liftCol p f w) k s =
      (sink D p k s).transfer f w c := (transfer_shift ..).symm

namespace Peel

section
variable (b : κ) (D : QHerm (ι ⊕ κ))

abbrev Rest := {j // j ≠ b}

def drop : ι ⊕ Rest b → ι ⊕ κ := Sum.map id Subtype.val

def head : Unit → κ := fun _ => b

def rest : QHerm (ι ⊕ Rest b) := D.submatrix (drop b)

def shaft : QCol (ι ⊕ Rest b) := D.off (drop b) (inr ∘ head b)

def excess : ℝ := D.diag (inr b) - 1

variable (v : κ → ℝ)

theorem rest_transfer :
    (D.transfer id v 1).submatrix (drop b) = (rest b D).transfer id (v ∘ Subtype.val) 1 := by
  classical
  ext (i|i) (j|j) : 2 <;>
    simp [rest, drop, transfer_ll, transfer_lr, transfer_rl, transfer_rr, Subtype.val_inj]

theorem shaft_transfer :
    (D.transfer id v 1).off (drop b) (inr ∘ head b) =
      v b • liftCol (shaft b D) id (v ∘ Subtype.val) := by
  classical
  ext (i|i) j : 1
  · simp [drop, head, shaft, liftCol, transfer_lr]
  · simp [drop, head, shaft, liftCol, transfer_rr, i.property, smul_smul, mul_comm]

theorem scalar_transfer :
    (D.transfer id v 1).submatrix (inr ∘ head b) =
      scalar (g (excess b D) (v b ^ 2)) := by
  refine (eq_scalar _).trans ?_
  rw [diag_submatrix, comp_apply, comp_apply, transfer_diag_r]
  simp [head, g, excess, mul_comm, add_comm]

def lower (s : ℝ) : QHerm (ι ⊕ Rest b) :=
  sink (rest b D) (shaft b D) (excess b D) s

theorem schur_transfer :
    (D.transfer id v 1).schur (inr ∘ head b) (drop b) =
      (lower b D (v b ^ 2)).transfer id (v ∘ Subtype.val) 1 := by
  rw [schur_eq, rest_transfer, shaft_transfer, scalar_transfer,
    inv_scalar, cong_scalar, rankOne_smul, smul_smul,
    lower, ← sink_transfer, sink, zeta, div_eq_inv_mul, neg_smul]
  rfl

theorem bijective :
    Bijective (Sum.elim (head b) (Subtype.val : Rest b → κ)) := by
  constructor
  · exact Sum.elim_injective.mpr ⟨injective_of_subsingleton _, Subtype.val_injective,
      fun _ x => x.property.symm⟩
  · intro x
    by_cases hx : x = b
    · exact ⟨inl (), hx.symm⟩
    · exact ⟨inr ⟨x,hx⟩,rfl⟩

variable [Fintype ι] [Fintype κ] [DecidableEq κ]
variable (N : Numerics) (P : WGraph ι)

theorem mixed_pos (h : 0 < g (excess b D) (v b ^ 2)) :
    N.mixedV P (D.transfer id v 1) =
      g (excess b D) (v b ^ 2) ^ N.a *
        N.mixedV P ((lower b D (v b ^ 2)).transfer id (v ∘ Subtype.val) 1) := by
  rw [N.mixedV_schur P (bijective b), scalar_transfer, det_scalar,
    abs_of_pos h, ← schur_transfer]
  · rfl
  · rwa [scalar_transfer, scalar_pd]

omit [DecidableEq κ] in
theorem mixed_neg (h : g (excess b D) (v b ^ 2) ≤ 0) :
    N.mixedV P (D.transfer id v 1) = 0 := by
  refine N.mixedV_of_not_PD P (fun hp => h.not_gt ?_)
  have hx := hp.submatrix (f := head b) (injective_of_subsingleton _)
  rwa [submatrix_submatrix, scalar_transfer, scalar_pd] at hx

end

section Split

variable (b : κ) (f : η → κ)

abbrev Fiber := {x // f x = b}
abbrev Outside := {x // f x ≠ b}

def perm : (ι ⊕ Outside b f) ⊕ Fiber b f → ι ⊕ η :=
  Sum.elim (Sum.map id Subtype.val) (inr ∘ Subtype.val)

theorem perm_bijective : Bijective (perm (ι := ι) b f) := by
  constructor
  · refine Sum.elim_injective.mpr ⟨injective_id.sumMap Subtype.val_injective,
      inr_injective.comp Subtype.val_injective, ?_⟩
    rintro (x|x) y
    · simp
    · exact fun h => x.property ((congrArg f (inr_injective h)).trans y.property)
  · rintro (x|x)
    · exact ⟨inl (inl x),rfl⟩
    by_cases hx : f x = b
    · exact ⟨inr ⟨x,hx⟩,rfl⟩
    · exact ⟨inl (inr ⟨x,hx⟩),rfl⟩

abbrev restLabel : Outside b f → Rest b := restr (· ≠ b) f

variable (a : ℕ) (w : η → ℝ) (D : QHerm (ι ⊕ κ))

def base : QHerm (ι ⊕ Outside b f) :=
  (rest b D).transfer (restLabel b f) (w ∘ Subtype.val) (fun _ => (a : ℝ)⁻¹)

def spoke : QCol (ι ⊕ Outside b f) :=
  liftCol (shaft b D) (restLabel b f) (w ∘ Subtype.val)

theorem sink_base (s : ℝ) :
    sink (base b f a w D) (spoke b f w D) (excess b D) s =
      (lower b D s).transfer (restLabel b f) (w ∘ Subtype.val) (fun _ => (a : ℝ)⁻¹) :=
  sink_transfer ..

theorem base_eq :
    base b f a w D = (D.transfer f w (fun _ => (a : ℝ)⁻¹)).submatrix
      (Sum.map id Subtype.val) := by
  rw [base, rest, drop, transfer_submatrix _ _ _ _ Subtype.val_injective,
    submatrix_transfer _ _ _ _ _ Subtype.val_injective, Sum.map_id_id, submatrix_id]
  rw [Sum.map_id_id, submatrix_id]
  rfl

private theorem offdiag (i : ι ⊕ Outside b f) (j : Fiber b f) :
    D.transfer f w (fun _ => (a : ℝ)⁻¹) (Sum.map id Subtype.val i) (inr j.val) =
      w j.val • spoke b f w D i () := by
  classical
  rcases i with i|i
  · simp [transfer_lr, j.property, spoke, liftCol, shaft, head, drop]
  · have h : i.val ≠ j.val := fun e => i.property (e ▸ j.property)
    simp [transfer_rr, j.property, i.property, h, spoke, liftCol, shaft, head, drop,
      restLabel, restr, smul_smul, mul_comm]

theorem split :
    (D.transfer f w (fun _ => (a : ℝ)⁻¹)).submatrix (perm b f) =
      fan a (base b f a w D) (spoke b f w D) (excess b D) (w ∘ Subtype.val) := by
  classical
  ext (i|i) (j|j) : 2
  · rw [fan_ll, base_eq]; rfl
  · rw [fan_lr]; exact offdiag b f a w D i j
  · rw [fan_rl, ← star_apply]
    refine (congrArg star (offdiag b f a w D j i)).trans ?_
    simp
  · rw [fan_rr]
    simp [perm, transfer_rr, i.property, j.property, excess, Subtype.val_inj]

variable [Fintype ι] [Fintype η] [DecidableEq κ]

theorem V_split (N : Numerics) [N.CenterBasic] (P : WGraph ι) :
    N.V (P.join 0) (D.transfer f w (fun _ => (N.a : ℝ)⁻¹)) =
      N.V ((P.join 0).join 0)
        (fan N.a (base b f N.a w D) (spoke b f w D) (excess b D)
          (w ∘ (Subtype.val : Fiber b f → η))) := by
  rw [← split]
  have e : (P.join 0).join 0 = (P.join 0).sub (perm b f) :=
    Edges.ext (by rintro ((i|i)|i) ((j|j)|j) <;> rfl)
  rw [e]
  exact (N.V_reindex _ _ (Equiv.ofBijective _ (perm_bijective b f))).symm

end Split

section Induction

variable [Fintype ι] [Fintype κ]

def Convergence (N : Numerics) (P : WGraph ι) (l : Filter α)
    (κ : Type) [Fintype κ] : Prop :=
  ∀ {η : α → Type} [∀ i, Fintype (η i)]
    {f : ∀ i, η i → κ} {w : ∀ i, η i → ℝ} {v : κ → ℝ},
    Thin l f w v →
    ∀ {D : α → QHerm (ι ⊕ κ)} {D₀}, Tendsto D l (𝓝 D₀) →
    Tendsto (fun i => N.V (P.join 0) ((D i).transfer (f i) (w i) (fun _ => (N.a : ℝ)⁻¹)))
      l (𝓝 (N.mixedV P (D₀.transfer id v 1)))

variable (N : Numerics) [N.CenterBasic] (P : WGraph ι)

theorem empty [IsEmpty κ] : Convergence N P l κ := by
  intro η inst f w v _ D D₀ hD
  have e : (D₀.transfer id v 1).submatrix inl = D₀.submatrix inl :=
    QHerm.ext (Matrix.ext (transfer_ll D₀ id v 1))
  rw [N.mixedV_empty, e]
  refine (((N.V_continuous P).tendsto _).comp
    (((continuous_submatrix inl).tendsto _).comp hD)).congr (fun i => ?_)
  have hb : Bijective (inl : ι → ι ⊕ η i) :=
    ⟨inl_injective, by rintro (x|x); exact ⟨x,rfl⟩; exact isEmptyElim (f i x)⟩
  refine Eq.trans ?_ (N.V_reindex _ _ (Equiv.ofBijective _ hb))
  dsimp only [comp_apply]
  congr 1
  exact (QHerm.ext (Matrix.ext (transfer_ll (D i) (f i) (w i) _))).symm

variable [ScalarLimit N]

theorem reduce [DecidableEq κ] (b : κ)
    (h : Convergence N P l (Rest b)) : Convergence N P l κ := by
  intro η inst f w v thin D D₀ hD
  have thin' := thin.restrict (· ≠ b)
  have hr : Tendsto (fun i => rest b (D i)) l (𝓝 (rest b D₀)) :=
    ((continuous_submatrix (drop b)).tendsto _).comp hD
  have hp : Tendsto (fun i => shaft b (D i)) l (𝓝 (shaft b D₀)) :=
    ((continuous_off (drop b) (inr ∘ head b)).tendsto _).comp hD
  have hk : Tendsto (fun i => excess b (D i)) l (𝓝 (excess b D₀)) :=
    (tendsto_pi_nhds.mp ((QHerm.continuous_diag.tendsto _).comp hD) (inr b)).sub_const _
  let u (i : α) : Fiber b (f i) → ℝ := w i ∘ Subtype.val
  have hs : Tendsto (fun i => mass (u i)) l (𝓝 (v b ^ 2)) := thin.fiber_mass b
  simp_rw [V_split b]
  refine ScalarLimit.single N
    (fun i => P.join 0)
    (fun i => base b (f i) N.a (w i) (D i))
    (fun i => spoke b (f i) (w i) (D i))
    (fun i => excess b (D i)) u
    (thin'.envelope N hr) (thin'.norm hp) hk ?_ hs ?_ (fun hn => mixed_neg b D₀ v N P hn)
  · exact fun ε hε => (thin.tiny ε hε).mono (fun _ e x => e x.val)
  · intro hg
    rw [mixed_pos b D₀ v N P hg]
    simp_rw [sink_base]
    refine ((tendsto_g hk hs).pow N.a).mul ?_
    exact h thin' (tendsto_sink hr hp hk hs hg.ne')

theorem converge : Convergence N P l κ := by
  classical
  induction h : Fintype.card κ using Nat.strong_induction_on generalizing κ with
  | h n ih =>
    rcases isEmpty_or_nonempty κ with hκ|hκ
    · exact empty N P
    obtain ⟨b⟩ := hκ
    apply reduce N P b
    have : Fintype.card (Rest b) < n := by
      rw [← h]
      exact Fintype.card_subtype_lt (x := b) (fun h => h rfl)
    exact @ih _ this (Rest b) _ rfl

end Induction

end Peel

theorem thinLimit (N : Numerics) [N.CenterBasic] [ScalarLimit N] : ThinLimit N where
  tendsto P := fun thin _ _ hD => Peel.converge N P thin hD

end OAI.NumberTheory.BSD.C09.Sprinkle

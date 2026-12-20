module
public import OAI.NumberTheory.HeckeWeil.EN.Geometry
public import OAI.NumberTheory.HeckeWeil.AR.Axial

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.CAT AR
open scoped unitInterval

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

namespace Gate
variable (g : Gate A B) (h : Gate B C) (x x' : G A) (y : G B) (t : ℝ)

lemma ext {g h : Gate A B} (he : ∀ i a, g i a = h i a) : g = h :=
  funext fun i => Equiv.ext (he i)

@[simp] lemma act_refl : (refl A).act x = x := G.on_refl x

@[simp] lemma act_trans : (g.trans h).act x = h.act (g.act x) := G.on_trans ..

@[simp] lemma dist_act : dist (g.act x) (g.act x') = dist x x' := G.dist_on ..

lemma isometry_act : Isometry (g.act (G := G)) := Isometry.of_dist_eq g.dist_act

@[fun_prop] lemma continuous_act : Continuous (g.act (G := G)) := g.isometry_act.continuous

lemma act_injective : Function.Injective (g.act (G := G)) := g.isometry_act.injective

@[simp] lemma act_inj : g.act x = g.act x' ↔ x = x' := g.act_injective.eq_iff

@[simp] lemma symm_act_act : g.symm.act (g.act x) = x := by
  rw [← act_trans, show g.trans g.symm = refl A from ext (by simp), act_refl]

@[simp] lemma symm_symm : g.symm.symm = g := rfl

@[simp] lemma act_symm_act : g.act (g.symm.act y) = y := g.symm.symm_act_act _

lemma act_eq_iff : g.act x = y ↔ x = g.symm.act y := by
  rw [← g.act_inj x (g.symm.act y), act_symm_act]

lemma dist_act_eq : dist (g.act x) y = dist x (g.symm.act y) := by
  rw [← g.dist_act x, act_symm_act]

@[simp] lemma act_anchor : g.act (anch G A t) = anchor t := G.on_anchor ..

@[simp] lemma act_zero : g.act (0 : G A) = 0 := by
  simpa only [anch, anchor_zero] using g.act_anchor (G := G) 0

@[simp] lemma size_act : size (g.act x) = size x := by simp [size, dist_act_eq]

@[simp] lemma pair_act : pair (g.act x) (g.act x') = pair x x' := by simp [pair]

@[simp] lemma len_act : len (g.act x) = len x := by
  simpa using g.pair_act x (anchor 1)

lemma act_shift : g.act (shift x t) = shift (g.act x) t := by
  apply pair_ext
  intro y
  rw [← g.act_symm_act y, pair_act, pair_shift_left, pair_shift_left, pair_act, g.len_act]

lemma act_chord (r : I) : g.act (chord x x' r) = chord (g.act x) (g.act x') r :=
  g.isometry_act.map_chord ..

lemma act_halfChord : g.act (halfChord x x') = halfChord (g.act x) (g.act x') :=
  g.act_chord ..

lemma act_dil [Conical G] : g.act (dil t x) = dil t (g.act x) := by
  rcases le_total t 0 with ht | ht
  · simp [dil_nonpos ht]
  apply pair_ext
  intro y
  rw [← g.act_symm_act y, pair_act, pair_dil_left ht, pair_dil_left ht, pair_act]

lemma act_cadd [Conical G] :
    g.act (cadd x x') = cadd (g.act x) (g.act x') := by
  rw [cadd, cadd, act_dil, act_halfChord]

end Gate

section
variable (x x' : G A) (y y' : G B)

lemma dist_sq_tensor :
    dist (x ⊗ₑ y) (x' ⊗ₑ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := G.dist_cross ..

lemma dist_tensor_le :
    dist (x ⊗ₑ y) (x' ⊗ₑ y') ≤ dist x x' + dist y y' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_sq_tensor, add_sq]
  have : 0 ≤ 2 * dist x x' * dist y y' := by positivity
  linarith

lemma lipschitz_tensor :
    LipschitzWith 2 (Function.uncurry tensor : (G A × G B) → _) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨x', y'⟩
  refine (dist_tensor_le ..).trans ?_
  push_cast
  rw [Prod.dist_eq, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma dist_left_le :
    dist x x' ≤ dist (x ⊗ₑ y) (x' ⊗ₑ y') := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_tensor]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma dist_right_le :
    dist y y' ≤ dist (x ⊗ₑ y) (x' ⊗ₑ y') := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_tensor]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma antilipschitz_tensor :
    AntilipschitzWith 1 (Function.uncurry tensor : (G A × G B) → _) := by
  apply AntilipschitzWith.of_le_mul_dist
  rintro ⟨x, y⟩ ⟨x', y'⟩
  push_cast
  rw [one_mul, Prod.dist_eq]
  exact max_le (dist_left_le ..) (dist_right_le ..)

lemma closedEmbedding_tensor :
    Topology.IsClosedEmbedding (Function.uncurry tensor : (G A × G B) → _) :=
  antilipschitz_tensor.isClosedEmbedding lipschitz_tensor.uniformContinuous

@[simp] lemma tensor_inj :
    x ⊗ₑ y = x' ⊗ₑ y' ↔ x = x' ∧ y = y' :=
  (closedEmbedding_tensor.injective.eq_iff (a := (x, y)) (b := (x', y'))).trans (by simp)

@[simp] lemma dist_tensor_left : dist (x ⊗ₑ y) (x' ⊗ₑ y) = dist x x' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_tensor]

@[simp] lemma dist_tensor_right : dist (x ⊗ₑ y) (x ⊗ₑ y') = dist y y' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_tensor]

@[simp] lemma tensor_anchor (t : ℝ) :
    anch G A t ⊗ₑ anch G B t = anchor t := G.cross_anchor ..

@[simp] lemma tensor_zero :
    (0 : G A) ⊗ₑ (0 : G B) = 0 := by
  simpa only [anch, anchor_zero] using tensor_anchor (G := G) (A := A) (B := B) 0

lemma size_sq_tensor :
    size (x ⊗ₑ y) ^ 2 = size x ^ 2 + size y ^ 2 := by
  rw [size, ← tensor_zero, dist_sq_tensor]; rfl

@[simp] lemma pair_tensor :
    pair (x ⊗ₑ y) (x' ⊗ₑ y') = pair x x' + pair y y' := by
  simp only [pair, dist_sq_tensor, size_sq_tensor]; ring

@[simp] lemma len_tensor : len (x ⊗ₑ y) = len x + len y := by
  simpa using pair_tensor x (anchor 1) y (anchor 1)

lemma shift_tensor (t : ℝ) : shift (x ⊗ₑ y) t = shift x t ⊗ₑ shift y t := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_shift, dist_sq_tensor, dist_sq_shift_right, dist_sq_shift_right]
  simp only [len_tensor, dist_self, len_shift, G.rate_eq, Reg.rate_prod]
  ring

lemma chord_tensor (r : I) :
    chord (x ⊗ₑ y) (x' ⊗ₑ y') r = chord x x' r ⊗ₑ chord y y' r := by
  have h := unitInterval.nonneg r
  have := unitInterval.one_minus_nonneg r
  symm
  apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [dist_sq_tensor, mul_pow, dist_sq_tensor]
  · rw [dist_chord_left, dist_chord_left]; exact le_of_eq (by ring)
  · rw [dist_chord_right, dist_chord_right]; exact le_of_eq (by ring)

lemma halfChord_tensor :
    halfChord (x ⊗ₑ y) (x' ⊗ₑ y') = halfChord x x' ⊗ₑ halfChord y y' :=
  chord_tensor ..

lemma dil_tensor [Conical G] (t : ℝ) :
    dil t (x ⊗ₑ y) = dil t x ⊗ₑ dil t y := by
  rcases le_total t 0 with ht | ht
  · simp [dil_nonpos ht]
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have P : pair (dil t (x ⊗ₑ y)) (dil t x ⊗ₑ dil t y) =
      t * (t * size x ^ 2 + t * size y ^ 2) := by
    simp [pair_dil_left ht, pair_dil_right ht]
  rw [pair, size_dil ht, mul_pow, size_sq_tensor, size_sq_tensor, size_dil ht, size_dil ht] at P
  linarith

lemma cadd_tensor [Conical G] :
    cadd (x ⊗ₑ y) (x' ⊗ₑ y') = cadd x x' ⊗ₑ cadd y y' := by
  rw [cadd, halfChord_tensor, dil_tensor]; rfl

end

@[fun_prop] lemma continuous_tensor :
    Continuous (fun p : G A × G B => p.1 ⊗ₑ p.2) :=
  lipschitz_tensor.continuous

lemma tendsto_tensor {ι : Type*} {l : Filter ι}
    {x : ι → G A} {y : ι → G B} {a : G A} {b : G B}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => x i ⊗ₑ y i) l (𝓝 (a ⊗ₑ b)) :=
  tendsto_op tensor continuous_tensor hx hy

@[fun_prop] lemma continuous_tensor_comp {ι : Type*} [TopologicalSpace ι]
    {x : ι → G A} {y : ι → G B}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => x i ⊗ₑ y i) :=
  continuous_op tensor continuous_tensor hx hy

namespace Gate
variable (x : G A) (y : G B) (z : G C) (w : G D)

@[simp] lemma act_prod (g : Gate A C) (h : Gate B D) :
    (g.prod h).act (x ⊗ₑ y) = g.act x ⊗ₑ h.act y := G.on_prod ..

@[simp] lemma act_swap : (swap A B).act (x ⊗ₑ y) = y ⊗ₑ x := G.on_swap ..

@[simp] lemma act_assoc :
    (assoc A B C).act ((x ⊗ₑ y) ⊗ₑ z) = x ⊗ₑ y ⊗ₑ z := G.on_assoc ..

@[simp] lemma act_assoc_symm :
    (assoc A B C).symm.act (x ⊗ₑ y ⊗ₑ z) = (x ⊗ₑ y) ⊗ₑ z := by
  rw [← act_assoc, symm_act_act]

/-- Swap the last two slots (association to the left). -/
def last (A B C : Reg s) :
    Gate ((A ×ₑ B) ×ₑ C) ((A ×ₑ C) ×ₑ B) :=
  ((assoc A B C).trans ((refl _).prod (swap _ _))).trans (assoc _ _ _).symm

/-- Swap the first two slots (association to the right). -/
def first (A B C : Reg s) :
    Gate (A ×ₑ B ×ₑ C) (B ×ₑ A ×ₑ C) :=
  ((assoc A B C).symm.trans ((swap _ _).prod (refl _))).trans (assoc _ _ _)

@[simp] lemma last_apply (i) (p) :
    last A B C i p = ((p.1.1, p.2), p.1.2) := rfl

@[simp] lemma first_apply (i) (p) :
    first A B C i p = (p.2.1, p.1, p.2.2) := rfl

@[simp] lemma act_last :
    (last A B C).act ((x ⊗ₑ y) ⊗ₑ z) = (x ⊗ₑ z) ⊗ₑ y := by simp [last]

@[simp] lemma act_first :
    (first A B C).act (x ⊗ₑ y ⊗ₑ z) = y ⊗ₑ x ⊗ₑ z := by simp [first]

@[simp] lemma act_inter :
    (inter A B C D).act ((x ⊗ₑ y) ⊗ₑ z ⊗ₑ w) = (x ⊗ₑ z) ⊗ₑ y ⊗ₑ w := by
  change ((((assoc A B _).trans ((refl _).prod (first B C D))).trans
    (assoc _ _ _).symm).act _) = _
  rw [act_trans, act_trans, act_assoc, act_prod, act_refl, act_first, act_assoc_symm]

@[simp] lemma symm_last : (last A B C).symm = last A C B := rfl
@[simp] lemma symm_first : (first A B C).symm = first B A C := rfl
@[simp] lemma symm_inter : (inter A B C D).symm = inter A C B D := rfl
@[simp] lemma symm_swap : (swap A B).symm = swap B A := rfl
@[simp] lemma symm_refl : (refl A).symm = refl A := rfl

lemma symm_prod (g : Gate A C) (h : Gate B D) :
    (g.prod h).symm = g.symm.prod h.symm := rfl

lemma symm_trans (g : Gate A B) (h : Gate B C) :
    (g.trans h).symm = h.symm.trans g.symm := rfl

instance : Subsingleton (G (Reg.unit s)) where
  allEq x y := by
    have h := act_swap x y
    rw [show swap _ _ = refl _ from rfl, act_refl, tensor_inj] at h
    exact h.1

@[simp] lemma act_runit (u : G (Reg.unit s)) :
    (runit A).act (x ⊗ₑ u) = x := by
  obtain rfl : u = 0 := Subsingleton.elim _ _
  let I' := Reg.unit s
  have h : (runit A).prod (refl I') =
      (assoc A I' I').trans ((refl A).prod (runit I')) := rfl
  have e := congrArg (fun g => g.act ((x ⊗ₑ 0) ⊗ₑ 0)) h
  simpa [I'] using e

@[simp] lemma act_runit_symm :
    (runit A).symm.act x = x ⊗ₑ 0 := by
  rw [act_eq_iff, symm_symm, act_runit]

end Gate

end OAI.NumberTheory.HeckeWeil.Ent

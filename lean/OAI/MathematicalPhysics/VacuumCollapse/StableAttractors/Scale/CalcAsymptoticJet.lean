module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcAsymptotic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Asymptotic scalar jets

At a point (sequence), fields differentiable and moderate through each
order have jets in the asymptotic scalar field. Thus negligible errors
in identities, provided they persist to all derivative orders, become
exact algebraic identities in this differential ring. Isotropic symbol
estimates (`JBd`) remain meaningful for the resulting jets.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open Filter Topology

abbrev J (K : Scale) (ι R : Type) [NormedField R] := Jet ι (K.A R)

variable {E R ι : Type} {K : Scale} [NormedField R]

/-- Symbol bounds on an asymptotic jet (cost exponent `d`, size exponent `b`). -/
def JBd (d b : ℝ) (j : K.J ι R) : Prop :=
  ∀ w, A.Bd (b + w.length * d) (j.coeff w)

section HasJet
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [NormedAlgebra ℝ R]

def jet (K : Scale) (x : ℋ E) (f : ℋ (E → R)) : K.J ι R where
  coeff w := K.asc ((jetAt f x).coeff w)
  perm h := asc_congr (Ev.all ((jetAt f x).perm h))

/-- Jet of a field at a hyperpoint; includes regularity and moderateness
(each derivative bounded by some power). -/
structure HasJet (K : Scale) (x : ℋ E) (f : ℋ (E → R)) (j : K.J ι R) : Prop where
  uc : UCAt ⊤ f x
  modt (w : List ι) : K.Modt (pds w f x)
  asc (w : List ι) : K.asc (pds w f x) = j.coeff w

variable {x : ℋ E} {f g : ℋ (E → R)} {j l : K.J ι R}

theorem jet_coeff (hf : UCAt ⊤ f x) (w : List ι) :
    (K.jet x f).coeff w = K.asc (pds w f x) :=
  asc_congr ((hf w.length le_top).mono fun h => (h.matchesJet.eq w le_rfl).symm)

theorem hasJet (K : Scale) (hf : UCAt ⊤ f x) (h : ∀ w : List ι, K.Modt (pds w f x)) :
    K.HasJet x f (K.jet x f) :=
  ⟨hf, h, fun w => (jet_coeff hf w).symm⟩

end HasJet

private theorem tail_lt {u v w : List ι} (hp : (u ++ v).Perm w) (hn : v ≠ []) :
    u.length < w.length := by
  rw [← hp.length_eq, List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hn)

/-- A moderate representative of a scalar. -/
def ModelsAsc (a : ℋ R) (z : K.A R) : Prop := K.Modt a ∧ K.asc a = z

namespace ModelsAsc
variable {a b : ℋ R} {z w : K.A R}

theorem zero : ModelsAsc 0 (0 : K.A R) := ⟨Negl.zero.modt, K.asc_zero⟩

theorem congr (ha : ModelsAsc a z) (h : Ev (b = a)) : ModelsAsc b z :=
  ⟨ha.1.congr (h.mono fun hi => hi.symm), (asc_congr h).trans ha.2⟩

theorem add (ha : ModelsAsc a z) (hb : ModelsAsc b w) : ModelsAsc (a+b) (z+w) :=
  ⟨ha.1.add hb.1, by rw [asc_add ha.1 hb.1, ha.2, hb.2]⟩

theorem neg (ha : ModelsAsc a z) : ModelsAsc (-a) (-z) :=
  ⟨ha.1.neg, by rw [asc_neg ha.1, ha.2]⟩

theorem mul (ha : ModelsAsc a z) (hb : ModelsAsc b w) : ModelsAsc (a*b) (z*w) :=
  ⟨ha.1.mul hb.1, by rw [asc_mul ha.1 hb.1, ha.2, hb.2]⟩

theorem list (s : List ι) {a : ℋ (ι → R)} {z : ι → K.A R}
    (h : ∀ i ∈ s, ModelsAsc (a i) (z i)) : ModelsAsc (s.map a).sum (s.map z).sum := by
  induction s with
  | nil => exact zero
  | cons i s ih => exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem sum (s : Finset ι) {a : ℋ (ι → R)} {z : ι → K.A R}
    (h : ∀ i ∈ s, ModelsAsc (a i) (z i)) : ModelsAsc (∑ i ∈ s, a i) (∑ i ∈ s, z i) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact sum_induction₂ _ add zero h

end ModelsAsc

section Algebra
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [NormedAlgebra ℝ R]
  {x : ℋ E} {f g : ℋ (E → R)} {j l : K.J ι R}

namespace HasJet

theorem eq (hf : K.HasJet x f j) : K.jet x f = j :=
  Jet.ext fun w => (jet_coeff hf.uc w).trans (hf.asc w)

theorem unique (hf : K.HasJet x f j) (hg : K.HasJet x f l) : j = l :=
  hf.eq.symm.trans hg.eq

theorem val (hf : K.HasJet x f j) : K.asc (f x) = j.coeff [] := hf.asc []

theorem of_models (hf : UCAt ⊤ f x)
    (h : ∀ w, ModelsAsc (pds w f x) (j.coeff w)) : K.HasJet x f j :=
  ⟨hf, fun w => (h w).1, fun w => (h w).2⟩

theorem models (hf : K.HasJet x f j) (w : List ι) :
    ModelsAsc (pds w f x) (j.coeff w) := ⟨hf.modt w, hf.asc w⟩

theorem congr (hf : K.HasJet x f j) (h : Ev (g =ᶠ[𝓝 x] f)) : K.HasJet x g j :=
  of_models (hf.uc.congr h) fun w =>
    (hf.models w).congr (h.mono fun hi => pds_congr w hi)

theorem pd (hf : K.HasJet x f j) (i : ι) : K.HasJet x (pd i f) (j.diff i) :=
  of_models (hf.uc.pd i le_top) fun w => by simp_rw [← pds_snoc]; exact hf.models _

theorem neg (hf : K.HasJet x f j) : K.HasJet x (fun y => -f y) (-j) :=
  of_models hf.uc.neg fun w => (hf.models w).neg.congr (Ev.all (pds_neg ..))

theorem add (hf : K.HasJet x f j) (hg : K.HasJet x g l) :
    K.HasJet x (fun y => f y + g y) (j+l) :=
  of_models (hf.uc.add hg.uc) fun w =>
    ((hf.models w).add (hg.models w)).congr <|
      ((hf.uc _ le_top).and (hg.uc _ le_top)).mono fun h => pds_add w h.1 h.2

theorem sub (hf : K.HasJet x f j) (hg : K.HasJet x g l) :
    K.HasJet x (fun y => f y - g y) (j-l) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : K.HasJet x f j) (hg : K.HasJet x g l) :
    K.HasJet x (fun y => f y * g y) (j*l) := by
  refine of_models (hf.uc.bilinear hg.uc (.mul ℝ R)) fun w => ?_
  rw [Jet.coeff_mul]
  refine ModelsAsc.congr ?_ (((hf.uc _ le_top).and (hg.uc _ le_top)).mono fun h =>
    pds_mul w h.1 h.2)
  exact ModelsAsc.list _ fun _ _ => (hf.models _).mul (hg.models _)

theorem const {a : ℋ R} (ha : K.Modt a) :
    K.HasJet x (fun _ => a) (Jet.const (K.asc a)) := by
  refine of_models (UCAt.const _) fun w => ?_
  by_cases he : w = []
  · subst w; exact ⟨ha, rfl⟩
  · rw [Jet.coeff_const_ne _ he]
    exact ModelsAsc.zero.congr (Ev.all (pds_const_of_ne_nil w he _))

theorem fixed (a : R) : K.HasJet x (fun _ => a) (Jet.const (A.const a)) :=
  const (K.const_bd a).modt

theorem zero : K.HasJet x (fun _ => (0 : R)) 0 := by
  simpa [Jet.const_zero] using! fixed (0 : R)

theorem one : K.HasJet x (fun _ => (1 : R)) 1 := by
  simpa only [map_one] using! fixed (1 : R)

theorem rat [CharZero R] (q : ℚ) :
    K.HasJet x (fun _ => algebraMap ℚ R q) (algebraMap ℚ _ q) := by
  simpa only [map_ratCast] using! fixed (q : R)

theorem pow (hf : K.HasJet x f j) (n : ℕ) :
    K.HasJet x (fun y => f y ^ n) (j ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

theorem sum {κ : Type} (s : Finset κ) {f : ℋ (κ → E → R)} {j : κ → K.J ι R}
    (hf : ∀ i ∈ s, K.HasJet x (f i) (j i)) :
    K.HasJet x (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, j i) := /-impl-/ by
  rw [← sum_fn₂]
  exact sum_induction₂ _ add zero hf

theorem map {S : Type} [NormedField S] [NormedAlgebra ℝ S]
    (hf : K.HasJet x f j) (φ : R →ₐ[ℝ] S) (hφ : ∀ r, ‖φ r‖ = ‖r‖)
    {ψ : K.A R →+* K.A S} (hψ : ∀ a : ℋ R, K.Modt a → K.asc (φ a) = ψ (K.asc a)) :
    K.HasJet x (fun y => φ (f y)) (Jet.mapRing ψ j) := by
  let I : R →ₗᵢ[ℝ] S := ⟨φ.toLinearMap, hφ⟩
  let L := I.toContinuousLinearMap
  refine of_models (hf.uc.clm L) fun w => ?_
  refine ModelsAsc.congr ?_ ((hf.uc w.length le_top).mono fun h => pds_clm L w h)
  rw [Jet.coeff_mapRing, ← hf.asc w]
  refine ⟨?_, hψ _ (hf.modt w)⟩
  obtain ⟨b, hb⟩ := hf.modt w
  exact (Bd.of_norm (hb.norm.congr (Ev.all (hφ _).symm))).modt

theorem ofReal {f : ℋ (E → ℝ)} {j : K.J ι ℝ} (hf : K.HasJet x f j) :
    K.HasJet x (fun y => (f y : ℂ)) (Jet.mapRing A.ofReal j) :=
  hf.map (Algebra.ofId ℝ ℂ) Complex.norm_real (fun _ => asc_ofReal)

theorem conj {f : ℋ (E → ℂ)} {j : K.J ι ℂ} (hf : K.HasJet x f j) :
    K.HasJet x (fun y => (starRingEnd ℂ) (f y)) (Jet.mapRing A.conj j) :=
  hf.map Complex.conjAe.toAlgHom Complex.norm_conj (fun _ => asc_conj)

theorem zero_iff (hf : UCAt ⊤ f x) :
    K.HasJet x f 0 ↔ ∀ w : List ι, K.Negl (pds w f x) :=
  ⟨fun h w => (asc_eq_zero (h.modt w)).mp (h.asc w),
    fun h => ⟨hf, fun w => (h w).modt, fun w => (asc_eq_zero (h w).modt).mpr (h w)⟩⟩

theorem isUnit_iff (hf : K.HasJet x f j) : IsUnit j ↔ ¬ K.Negl (f x) := by
  rw [Jet.isUnit_iff, ← hf.val, isUnit_iff_ne_zero, Ne]
  exact not_congr (asc_eq_zero (hf.modt []))

omit [NormedAlgebra ℝ R] in
private theorem list_modt (s : List ι) {a : ℋ (ι → R)}
    (h : ∀ i ∈ s, K.Modt (a i)) : K.Modt (s.map a).sum := by
  induction s with
  | nil => exact Negl.zero.modt
  | cons i s ih => exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem cancel (hf : K.HasJet x f j) (hu : IsUnit j)
    (hg : UCAt ⊤ g x) (h : K.HasJet x (fun y => g y * f y) (l*j)) :
    K.HasJet x g l := by
  obtain ⟨_, hlow⟩ := not_negl_iff.mp (hf.isUnit_iff.mp hu)
  have hm (w : List ι) : K.Modt (pds w g x) := by
    induction w using (measure List.length).wf.induction with
    | h w ih =>
      have ht : K.Modt ((splits w).tail.map
          (fun p => pds p.1 g x * pds p.2 f x)).sum := by
        refine list_modt _ fun p hp => ?_
        obtain ⟨hp, hn⟩ := splits_tail hp
        exact (ih _ (tail_lt hp hn)).mul (hf.modt p.2)
      refine (((h.modt w).sub ht).mul hlow.inv.modt).congr ?_
      evt [hf.uc w.length le_top, hg w.length le_top, hlow.ne_zero] with hf hg hn
      rw [pds_mul w hg hf]
      conv_lhs => lhs; lhs; rw [splits_head w, List.map_cons, List.sum_cons]
      rw [add_sub_cancel_right]
      exact mul_inv_cancel_right₀ hn _
  have hj := K.hasJet hg hm
  have he := hu.mul_right_cancel ((hj.mul hf).unique h)
  exact he ▸ hj

theorem inv (hf : K.HasJet x f j) (hu : IsUnit j) :
    K.HasJet x (fun y => (f y)⁻¹) (Ring.inverse j) := by
  obtain ⟨_, h⟩ := not_negl_iff.mp (hf.isUnit_iff.mp hu)
  refine hf.cancel hu (fun n _ => ?_) ?_
  · evt [hf.uc n le_top, h.ne_zero] with hf hn
    exact hf.inv hn
  · rw [Ring.inverse_mul_cancel _ hu]
    apply one.congr
    evt [hf.uc.continuous, h.ne_zero] with hf hn
    exact (hf.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn)).mono
      fun _ hy => inv_mul_cancel₀ hy

end HasJet
end Algebra

variable {j l : K.J ι R} {d b c : ℝ}

namespace JBd

theorem mono (h : JBd d b j) (hb : b ≤ c) : JBd d c j :=
  fun w => (h w).mono (by gcongr)

theorem cost (h : JBd d b j) (hd : d ≤ c) : JBd c b j :=
  fun w => (h w).mono (by gcongr)

theorem val (h : JBd d b j) : A.Bd b (j.coeff []) := by simpa using h []

theorem diff (h : JBd d b j) (i : ι) : JBd d (b+d) (j.diff i) := by
  intro w
  have hb := h (w ++ [i])
  rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul, add_comm _ d, ← add_assoc] at hb
  exact hb

theorem const {z : K.A R} (h : A.Bd b z) : JBd d b (Jet.const z : K.J ι R) := by
  intro w
  by_cases he : w = []
  · subst w; simpa
  · rw [Jet.coeff_const_ne _ he]; exact A.Bd.zero

theorem zero : JBd d b (0 : K.J ι R) := fun _ => A.Bd.zero

theorem one : JBd d 0 (1 : K.J ι R) := const A.Mag.one.bd

theorem neg (h : JBd d b j) : JBd d b (-j) := fun w => (h w).neg

theorem add (h : JBd d b j) (g : JBd d b l) : JBd d b (j+l) :=
  fun w => (h w).add (g w)

theorem sub (h : JBd d b j) (g : JBd d b l) : JBd d b (j-l) :=
  fun w => (h w).sub (g w)

theorem sum {κ : Type} (s : Finset κ) {j : κ → K.J ι R}
    (h : ∀ i ∈ s, JBd d b (j i)) : JBd d b (∑ i ∈ s, j i) := by
  intro w
  rw [Jet.coeff_sum]
  exact A.Bd.sum _ fun i hi => h i hi w

private theorem list (s : List ι) {z : ι → K.A R} (h : ∀ i ∈ s, A.Bd b (z i)) :
    A.Bd b (s.map z).sum := by
  induction s with
  | nil => exact A.Bd.zero
  | cons i s ih => exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

private theorem term {u v w : List ι} (hp : (u ++ v).Perm w)
    (h : A.Bd (b + u.length * d) (j.coeff u))
    (g : A.Bd (c + v.length * d) (l.coeff v)) :
    A.Bd ((b+c) + w.length * d) (j.coeff u * l.coeff v) := by
  rw [← hp.length_eq, List.length_append, Nat.cast_add, add_mul, add_add_add_comm]
  exact h.mul g

theorem mul (h : JBd d b j) (g : JBd d c l) : JBd d (b+c) (j*l) := by
  intro w
  rw [Jet.coeff_mul]
  exact list _ fun p hp => term (splits_perm hp) (h _) (g _)

theorem pow (h : JBd d b j) (n : ℕ) : JBd d (b*n) (j^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [mul_add, pow_succ] using ih.mul h

theorem cancel (h : JBd d c l) (hl : A.Lo c (l.coeff []))
    (g : JBd d (b+c) (j*l)) : JBd d b j := by
  intro w
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    have hw := g w
    rw [Jet.coeff_mul, splits_head w, List.map_cons, List.sum_cons] at hw
    have ht : A.Bd ((b+c) + w.length * d) (((splits w).tail.map
        (fun p => j.coeff p.1 * l.coeff p.2)).sum) := by
      refine list _ fun p hp => ?_
      obtain ⟨hp, hn⟩ := splits_tail hp
      exact term hp (ih _ (tail_lt hp hn)) (h _)
    have h' := (hw.sub ht).mul hl.inv
    rw [add_sub_cancel_right, mul_inv_cancel_right₀ hl.ne_zero, add_right_comm _ _ (-c),
      add_neg_cancel_right] at h'
    exact h'

theorem inv (h : JBd d b j) (hl : A.Lo b (j.coeff [])) :
    JBd d (-b) (Ring.inverse j) := by
  have hu : IsUnit j := (Jet.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr hl.ne_zero)
  apply h.cancel hl
  rw [Ring.inverse_mul_cancel _ hu, neg_add_cancel]
  exact one

end JBd

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [NormedAlgebra ℝ R]
  {x : ℋ E} {f : ℋ (E → R)}

private theorem sym_iff :
    K.g.Sym ⊤ f x (fun _ => K.val ^ d) (K.val ^ b) ↔
    UCAt ⊤ f x ∧ ∀ w, K.Bd (b + w.length * d) (pds w f x) := by
  have he [Cur] (w : List ι) :
      K.val ^ (b + w.length * d) = K.val ^ b * (w.map fun _ => K.val ^ d).prod := by
    rw [Real.rpow_add K.pos, mul_comm _ d, Real.rpow_mul_natCast K.pos.le]
    simp
  simp_rw [bd_iff_dom, he]
  exact ⟨fun h => ⟨h.uc, fun w => h.bound w le_top⟩,
    fun h => ⟨h.1, fun w _ _ => h.2 w⟩⟩

theorem HasJet.jBd_iff (hf : K.HasJet x f j) :
    JBd d b j ↔ K.g.Sym ⊤ f x (fun _ => K.val ^ d) (K.val ^ b) := by
  rw [sym_iff, and_iff_right hf.uc]
  exact forall_congr' fun w => by rw [← hf.asc w, asc_bd (hf.modt w)]

theorem hasJet_sym (hf : K.g.Sym ⊤ f x (fun _ => K.val ^ d) (K.val ^ b)) :
    K.HasJet x f (K.jet x f) :=
  K.hasJet hf.uc fun w => ((sym_iff.mp hf).2 w).modt

theorem jBd_jet (hf : K.g.Sym ⊤ f x (fun _ => K.val ^ d) (K.val ^ b)) :
    JBd d b (K.jet x f) :=
  (hasJet_sym hf).jBd_iff.mpr hf

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

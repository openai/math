module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Bounds and product rule for mixed coefficients

Polarization preserves properties stable under coefficient extraction,
such as power bounds and plot dependence. Polarize a product by
Leibniz; additivity with respect to a direction for arc maps.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open scoped FastAdditive

open scoped Sat.Tactic

variable {K : Scale} {ι : Type*} {s : Finset ι} {a : ℝ}
variable {V : ℋ (Type*)} [∀ [Cur], AddCommGroup V] [∀ [Cur], Module ℝ V]
variable {D : (ℋ V) → Prop} {v : ℋ (ι → V)} {x : ℋ V}

/-! ## Closure properties -/

lemma IsDisk.neg (hd : K.IsDisk D) (hx : D x) : D (-x) := by
  simpa using hd.smul (PlotDom.arc (-1)) hx

lemma IsDisk.sum (hd : K.IsDisk D) (h : ∀ i ∈ s, D (v i)) : D (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hd.zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa [hi] using hd.add h.1 (ih h.2)

lemma isDisk_bd {E : ℋ (Type*)}
    [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E] :
    K.IsDisk (V := E) (K.Bd a) where
  zero := .zero
  add := .add
  smul h hx := by simpa using h.smul hx

section

variable {E : ℋ (Type*)} [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℝ E]

/-- Any criterion inherited under one-variable coefficient extraction is inherited
under polarization. E.g. bounds, smoothness at a point, a band or cap condition. -/
lemma polarAt_of_pcoeff {f : ℋ (V → E)} (hd : K.IsDisk D)
    (P : (ℋ E) → Prop)
    (hp : ∀ h : ℋ (ℝ → E), (∀ t : ℋ ℝ, K.Bd 0 t → P (h t)) → P (K.pcoeff .arc h 1))
    (hf : ∀ y : ℋ V, D y → P (f y))
    (hv : ∀ i ∈ s, D (v i)) (hx : D x) :
    P (K.polarAt f v s x) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using hf x hx
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hv
    simp only [polarAt_insert, hi, not_false_eq_true, polarD]
    exact hp _ fun _ ht => ih hv.2 (hd.add hx (hd.smul ht hv.1))

lemma mix_of_pcoeff [Fintype ι] {f : ℋ ((ι → ℝ) → E)}
    (P : (ℋ E) → Prop)
    (hp : ∀ h : ℋ (ℝ → E), (∀ t : ℋ ℝ, K.Bd 0 t → P (h t)) → P (K.pcoeff .arc h 1))
    (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → P (f r))
    (s : Finset ι) : P (K.mix f s) :=
  polarAt_of_pcoeff isDisk_bd P hp hf (fun _ _ => K.const_bd _) .zero

lemma polarAt_congr_ev {f g : ℋ (V → E)} (hd : K.IsDisk D)
    (h : ∀ y : ℋ V, D y → Ev (f y = g y)) (hv : ∀ i ∈ s, D (v i)) (hx : D x) :
    Ev (K.polarAt f v s x = K.polarAt g v s x) := by
  let P (z : ℋ E) := Ev (z = 0)
  have hp : P (K.polarAt (fun y => f y - g y) v s x) := by
    refine polarAt_of_pcoeff hd P ?_ ?_ hv hx
    · intro k hk
      have : Ev (K.pcoeff .arc k = K.pcoeff .arc (fun _ => 0)) := pcoeff_congr hk
      evt [this]
      rw [this, pcoeff_zero]
    · intro y hy
      simpa only [sub_eq_zero, P] using h y hy
  simpa only [sub_eq_zero, P, polarAt_sub] using hp

lemma mix_congr [Fintype ι] {f g : ℋ ((ι → ℝ) → E)}
    (h : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → Ev (f r = g r)) (s : Finset ι) :
    Ev (K.mix f s = K.mix g s) :=
  polarAt_congr_ev isDisk_bd h (fun _ _ => K.const_bd _) .zero

end

variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
variable {f g : ℋ (V → E)}

lemma polarAt_bd (hd : K.IsDisk D) (hf : ∀ y : ℋ V, D y → K.Bd a (f y))
    (hv : ∀ i ∈ s, D (v i)) (hx : D x) :
    K.Bd a (K.polarAt f v s x) :=
  polarAt_of_pcoeff hd (K.Bd a) (fun g h => pcoeff_bd (m := .arc) (f := g) h 1) hf hv hx

lemma polarAt_negl (hd : K.IsDisk D) (hf : ∀ y : ℋ V, D y → K.Negl (f y))
    (hv : ∀ i ∈ s, D (v i)) (hx : D x) :
    K.Negl (K.polarAt f v s x) :=
  fun a => polarAt_bd hd (fun y hy => hf y hy a) hv hx

lemma polarAt_congr_negl (hd : K.IsDisk D) (h : ∀ y : ℋ V, D y → K.Negl (f y - g y))
    (hv : ∀ i ∈ s, D (v i)) (hx : D x) :
    K.Negl (K.polarAt f v s x - K.polarAt g v s x) := by
  simpa [polarAt_sub] using polarAt_negl hd (f := fun y => f y - g y) h hv hx

lemma mix_bd [Fintype ι] {f : ℋ ((ι → ℝ) → E)}
    (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → K.Bd a (f r)) (s : Finset ι) :
    K.Bd a (K.mix f s) :=
  polarAt_bd isDisk_bd hf (fun _ _ => K.const_bd _) .zero

lemma mix_negl [Fintype ι] {f : ℋ ((ι → ℝ) → E)}
    (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → K.Negl (f r)) (s : Finset ι) :
    K.Negl (K.mix f s) :=
  polarAt_negl isDisk_bd hf (fun _ _ => K.const_bd _) .zero

lemma mix_congr_negl [Fintype ι] {f g : ℋ ((ι → ℝ) → E)}
    (h : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → K.Negl (f r - g r)) (s : Finset ι) :
    K.Negl (K.mix f s - K.mix g s) :=
  polarAt_congr_negl isDisk_bd h (fun _ _ => K.const_bd _) .zero

lemma Plot.polarAt_right {f : ℋ (ℝ → V → E)} {m : PlotKind} (hd : K.IsDisk D)
    (hf : ∀ y : ℋ V, D y → K.Plot m (fun t => f t y))
    (hv : ∀ i ∈ s, D (v i)) (hx : D x) :
    K.Plot m (fun t => K.polarAt (f t) v s x) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using hf x hx
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hv
    simp only [polarAt_insert, hi, not_false_eq_true, polarD]
    exact Plot.pcoeff_right (fun _ ht => ih hv.2 (hd.add hx (hd.smul ht.bd hv.1))) 1

lemma Plot.mix_right [Fintype ι] {f : ℋ (ℝ → (ι → ℝ) → E)} {m : PlotKind}
    (hf : ∀ r : ℋ (ι → ℝ), K.Bd 0 r → K.Plot m (fun t => f t r)) (s : Finset ι) :
    K.Plot m (fun t => K.mix (f t) s) :=
  Plot.polarAt_right isDisk_bd hf (fun _ _ => K.const_bd _) .zero

lemma ArcMap.modt (hf : K.ArcMap D f) (hx : D x) : K.Modt (f x) := by
  simpa using (hf _ _ hx hx).modt .zero

lemma ArcMap.polarD (hf : K.ArcMap D f) (hd : K.IsDisk D) {u : ℋ V} (hu : D u) :
    K.ArcMap D (K.polarD u f) := by
  intro x w hx hw
  apply Plot.pcoeff_right
  intro s hs
  simpa only [add_right_comm] using hf _ _ (hd.add hx (hd.smul hs.bd hu)) hw

lemma ArcMap.polarAt (hf : K.ArcMap D f) (hd : K.IsDisk D) (hv : ∀ i ∈ s, D (v i)) :
    K.ArcMap D (K.polarAt f v s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hv
    simpa only [polarAt_insert, hi, not_false_eq_true] using (ih hv.2).polarD hd hv.1

lemma GridPlot.modt [Fintype ι] {f : ℋ ((ι → ℝ) → E)}
    (hf : K.GridPlot f) {x : ℋ (ι → ℝ)} (hx : K.Bd 0 x) :
    K.Modt (f x) := ArcMap.modt hf hx

lemma GridPlot.bound [Fintype ι] {f : ℋ ((ι → ℝ) → E)} (hf : K.GridPlot f) :
    ∃ b, ∀ r : ℋ (ι → ℝ), K.Bd 0 r → K.Bd b (f r) := by
  obtain ⟨b, hb⟩ := plot_uniform_bound (m := .arc)
    (f := fun x t => f (x + t • x)) (D := K.Bd 0) (by sati) (fun x hx => hf x x hx hx)
  exact ⟨b, fun r hr => by simpa using hb r hr 0 .zero⟩

lemma GridPlot.mix_modt [Fintype ι] {f : ℋ ((ι → ℝ) → E)}
    (hf : K.GridPlot f) (s : Finset ι) : K.Modt (K.mix f s) := by
  obtain ⟨b, hb⟩ := hf.bound
  exact ⟨b, mix_bd hb s⟩

/-! ## Leibniz -/

section Leibniz

variable {F : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
variable {G : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup G] [∀ [Cur], NormedSpace ℝ G]
variable [DecidableEq ι]

/-- Product rule deduced from product rule in one variable. -/
lemma polarAt_leibniz {g : ℋ (V → F)} (hd : K.IsDisk D)
    (hf : K.ArcMap D f) (hg : K.ArcMap D g) (L : ℋ (E → F → G))
    (hL : ∀ (a : ℋ (ℝ → E)) (b : ℋ (ℝ → F)), K.Plot .arc a → K.Plot .arc b →
      K.Negl (K.pcoeff .arc (fun t => L (a t) (b t)) 1 -
        (L (K.pcoeff .arc a 1) (b 0) + L (a 0) (K.pcoeff .arc b 1))))
    (hv : ∀ i ∈ s, D (v i)) (hx : D x) :
    K.Negl (K.polarAt (fun y => L (f y) (g y)) v s x -
      ∑ t ∈ s.powerset, L (K.polarAt f v t x) (K.polarAt g v (s \ t) x)) := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp [Negl.zero]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hv
    -- Differentiate in direction i first, then polarize.
    let sum : ℋ (V → G) := fun y =>
      L (K.polarD (v i) f y) (g y) + L (f y) (K.polarD (v i) g y)
    have ha (y : ℋ V) (hy : D y) :
        K.Negl (K.polarD (v i) (fun z => L (f z) (g z)) y - sum y) := by
      simpa [sum, polarD] using hL _ _ (hf _ _ hy hv.1) (hg _ _ hy hv.1)
    have h := polarAt_congr_negl hd ha hv.2 hx
    have hf' := ih (hf.polarD hd hv.1) hg hv.2
    have hg' := ih hf (hg.polarD hd hv.1) hv.2
    apply (h.add (hf'.add hg')).congr
    evt []
    dsimp only [sum]
    rw [polarAt_add, polarAt_insert' _ _ _ hi, Finset.sum_powerset_insert hi,
      sub_add_sub_comm, sub_add_sub_cancel]
    apply congrArg (_ - ·)
    rw [add_comm]
    -- Terms from differentiating g correspond to subsets omitting i.
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
    · intro t ht
      have hit : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      have hi' : i ∉ s \ t := fun h => hi (Finset.sdiff_subset h)
      rw [Finset.insert_sdiff_of_notMem _ hit, polarAt_insert' _ _ _ hi']
    · intro t ht
      have hit : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi, polarAt_insert' _ _ _ hit]

variable [Fintype ι]

lemma GridPlot.mix_bilinear {f : ℋ ((ι → ℝ) → E)} {g : ℋ ((ι → ℝ) → F)}
    (hf : K.GridPlot f) (hg : K.GridPlot g)
    {L : ℋ (E →L[ℝ] F →L[ℝ] G)} (hL : K.Modt L) (s : Finset ι) :
    K.Negl (K.mix (fun r => L (f r) (g r)) s -
      ∑ t ∈ s.powerset, L (K.mix f t) (K.mix g (s \ t))) :=
  polarAt_leibniz isDisk_bd hf hg (fun x y => L x y)
    (fun _ _ ha hb => ha.pcoeff_one_bilinear hb hL) (fun _ _ => K.const_bd _) .zero

variable {R : ℋ (Type*)} [∀ [Cur], NormedRing R] [∀ [Cur], NormedAlgebra ℝ R]

lemma GridPlot.mix_mul {f g : ℋ ((ι → ℝ) → R)} (hf : K.GridPlot f) (hg : K.GridPlot g)
    (s : Finset ι) :
    K.Negl (K.mix (fun r => f r * g r) s -
      ∑ t ∈ s.powerset, K.mix f t * K.mix g (s \ t)) :=
  polarAt_leibniz isDisk_bd hf hg (· * ·)
    (fun _ _ ha hb => ha.pcoeff_one_mul hb) (fun _ _ => K.const_bd _) .zero

lemma GridPlot.mix_smul [∀ [Cur], Module R E] [∀ [Cur], IsBoundedSMul R E]
    [∀ [Cur], IsScalarTower ℝ R E]
    {f : ℋ ((ι → ℝ) → R)} {g : ℋ ((ι → ℝ) → E)}
    (hf : K.GridPlot f) (hg : K.GridPlot g) (s : Finset ι) :
    K.Negl (K.mix (fun r => f r • g r) s -
      ∑ t ∈ s.powerset, K.mix f t • K.mix g (s \ t)) :=
  polarAt_leibniz isDisk_bd hf hg (· • ·)
    (fun _ _ ha hb => ha.pcoeff_one_smul hb) (fun _ _ => K.const_bd _) .zero

end Leibniz

/-! ## Additivity in a direction -/

/-- Separate analyticity and analyticity on the diagonal suffice
to identify the derivative on the diagonal. -/
lemma pcoeff_diag {f : ℋ (ℝ → ℝ → E)}
    (hx : ∀ y : ℋ ℝ, K.Bd 0 y → K.Plot .arc (fun x => f x y))
    (hy : ∀ x : ℋ ℝ, K.Bd 0 x → K.Plot .arc (f x))
    (hd : K.Plot .arc (fun t => f t t)) :
    K.Negl (K.pcoeff .arc (fun t => f t t) 1 -
      (K.pcoeff .arc (fun t => f t 0) 1 + K.pcoeff .arc (f 0) 1)) := by
  obtain ⟨b, hb⟩ := plot_uniform_bound (by sati) hy
  apply hd.pcoeff_one_of_linear 0 b
  intro r hr
  let t : ℋ ℝ := K.val ^ r
  have ht : K.Bd r t := (K.pow_mag r).1
  have ht' := ht.mono hr
  have ht0 : K.Bd r (t - 0) := by simpa
  have h₁ := (hx 0 .zero).linear (fun x h => hb x h 0 .zero) ht hr
  have h₂ := (hy 0 .zero).linear (hb 0 .zero) ht hr
  -- Also second-order control of f(t,t)−f(t,0)−f(0,t)+f(0,0).
  have h₃ := ((hx t ht').sub (hx 0 .zero)).lip
    (fun x h => (hy x h.bd).lip (hb x h.bd) ht' .zero ht0) ht' .zero ht0
  rw [add_assoc, ← two_mul] at h₃
  apply ((h₁.add h₂).add h₃).congr
  evt []
  dsimp only [t]
  rw [smul_add]
  abel

lemma ArcMap.polarD_add (hf : K.ArcMap D f) (hd : K.IsDisk D)
    {u w : ℋ V} (hu : D u) (hw : D w) (hx : D x) :
    K.Negl (K.polarD (u + w) f x - (K.polarD u f x + K.polarD w f x)) := by
  have h := pcoeff_diag (K := K) (f := fun r t => f (x + r • u + t • w))
    (fun t ht => by simpa only [add_right_comm] using hf _ _ (hd.add hx (hd.smul ht hw)) hu)
    (fun r hr => hf _ _ (hd.add hx (hd.smul hr hu)) hw)
    (by simpa [smul_add, add_assoc] using hf _ _ hx (hd.add hu hw))
  simpa [Scale.polarD, smul_add, add_assoc] using h

lemma ArcMap.polarD_smul (hf : K.ArcMap D f)
    {u : ℋ V} {t : ℋ ℝ} (ht : K.Bd 0 t) (hu : D u) (hx : D x) :
    K.Negl (K.polarD (t • u) f x - t • K.polarD u f x) := by
  simpa [Scale.polarD, smul_smul, mul_comm] using (hf _ _ hx hu).pcoeff_comp_mul ht 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

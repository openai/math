module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Feed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Scaled jets

`Mag` is the `AllJetAt` estimate under magnification at a point (coordinate lengths `L`).
Always on actual ordinary jets, though statements are asymptotic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {n : ℕ} {L : Hy (V n)}

/-- None of the lengths degenerate. -/
def Awake (L : Hy (V n)) : Prop := Ev (∀ i, L i ≠ 0)

theorem Awake.ne (h : Awake L) (i : Fin n) : Ev (L i ≠ 0) :=
  Ev.all h i

theorem Awake.one : Awake (n := n) 1 := Ev.of_forall fun _ => one_ne_zero

theorem Awake.prepend (h : Awake L) : Awake (tx 1 L) := by
  refine Ev.mono h fun h i => ?_
  cases i using Fin.cases
  · exact one_ne_zero
  · exact h _

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Mag (b : Budget) (L : Hy (V n)) (R : Hy ℝ)
    (f : Hy (V n → E)) (z : Hy (V n)) : Prop :=
  AllJetAt b R (fun y => f (z + L * y)) 0

variable {b c : Budget} {z : Hy (V n)} {R S : Hy ℝ} {f g : Hy (V n → E)}

namespace Mag
open SmoothBranching.Extensions

theorem jet (h : Mag b L R f z) : AllJetAt b R (fun y => f (z + L * y)) 0 := h

theorem val (h : Mag b L R f z) : ‖f z‖ ≲[b] R := by
  simpa only [mul_zero, add_zero] using h.jet.val

theorem mono (h : Mag b L R f z) (hr : R ≲[b] S) : Mag b L S f z :=
  h.jet.mono hr

theorem mono_budget (h : Mag b L R f z) (hb : b ≤ c) : Mag c L R f z :=
  h.jet.mono_budget hb

theorem congr (h : Mag b L R f z) (e : Ev (g =ᶠ[𝓝 z] f)) : Mag b L R g z := by
  refine h.jet.congr ?_
  filter_upwards [e] with _ he
  have ht : Tendsto (fun y => z + L * y) (𝓝 0) (𝓝 z) := by
    have hc : ContinuousAt (fun y => z + L * y) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    simpa only [mul_zero, add_zero] using hc.tendsto
  exact ht.eventually he

theorem zero : Mag b L R (fun _ => (0 : E)) z := AllJetAt.zero

theorem const {c : Hy E} (h : ‖c‖ ≲[b] R) : Mag b L R (fun _ => c) z :=
  AllJetAt.const h

theorem add (hf : Mag b L R f z) (hg : Mag b L R g z) :
    Mag b L R (fun y => f y + g y) z := hf.jet.add hg

theorem sub (hf : Mag b L R f z) (hg : Mag b L R g z) :
    Mag b L R (fun y => f y - g y) z := hf.jet.sub hg

theorem neg (hf : Mag b L R f z) : Mag b L R (fun y => -f y) z :=
  hf.jet.neg

theorem map (T : E →L[ℝ] F) (h : Mag b L R f z) :
    Mag b L R (fun y => T (f y)) z := h.jet.map T

theorem bilinear {g : Hy (V n → F)} (T : E →L[ℝ] F →L[ℝ] G)
    (hf : Mag b L R f z) (hg : Mag b L S g z) :
    Mag b L (R * S) (fun y => T (f y) (g y)) z :=
  hf.jet.bilinear T hg

theorem smul {f : Hy (V n → ℝ)} (hf : Mag b L R f z) (hg : Mag b L S g z) :
    Mag b L (R * S) (fun y => f y • g y) z :=
  hf.jet.smul hg

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : Hy (V n → A)}
    (hf : Mag b L R f z) (hg : Mag b L S g z) :
    Mag b L (R * S) (fun y => f y * g y) z :=
  hf.jet.mul hg

theorem sum {ι : Type*} {f : Hy (ι → V n → E)} {s : Finset ι}
    (h : ∀ i ∈ s, Mag b L R (f i) z) :
    Mag b L R (fun y => ∑ i ∈ s, f i y) z :=
  AllJetAt.sum (f := fun i y => f i (z + L * y)) h

theorem pair {g : Hy (V n → F)}
    (hf : Mag b L R f z) (hg : Mag b L R g z) :
    Mag b L R (fun y => (f y, g y)) z :=
  hf.jet.prodMk hg

variable {ι : Type*} [Fintype ι]

theorem apply {p : Hy (V n → ι → E)} (hp : Mag b L R p z) (i : ι) :
    Mag b L R (fun y => p y i) z := hp.jet.apply i

theorem pi {p : Hy (V n → ι → E)}
    (hp : ∀ i, Mag b L R (fun y => p y i) z) :
    Mag b L R p z := AllJetAt.pi hp

theorem post {g : Hy (E → F)} (hf : Mag b L 1 f z)
    (hg : AllJetAt b R g (f z)) : Mag b L R (fun y => g (f y)) z :=
  hf.jet.comp_left (by simpa only [mul_zero, add_zero] using hg)

theorem of_plain (h : AllJetAt b R f z) (hl : ∀ i : Fin n, L i ≲[b] 1) :
    Mag b L R f z := by
  refine AllJetAt.comp_centered (f := fun y => z + L * y)
    (by simpa only [mul_zero, add_zero] using h) ?_
  simp only [mul_zero, add_zero, add_sub_cancel_left]
  have hi : AllJetAt b 1 (fun y : V n => y) 0 :=
    .id (by simp only [norm_zero]; exact .zero)
  refine .pi fun i => ?_
  exact (hi.apply i).const_smul (B := 1) (hl i) |>.mono (by simp only [one_mul]; exact .refl _)

private theorem zoom_un {z L : V n} (h : ∀ i, L i ≠ 0) (y : V n) :
    z + L * ((y - z) / L) = y := by
  funext i
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]
  rw [mul_div_cancel₀ _ (h i), add_sub_cancel]

theorem pre {g : Hy (F → V n)} {x : Hy F}
    (hf : Mag b L R f z) (hl : Awake L) (he : Ev (g x = z))
    (hg : AllJetAt b 1 (fun y => (g y - z) / L) x) :
    AllJetAt b R (fun y => f (g y)) x := by
  have he' : Ev (0 = (g x - z) / L) := by
    filter_upwards [he] with _ he
    rw [he, sub_self]
    funext; simp
  refine (hg.comp_left (hf.jet.congr_point he')).congr ?_
  filter_upwards [hl] with _ hl
  exact Eventually.of_forall fun y => (congrArg f (zoom_un hl _)).symm

theorem compose {m : ℕ} {g : Hy (V m → V n)} {M x : Hy (V m)}
    (hf : Mag b L R f z) (hl : Awake L) (he : Ev (g x = z))
    (hg : Mag b M 1 (fun y => (g y - z) / L) x) :
    Mag b M R (fun y => f (g y)) x :=
  hf.pre (g := fun y => g (x + M * y)) hl
    (by simpa only [mul_zero, add_zero] using he) hg

theorem one : Mag b 1 R f z ↔ AllJetAt b R f z := by
  constructor
  · intro h
    have h' := h.jet
    simp only [one_mul] at h'
    simpa only [← add_assoc, add_neg_cancel, zero_add] using AllJetAt.comp_add_left (-z)
      (h'.congr_point (y := -z + z) (.of_forall (neg_add_cancel _).symm))
  · exact fun h => of_plain h fun _ => .refl _

theorem cd (h : Mag b L R f z) (hl : Awake L) (k : ℕ) : Ev (ContDiffAt ℝ k f z) := by
  filter_upwards [(h.jet k).cd, hl] with _ hc hl
  have hu : ContDiffAt ℝ k (fun y => (y - z) / L) z :=
    contDiffAt_pi.mpr fun i =>
      (((contDiff_apply ℝ ℝ i).contDiffAt).sub contDiffAt_const).div_const _
  have he : (z - z) / L = 0 := by funext; simp
  exact (ContDiffAt.comp z (by rw [he]; exact hc) hu
    (g := fun w => f (z + L * w))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (congrArg f (zoom_un hl _)).symm)

private theorem pd_zoom (i : Fin n) (z L y : V n) {f : V n → E}
    (h : DifferentiableAt ℝ f (z + L * y)) :
    pd i (fun w => f (z + L * w)) y = L i • pd i f (z + L * y) := by
  let d : V n →L[ℝ] V n := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ L)
  have hz := d.hasFDerivAt (x := y) |>.const_add z
  have he : d (Pi.single i 1) = L i • (Pi.single i 1 : V n) := by
    change L * Pi.single i 1 = _
    funext j
    by_cases h : j = i <;> simp [h]
  exact ((h.hasFDerivAt.comp y hz).pd).trans
    (by rw [ContinuousLinearMap.comp_apply, he, map_smul]; rfl)

protected theorem pd (h : Mag b L R f z) (hl : Awake L) (i : Fin n) :
    Mag b L (R / L i) (pd i f) z := by
  have hc := (h.jet.pd i).const_smul (c := (L i)⁻¹) (.refl _)
  rw [show Eq (α := Hy ℝ) ((L i)⁻¹ * R) (R / L i) from
    funext fun _ => (mul_comm ..).trans (div_eq_mul_inv ..).symm] at hc
  refine hc.congr ?_
  filter_upwards [hl.ne i, h.cd hl 1] with _ hn hd
  have ht : Tendsto (fun w => z + L * w) (𝓝 0) (𝓝 z) :=
    (by
      have hu : ContinuousAt (fun w => z + L * w) 0 := by fun_prop
      simpa only [mul_zero, add_zero] using hu.tendsto)
  filter_upwards [ht.eventually (hd.eventually (by simp))] with y hy
  simp only [pd_zoom i z L y (hy.differentiableAt (by simp)), inv_smul_smul₀ hn]

protected theorem pds (h : Mag b L R f z) (hl : Awake L)
    {D : Hy ℝ} (hd : ∀ i : Fin n, (L i)⁻¹ ≲[b] D) (h1 : 1 ≲[b] D)
    (l : List (Fin n)) (k : ℕ) (hk : l.length ≤ k) :
    Mag b L (R * D ^ k) (pds l f) z := by
  induction k generalizing l with
  | zero =>
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    simpa only [pow_zero, mul_one, pds_nil] using h
  | succ k ih =>
    simp only [pow_succ, ← mul_assoc]
    cases l with
    | nil =>
      apply (ih [] (Nat.zero_le k)).mono
      simpa only [mul_one] using (Budget.Bound.refl (b := b) (R * D ^ k)).mul h1
    | cons i l =>
      simp only [pds_cons]
      exact ((ih l (Nat.le_of_succ_le_succ hk)).pd hl i).mono
        (by simp only [div_eq_mul_inv]; exact (Budget.Bound.refl _).mul (hd i))

private theorem finite_length (k : ℕ) :
    Set.Finite {l : List (Fin n) | l.length ≤ k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply ((Set.finite_iUnion fun i : Fin n => ih.image (List.cons i)).insert []).subset
    rintro (_|⟨i, l⟩) h
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, l, Nat.le_of_succ_le_succ h, rfl⟩)

/-- Cost of zooming back for an ordinary jet of order `k`. -/
theorem unscale (h : Mag b L R f z) (hl : Awake L)
    {D : Hy ℝ} (hd : ∀ i : Fin n, (L i)⁻¹ ≲[b] D) (h1 : 1 ≲[b] D) (k : ℕ) :
    JetAt b k (R * D ^ k) f z := by
  refine JetAt.of_pds (h.cd hl k) (fun l hl' => ?_) (.const k)
  obtain ⟨l', hk, e⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun l' i => @l i = l')
    (f := ultra) (finite_length k)).mp (Ev.mono hl' fun h => ⟨_, h, rfl⟩)
  exact Budget.Bound.trans (.of_ev_eq (Ev.mono e (fun h =>
    congrArg (fun j => ‖SmoothBranching.pds j f z‖) h))) (h.pds hl hd h1 l' k hk).val

theorem unscale_easy (h : Mag b L R f z) (hl : Awake L)
    (hd : ∀ i : Fin n, (L i)⁻¹ ≲[b] 1) : AllJetAt b R f z :=
  fun k => by simpa only [one_pow, mul_one] using h.unscale hl hd (.refl _) k

variable {θ : Hy ℝ}

theorem lift (h : Mag b L R f z) :
    Mag b (tx 1 L) R (fun y => f (sp y)) (tx θ z) :=
  all_pre (x := 0) (spCLM n) h.jet

private def inc (n : ℕ) : V n →L[ℝ] V (n + 1) :=
  (txCLE n).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (V n))

theorem slice {f : Hy (V (n + 1) → E)} {d : Hy ℝ}
    (h : Mag b (tx d L) R f (tx θ z)) :
    Mag b L R (fun w => f (tx θ w)) z := by
  have he : Ev ((fun w => f (tx θ (z + L * w))) =ᶠ[𝓝 0]
      fun w => f (tx θ z + tx d L * inc n w)) := by
    refine .of_forall (Eventually.of_forall fun w => congrArg f ?_)
    change _ = _ + tx d L * tx 0 w
    funext i
    cases i using Fin.cases <;> simp
  refine AllJetAt.congr (all_pre (f := fun y => f (tx θ z + tx d L * y)) (inc n) ?_) he
  simpa only [map_zero] using h.jet

theorem lift_iff :
    Mag b (tx 1 L) R (fun y => f (sp y)) (tx θ z) ↔ Mag b L R f z :=
  ⟨fun h => h.slice, lift⟩

end Mag

theorem allJetAt_translate {x : Hy E} {f : Hy (E → F)} :
    AllJetAt b R f x ↔ AllJetAt b R (fun y => f (x + y)) 0 := by
  constructor
  · intro h; exact AllJetAt.comp_add_left x (by simpa only [add_zero])
  · intro h
    simpa only [← add_assoc, add_neg_cancel, zero_add] using AllJetAt.comp_add_left (-x)
      (h.congr_point (y := -x + x) (.of_forall (neg_add_cancel _).symm))

theorem mag_fiber_iff {θ : Hy ℝ} {f : Hy (V (n + 1) → E)} :
    Mag b (tx 1 L) R f (tx θ z) ↔
      AllJetAt b R (fun y => f (tx (y 0) (z + L * sp y))) (tx θ 0) := by
  rw [allJetAt_translate]
  have h (θ : ℝ) (z L : V n) (y : V (n + 1)) :
      tx ((tx θ 0 + y : V (n + 1)) 0) (z + L * sp (tx θ 0 + y)) = tx θ z + tx 1 L * y := by
    funext i
    cases i using Fin.cases <;> simp [sp_add, sp_apply]
  simp only [h]
  rfl

theorem tx_one : tx (n := n) 1 1 = 1 := by
  funext i
  cases i using Fin.cases <;> rfl

theorem ev_forall_fin {ι : Type*} [Finite ι] {p : Hy (ι → Prop)} :
    Ev (∀ i, p i) ↔ ∀ i : ι, Ev (p i) := Filter.eventually_all

namespace Window

variable {W : Window} {x : Hy (V 5)} {wt : Hy (V 5 → ℝ)}

theorem NormalAt.awake (h : W.NormalAt x) : Awake (W.L x) :=
  ev_forall_fin.mpr (fun i => (h.L_pos i).mono (·.ne'))

theorem ScaledAt.mag {f : Hy (V 5 → E)} (h : W.ScaledAt b R f x) :
    Mag b (W.L x) R f x := h

namespace Bounds

variable {u : Pair E}

theorem map (T : E →L[ℝ] F) (h : W.Bounds b R wt u) :
    W.Bounds b R wt (fun i w => T (u i w)) where
  under x hx := (h.under x hx).map T
  low x hx := (h.low x hx).mono fun h => h.mono fun _ => congrArg T
  band x hx := by simp only [←map_sub]; exact (h.band x hx).mag.map T

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem apply {u : Pair (ι → E)} (h : W.Bounds b R wt u) (j : ι) :
    W.Bounds b R wt (fun i w => u i w j) :=
  map (ContinuousLinearMap.proj j) h

theorem pi {u : Pair (ι → E)}
    (h : ∀ j, W.Bounds b R wt (fun i w => u i w j)) :
    W.Bounds b R wt u where
  under x hx := .pi (fun j => (h j).under x hx)
  band x hx := Mag.pi (fun j => ((h j).band x hx).mag)
  low x hx := by
    have he : Ev (∀ j, ∀ᶠ w in 𝓝 x, u true w j = u false w j) :=
      ev_forall_fin.mpr fun j => (h j).low x hx
    exact he.mono fun h => (eventually_all.mpr h).mono fun _ => funext

theorem entry {u : Pair (Matrix ι κ E)} (h : W.Bounds b R wt u) (j : ι) (k : κ) :
    W.Bounds b R wt (fun i w => u i w j k) :=
  ((apply h j).apply k)

theorem matrix {u : Pair (Matrix ι κ E)}
    (h : ∀ j k, W.Bounds b R wt (fun i w => u i w j k)) :
    W.Bounds b R wt u :=
  pi (fun j => pi (h j))

end Bounds

variable {ι : Type*} [Finite ι] {u : Pair (ι → E)}

omit [NormedSpace ℝ E] in
theorem supported_pi :
    W.Supported u ↔ ∀ j, W.Supported (fun i w => u i w j) := by
  constructor
  · intro h j i x hx hn
    exact (h i x hx hn).mono fun h => h.mono fun _ e => congrFun e j
  · intro h i x hx hn
    have he : Ev (∀ j, ∀ᶠ w in 𝓝 x, u i w j = 0) :=
      ev_forall_fin.mpr fun j => h j i x hx hn
    exact he.mono fun h => (eventually_all.mpr h).mono fun _ => funext

variable {p : Pair E}

theorem Bounds.cd (h : W.Bounds b R wt p) (hn : W.Normal)
    (k : ℕ) (i : Bool) (x : Hy (V 5)) (hx : W.Here i x) :
    Ev (ContDiffAt ℝ k (p i) x) := by
  cases i
  · exact (h.under x hx k).cd
  · rcases hx with hx|hx
    · filter_upwards [(h.under x hx.1 k).cd, h.low x hx] with _ h e
      exact h.congr_of_eventuallyEq e
    · filter_upwards [(h.under x hx.1 k).cd,
        (h.band x hx).mag.cd (hn x hx).awake k] with _ hu hd
      simpa only [sub_add_cancel] using hd.add hu

end Window

theorem fiber_mag {W : Window} {z : Hy (V 5)} {f : Hy (V 6 → E)} :
    Fiber W z b R f ↔ ∀ θ : Hy ℝ, Mag b (tx 1 (W.L z)) R f (tx θ z) := Iff.rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

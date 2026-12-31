module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyWeight

/-!
# Sharp Sobolev propagation and propagator leakage

We work with an abstract Galerkin generator, with sharp energy Meter.
This decouples propagation from construction of the generator and Meter.

The assumptions are packaged in `Track`: besides the Meter
comparison (`Rail`), we assume sharp commutator bounds and the
`Tilt` factorization for our log window observation. The goal is
`Track.bounds`: the resulting forward propagator has all sharp
Sobolev bounds and keeps bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Grow

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open scoped OpShortcut
open Rf

/-! ## Propagation criterion -/

section

open Rf.Energy Freq Set

variable {I : Type} [Freq]

/-- Sharp energy estimate setup. `model`: sharp Meter for a model generator
differing by a bounded operator. -/
public structure Rail (T : Hy ℝ) (G : Hy (ℝ → FOp 3 I I)) : Prop where
  short : Ev (T ≤ 1)
  gen : Ev (FGenOn (Icc 0 T) (cap N) G)
  model (S : Hy (Set (Port I))) (hS : Ev S.Finite) :
    ∃ A E, Meter S T 1 A E ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → OBd sharp 1 1 (G t - A t) 1

variable [Fintype I] {T τ t : Hy ℝ} {G : Hy (ℝ → FOp 3 I I)}

/-- Propagation setup: energy Rail, sharp scalar commutator estimate
and tilt. -/
public structure Track (γ : Hy (PS 3 → ℝ)) (f T : Hy ℝ) (G : Hy (ℝ → FOp 3 I I)) : Prop where
  length : Length γ
  fee : f ≺ₛ 1
  rail : Rail T G
  prompt {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → Prompt 1 1 (G t)
  tilt {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → Tilt γ f (G t)

namespace Rail

/-! ## Sobolev bounds -/

open Rf.CT

omit [Freq] in
private theorem sob_gap (a : ℝ) (U : FOp 3 I I) :
    (kick (fun z => ↑(brk z.2 ^ a)) U ∘ₗ scaleOp (-sobLog a)) =
      cloak (sobLog a) U - U := by
  classical
  have e : test I (fun z => ↑(brk z.2 ^ a)) = scaleOp (sobLog a) := by
    rw [test, shell_eq, qt_diag _ (fun ξ => ↑(brk ξ ^ a)), scaleOp]
    exact congrArg diagOp (funext fun _ => congrArg _ (exp_sobLog _ (brk_pos _)).symm)
  rw [kick_eq, e, LinearMap.sub_comp, cloak_eq, LinearMap.comp_assoc]
  apply congrArg
  apply LinearMap.ext
  intro x
  exact congrArg U (scale_cancel_right _ x)

omit [Freq] in
private theorem sob_cloak {U : Hy (FOp 3 I I)} (h : Prompt 1 1 U) (a : ℝ) :
    OBd sharp 1 1 (cloak (sobLog a) U - U) 1 := by
  have s : Symb sharp 1 0 a (fun z : PS 3 => (↑(brk z.2 ^ a) : ℂ)) :=
    (.map Complex.ofRealCLM (.brk_power le_rfl a))
  have b := (h.comm le_rfl s).bd 0
  simp only [inv_one, one_smul, add_sub_cancel_left, zero_add, vsob_zero] at b
  simpa only [one_mul, sob_gap] using b.comp (.of_ball (.of_forall (sob_cost_inv a)))

omit [Freq] in
private theorem earlier (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t)) :
    Ev (τ ∈ Icc 0 T) :=
  filter_all _i => ⟨(¡hτ).1, (¡hτ).2.trans (¡ht).2⟩

/-- Sharp Sobolev estimates from conjugating by a weight: a commutator
estimate keeps the error bounded. -/
private theorem sob (h : Rail T G) (g : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 T) → Prompt 1 1 (G r))
    (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t)) (a : ℝ) :
    OBd sharp (vsob a) (vsob a) (prop G t τ) 1 := by
  obtain ⟨_, _, m, d⟩ := h.model _ (.of_forall (finite_cap N))
  refine sob_uncloak_zero ((m.propagate h.short ht hτ accepts_one .rfl
    (h.gen.mono fun e => cloak_fgen (sobLog a) e) ?_).congr ?_)
  · intro r hr
    simpa only [sub_add_sub_cancel] using (sob_cloak (g r hr) a).add (d r hr)
  · exact filter_all _i => (cloak_prop _ ¡h.gen ¡ht ¡(earlier ht hτ)).symm

/-! ## Path estimate for an observation -/

variable {z κ : Hy ℝ}

section
variable {J : Type} {x : Hy (Arr J)} {S : Hy (Set J)}
omit [Freq]

private theorem unscale {b : Budget} {R : Hy ℝ} (hz : Ev (z ≠ 0))
    (tail : OBall b 1 (projOp Sᶜ x) z)
    (main : OBall b 1 (z⁻¹ • projOp S x) R)
    (hzR : z ≲[b] z*R) :
    OBall b 1 x (z*R) := by
  refine ((main.rsmul .rfl).add (tail.trans hzR)).congr (hz.mono fun nz => ?_)
  rw [smul_inv_smul₀ nz, projOp_add_compl]

/-- The source criterion for a path value `x`.
If the path value fits in an L² ball, the source must fit with cost κ.
Only tested at radii not smaller than the target `z`. -/
def Source (x src : Hy (Arr J)) (z κ : Hy ℝ) : Prop :=
  ∀ R : Hy ℝ, z ≲[sharp] R → OBall sharp 1 x R → OBall sharp 1 src (κ*R)

private theorem supp_scale (S : Set J) (x : Arr J) (c : ℝ) :
    Supported S (c • projOp S x) :=
  fun i hi => by rw [Pi.smul_apply, supported_projOp S x i hi, smul_zero]

/-- To estimate `x`, use the source criterion with `R = z` times one
plus the scaled norm of the finite part. Here we verify the source
condition for this truncated and scaled path as required by `Meter.path`:
the source size must cost at most κ times one plus the norm. -/
private theorem one_step {A B : Hy (Op J J)} {y : Hy (Arr J)}
    (hz : Ev (z ≠ 0)) (fs : Ev S.Finite) (box : Ev (Box S S B))
    (tail : OBall sharp 1 (projOp Sᶜ x) z)
    (diff : OBd sharp 1 1 (B - A) κ)
    (g : Source x (y - B x) z κ) :
    OBall sharp 1 (z⁻¹ • projOp S y - A (z⁻¹ • projOp S x))
      (κ * (1 + wnorm 1 (z⁻¹ • projOp S x))) := by
  let p : Hy (Arr J) := z⁻¹ • projOp S x
  let r : Hy ℝ := 1 + wnorm 1 p
  have b : OBall sharp 1 p r := .of_ball (fs.mono fun f =>
    (((supp_scale S x z⁻¹).finSupp f).fits 1).self.mono
      (le_add_of_nonneg_left zero_le_one))
  have low : 1 ≲[sharp] r := .of_le (.of_forall zero_le_one)
    (.of_forall (le_add_of_nonneg_right (wnorm_nonneg 1 p)))
  have scale : z ≲[sharp] z*r := by simpa only [mul_one] using (Budget.Bound.refl z).mul low
  have lead : OBall sharp 1 (z⁻¹ • projOp S (y - B x)) (κ*r) :=
    (((g _ scale (unscale hz tail b scale)).proj S).rsmul .rfl).trans
      (.of_ev_eq (hz.mono fun nz => by rw [mul_left_comm, inv_mul_cancel_left₀ nz]))
  refine (lead.add (diff.ap b)).congr (box.mono fun e => ?_)
  dsimp only [p]
  rw [map_sub, (e.out.write x).proj, smul_sub, LinearMap.sub_apply,
    LinearMap.map_smul_of_tower, e.inp.proj, sub_add_sub_cancel]

end

abbrev Ahead (τ T t : Hy ℝ) :=
  Ev (t ∈ Icc 0 T) ∧ Ev (τ ∈ Icc 0 t)

/-- Finite path with known forward L² bound. -/
structure Ride (τ T : Hy ℝ) (G : Hy (ℝ → FOp 3 I I)) (v : Hy (Traj (Port I))) : Prop where
  deriv : Ev (PathDerivOn (Icc 0 T) v (fun t => G t (v t)))
  fin : Ev (∃ S : Set (Port I), S.Finite ∧ ∀ t ∈ Icc 0 T,
    Supported S (v t) ∧ Supported S (G t (v t)))
  bound {t : Hy ℝ} : Ahead τ T t → OBall sharp 1 (v t) 1

variable {v : Hy (Traj (Port I))}

/-- Sharp energy applied to an observation `test q` of a path.
The output may not itself be finitely supported, so run the estimate
on a large finite truncation `S`. -/
private theorem observe (h : Rail T G) (hv : Ride τ T G v)
    (hz : Ev (z ≠ 0)) {b : Budget} (fee : Accepts b κ) (hk : 1 ≲[sharp] κ)
    (S : Hy (Set (Port I))) (fs : Ev S.Finite) (cs : Ev (cap N ⊆ S))
    {q : Hy (PS 3 → ℂ)} (init : Ev (test I q (v τ) = 0))
    (tail : ∀ t : Hy ℝ, Ahead τ T t → OBall sharp 1 (projOp Sᶜ (test I q (v t))) z)
    (src : ∀ t : Hy ℝ, Ahead τ T t →
      Source (test I q (v t)) (kick q (G t) (v t)) z κ)
    (ht : Ahead τ T t) :
    OBall b 1 (test I q (v t)) z := by
  obtain ⟨_, _, m, d⟩ := h.model S fs
  let P : Hy (FOp 3 I I) := z⁻¹ • (projOp S ∘ₗ test I q)
  have main : OBall b 1 (z⁻¹ • projOp S (test I q (v t))) 1 := by
    apply m.path h.short ht.1 ht.2 fee hk (x := fun t => P (v t)) (x' := fun t => P (G t (v t)))
    · exact filter_all _i => by
        obtain ⟨_, f, supp⟩ := ¡hv.fin
        exact op_deriv f ¡hv.deriv supp _
    · exact .of_forall (fun _ _ => ⟨supp_scale _ _ _, supp_scale _ _ _⟩)
    · apply RBall.zero.congr
      exact init.mono fun e => by simp only [P, LinearMap.smul_apply, LinearMap.comp_apply,
        e, map_zero, smul_zero]
    · intro r hr rτ
      have a : Ahead τ T r :=
        ⟨hr, filter_all _i => ⟨(¡(ht.2)).1, ¡rτ⟩⟩
      exact one_step hz fs (filter_all _i => ((¡h.gen).box ¡hr).mono ¡cs ¡cs)
        (tail r a) ((d r hr).trans hk) (src r a)
  simpa only [mul_one] using unscale hz ((tail t ht).mono fee.enlarge) main
    (.of_ev_eq (.of_forall (mul_one z).symm))

variable (h : Rail T G)
  (g : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 T) → Prompt 1 1 (G r))

include h g in
private theorem column (hτ : Ev (τ ∈ Icc 0 T)) (i : Hy (Port I)) :
    Ride τ T G (fun t => prop G t τ (unit i)) where
  deriv := filter_all _i => (¡h.gen).prop_deriv ¡hτ _
  fin := filter_all _i => by
    have e := (¡h.gen).enlarge (subset_insert i (cap N)) ((¡h.gen).finite.insert i)
    exact ⟨_, e.finite, fun _ ht =>
      ⟨e.prop_supported ¡hτ ht (supported_unit (mem_insert _ _)), (e.box ht).out.write _⟩⟩
  bound ht := by
    have w := h.sob g ht.1 ht.2 0
    simp only [vsob_zero] at w
    exact w.ap₁ (.of_ball (.of_forall (ball_unit ..)))

variable [Later]

omit [Fintype I] in
private theorem low {U : Hy (FOp 3 I I)}
    (u : ∀ a, OBd sharp (vsob a) (vsob a) U 1)
    {i j : Hy (Port I)} (hi : 1 ≺ₛ mass i) (hj : mass j ≲ₛ 1) :
    Tiny ‖mat U j i‖ := by
  apply tiny_of_growth hi (.refl 1)
  intro k
  have e : (mass j ^ k)⁻¹ * ‖mat U j i‖ ≲ₛ (mass i ^ k)⁻¹ := by
    simpa only [vsob_apply, sob_apply, mass, Real.rpow_neg (brk_pos _).le, Real.rpow_natCast, one_mul]
      using ((u (-k)).mat_le j i).mono sharp_le
  have ni : Ev (mass i ^ k ≠ 0) := .of_forall (pow_ne_zero _ (mass_pos _).ne')
  have nj : Ev (mass j ^ k ≠ 0) := .of_forall (pow_ne_zero _ (mass_pos _).ne')
  have b : mass j ^ k ≲ₛ 1 := by simpa only [one_pow] using hj.pow k
  ugrow [e, ni, nj, b]

include h g in
/-- To prove leakage it remains to get tiny entries for power-large targets;
otherwise Sobolev bounds suffice. -/
private theorem via_high (ht : Ahead τ T t)
    (high : ∀ i j : Hy (Port I), ¬ mass i ≐[sharp] mass j → 1 ≺ₛ mass j →
      ∀ v : Hy (Traj (Port I)), Ride τ T G v → Ev (v τ = unit i) → Tiny ‖v t j‖) :
    PropBounds (prop G t τ) := by
  have hτ := earlier ht.1 ht.2
  have b := h.sob g ht.1 ht.2
  refine ⟨b, AcrossBox.keeps
    (AcrossBox.box_sub (filter_all _i => (¡h.gen).prop_sub_box ¡hτ ¡(ht.1))) ?_⟩
  intro i j gap
  by_cases p : mass j ≲ₛ 1
  · exact low b (gap.2.resolve_right (fun s => s p)) p
  · exact high i j gap.1 p _ (h.column g hτ i) (.of_forall (by intro; rw [prop_self]; rfl))

end Rail

end

/-!
## Leakage of the propagator

Induct through log windows centered at a tall target and away from the
initial frequency. At each step, observe with exponential tint; the
`Tilt` factorization closes the observation estimate, gaining a small
power. Iteration yields tiny entries.
-/

section

open Freq Rail Wide Set

variable {I : Type} [Fintype I]

section Masks

private theorem match_mask (s : Set (Λ 3)) {a b : MSym 3 I I}
    (h : ∀ l ∈ s, ∀ x, a (x, freq l) = b (x, freq l)) :
    qt 0 a ∘ₗ projOp (Prod.fst ⁻¹' s) =
      qt 0 b ∘ₗ projOp (Prod.fst ⁻¹' s) := by
  classical
  have mask : projOp (Prod.fst ⁻¹' s : Set (Port I)) = diagOp (fun i => s.indicator 1 i.1) :=
    congrArg diagOp (funext fun i => by by_cases e : i.1 ∈ s <;> simp [Set.indicator, e])
  rw [mask, qt, LinearMap.comp_apply, LinearMap.comp_apply,
    matK_comp_diagOp _ (s.indicator 1), matK_comp_diagOp _ (s.indicator 1)]
  apply congrArg matK
  funext k l
  by_cases e : l ∈ s
  · change _ • xhat a _ (qtCenter 0 k l) = _ • xhat b _ _
    rw [qtCenter, zero_smul, add_zero, xhat, xhat, funext (h l e)]
  · rw [indicator_of_notMem e, zero_smul, zero_smul]

private theorem solid (s : Set (Λ 3)) (q : PS 3 → ℂ) (c : ℝ)
    (h : ∀ l ∈ s, ∀ x, q (x, freq l) = c) (y : FSeq 3 I) :
    test I q (projOp (Prod.fst ⁻¹' s) y) = c • projOp (Prod.fst ⁻¹' s) y := by
  classical
  have e := match_mask s (a := shell I q) (b := (c : ℂ) • 1) (by
    intro l hl x
    simp only [shell_eq, h l hl, Pi.smul_apply, Pi.one_apply])
  rw [map_smul, qt_one] at e
  have g := LinearMap.congr_fun e y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Complex.coe_smul] at g
  exact g

end Masks

variable [Freq] {p W : Hy ℝ} {Q : Hy (FOp 3 I I)}

/-- Plateau and support properties of the observation. -/
structure Mask (p W : Hy ℝ) (Q : Hy (FOp 3 I I)) : Prop where
  pay : Paid subpow 0 Q
  read : Ev (InSupp (win p W 5) Q)
  core : Ev (∀ y, Q (projOp (win p W 2) y) = (1-N⁻¹) • projOp (win p W 2) y)

private theorem tint_mask [Later] [QTAPI] {γ : Hy (PS 3 → ℝ)}
    (l : Length γ) (p : Hy ℝ) (w : Wide W) :
    Mask p W (test I (tint γ p W)) where
  pay := paid_test _ (tint_sym l p w)
  core := (tint_core l p w).mono fun h =>
    solid {k | (k, ()) ∈ win p W 2} _ _ (fun k => h (k, ()))
  read := (tint_blank l p w).mono fun h => by
    apply LinearMap.ext
    intro x
    have z : test I (tint γ p W) (projOp (win p W 5)ᶜ x) = 0 := by
      exact (solid {k | (k, ()) ∉ win p W 5} (tint γ p W) 0
        (fun k g y => (h (k, ()) g y).trans Complex.ofReal_zero.symm) x).trans (zero_smul ..)
    rw [← sub_projOp, map_sub] at z
    exact (sub_eq_zero.mp z).symm

omit [Fintype I] [Freq] in
private theorem wider (p W : ℝ) {a c : ℝ} (h : a ≤ c) :
    win (I := I) p W a ⊆ win p W c := fun _ g => le_trans g h

variable {z : Hy ℝ}

omit [Freq] in
private theorem cash {J : Type} {b : Budget} {y : Hy (Arr J)} (h : RBall b.Little 1 y z) :
    OBall sharp 1 y z := by
  obtain ⟨_, a, c⟩ := h
  exact ⟨_, a, c.elim (fun e => .trans (.of_ev_eq e) .zero)
    (fun d => .of_abs_le (d.strict.lt.mono fun h => h.le))⟩

variable [Later] {y : Hy (FSeq 3 I)}

omit [Fintype I] in
private theorem cashMute {B : Hy (FOp 3 I I)} (h : Mute B)
    (v : OBall sharp 1 y 1) (g : 1 ≲[poly] z) :
    OBall sharp 1 (B y) z := by
  have a := h 0 0
  rw [vsob_zero] at a
  exact cash ((a.ap_one ((v.mono sharp_le).mono subpow_le_poly)).trans g)

namespace Mask

omit [Fintype I]
variable (m : Mask p W Q)
include m

omit [Later] in
private theorem initial (w : Wide W) {i : Hy (Port I)} (g : Gap (mass i) p W) :
    Ev (Q (unit i) = 0) :=
  filter_all _i => by
    have s := supported_unit (show i ∈ (win p W 5)ᶜ from ¡(w.outside g 5))
    exact ((¡m.read).read (fun j hj => s j (not_not.mpr hj))).trans (map_zero _)

omit [Later] in
private theorem read6 : Ev (InSupp (win p W 6) Q) :=
  m.read.mono fun h => h.mono (wider _ _ (by norm_num))

variable (w : Wide W) (e : High p) (v : OBall sharp 1 y 1) (g : 1 ≲[poly] z)
include w e v g

private theorem tail (S : Hy (Set (Port I))) (s : Ev (win p W 6 ⊆ S)) :
    OBall sharp 1 (projOp Sᶜ (Q y)) z := by
  have h := cashMute (m.pay.in_tall (w.apart p (by norm_num : (5:ℝ)<6)).symm (w.tall e _)) v g
  exact (h.proj Sᶜ).congr (filter_all _i => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (¡m.read).proj, projOp_projOp,
      inter_eq_self_of_subset_left (compl_subset_compl.mpr ¡s)])

private theorem remote {U : Hy (FOp 3 I I)} (u : Paid sharp 1 U) :
    OBall sharp 1 (((Q ∘ₗ U) - (U ∘ₗ Q)) (projOp (win p W 6)ᶜ y)) z := by
  have a := (u.mono_budget sharp_le).out_tall (w.apart p (by norm_num : (5:ℝ)<6)) (w.tall e _)
  exact (cashMute (a.left (m.pay.ord.mono_budget subpow_le_poly)) v g).congr (filter_all _i => by
    have b : Q (projOp (win p W 6)ᶜ y) = 0 := by
      rw [← sub_projOp, map_sub, (¡m.read6).proj, sub_self]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, (¡m.read).proj,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, b, map_zero, sub_zero])

/-- Recover just inside the plateau if the observation is small. -/
private theorem recover (h : OBall subpow 1 (Q y) z) :
    OBall subpow 1 (projOp (win p W 1) y) z := by
  have a := cashMute (m.pay.out_tall (w.apart p (by norm_num : (1:ℝ)<2)) (w.tall e _)) v g
  have b := (h.proj (win p W 1)).sub (a.mono sharp_le)
  have c : 1 ≲ₛ (1-N⁻¹) := by ugrow [Freq.huge.one_strict]
  have d := b.rsmul (show (1-N⁻¹)⁻¹ ≲ₛ 1 by ugrow [c])
  simp only [one_mul] at d
  exact d.congr (filter_all _i => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, ← map_sub, ← sub_projOp,
      sub_sub_cancel, (¡m.core) y, LinearMap.map_smul_of_tower, projOp_projOp,
      inter_eq_self_of_subset_left (wider _ _ (by norm_num)), inv_smul_smul₀
        ¡(c.nz (.of_forall one_ne_zero))])

end Mask

/-! ## Price of an induction step -/

variable {f r : Hy ℝ}

/-- Step size: power-small, but well above all three small
parameters. -/
structure Gain (p f r : Hy ℝ) : Prop where
  small : r ≺ₛ 1
  base : N⁻¹ ≺ₛ r
  fee : f ≺ₛ r
  freq : p⁻¹ ≺ₛ r

omit [Later] in
private theorem find_gain (h : High p) (s : f ≺ₛ 1) : ∃ r, Gain p f r := by
  let t : Hy ℝ := N⁻¹ + |f| + p⁻¹
  have t1 : t ≺ₛ 1 := by
    unfold t; ugrow [s, h.tall, show 1 ≺ₛ N from Freq.huge.one_strict]
  have low : N⁻¹ ≲ₛ t ∧ f ≲ₛ t ∧ p⁻¹ ≲ₛ t := by
    unfold t; ugrow [h.pos, Freq.huge.pos]
  obtain ⟨r, _, a, b⟩ := between (low.1.nz (Freq.huge.pos.mono fun e => inv_ne_zero e.ne')) t1
  exact ⟨r, b, low.1.trans_strict a, low.2.1.trans_strict a, low.2.2.trans_strict a⟩

omit [Later] in
private theorem Gain.floor (h : Gain p f r) (n : ℕ) : 1 ≲[poly] r ^ n := by
  have b := h.base.bound.mono subpow_le_poly
  have z : 1 ≲[poly] r := by ugrow [show N ≐[poly] 1 from Freq.huge.same_poly, b, Freq.huge.pos]
  simpa only [one_pow] using z.pow n

omit [Later] in
private theorem step_cash {d : Hy ℝ} (g : d ≺ₛ r) {n : ℕ} {J : Type} {x : Hy (Arr J)}
    (b : OBall subpow 1 x (d * r ^ n)) :
    OBall sharp 1 x (r ^ (n+1)) := by
  simp only [pow_succ']
  exact cash (b.trans_rel (g.mul_bound .rfl
    (g.nz.mono fun p => pow_ne_zero _ p)).little)

omit [Fintype I] [Later] in
private theorem step_lower {A : Hy (Set (Port I))} (t : Tall A p)
    {F : Hy (FOp 3 I I)} (b : OrdOp subpow (-1) F)
    (g : p⁻¹ ≺ₛ r) {n : ℕ}
    (h : OBall subpow 1 (projOp A y) (r ^ n)) :
    OBall sharp 1 (F (projOp A y)) (r ^ (n+1)) := by
  have s := t.gain (-1) 1
  simp only [Nat.cast_one, neg_add_cancel, vsob_zero, pow_one] at s
  have q := s.ap h
  simp only [projOp_projOp, inter_self] at q
  have o := b.bd 0
  rw [zero_add, vsob_zero] at o
  exact step_cash g (o.ap₁ q)

variable {γ : Hy (PS 3 → ℝ)}

/-- Source term for observation of a solution by `Q`.
Use the previous estimate on the wider window. -/
private theorem step_source {U : Hy (FOp 3 I I)}
    (u : Paid sharp 1 U) (t : Tilt γ f U) (w : Wide W) (e : High p) (g : Gain p f r)
    (m : Mask p W (test I (tint γ p W))) (v : OBall sharp 1 y 1) {n : ℕ}
    (h : OBall subpow 1 (projOp (win p W 6) y) (r ^ n)) :
    Source (test I (tint γ p W) y) (kick (tint γ p W) U y) (r ^ (n+1)) (slope W) := by
  let Q : Hy (FOp 3 I I) := test I (tint γ p W)
  let L : Hy (FOp 3 I I) := kick (tint γ p W) U
  let i : Hy (Set (Port I)) := win p W 6
  intro R j b
  have cost : r ^ (n+1) ≲[sharp] slope W * R := by simpa only [one_mul] using w.slope_low.mul j
  -- Far window: rely only on generator leakage and mask support.
  have far : OBall sharp 1 (L (projOp iᶜ y)) (r ^ (n+1)) :=
    m.remote w e v (g.floor _) u
  -- Near: apply Tilt.
  obtain ⟨B, E, fb, fe, fresh⟩ := t p W w
  have ad : OBall sharp 1 (Q (projOp i y)) R :=
    b.congr (m.read6.mono fun q => (q.proj y).symm)
  have main := fb.ap (ad.add ((step_cash g.base (h.rsmul .rfl)).trans j))
  have small := step_cash g.fee (fe.ap h)
  have low := step_lower (w.tall e _) fresh g.freq h

  have near : OBall sharp 1 (L (projOp i y)) (slope W * R) := by
    simpa only [L, i, Q, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_add_cancel] using
      (((low.add small).trans cost).add main)
  exact (near.add (far.trans cost)).congr (.of_forall (by
    intro; rw [← map_add, projOp_add_compl]))

/-! ## Iteration -/

variable [QTAPI] {τ T : Hy ℝ} {G : Hy (ℝ → FOp 3 I I)} (h : Track γ f T G)
include h

/-- Iteratively improve the estimates on any window, gaining a power of r
at each step. -/
private theorem ladder {v : Hy (Traj (Port I))} (s : Ride τ T G v)
    {i : Hy (Port I)} (a : Ev (v τ = unit i)) (e : High p) (g : Gain p f r) (n : ℕ) :
    ∀ {W : Hy ℝ}, Wide W → Gap (mass i) p W →
      ∀ {t : Hy ℝ}, Ahead τ T t → OBall subpow 1 (projOp (win p W 1) (v t)) (r ^ n) := by
  induction n with
  | zero =>
    intro W _ _ t ht
    simpa only [pow_zero] using ((s.bound ht).mono sharp_le).proj (win p W 1)
  | succ n ih =>
    intro W w d t ht
    have m := tint_mask (I := I) h.length p w
    have b := g.floor (n+1)
    apply m.recover w e (s.bound ht) b
    refine h.rail.observe s (b.nz (.of_forall one_ne_zero)) w.labor w.slope_low
      (win p W 6 ∪ cap N) ?_ (.of_forall Or.inr) ?_ ?_ ?_ ht
    · exact w.pos.mono fun z => (win_finite _ _ _ z).union (finite_cap _)
    · exact filter_all _i => by rw [¡a, ¡(m.initial w d)]
    · exact fun _ ht => m.tail w e (s.bound ht) b _ (.of_forall Or.inl)
    · intro _ ht
      apply step_source (h.prompt ht.1).paid (h.tilt ht.1) w e g m (s.bound ht)
      have c : (0 : ℝ) < 6 := by norm_num
      simpa only [win_grow _ _ c] using ih (w.grow c) (d.grow 6) ht

public theorem Track.bounds {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t)) :
    PropBounds (prop G t τ) := by
  apply h.rail.via_high (fun _ => h.prompt) ⟨ht, hτ⟩
  intro i j diff high v s a
  have e : High (mass j) := ⟨.of_forall (mass_pos _), high⟩
  obtain ⟨r, g⟩ := find_gain e h.fee
  obtain ⟨W, w, d⟩ := find_window (.of_forall (mass_pos _)) e.pos diff
  apply tiny_of_decay g.small (.refl 1)
  intro n
  simp only [mul_one]
  have x := (ladder h s a e g n w d ⟨ht, hτ⟩).coord j
  simp only [Wt.one_apply, one_mul] at x
  exact .trans (.of_ev_eq (.of_forall (congrArg _ (projOp_eqOn (win_self j W)).symm))) x

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power

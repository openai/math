module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic
public import OAI.ArithmeticGeometry.Langlands.FF.Theta
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt

/-!
# Galois action on annulus rings
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.B

open NumberTheory.Langlands

open Filter Topology

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {I J : Region}

section Parameter
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
  [IsUltrametricDist S] [CharP S p] [PerfectRing S p]

/-- Functoriality with parameters. -/
lemma continuous_map_family {X : Type*} [TopologicalSpace X]
    (f : X → R →+* S) (hf : ∀ i x, ‖f i x‖ ≤ ‖x‖)
    (cont : ∀ x, Continuous (fun i => f i x)) :
    Continuous (fun z : X × B p R I => map p I (f z.1) (hf z.1) z.2) := by
  let F i := map p I (f i) (hf i)
  have h {y : B p R I}
      (hy : y ∈ Submodule.span ℚ_[p] (teich p I '' {x : R | I.plus → ‖x‖ ≤ 1})) :
      Continuous (fun i => F i y) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [F, map_teich x hx]
      exact continuous_teich.comp (cont x)
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ _ _ ih₁ ih₂ => simp only [map_add]; exact ih₁.add ih₂
    | smul c _ _ ih => simp only [map_smul]; exact continuous_const.smul ih
  rw [continuous_iff_continuousAt]
  intro z
  refine (tendsto_iff _).mpr fun s hs => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp (dense_teich z.2)
    {y | gauss s (z.2 - y) < ε}
    (isOpen_lt ((continuous_gauss s).comp (continuous_const.sub continuous_id)) continuous_const)
    (by simpa using hε)
  have h1 : ∀ᶠ w in 𝓝 z, gauss s (w.2 - y) < ε :=
    (isOpen_lt ((continuous_gauss s).comp (continuous_snd.sub continuous_const))
      continuous_const).mem_nhds hy
  have h2 : ∀ᶠ w in 𝓝 z, gauss s (F w.1 y - F z.1 y) < ε :=
    (isOpen_lt ((continuous_gauss s).comp (((h hy').comp continuous_fst).sub continuous_const))
      continuous_const).mem_nhds (by simpa using hε)
  filter_upwards [h1, h2] with w hw hw'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gauss_nonneg ..)]
  change gauss s (F w.1 w.2 - F z.1 z.2) < ε
  rw [show F w.1 w.2 - F z.1 z.2 =
    F w.1 (w.2 - y) + (F w.1 y - F z.1 y) - F z.1 (z.2 - y) by rw [map_sub, map_sub]; abel]
  exact (gauss_sub ..).trans_lt (max_lt
    ((gauss_add ..).trans_lt (max_lt ((gauss_map_le hs _).trans_lt hw) hw'))
    ((gauss_map_le hs _).trans_lt hy))

end Parameter

variable (I) in
/-- Galois action by functoriality. -/
def galois (g : Gp p) : Bt p (Cp p) I →ₐ[ℚ_[p]] Bt p (Cp p) I :=
  map p I (Tilt.galois g) (fun x => (Tilt.norm_smul_galois g x).le)

instance : SMul (Gp p) (Bt p (Cp p) I) := ⟨fun g => galois I g⟩

lemma galois_apply (g : Gp p) (x : Bt p (Cp p) I) : galois I g x = g • x := rfl

instance : MulSemiringAction (Gp p) (Bt p (Cp p) I) where
  one_smul x := map_eq_id (fun a => one_smul (Gp p) a) x
  mul_smul g h x := by
    change galois _ _ _ = galois _ _ (galois _ _ _)
    symm
    exact transport_transport (fun a => (mul_smul g h a).symm) _
  smul_zero g := map_zero (galois I g)
  smul_add g := map_add (galois I g)
  smul_one g := map_one (galois I g)
  smul_mul g := map_mul (galois I g)

instance : SMulCommClass (Gp p) ℚ_[p] (Bt p (Cp p) I) :=
  ⟨fun g _ _ => map_smul (galois I g) _ _⟩

instance : SMulCommClass ℚ_[p] (Gp p) (Bt p (Cp p) I) := .symm _ _ _

instance : ContinuousSMul (Gp p) (Bt p (Cp p) I) where
  continuous_smul := continuous_map_family Tilt.galois _
    (fun _ => continuous_id.smul continuous_const)

variable (g : Gp p) (x : Bt p (Cp p) I)

lemma smul_teich (y : Tilt p (Cp p)) (hy : I.plus → ‖y‖ ≤ 1) :
    g • teich p I y = teich p I (g • y) :=
  map_teich y hy

lemma res_smul (h : J ≤ I) : res p _ h (g • x) = g • res p _ h x :=
  (map_res _).symm

lemma phi_smul (n : ℤ) (h : Region.Fits ((p : ℝ) ^ n) I J) :
    phi p _ n h (g • x) = g • phi p _ n h x :=
  (map_phi _).symm

lemma frob_smul (x : Bt p (Cp p) .allPlus) :
    frob p _ (g • x) = g • frob p _ x :=
  phi_smul g x _ _

lemma gauss_smul_galois {s : ℝ} (hs : s ∈ I) : gauss s (g • x) = gauss s x :=
  gauss_map (Tilt.norm_smul_galois g) hs _

lemma norm_smul_galois [I.IsBounded] : ‖g • x‖ = ‖x‖ := by
  apply eq_of_forall_ge_iff
  intro r
  rw [norm_le_iff, norm_le_iff]
  exact forall₂_congr fun s hs => by rw [gauss_smul_galois _ _ hs]

instance [I.IsBounded] : IsIsometricSMul (Gp p) (Bt p (Cp p) I) where
  isometry_smul g := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul_galois]

lemma theta_smul [Theta] (x : Bt p (Cp p) .unit) :
    theta p _ (g • x) = g • theta p _ x := by
  refine induction_on (P := fun x => theta p _ (g • x) = g • theta p _ x) x
    (isClosed_eq (continuous_theta.comp (continuous_const_smul g))
      (continuous_const.smul continuous_theta)) ?_ ?_ ?_
  · intro a ha
    rw [smul_teich g a ha, theta_teich, theta_teich, Tilt.sharp_smul]
  · intro x y hx hy
    rw [smul_add, map_add, map_add, smul_add, hx, hy]
  · intro c x hx
    rw [smul_comm g c, map_smul, hx, map_smul, smul_comm g c]

end OAI.ArithmeticGeometry.Langlands.FF.B

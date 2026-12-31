module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Convergence of Taylor coefficients and rescalings

* At zero, `TendsJet` amounts to convergence of coefficients (assuming
  regularity). The Taylor polynomials themselves converge smoothly.
* `TendsJet.zoom_piece`: rescaling when all lower coefficients vanish.
* `TendsJet.zoom`: first-order zoom, at arbitrary points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} {l : Filter ι} {n m : ℕ} {k : ℕ∞ω}

section Taylor
open Extensions

open Taylor

variable {α : Type*} [Fintype α] [DecidableEq α]
  {f : ι → (α → ℝ) → E} {f₀ : (α → ℝ) → E}
  {x : ι → α → ℝ} {x₀ : α → ℝ} {S : Finset (Multiset α)}

lemma TendsJet.pd_right (h : TendsJet n l f x f₀ x₀)
    (a : α) (hm : m + 1 ≤ n) :
    TendsJet m l (fun i => pd a (f i)) x (pd a f₀) x₀ :=
  (h.fderiv_right hm).clm_apply (.fixed (c := Pi.single a 1))

lemma TendsJet.pds_right (h : TendsJet n l f x f₀ x₀)
    (t : List α) (hm : m + t.length ≤ n) :
    TendsJet m l (fun i => pds t (f i)) x (pds t f₀) x₀ := by
  induction t generalizing m with
  | nil => exact h.of_le hm
  | cons a t ih =>
    rw [List.length_cons, add_comm _ 1, ← add_assoc] at hm
    exact (ih hm).pd_right a le_rfl

lemma TendsJet.tendsto_coeff (h : TendsJet n l f (fun _ => 0) f₀ 0)
    {s : Multiset α} (hs : s.card ≤ n) :
    Tendsto (fun i => coeff (f i) s) l (𝓝 (coeff f₀ s)) :=
  (h.pds_right s.toList (m := 0) (by simpa using hs)).tendsto

lemma TendsCAt.tendsto_coeff (h : TendsCAt k l f f₀ 0)
    {s : Multiset α} (hs : s.card ≤ k) :
    Tendsto (fun i => coeff (f i) s) l (𝓝 (coeff f₀ s)) :=
  ((h.of_le hs).tendsJet tendsto_const_nhds).tendsto_coeff le_rfl

lemma TendsJet.tendsto_pack (h : TendsJet n l f (fun _ => 0) f₀ 0)
    (hs : ∀ s ∈ S, s.card ≤ n) :
    Tendsto (fun i => pack S (f i)) l (𝓝 (pack S f₀)) :=
  tendsto_pi_nhds.mpr fun s => h.tendsto_coeff (hs _ s.property)

lemma TendsCAt.tendsto_pack (h : TendsCAt k l f f₀ 0)
    (hs : ∀ s ∈ S, s.card ≤ k) :
    Tendsto (fun i => pack S (f i)) l (𝓝 (pack S f₀)) :=
  tendsto_pi_nhds.mpr fun s => h.tendsto_coeff (hs _ s.property)

lemma tendsCAt_unpack {a : ι → S → E} {a₀ : S → E} (ha : Tendsto a l (𝓝 a₀)) :
    TendsCAt k l (fun i => unpack (a i)) (unpack a₀) x₀ :=
  ((tendsCAt_const ha).prodMk tendsCAt_id).post contDiff_uncurry_unpack.contDiffAt

lemma tendsCAt_poly {a : ι → Multiset α → E} {a₀ : Multiset α → E}
    (ha : ∀ s ∈ S, Tendsto (fun i => a i s) l (𝓝 (a₀ s))) :
    TendsCAt k l (fun i => poly S (a i)) (poly S a₀) x₀ :=
  TendsCAt.sum fun s hs => (contDiff_mon s).contDiffAt.tendsCAt.smul (tendsCAt_const (ha s hs))

lemma TendsJet.tendsCAt_part (h : TendsJet n l f (fun _ => 0) f₀ 0)
    (hs : ∀ s ∈ S, s.card ≤ n) :
    TendsCAt k l (fun i => part S (f i)) (part S f₀) x₀ :=
  tendsCAt_poly fun s hs' => h.tendsto_coeff (hs s hs')

lemma TendsJet.tendsCAt_cut (h : TendsJet n l f (fun _ => 0) f₀ 0) :
    TendsCAt k l (fun i => cut n (f i)) (cut n f₀) x₀ :=
  h.tendsCAt_part fun _ => mem_through.mp

lemma TendsJet.tendsCAt_piece (h : TendsJet n l f (fun _ => 0) f₀ 0) :
    TendsCAt k l (fun i => piece n (f i)) (piece n f₀) x₀ :=
  h.tendsCAt_part fun _ hs => (mem_layer.mp hs).le

lemma TendsJet.of_coeff (hf : ∀ᶠ i in l, ContDiffAt ℝ n (f i) 0)
    (hf₀ : ContDiffAt ℝ n f₀ 0)
    (h : ∀ s : Multiset α, s.card ≤ n → Tendsto (fun i => coeff (f i) s) l (𝓝 (coeff f₀ s))) :
    TendsJet n l f (fun _ => 0) f₀ 0 := by
  refine ⟨hf₀, hf, fun k hk => ?_⟩
  rw [← iterated_cut_zero (hf₀.of_le (Nat.cast_le.mpr hk)) hk]
  have hc : TendsCAt n l (fun i => cut n (f i)) (cut n f₀) 0 :=
    tendsCAt_poly fun s hs => h s (mem_through.mp hs)
  exact ((hc.tendsJet tendsto_const_nhds).iter k hk).congr'
    (hf.mono fun _ hi => iterated_cut_zero (hi.of_le (Nat.cast_le.mpr hk)) hk)

lemma TendsJet.congr_cut {g : ι → (α → ℝ) → E} {g₀ : (α → ℝ) → E}
    (h : TendsJet n l f (fun _ => 0) f₀ 0)
    (hg : ∀ᶠ i in l, ContDiffAt ℝ n (g i) 0)
    (hg₀ : ContDiffAt ℝ n g₀ 0)
    (he : ∀ᶠ i in l, cut n (f i) = cut n (g i))
    (he₀ : cut n f₀ = cut n g₀) :
    TendsJet n l g (fun _ => 0) g₀ 0 := by
  refine of_coeff hg hg₀ (fun s hs => ?_)
  rw [← cut_eq_iff.mp he₀ s hs]
  exact (h.tendsto_coeff hs).congr' (he.mono fun _ hi => cut_eq_iff.mp hi s hs)

lemma TendsJet.cut_unique {g₀ : (α → ℝ) → E} [l.NeBot]
    (hf : TendsJet n l f (fun _ => 0) f₀ 0)
    (hg : TendsJet n l f (fun _ => 0) g₀ 0) :
    cut n f₀ = cut n g₀ :=
  cut_eq_iff.mpr fun _ hs => tendsto_nhds_unique (hf.tendsto_coeff hs) (hg.tendsto_coeff hs)

/-- Zoom to homogeneous degree `m` when all lower coefficients vanish.
No assumptions on the coefficients higher than `n`. -/
lemma TendsJet.zoom_piece (hf : TendsJet n l f (fun _ => 0) f₀ 0)
    (m : ℕ) (h : ∀ᶠ i in l, ∀ s : Multiset α, s.card < m → coeff (f i) s = 0)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ i in l, r i ≠ 0) :
    TendsJet n l (fun i x => (r i ^ m)⁻¹ • f i (r i • x)) (fun _ => 0)
      (piece m f₀) 0 := by
  refine of_coeff (hf.eventually_cd.mono fun i hi => ?_) isHom_piece.contDiffAt (fun s hs => ?_)
  · refine contDiffAt_const.smul (ContDiffAt.comp 0 ?_ (contDiffAt_id.const_smul (r i)))
    rwa [smul_zero]
  · rw [coeff_piece]
    by_cases hm : s.card < m
    · rw [ite_eq_right hm.ne]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hf.eventually_cd, h] with i hi hi'
      rw [coeff_const_smul, coeff_scale _ (hi.of_le (Nat.cast_le.mpr hs)), hi' _ hm,
        smul_zero, smul_zero]
    · have he : (if s.card = m then coeff f₀ s else 0) =
          (0 : ℝ) ^ (s.card - m) • coeff f₀ s := by
        split_ifs with hs
        · rw [hs, Nat.sub_self, pow_zero, one_smul]
        · rw [zero_pow (by omega), zero_smul]
      rw [he]
      refine ((hr.pow _).smul (hf.tendsto_coeff hs)).congr' ?_
      filter_upwards [hf.eventually_cd, hne] with i hi hi'
      rw [coeff_const_smul, coeff_scale _ (hi.of_le (Nat.cast_le.mpr hs)), smul_smul,
        pow_sub₀ _ hi' (not_lt.mp hm), mul_comm]

end Taylor

namespace TendsJet

variable {f : ι → E → F} {x : ι → E} {f₀ : E → F} {x₀ : E} {r : ι → ℝ}

lemma centered (hf : TendsJet n l f x f₀ x₀) :
    TendsJet n l (fun i y => f i (x i + y)) (fun _ => 0) (fun y => f₀ (x₀ + y)) 0 := by
  have aux {f : E → F} {x} (h : ContDiffAt ℝ n f x) :
      ContDiffAt ℝ n (fun y => f (x + y)) 0 :=
    ContDiffAt.comp (f := fun y => x + y) 0 (by rwa [add_zero])
      (contDiffAt_const.add contDiffAt_id)
  exact ⟨aux hf.cd, hf.eventually_cd.mono fun _ => aux,
    fun k hk => by simpa only [iteratedFDeriv_comp_add_left, add_zero] using hf.iter k hk⟩

lemma shrink (hf : TendsJet n l f x f₀ x₀) (hr : Tendsto r l (𝓝 0)) :
    TendsJet n l (fun i y => f i (x i + r i • y)) (fun _ => 0) (fun _ => f₀ x₀) 0 := by
  have sc : TendsJet n l (fun i (y : E) => r i • y) (fun _ => 0)
      (fun y => (0 : ℝ) • y) 0 :=
    (const hr).smul (id tendsto_const_nhds)
  simpa only [zero_smul, add_zero] using sc.andThen (hf.centered.congr_point
    (.of_forall fun _ => (smul_zero _).symm) (smul_zero _).symm)

/-- Centered increments linearize under zoom by any scalar tending to zero.
Same order, just at the level of jets. -/
lemma zoom (hf : TendsJet n l f x f₀ x₀)
    (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ i in l, r i ≠ 0) :
    TendsJet n l (fun i y => (r i)⁻¹ • (f i (x i + r i • y) - f i (x i)))
      (fun _ => 0) (fderiv ℝ f₀ x₀) 0 := by
  have ht : Tendsto (fun i => (r i)⁻¹ • (f i (x i + r i • 0) - f i (x i))) l
      (𝓝 (fderiv ℝ f₀ x₀ 0)) := by
    simp only [smul_zero, add_zero, sub_self, map_zero]
    exact tendsto_const_nhds
  cases n with
  | zero =>
    refine .zero ht ?_ (fderiv ℝ f₀ x₀).contDiff.contDiffAt
    filter_upwards [(hf.shrink hr).eventually_cd] with i hi
    rw [Nat.cast_zero] at hi
    exact (hi.sub contDiffAt_const).const_smul _
  | succ n =>
    refine .succ_of_hasFDerivAt ht ?_ (.of_forall fun _ => (fderiv ℝ f₀ x₀).hasFDerivAt)
      ((hf.fderiv_right le_rfl).shrink hr)
    filter_upwards [hf.eventually_cd, hne] with i hi hri
    have hs : Tendsto (fun y => x i + r i • y) (𝓝 0) (𝓝 (x i)) := by
      simpa using tendsto_const_nhds (x := x i) |>.add
        ((tendsto_const_nhds (x := r i)).smul (tendsto_id (x := 𝓝 (0 : E))))
    filter_upwards [hs.eventually (hi.eventually (by simp))] with y hy
    have hd := ((hy.differentiableAt (Nat.cast_ne_zero.mpr n.succ_ne_zero)).hasFDerivAt.comp
      (f := fun y => x i + r i • y) y
      (((hasFDerivAt_id y).const_smul (r i)).const_add (x i)))
    have hd := (hd.sub_const (f i (x i))).const_smul (r i)⁻¹
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, inv_smul_smul₀ hri] at hd
    exact hd

end TendsJet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsStair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Rem

V A.4, estimate 3 (Sobolev): nonlinear paralinearization remainder
on the torus. The costs can depend polynomially on the geometry
of the cover and kernel aperture and the coarse frequency scale.

* `bd_parRem_tame`: quantitative value estimate. This is where
  the smoothing gain enters directly; follow the telescoping
  argument in `Stair`, then glue over a partition of unity.
* `contDiff_parRemMap`, `norm_iteratedFDeriv_parRemMap`: smooth
  with bounds in the improved regularity. Here we avoid computing
  any field-level derivatives. Footing: a chord of `parRemMap`
  is itself a remainder on a doubled fiber (`RemTools.lift`).
  Apply the abstract variations argument of `Stair`; to estimate
  high finite differences in the improved regularity, it suffices
  to apply our value estimate on that doubled fiber!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Price
open scoped ContDiff

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- V A4 paralinearization remainder as a map on the bundled Sobolev space. -/
@[expose] def parRemMap (c : ConeCover d) (b : ℕ) (f : X d × (ι → ℝ) → ℝ)
    (t : ℝ) {s : ℝ} (u : ι → (tor d).Space s) : (tor d).Space t := by
  classical
  let y := parRem c b f (fun i => (u i).val)
  exact if h : (tor d).Has t y then ⟨y, h⟩ else 0

-- begin internal

open Stair Stair.Variations

section

variable {r : ℕ}

private theorem gluing (c : ConeCover d) (b : ℕ)
    {x : D d} {a v : ι → D d} (hx : Slow x) (ha : ∀ i, Slow (a i)) (hv : ∀ i, Slow (v i)) :
    x - ∑ i, para c b (a i) (v i) =
      ∑ j, c.localize j (x - ∑ i, (c.stub j).para b (a i) (v i)) := by
  unfold para
  conv => lhs; rw [Finset.sum_comm, ← c.sum_localize hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h i := (c.stub j).slow_para b (ha i) (hv i)
  rw [c.localize_sub j hx (Slow.sum _ (fun i _ => h i)),
    c.localize_sum j _ (fun i _ => h i)]

private theorem cb_syn {v : D d} {B : ℝ} (hv : Summable v) (h : CBdD r v B) :
    CBd r (synr v) B :=
  cb_re (cb_fc (per_syn _) (continuous_syn hv) (by rw [fc_syn hv]; exact h))

private theorem diff_bill (d r : ℕ) (s : ℝ) (hs : d/2 + r < s)
    (m : ℕ) (hm : s + 0.8*r + 1 < m) :
    ∃ P : Bill, ∀ (t : Tab) (c : ConeCover d) (b : ℕ), c.Fits t → 2^b ≤ t 0 →
      ∀ ⦃f : X d × (ι → ℝ) → ℝ⦄ ⦃u : ι → D d⦄ ⦃U L A⦄,
      FiberBd m f (pad d * U) L → 0 ≤ U → U ≤ t 0 → 0 ≤ A →
      (∀ i, CBdD r (u i) U) → (∀ i, (tor d).Bd s (u i) A) →
      (tor d).Bd (s+0.8*r) (parRem c b f u - fcr (fun x => f (x, 0))) (P t * L * A) := by
  obtain _|k := m
  · push_cast at hm; price only [hs, hm]
  push_cast at hm
  have rk : r ≤ k := by exact_mod_cast (show (r:ℝ) ≤ k by price only [hs, hm])
  obtain ⟨P, HP⟩ := ConeCover.bd_patch d (s+0.8*r)
  obtain ⟨Q, HQ⟩ := Frame.rem (ι := ι) d r k s (by price only [hs]) rk (by price only [hm])
  refine ⟨P*Q, fun t c b hc hb f u U L A hf U0 U' A0 bu hu => ?_⟩
  have su i := (hu i).has.tor_summable (by price only [hs])
  have hu' i : (tor d).Bd s (realD (u i)) A := (hu i).re
  unfold parRem compD fcr
  rw [sub_right_comm, Bill.mul_apply, mul_assoc (P.val _), mul_assoc (P.val _),
    gluing c b ((slow_fc _).sub (slow_fc _)) (fun _ => slow_fc _) (fun i => (hu' i).has.slow)]
  refine HP hc (fun j => ?_)
  let p : Frame d r ι :=
    ⟨fun x i => synr (u i) x, c.stub j, b, U, t,
      fun x l => funext fun i => congrArg Complex.re (per_syn (u i) x l),
      CBd.pi_iff.mpr ⟨U0, fun i => cb_syn (su i) (bu i)⟩, hc.aperture j, hb, U'⟩
  have e i : p.sig i = realD (u i) := fcr_synr (su i)
  have h := HQ p hf A0 (fun i => by rw [e]; exact hu' i)
  simp only [Frame.bulk, e] at h
  exact h

end

private theorem high_norm {s : ℝ} (y : ι → (tor d).Space s) (i : ι) :
    (tor d).Bd s (y i).val ‖y‖ :=
  (y i).property.bd.mono (norm_le_pi_norm y i)

private theorem embedding {r : ℕ} {s : ℝ} (hs : d/2+r < s) :
    ∃ D, 1 ≤ D ∧ ∀ (u : ι → (tor d).Space s) i, CBdD r (u i).val (D*‖u‖) := by
  obtain ⟨D, _, HD⟩ := cBdD_of_bd d r (by rwa [add_comm] : r + d/2 < s)
  exact ⟨_, le_max_left 1 D, fun u i => (HD (high_norm u i)).mono
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

-- end internal

/-- Quantitative smoothing. The norm in input H^s enters linearly,
with polynomial growth in the C^r norm. -/
theorem bd_parRem_tame (d : ℕ) (r : ℕ) (s : ℝ) (hs : d / 2 + r < s)
    (m : ℕ) (hm : s + 0.8*r + 1 < m) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (c : ConeCover d) (b : ℕ)
      ⦃f : X d × (ι → ℝ) → ℝ⦄ ⦃u : ι → D d⦄ ⦃U A L : ℝ⦄,
      FiberBd m f (C*U) L → 0 ≤ U → 0 ≤ A →
      (∀ i, CBdD r (u i) U) → (∀ i, (tor d).Bd s (u i) A) →

      let K := C * L * (c.cost N * 2^b * (1+U))^N
      (tor d).Bd (s + 0.8*r) (parRem c b f u) (K * (1+A)) ∧
      (tor d).Bd (s + 0.8*r) (parRem c b f u - fcr (fun x => f (x, 0))) (K * A) := /-impl-/ by
  obtain ⟨P, HP⟩ := diff_bill (ι := ι) d r s hs m hm
  obtain ⟨N, C, h1, h2, H⟩ := budget P d m le_rfl
  refine ⟨N, C, h1, fun c b f u U A L hf U0 A0 bu hu => ?_⟩
  have hR : 0 ≤ C*U := by positivity
  have hL := hf.nn hR
  specialize H (c.tabB b) U0 hL
  simp only [one_mul] at H
  obtain ⟨hr, t, h, ht, cost⟩ := H
  have diff := (HP t c b (fun i => (c.fits_tabB b i).trans (h i))
    ((c.coarse_tabB b).trans (h 0)) (hf.small hr) U0 ht A0 bu hu).mono (cost A0)
  refine ⟨?_, diff⟩
  rw [mul_add, mul_one, ← add_sub_cancel (fcr (fun x => f (x, 0))) (parRem c b f u)]
  refine ((hf.base hR h2 (by price only [hm])).mono
    (le_mul_of_one_le_right (by positivity) ?_)).add diff
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le ((c.tabB b).one_le N)
    (le_add_of_nonneg_right U0))

variable {r : ℕ} {s t : ℝ} (c : ConeCover d) (b : ℕ)
    {f : X d × (ι → ℝ) → ℝ}

theorem has_parRem (hs : d / 2 + r < s)
    (ht : t ≤ s + 0.8*r) {m : ℕ} (hm : s + 0.8*r + 1 < m)
    (hp : BasePer f) (hf : ContDiff ℝ m f)
    {u : ι → D d} (hu : ∀ i, (tor d).Has s (u i)) :
    (tor d).Has t (parRem c b f u) := /-impl-/ by
  obtain ⟨N, C, _, H⟩ := bd_parRem_tame (ι := ι) d r s hs m hm
  obtain ⟨D, hD, HD⟩ := embedding (ι := ι) hs
  let v : ι → (tor d).Space s := fun i => ⟨_, hu i⟩
  obtain ⟨L, _, hL⟩ := exists_fiberBd hp hf (C*(D*‖v‖))
  exact (H c b hL (by positivity) (norm_nonneg _)
    (HD v) (high_norm v)).1.has.lower ht

theorem val_parRemMap (hs : d / 2 + r < s)
    (ht : t ≤ s + 0.8*r) {m : ℕ} (hm : s + 0.8*r + 1 < m)
    (hp : BasePer f) (hf : ContDiff ℝ m f)
    (u : ι → (tor d).Space s) :
    (parRemMap c b f t u).val = parRem c b f (fun i => (u i).val) := /-impl-/ by
  unfold parRemMap
  simp [has_parRem c b hs ht hm hp hf (fun i => (u i).property)]

-- begin internal

namespace RemTools

/-! Repackage the formula, still with raw distribution outputs:
harmonics of superposition (`comp`) minus the para terms. -/

private abbrev Vec (ι : Type) := ι → ℝ
private abbrev NL (d : ℕ) (ι : Type) := X d × Vec ι → ℝ
private abbrev Y (d : ℕ) (s : ℝ) := (tor d).Space s

private def comp (u : ι → Y d s) (f : NL d ι) := compD f (fun i => (u i).val)

private def channel (u : Y d s) := ((tor d).reCLM s u).val

private theorem slow_ch (u : Y d s) : Slow (channel u) :=
  ((tor d).reCLM s u).property.slow

omit [Fintype ι] in
private theorem slow_comp (u : ι → Y d s) (f : NL d ι) : Slow (comp u f) :=
  slow_fc _

private def rem (u : ι → Y d s) (f : NL d ι) :=
  comp u f - ∑ i, para c b (comp u (vert i f)) (channel (u i))

omit [Fintype ι] in
private theorem comp_sub (hs : d/2 < s) (u : ι → Y d s)
    (hf : Continuous f) {g : NL d ι} (hg : Continuous g) :
    comp u (f-g) = comp u f - comp u g := by
  let view (x : X d) := (x, fun i => synrCLM hs (u i) x)
  have h : Continuous view :=
    continuous_id.prodMk (continuous_pi (fun i => (synrCLM hs (u i)).has.cont))
  change fcr (f ∘ view - g ∘ view) = fcr (f ∘ view) - fcr (g ∘ view)
  rw [eq_sub_iff_add_eq, ← fcr_add_cont ((hf.comp h).sub (hg.comp h)) (hg.comp h), sub_add_cancel]

private theorem cont_vert (hf : ContDiff ℝ 1 f) (i : ι) : Continuous (vert i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem rem_sub (hs : d/2 < s) (u : ι → Y d s)
    (hf : ContDiff ℝ 1 f) {g : NL d ι} (hg : ContDiff ℝ 1 g) :
    rem c b u (f-g) = rem c b u f - rem c b u g := by
  unfold rem
  rw [comp_sub hs u hf.continuous hg.continuous, sub_sub_sub_comm]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  classical
  have e : vert i (f - g) = vert i f - vert i g := funext fun x =>
    pd_sub (Sum.inr i) (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  rw [e, comp_sub hs u (cont_vert hf i) (cont_vert hg i)]
  exact para_sub_left c b (slow_comp ..) (slow_comp ..) (slow_ch _)

/-! Double the fiber, implemented by doubling the coordinate set.
We will read variations along chords as values of new remainders.
Here, vertical derivatives of the chord transform by a linear rule;
the rearrangement of the paralinearization terms is exact. -/

private abbrev PairNL (d : ℕ) (ι : Type) := X d × Vec ι × Vec ι → ℝ

private def left : Vec (ι ⊕ ι) →L[ℝ] Vec ι :=
  .pi (fun i => .proj (.inl i))

private def right : Vec (ι ⊕ ι) →L[ℝ] Vec ι :=
  .pi (fun i => .proj (.inr i))

private def cut (g : PairNL d ι) : NL d (ι ⊕ ι) :=
  fun z => g (z.1, left z.2, right z.2)

private theorem cut_good {n : ℕ} {g : PairNL d ι} (h : Good n g) : Good n (cut g) :=
  ⟨fun v => h.1 (left v, right v), h.2.comp
    ((ContinuousLinearMap.id ℝ (X d)).prodMap ((left (ι := ι)).prod right)).contDiff⟩

private theorem vert_chord (hf : ContDiff ℝ 1 f) (a : ℝ) (i : ι) :
    vert (.inl i) (cut (chord f a)) = cut (chord (vert i f) a) ∧
    vert (.inr i) (cut (chord f a)) = a • cut (chord (vert i f) a) := by
  classical
  let M := (ContinuousLinearMap.id ℝ (X d)).prodMap (left (ι := ι) + a • right)
  have hd (z) : fderiv ℝ (cut (chord f a)) z = (fderiv ℝ f (M z)).comp M :=
    ((hf.differentiable (by simp) (M z)).hasFDerivAt.comp z M.hasFDerivAt).fderiv
  constructor
  · funext z
    unfold vert pd
    rw [hd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (M z) _ = fderiv ℝ f (M z) _
    exact congrArg _ (by ext <;> simp [M, left, right, Vec])
  · funext z
    unfold vert pd
    rw [hd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (M z) _ = a • fderiv ℝ f (M z) _
    rw [← map_smul]
    exact congrArg _ (by ext <;> simp [M, left, right, Vec])

private theorem comp_chord (hs : d/2 < s) (f : NL d ι) (a : ℝ) (y v : ι → Y d s) :
    comp (Sum.elim y v) (cut (chord f a)) = comp (y + a • v) f := by
  refine congrArg fcr (funext fun x => congrArg (fun z => f (x, z)) (funext fun i => ?_))
  change synrCLM hs (y i) x + a • synrCLM hs (v i) x = synrCLM hs (y i + a • v i) x
  rw [map_add, map_smul]
  rfl

omit [Fintype ι] in
private theorem comp_smul (u : ι → Y d s) (a : ℝ) (f : NL d ι) :
    comp u (a • f) = (a : ℂ) • comp u f :=
  fcr_smul_real _ _

private theorem rem_chord (hs : d/2 < s) (hf : ContDiff ℝ 1 f)
    (a : ℝ) (y v : ι → Y d s) :
    rem c b (Sum.elim y v) (cut (chord f a)) = rem c b (y + a • v) f := by
  unfold rem
  rw [comp_chord hs, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine congrArg (_ - ·) (Finset.sum_congr rfl (fun i _ => ?_))
  obtain ⟨l, r⟩ := vert_chord hf a i
  have e : channel ((y + a • v) i) = channel (y i) + (a : ℂ) • channel (v i) := by
    unfold channel
    rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rfl
  rw [l, r, comp_smul, comp_chord hs, para_smul_left, ← para_smul_right, e]
  exact (para_add_right c b (slow_comp ..) (slow_ch _) ((slow_ch _).smul _)).symm

variable {n : ℕ}

private theorem val_of (hs : d/2+r < s) (ht : t ≤ s+0.8*r) (hn : s+0.8*r+1 < n)
    (hf : Good n f) (u : ι → Y d s) :
    (parRemMap c b f t u).val = rem c b u f :=
  val_parRemMap c b hs ht hn hf.1 hf.2 _

private theorem lift (hs : d/2+r < s) (ht : t ≤ s+0.8*r) (hn : s+0.8*r+1 < n)
    (hf : Good n f) :
    Lift n f (parRemMap (s := s) c b f t)
      (fun g y v => parRemMap c b (cut g) t (Sum.elim y v)) := by
  have hs' : d/2 < s := by price only [hs]
  have hn' : 1 ≤ (n : ℕ∞ω) := by
    have : (1:ℝ) ≤ n := by price only [hs, hn]
    exact_mod_cast this
  constructor
  · intro a y v
    refine HScale.Space.ext ?_
    rw [val_of c b hs ht hn (cut_good (hf.chord a)), val_of c b hs ht hn hf]
    exact rem_chord c b hs' (hf.2.of_le hn') _ _ _
  · intro g g' hg hg' y v
    refine HScale.Space.ext ?_
    rw [HScale.Space.val_sub, val_of c b hs ht hn (cut_good (hg.sub hg')),
      val_of c b hs ht hn (cut_good hg), val_of c b hs ht hn (cut_good hg')]
    exact rem_sub c b hs' _ ((cut_good hg).2.of_le hn') ((cut_good hg').2.of_le hn')

/-! Apply the pure-differences argument with the patched estimate on doubled fibers. -/

private theorem jets (d r : ℕ) (s : ℝ) (hs : d / 2 + r < s)
    (m k : ℕ) (hm : s + 0.8*r + k + 4 < m) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (c : ConeCover d) (b : ℕ)
      ⦃f : X d × (ι → ℝ) → ℝ⦄ ⦃U L : ℝ⦄ (u : ι → (tor d).Space s)
      (t : ℝ), t ≤ s + 0.8*r →
      FiberBd m f (C*(1+U)) L → 0 ≤ U → (∀ i, CBdD r (u i).val U) →
      ContDiffAt ℝ k (parRemMap c b f t) u ∧
      ‖iteratedFDeriv ℝ k (parRemMap c b f t) u‖ ≤
        C * L * (c.cost N * 2^b * (1+U))^N * (1+‖u‖) := by
  let n := m-(k+1)
  have hkm : k+1 ≤ m := by
    exact_mod_cast (show (k:ℝ)+1 ≤ m by price only [hs, hm])
  have hn : s+0.8*r+1 < n := by rw [Nat.cast_sub hkm]; push_cast; price only [hm]
  have hn' : n+(k+1) ≤ m := by omega
  obtain ⟨N, C, hC, H⟩ := bd_parRem_tame (ι := ι ⊕ ι) d r s hs n hn
  obtain ⟨D, hD, HD⟩ := embedding (ι := ι) hs
  refine ⟨N+(k+1), _, price_one m k N C D, fun c b f U L u t ht hf hU hu => ?_⟩
  refine Variations.smooth u hn' hC hD ((c.tabB b).one_le _) hU hf
    (lift c b hs ht hn ⟨hf.per, (hf.lower (by omega)).reg⟩) ?_
  intro V g A hg y hy v hv
  have hV : D + U ≤ V := by
    unfold V; rw [mul_add, mul_one]; gcongr; exact le_mul_of_one_le_left hU hD
  have h0 : 0 ≤ V := by unfold V; positivity
  have high (i : ι ⊕ ι) : (tor d).Bd s (Sum.elim y v i).val (‖y‖+1) := by
    cases i with
    | inl i => exact (high_norm y i).mono (by simp)
    | inr i => exact (high_norm v i).mono (hv.trans (by simp))
  have low (i : ι ⊕ ι) : CBdD r (Sum.elim y v i).val V := by
    have unit (w : ι → Y d s) (hw : ‖w‖ ≤ 1) (i : ι) :=
      (HD w i).mono (mul_le_of_le_one_right (by positivity) hw)
    cases i with
    | inl i =>
      rw [dist_eq_norm] at hy
      rw [← sub_add_cancel y u]
      exact ((unit _ hy.le i).add (hu i)).mono hV
    | inr i => exact (unit _ hv i).mono ((le_add_of_nonneg_right hU).trans hV)
  have h : FiberBd n (cut g) (C*V) A := hg.pre (left.prod right) (fun z => max_le
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => norm_le_pi_norm z _))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => norm_le_pi_norm z _)))
  change (tor d).norm t (parRemMap _ _ _ _ _).val ≤ _
  rw [val_parRemMap c b hs ht hn h.per h.reg]
  refine ((H c b h h0 (by positivity) low high).1.lower ht).norm_le.trans ?_
  have := h.nn (by positivity)
  have := c.one_le_cost N
  gcongr
  exact c.cost_mono (by omega)

end RemTools

open RemTools

-- end internal

theorem contDiff_parRemMap (hs : d / 2 + r < s)
    (ht : t ≤ s + 0.8*r) {m k : ℕ} (hm : s + 0.8*r + k + 4 < m)
    (hp : BasePer f) (hf : ContDiff ℝ m f) :
    ContDiff ℝ k (parRemMap (s := s) c b f t) := /-impl-/ by
  obtain ⟨_, C, _, H⟩ := jets (ι := ι) d r s hs m k hm
  obtain ⟨D, hD, HD⟩ := embedding (ι := ι) hs
  refine contDiff_iff_contDiffAt.mpr (fun u => ?_)
  obtain ⟨_, _, h⟩ := exists_fiberBd hp hf (C * (1+D*‖u‖))
  exact (H c b u t ht h (by positivity) (HD u)).1

theorem norm_iteratedFDeriv_parRemMap (d r : ℕ) (s : ℝ) (hs : d / 2 + r < s)
    (m k : ℕ) (hm : s + 0.8*r + k + 4 < m) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (c : ConeCover d) (b : ℕ)
      ⦃f : X d × (ι → ℝ) → ℝ⦄ ⦃U L : ℝ⦄ (u : ι → (tor d).Space s)
      (t : ℝ), t ≤ s + 0.8*r →
      FiberBd m f (C*(1+U)) L → 0 ≤ U → (∀ i, CBdD r (u i).val U) →
      ‖iteratedFDeriv ℝ k (parRemMap c b f t) u‖ ≤
        C * L * (c.cost N * 2^b * (1+U))^N * (1+‖u‖) := /-impl-/ by
  obtain ⟨N, C, hC, H⟩ := jets (ι := ι) d r s hs m k hm
  exact ⟨N, C, hC, fun c b _ _ _ u t ht hf hU h =>
    (H c b u t ht hf hU h).2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

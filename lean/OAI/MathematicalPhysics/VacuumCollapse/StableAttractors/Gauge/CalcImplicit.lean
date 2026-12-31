module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import Mathlib.LinearAlgebra.Determinant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Implicit symbol bounds

If `g ∘ f` and `g` fit the appropriate costs, and the linearization of
`g` satisfies the corresponding lower bound, then `f` fits (given
regularity). See `Fits.undo`, also with masks. Consequences: estimates
on inverse functions and solutions of implicit equations. We also
give a criterion for the lower bound via determinants.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open Filter Topology
open scoped FastAdditive

variable {E F ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  {P : Gauge} {x : ℋ E} {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {s t : ℋ ℝ}

/-- Size in a cost box. -/
def Box (P : Gauge) (c : ℋ (ι → ℝ)) (x : ℋ E) (s : ℋ ℝ) : Prop :=
  ∀ i, P.Dom (c i * Axes.coord i x) s

namespace Box
variable {y : ℋ E}

theorem congr (h : P.Box c x s) (he : Ev (x = y)) : P.Box c y s :=
  fun i => (h i).congr (he.mono fun h => congrArg (fun z => c i * Axes.coord i z) h)

theorem mono (h : P.Box c x s) (hs : P.Dom s t) : P.Box c x t :=
  fun i => (h i).trans hs

theorem zero : P.Box c (0 : ℋ E) s := by intro i; simpa using Dom.zero

theorem add (h : P.Box c x s) (g : P.Box c y s) : P.Box c (x+y) s := by
  intro i; simpa [mul_add] using (h i).add (g i)

theorem sub (h : P.Box c x s) (g : P.Box c y s) : P.Box c (x-y) s := by
  intro i; simpa [mul_sub] using (h i).sub (g i)

theorem smul {a : ℋ ℝ} (ha : P.Dom a s) (h : P.Box c x t) : P.Box c (a • x) (s*t) := by
  intro i
  apply (ha.mul_real (h i)).congr
  evt []
  rw [map_smul, smul_eq_mul, mul_left_comm]

theorem fst {z : ℋ (E × F)} (h : P.Box (Sum.elim c d) z s) : P.Box c z.1 s :=
  fun i => h (.inl i)

theorem snd {z : ℋ (E × F)} (h : P.Box (Sum.elim c d) z s) : P.Box d z.2 s :=
  fun i => h (.inr i)

theorem prodMk {z : ℋ F} (h : P.Box c x s) (g : P.Box d z s) :
    P.Box (Sum.elim c d) (x, z) s := by
  rintro (i|i)
  · exact h i
  · exact g i

theorem axis (i : ι) : P.Box c (axis E i) (c i) := by
  classical
  intro j
  by_cases h : j = i
  · simpa [h] using Dom.refl
  · simpa [h] using Dom.zero

theorem coord (h : P.Box c x s) (i : ι) (hn : Ev (c i ≠ 0)) :
    P.Dom (Axes.coord i x) ((c i)⁻¹ * s) :=
  ((h i).mul_left _).congr (hn.mono fun hi => inv_mul_cancel_left₀ hi _)

theorem iso [Fintype ι] (hn : Ev (t ≠ 0)) :
    P.Box (fun _ => t) x s ↔ P.Dom x (t⁻¹*s) :=
  ⟨fun h => Dom.of_coord fun i => h.coord i hn,
    fun h i => ((h.clm (Axes.coord i)).mul_left _).congr_right
      (hn.mono fun hi => mul_inv_cancel_left₀ hi _)⟩

theorem linear [Fintype ι] {L : ℋ (E →L[ℝ] F)} (h : P.Box c x s)
    (hL : ∀ i, P.Box d (L (StableAttractors.axis E i)) (c i)) : P.Box d (L x) s := by
  intro j
  let a : ℋ (ι → ℝ) := fun i => Axes.coord i x * (d j * Axes.coord j (L (StableAttractors.axis E i)))
  have eq [Cur] : ∑ i, a i = d j * Axes.coord j (L x) := by
    conv_rhs => rw [← Axes.expansion x]
    simp only [map_sum, map_smul, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [← eq]
  exact Dom.sum _ fun i _ => ((hL i j).mul_left _).trans <|
    (h i).congr (Ev.all (mul_comm _ _))

end Box

variable {f : ℋ (E → F)} {k : ℕ∞} {m : Mask ι}

namespace Fits

theorem box (hf : P.Fits k f x c d m) (w : List ι) (hn : w ≠ []) (hw : w.length ≤ k)
    (hm : w ∈ m := by exact True.intro) :
    P.Box d (pds w f x) (w.map c).prod :=
  fun j => hf.bound w j hn hw hm

theorem drift [Fintype κ] (hf : P.Fits k f x c (fun _ => s) m) (hs : Ev (s ≠ 0)) :
    P.Drift k f x c s⁻¹ m :=
  ⟨hf.uc, fun w hn hw hm => (Box.iso hs).mp (hf.box w hn hw hm)⟩

theorem congr {g : ℋ (E → F)} (hf : P.Fits k f x c d m) (he : Ev (g =ᶠ[𝓝 x] f)) :
    P.Fits k g x c d m :=
  ⟨hf.uc.congr he, fun w j hn hw hm =>
    (hf.box w hn hw hm).congr (he.mono fun h => pds_congr w h.symm) j⟩

theorem fderiv_axis (hf : P.Fits k f x c d m) (hk : 1 ≤ k) (i : ι)
    (hm : [i] ∈ m := by exact True.intro) :
    P.Box d (fderiv ℝ f x (axis E i)) (c i) := by
  simpa only [List.map_singleton, List.prod_singleton] using! hf.box [i] (by simp) hk hm

theorem fderiv_box [Fintype ι] (hf : P.Fits k f x c d m) (hk : 1 ≤ k)
    {v : ℋ E} (hv : P.Box c v s) (hm : ∀ i, [i] ∈ m := by exact fun _ => True.intro) :
    P.Box d (fderiv ℝ f x v) s :=
  hv.linear (fun i => hf.fderiv_axis hk i (hm i))

variable {G γ τ : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Axes G γ]
  {g : ℋ (F → G)} {e : ℋ (γ → ℝ)}
  {p : Mask τ} {a : ι → Option τ} {b : κ → Option τ}

theorem undo_mask [Fintype κ] (hg : P.Fits k g (f x) d e (p.via b))
    (hf : UCAt k f x) (ht : Tied a b f x)
    (hc : P.Fits k (g ∘ f) x c e (p.via a))
    (hl : 1 ≤ k → ∀ v : ℋ F, ∀ z : ℋ ℝ,
      P.Box e (fderiv ℝ g (f x) v) z → P.Box d v z) :
    P.Fits k f x c d (p.via a) := by
  refine ⟨hf, fun w j hn hw hm => ?_⟩
  induction w using (measure List.length).wf.induction generalizing j with
  | h w ih =>
    obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hn).ne'
    have total (i : γ) := (hc.scaled i).bound w hn hw hm
    rw [he, Nat.cast_succ] at hw
    have hk : 1 ≤ k := le_trans (by simp) hw
    have hn' : (n : ℕ∞) ≤ k := le_trans (by simp) hw
    have hf' : P.Fits n f x c d (p.via a) :=
      ⟨hf.lower hn', fun u i hu hl hm =>
        have lt : u.length < w.length := he.symm ▸ Nat.lt_succ_of_le (Nat.cast_le.mp hl)
        ih u lt i hu (hl.trans hn') hm⟩
    refine hl hk _ _ (fun i => ?_) j
    have tail := ((hg.scaled i).lower hw).comp_tail_mask (hf.lower hw) hf' ht w he hm
    specialize total i
    simp only [one_mul, Function.comp_def] at total tail
    apply (total.sub tail).congr
    evt [hg.uc.diff hk] with h
    rw [sub_sub_cancel]
    let L := e i • Axes.coord (E := G) i
    change fderiv ℝ (L ∘ g) (f x) _ = _
    rw [fderiv_comp _ L.differentiableAt h, L.fderiv]; rfl

theorem undo [Fintype κ] (hg : P.Fits k g (f x) d e)
    (hf : UCAt k f x) (hc : P.Fits k (g ∘ f) x c e m)
    (hl : 1 ≤ k → ∀ v : ℋ F, ∀ z : ℋ ℝ,
      P.Box e (fderiv ℝ g (f x) v) z → P.Box d v z) :
    P.Fits k f x c d m := by
  have he : m.via some = m := by ext; simp [Mask.mem_via]
  rw [← he] at hc ⊢
  exact (hg.mask le_top).undo_mask (b := fun _ => none) hf
    (fun _ _ h => (h rfl).elim) hc hl

theorem inverse [Fintype κ] {g : ℋ (F → E)} (hg : P.Fits k g (f x) d c)
    (hf : UCAt k f x) (hr : Ev (∀ᶠ y in 𝓝 x, g (f y) = y))
    (hl : 1 ≤ k → ∀ v : ℋ F, ∀ z : ℋ ℝ,
      P.Box c (fderiv ℝ g (f x) v) z → P.Box d v z) :
    P.Fits k f x c d :=
  hg.undo hf (Fits.id.congr hr) hl

theorem fst {f : ℋ (E → F × G)} (hf : P.Fits k f x c (Sum.elim d e) m) :
    P.Fits k (fun y => (f y).1) x c d m :=
  of_scaled (hf.uc.clm (.fst ℝ F G)) fun i => hf.scaled (.inl i)

theorem snd {f : ℋ (E → F × G)} (hf : P.Fits k f x c (Sum.elim d e) m) :
    P.Fits k (fun y => (f y).2) x c e m :=
  of_scaled (hf.uc.clm (.snd ℝ F G)) fun i => hf.scaled (.inr i)

end Fits

section Implicit
variable {G γ τ : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Axes G γ]
  {g : ℋ (E × F → G)} {e : ℋ (γ → ℝ)}
  {p : Mask τ} {a : ι → Option τ}

theorem Tied.graph : Tied a (Sum.elim a fun _ => none) (fun y => (y, f y)) x := by
  rintro i (j|j) hn h
  · refine Ev.all (Eventually.of_forall fun y => ?_)
    by_cases hd : DifferentiableAt ℝ (fun y => (y, f y)) y
    · rw [pd_prod _ (by fun_prop) (show DifferentiableAt ℝ f y from hd.snd), pd_id]
      exact Axes.ne (by rintro rfl; exact h rfl)
    · simp [pd, fderiv_zero_of_not_differentiableAt hd]
  · exact (hn rfl).elim

variable [Fintype ι] [Fintype κ]

/-- Bounds via an implicit equation (allowing a nonzero right hand side). -/
theorem Fits.implicit_mask
    (hg : P.Fits k g (x, f x) (Sum.elim c d) e (p.via (Sum.elim a fun _ => none)))
    (hf : UCAt k f x) (hc : P.Fits k (fun y => g (y, f y)) x c e (p.via a))
    (hl : 1 ≤ k → ∀ v : ℋ F, ∀ z : ℋ ℝ,
      P.Box e (fderiv ℝ (fun w => g (x, w)) (f x) v) z → P.Box d v z)
    (hm : ∀ i, [i] ∈ p) :
    P.Fits k f x c d (p.via a) := by
  have hu := (UCAt.of_ev (Ev.all contDiffAt_id)).prod hf
  -- Apply 'undo' to the graph, postcomposed with (y,u) ↦ (y,g(y,u))
  refine ((Fits.id.fst.prodMk hg).undo_mask (x := x) (f := fun y => (y, f y))
    hu Tied.graph (Fits.id.prodMk hc) ?_).snd
  intro hk v z h
  have h' : P.Box (Sum.elim c e) (v.1, fderiv ℝ g (x, f x) v) z := by
    apply h.congr
    evt [hg.uc.diff hk] with hd
    rw [((hasFDerivAt_fst ..).prodMk hd.hasFDerivAt).fderiv]
    rfl
  refine h'.fst.prodMk (hl hk _ _ ?_)
  have hm' : ∀ i : ι ⊕ κ, [i] ∈ p.via (Sum.elim a fun _ => none) := by
    intro i
    rw [Mask.mem_via, List.filterMap_cons]
    split
    · exact p.nil
    · exact hm _
  have h₀ : P.Box (Sum.elim c d) (v.1, (0 : F)) z := h'.fst.prodMk .zero
  apply (h'.snd.sub (hg.fderiv_box hk h₀ hm')).congr
  evt [hg.uc.diff hk] with hd
  rw [← map_sub, show v - (v.1, 0) = (0, v.2) from by ext <;> simp]
  change _ = fderiv ℝ (g ∘ Prod.mk x) (f x) v.2
  rw [(hd.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)).fderiv]
  rfl

theorem Fits.implicit (hg : P.Fits k g (x, f x) (Sum.elim c d) e)
    (hf : UCAt k f x) (he : Ev (∀ᶠ y in 𝓝 x, g (y, f y) = 0))
    (hl : 1 ≤ k → ∀ v : ℋ F, ∀ z : ℋ ℝ,
      P.Box e (fderiv ℝ (fun w => g (x, w)) (f x) v) z → P.Box d v z) :
    P.Fits k f x c d :=
  hg.implicit_mask (a := @some ι) (p := ⊤) hf ((Fits.const _).congr he) hl
    (fun _ => trivial)

omit [Fintype ι] [Fintype κ] in
theorem Drift.fits_inv (hf : P.Drift k f x c s⁻¹ m) :
    P.Fits k f x c (fun _ => s) m := by
  refine hf.fits fun _ => Dom.of_le (Ev.all ?_)
  intro
  by_cases h : s = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h]; exact le_rfl

omit [Axes G γ] in
theorem Drift.implicit [FiniteDimensional ℝ G]
    (hg : P.Drift k g (x, f x) (Sum.elim c fun _ => s) s⁻¹)
    (hs : Ev (s ≠ 0)) (hf : UCAt k f x) (he : Ev (∀ᶠ y in 𝓝 x, g (y, f y) = 0))
    (hl : ∀ v : ℋ F, P.Dom v ‖fderiv ℝ (fun w => g (x, w)) (f x) v‖) :
    P.Drift k f x c s⁻¹ :=
  letI := Axes.ofBasis (Module.finBasis ℝ G)
  (hg.fits_inv.implicit hf he fun _ v _ h => (Box.iso hs).mpr
    ((hl v).trans ((Box.iso hs).mp h).norm)).drift hs

end Implicit

theorem Drift.inverse [Fintype ι] [Fintype κ] {g : ℋ (F → E)}
    (hg : P.Drift k g (f x) (fun _ => s) s⁻¹)
    (hs : Ev (s ≠ 0)) (hf : UCAt k f x) (hr : Ev (∀ᶠ y in 𝓝 x, g (f y) = y))
    (hl : ∀ v : ℋ F, P.Dom v ‖fderiv ℝ g (f x) v‖) :
    P.Drift k f x (fun _ => s) s⁻¹ :=
  (hg.fits_inv.inverse hf hr fun _ v _ h => (Box.iso hs).mpr
    ((hl v).trans ((Box.iso hs).mp h).norm)).drift hs

omit [Axes E ι] [Axes F κ] in
theorem Dom.of_left_inverse {L : ℋ (E →L[ℝ] F)} {M : ℋ (F →L[ℝ] E)}
    (h : P.Dom M 1) (he : Ev (Function.LeftInverse M L)) (v : ℋ E) :
    P.Dom v ‖L v‖ := by
  simpa only [one_mul] using (h.eval Dom.self_norm).congr (he.mono fun hi => hi v)

section Determinant
theorem Dom.fintype_prod [Fintype ι] {a b : ℋ (ι → ℝ)} (h : ∀ i, P.Dom (a i) (b i)) :
    P.Dom (∏ i, a i) (∏ i, b i) := by
  simpa only [Finset.prod_map_toList] using Dom.list_prod Finset.univ.toList fun i _ => h i

variable [Fintype ι] {b : ℋ (ι → ℝ)}

private theorem det_bound [DecidableEq ι] {M : ℋ (Matrix ι ι ℝ)}
    (h : ∀ i j, P.Dom (b i * M i j) (c j)) :
    P.Dom (M.det * ∏ i, b i) (∏ i, c i) := by
  simp_rw [Matrix.det_apply', Finset.sum_mul, mul_assoc]
  refine Dom.sum _ fun σ _ => Dom.const_mul ?_ _
  refine (Dom.fintype_prod fun j => h (σ j) j).congr ?_
  evt []
  rw [Finset.prod_mul_distrib, Equiv.prod_comp σ, mul_comm]

omit [Fintype ι] in
private def mat (L : E →L[ℝ] E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Axes.coord i (L (axis E j))

private theorem mat_det [DecidableEq ι] (L : E →L[ℝ] E) : (mat L).det = L.det := by
  change _ = LinearMap.det L.toLinearMap
  rw [← LinearMap.det_conj _ (Axes.repr E).toLinearEquiv, ← LinearMap.det_toMatrix']
  refine congrArg _ ?_
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change Axes.coord i (L (axis E j)) = Axes.coord i (L ((Axes.repr E).symm (Pi.single j 1)))
  simp [Axes.repr_symm, Pi.single_apply]

private theorem cramer [DecidableEq ι] (L : E →L[ℝ] E) (x : E) (i : ι) (z : ℝ) :
    ((mat L).updateCol i fun j => z * Axes.coord j (L x)).det =
      z * Axes.coord i x * L.det := by
  have eq : (fun j => z * Axes.coord j (L x)) =
      fun j => ∑ k, (z * Axes.coord k x) • mat L j k := by
    funext j
    conv_lhs => rw [← Axes.expansion x]
    simp [Finset.mul_sum, mat, mul_assoc]
  rw [eq, Matrix.det_updateCol_sum, mat_det, smul_eq_mul]

theorem det_box {L : ℋ (E →L[ℝ] E)}
    (h : ∀ i, P.Box b (L (axis E i)) (c i)) :
    P.Dom (L.det * ∏ i, b i) (∏ i, c i) := by
  classical
  simp_rw [← mat_det]
  exact det_bound fun i j => h j i

/-- Lower bound via determinant (Cramer's rule). -/
theorem Box.of_det {L : ℋ (E →L[ℝ] E)} (hn : Ev (∀ i, c i ≠ 0))
    (h : ∀ i, P.Box b (L (StableAttractors.axis E i)) (c i))
    (hd : P.Dom (∏ i, c i) (L.det * ∏ i, b i)) (hx : P.Box b (L x) s) :
    P.Box c x s := by
  classical
  intro i
  let M : ℋ (Matrix ι ι ℝ) :=
    (mat L).updateCol i fun j => c i * Axes.coord j (L x)
  have hm (j k : ι) : P.Dom (b j * M j k) (c k * if i = k then s else 1) := by
    by_cases he : i = k
    · subst k
      simp only [M, Matrix.updateCol_self, ↓reduceIte]
      exact ((hx j).mul_left _).congr (Ev.all (mul_left_comm ..))
    · simp only [M, Matrix.updateCol_ne (Ne.symm he), ite_eq_right he, mul_one]
      exact h k j
  have hd' := det_bound hm
  simp only [M, cramer, Finset.prod_mul_distrib, Finset.prod_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hd'
  have hne := hd.ne_of_ne (hn.mono fun h => Finset.prod_ne_zero_iff.mpr fun j _ => h j)
  refine Dom.mul_cancel_right (Dom.trans ?_ (hd.mul_left s)) hne
  exact (hd'.congr (Ev.all (mul_assoc ..))).congr_right (Ev.all (mul_comm ..))

theorem Fits.inverse_volume {f g : ℋ (E → E)}
    (hg : P.Fits k g (f x) b c) (hn : Ev (∀ i, b i ≠ 0))
    (hf : UCAt k f x) (hr : Ev (∀ᶠ y in 𝓝 x, g (f y) = y))
    (hd : P.Dom (∏ i, b i) ((fderiv ℝ g (f x)).det * ∏ i, c i)) :
    P.Fits k f x c b :=
  hg.inverse hf hr fun hk _ _ => Box.of_det hn (fun i => hg.fderiv_axis hk i) hd

theorem Fits.inverse_det {f g : ℋ (E → E)}
    (hg : P.Fits k g (f x) c c) (hn : Ev (∀ i, c i ≠ 0))
    (hf : UCAt k f x) (hr : Ev (∀ᶠ y in 𝓝 x, g (f y) = y))
    (hd : P.Dom (1 : ℋ ℝ) (fderiv ℝ g (f x)).det) :
    P.Fits k f x c c :=
  hg.inverse_volume hn hf hr ((hd.mul_right _).congr (Ev.all (one_mul _)))

end Determinant

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

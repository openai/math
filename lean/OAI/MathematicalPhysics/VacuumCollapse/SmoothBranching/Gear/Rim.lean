module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Thermal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Rays in chambers with one-way faces

For applying the trapped-ray estimates (Ha1, He) we need control along
centered *lifts* of the rays, including between the seam times. Here we
give the elementary geometry that makes this possible. A radial level with
temporal gradient (or its negative) can be crossed in only one direction.
This applies also around each translated center. Consequently, if the ends
are in translates of our small chamber, they are in one and the same
translate, and strictly intermediate points are interior. Key lemmas:
`Basin.no_shift`, `Basin.inside`, `Basin.through`.

Also basic API on normalized symbols, shells, and the mild condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter _root_.Set Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {g g' : Met} {K : Set (V 3)} {a b P ν : ℝ}

@[expose] public section

/-- The shape condition of a Zephyr chamber. -/
def Basin (g : Met) (K : Set (V 3)) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b < 1/2 ∧ K = shell a b ∧
    (a ≠ 0 → Face g a) ∧ Face g b

lemma Zephyr.basin (h : Zephyr P ν g K) : Basin g K := h.shape

lemma shell_zero_left : shell 0 b = {x | rad x ≤ b} :=
  Set.ext fun _ => and_iff_right (rad_nonneg _)

lemma disk_eq : disk = shell 0 0.133 := shell_zero_left.symm

lemma compact_shell : IsCompact (shell a b) :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ hx => hx.2)

lemma compact_disk : IsCompact disk := disk_eq ▸ compact_shell

lemma interior_shell {x : V 3} (hl : a ≠ 0 → a < rad x) (hu : rad x < b) :
    x ∈ interior (shell a b) := by
  rw [mem_interior_iff_mem_nhds]
  have ha : ∀ᶠ y in 𝓝 x, a ≤ rad y := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact .of_forall rad_nonneg
    · exact continuous_rad.continuousAt (Ici_mem_nhds (hl ha))
  exact ha.and (continuous_rad.continuousAt (Iic_mem_nhds hu))

lemma interior_disk {x : V 3} (h : rad x < 0.133) :
    x ∈ interior disk := by rw [disk_eq]; exact interior_shell (by simp) h

lemma closure_shell (ha : 0 ≤ a) (hb : a < b) :
    closure (interior (shell a b)) = shell a b := by
  apply Subset.antisymm (closure_minimal interior_subset compact_shell.isClosed)
  rintro x ⟨hx, hx'⟩
  by_cases h : x = 0
  · subst x
    rw [rad_zero] at hx
    apply subset_closure (interior_shell (fun hn => (hn (le_antisymm hx ha)).elim) _)
    simpa using ha.trans_lt hb
  let f (r : ℝ) := r • dir x
  have fc : Continuous f := continuous_id.smul continuous_const
  have fm : MapsTo f (Ioo a b) (interior (shell a b)) := by
    rintro r ⟨hr,hr'⟩
    have rf : rad (f r) = r := by
      unfold f; rw [rad_smul, abs_of_pos (ha.trans_lt hr), rad_dir h, mul_one]
    exact interior_shell (fun _ => rf.symm ▸ hr) (rf.symm ▸ hr')
  have k : rad x ∈ closure (Ioo a b) := by rw [closure_Ioo hb.ne]; exact ⟨hx,hx'⟩
  simpa [f] using (fm.closure fc k)

lemma Basin.compact (h : Basin g K) : IsCompact K := by
  obtain ⟨_, _, _, _, _, rfl, _⟩ := h
  exact compact_shell

lemma Basin.closure_interior (h : Basin g K) : closure (interior K) = K := by
  obtain ⟨_, _, ha, hb, _, rfl, _⟩ := h
  exact closure_shell ha hb

lemma Basin.closure_sp (h : Basin g K) :
    closure (interior (sp ⁻¹' K)) = sp ⁻¹' K := by
  apply Subset.antisymm (closure_minimal interior_subset (h.compact.isClosed.preimage continuous_sp))
  intro x hx
  let f := tx (n:=3) (x 0)
  have fm : MapsTo f (interior K) (interior (sp ⁻¹' K)) :=
    fun y hy => preimage_interior_subset_interior_preimage continuous_sp (by simpa [f])
  have k := fm.closure (continuous_const.tx continuous_id) (show sp x ∈ _ by rwa [h.closure_interior])
  simpa [f] using k

lemma Basin.norm_lt (h : Basin g K) {x} (hx : x ∈ K) : ‖x‖ < 1/2 := by
  obtain ⟨_, _, _, _, hb, rfl, _⟩ := h
  exact (norm_le_rad x).trans_lt (hx.2.trans_lt hb)

lemma Basin.faces (h : Basin g (shell a b)) (ha : 0 ≤ a) (hab : a < b) :
    (a ≠ 0 → Face g a) ∧ Face g b := by
  obtain ⟨c,d,hc,hcd,-,he,h₁,h₂⟩ := h
  have eq (r) (hr : 0 ≤ r) : r ∈ Icc a b ↔ r ∈ Icc c d := by
    have hy := Set.ext_iff.mp he (r • dir 1)
    simp only [shell, mem_ofPred_eq, rad_smul, rad_dir one_ne_zero, abs_of_nonneg hr, mul_one] at hy
    exact hy
  have hl : a = c := le_antisymm
    ((eq _ hc).mpr ⟨le_rfl,hcd.le⟩).1
    ((eq _ ha).mp ⟨le_rfl,hab.le⟩).1
  have hr : b = d := le_antisymm
    ((eq _ (ha.trans hab.le)).mp ⟨hab.le,le_rfl⟩).2
    ((eq _ (hc.trans hcd.le)).mpr ⟨hcd.le,le_rfl⟩).2
  rw [hl,hr]
  exact ⟨h₁,h₂⟩

lemma basin_disk : Basin g disk ↔ Face g 0.133 := by
  rw [disk_eq]
  exact ⟨fun h => (h.faces le_rfl (by norm_num)).2,
    fun h => ⟨_, _, le_rfl, by norm_num, by norm_num, rfl, by simp, h⟩⟩

section Symbol

variable {G G' : Mat 4 4}

lemma symbol_good (h : Sliced G) : WJ.GoodA (symbol G) := by
  have hn : 0 < -(G⁻¹ 0 0) := neg_pos.mpr h.inv_neg
  refine ⟨h.toLorentz.inv.smul (inv_pos.mpr hn), ?_⟩
  rw [symbol, Matrix.smul_apply, smul_eq_mul, ← neg_inj, ← mul_neg, inv_mul_cancel₀ hn.ne',
    neg_neg]

lemma symbol_inv (h : Sliced G) :
    ∃ r : ℝ, 0 < r ∧ (symbol G)⁻¹ = r • G := by
  refine ⟨_, neg_pos.mpr h.inv_neg, ?_⟩
  rw [symbol, mat_inv_real_smul, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_ne),
    inv_inv]

lemma symbol_smul (G : Mat 4 4) {r : ℝ} (hr : 0 < r) :
    symbol (r • G) = symbol G := by
  rw [symbol, symbol, mat_inv_real_smul, Matrix.smul_apply, smul_eq_mul, ← mul_neg,
    mul_inv_rev, mul_smul, inv_smul_smul₀ (inv_ne_zero hr.ne')]

lemma symbol_eq (h : Sliced G) (h' : Sliced G') :
    symbol G = symbol G' ↔ ∃ r : ℝ, 0 < r ∧ G' = r • G := by
  constructor
  · intro e
    obtain ⟨r, hr, he⟩ := symbol_inv h
    obtain ⟨s, hs, hf⟩ := symbol_inv h'
    refine ⟨s⁻¹*r, by positivity, ?_⟩
    rw [mul_smul, ← he, e, hf, inv_smul_smul₀ hs.ne']
  · rintro ⟨_, hr, rfl⟩
    exact (symbol_smul G hr).symm

lemma symbol_cd (h : Sliced G) {n : ℕ∞ω} : ContDiffAt ℝ n symbol G := by
  have i : ContDiffAt ℝ n (fun A => A⁻¹) G := contDiffAt_id.matrix_inv h.det_ne
  have e : ContDiffAt ℝ n (fun A => A⁻¹ 0 0) G := by fun_prop
  exact (e.neg.inv (neg_pos.mpr h.inv_neg).ne').smul i

lemma regular_symbol {z : V 4} (h : Regular g z) :
    Regular (fun x => (symbol (g x))⁻¹) z := by
  refine ⟨((symbol_cd h.sliced).comp z h.cd).matrix_inv (symbol_good h.sliced).1.det_ne, ?_⟩
  filter_upwards [h.sliced_near] with x hx
  obtain ⟨r, hr, he⟩ := symbol_inv hx
  rw [he]
  exact hx.smul hr

lemma regular_met {I : Type} {z : V 4} {l : V 4 → WJ.LC I ℝ}
    (h : Regular g z) (he : ∀ᶠ x in 𝓝 z, (l x).a = symbol (g x)) :
    Regular (WJ.LC.met l) z :=
  (regular_symbol h).congr (he.mono fun _ h => congrArg Inv.inv h)

end Symbol

lemma Face.conformal {c : ℝ} (h : Face g c)
    (he : ∀ z : V 4, rad (sp z) = c → ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Face g' c := by
  rcases h with h | h
  · left
    intro z hz
    obtain ⟨r, hr, he⟩ := he z hz
    rw [he, Cone.ofSlice_smul hr, Cone.scale_temporal _ hr]
    exact h z hz
  · right
    intro z hz
    obtain ⟨r, hr, he⟩ := he z hz
    rw [he, Cone.ofSlice_smul hr, Cone.scale_temporal _ hr]
    exact h z hz

lemma Basin.conformal (h : Basin g K)
    (he : ∀ z : V 4, sp z ∈ K → ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Basin g' K := by
  obtain ⟨a, b, ha, hab, hb, rfl, h₀, h₁⟩ := h
  refine ⟨a, b, ha, hab, hb, rfl, fun hn => (h₀ hn).conformal ?_, h₁.conformal ?_⟩
  · exact fun z hz => he z ⟨hz.ge, hz.le.trans hab.le⟩
  · exact fun z hz => he z ⟨hab.le.trans hz.ge, hz.le⟩

lemma mild_iff :
    Mild K g ν ↔ ∃ C : ℝ, ∀ s t e, Through g (sp ⁻¹' K) s e t →
      |Real.log (mult g s e t)| ≤ C + ν * |t - s| := by
  constructor
  · rintro ⟨C, h⟩
    let D := Real.log (max 1 C)
    have upper (s t e) (he : Through g (sp ⁻¹' K) s e t) :
        Real.log (mult g s e t) ≤ D + ν * |t-s| := by
      have k := h _ _ _ he.rev
      rw [he.lives.back, abs_sub_comm] at k
      rw [← Real.exp_le_exp, Real.exp_log he.lives.mult_pos, Real.exp_add,
        show Real.exp D = max 1 C from Real.exp_log (by positivity),
        mult, div_le_iff₀ he.lives.rad_pos]
      apply k.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_nonneg _)) (rad_nonneg _)
    refine ⟨D, fun s t e he => abs_le.mpr ⟨?_, upper _ _ _ he⟩⟩
    have k := upper _ _ _ he.rev
    rw [he.lives.mult_rev, Real.log_inv, abs_sub_comm] at k
    exact neg_le.mp k
  · rintro ⟨C, h⟩
    refine ⟨Real.exp C, fun s t e he => ?_⟩
    have k := (abs_le.mp (h _ _ _ he.rev)).2
    rw [← Real.exp_le_exp, Real.exp_log he.lives.rev.mult_pos,
      Real.exp_add, mult, he.lives.back, abs_sub_comm] at k
    exact (div_le_iff₀ (rad_pos_iff.mpr he.lives.start.2)).mp k

lemma Mild.mono {K' : Set (V 3)} {ν' : ℝ} (h : Mild K g ν)
    (hk : K' ⊆ K) (hν : ν ≤ ν') : Mild K' g ν' := by
  rw [mild_iff] at h ⊢
  obtain ⟨C, hc⟩ := h
  exact ⟨C, fun _ _ _ he =>
    (hc _ _ _ (he.mono (preimage_mono hk))).trans
      (by gcongr)⟩

lemma Zephyr.mono {ν' : ℝ} (h : Zephyr P ν g K) (hν : ν ≤ ν') :
    Zephyr P ν' g K :=
  { h with mild := h.mild.mono (Subset.refl _) hν }

lemma Zephyr.restrict {K' : Set (V 3)} (h : Zephyr P ν g K) (hk : K' ⊆ K)
    (hb : Basin g K') : Zephyr P ν g K' :=
  { h with mild := h.mild.mono hk le_rfl, shape := hb, reg := fun z hz => h.reg z (hk hz) }

section
variable {I : Type} [Fintype I] [DecidableEq I] {l : Ground (WJ.LC I ℝ)}
  {K' : Set (V 3)} {v v' : ℝ}

lemma Thermal.mono (h : Thermal K l v) (hk : K' ⊆ K) (hv : v ≤ v') :
    Thermal K' l v' := by
  obtain ⟨C, hc⟩ := h
  refine ⟨max 0 C, fun s t e hs he =>
    (hc _ _ _ hs (he.mono (preimage_mono (interior_mono hk)))).trans ?_⟩
  exact mul_le_mul (le_max_right _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hs)))
    (Real.exp_nonneg _) (le_max_left _ _)

lemma Rated.mono (h : Rated P K g l v) (hv : v ≤ v') :
    Rated P K g l v' :=
  { h with thermal := h.thermal.mono (Subset.refl _) hv }

lemma Rated.restrict (h : Rated P K g l v) (hk : K' ⊆ K) :
    Rated P K' g l v :=
  { h with thermal := h.thermal.mono hk le_rfl,
           principal := fun x hx => h.principal x (hk hx) }

lemma Rated.conformal (h : Rated P K g l v)
    (he : ∀ z : V 4, sp z ∈ K → ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Rated P K g' l v := by
  refine { h with principal := ?_ }
  intro z hz
  obtain ⟨r, hr, he⟩ := he z hz
  rw [he, symbol_smul _ hr, h.principal z hz]

end
end

/-! ## No radial returns -/

public lemma crossing {f : ℝ → ℝ} (hab : a < b)
    (hc : ∀ x ∈ Icc a b, ContinuousAt f x)
    (hd : ∀ x ∈ Icc a b, f x = 0 → ∃ d, 0 < d ∧ HasDerivAt f d x)
    (ha : 0 ≤ f a) : 0 < f b := by
  have hclosed : IsClosed ({x | 0 ≤ f x} ∩ Icc a b) := by
    rw [inter_comm]
    let hn := (show ContinuousOn f (Icc a b) from fun x hx => (hc x hx).continuousWithinAt)
    exact hn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have nn : Icc a b ⊆ {x | 0 ≤ f x} := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsWithin ha
    rintro x ⟨hx, hx'⟩
    have hu : x ∈ Icc a b := ⟨hx'.1, hx'.2.le⟩
    change 0 ≤ f x at hx
    rcases hx.eq_or_lt with h | h
    · obtain ⟨d, hp, he⟩ := hd x hu h.symm
      have v := (hasDerivAt_iff_tendsto_slope_left_right.mp he).2.eventually (eventually_gt_nhds hp)
      filter_upwards [v, self_mem_nhdsWithin] with y hy (hy' : x < y)
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hy')] at hy
      rarith [hy,h]
    · exact mem_nhdsWithin_of_mem_nhds ((hc x hu) (Ici_mem_nhds h))
  have hb : 0 ≤ f b := nn (right_mem_Icc.mpr hab.le)
  rcases hb.eq_or_lt with h | h
  · obtain ⟨d, hp, he⟩ := hd b (right_mem_Icc.mpr hab.le) h.symm
    have v := (hasDerivAt_iff_tendsto_slope_left_right.mp he).1.eventually (eventually_gt_nhds hp)
    obtain ⟨y, hy, hy'⟩ := (v.and (Ioo_mem_nhdsLT hab)).exists
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hy'.2)] at hy
    have hh : 0 ≤ f y := nn ⟨hy'.1.le, hy'.2.le⟩
    rarith [hh,hy,h]
  · exact h

def Up (I : Set ℝ) (b : ℝ) (c : ℝ → V 3) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ∈ I → t ∈ I → s < t → b ≤ rad (c s) → b < rad (c t)

def Down (I : Set ℝ) (b : ℝ) (c : ℝ → V 3) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ∈ I → t ∈ I → s < t → rad (c s) ≤ b → rad (c t) < b

@[expose] public def radius (x : V 4) : ℝ := rad (sp x)

public lemma radial_deriv {c : ℝ → V 3} {t : ℝ} {v : V 4} (hb : 0 < rad (c t))
    (hc : HasDerivAt (fun s => tx s (c s)) v t) :
    HasDerivAt (fun s => rad (c s)) ((grad radius (tx t (c t))) ⬝ᵥ v) t := by
  have hp : sp (tx t (c t)) ≠ 0 := by rw [sp_tx]; exact rad_pos_iff.mp hb
  have h : DifferentiableAt ℝ radius (tx t (c t)) :=
    (differentiableAt_rad hp).comp _ (differentiableAt_id.sp)
  rw [grad_dot]
  simpa only [Function.comp_def, radius, sp_tx] using h.hasFDerivAt.comp_hasDerivAt t hc

variable {s t : ℝ} {e : Phase}

def Shifted (g : Met) (s : ℝ) (e : Phase) (prop : (ℝ → V 3) → Prop) : Prop :=
  ∀ d, (∀ r x, g (tx r (x+d)) = g (tx r x)) → prop (fun u => (ray g s e u).1 + d)

lemma Shifted.zero {prop : (ℝ → V 3) → Prop} (h : Shifted g s e prop) :
    prop (fun u => (ray g s e u).1) := by
  simpa only [add_zero] using h 0 (by simp)

lemma Face.turn (hb : 0 < b) (h : Face g b) (hl : Lives g s e t) :
    Shifted g s e (Up (uIcc s t) b) ∨ Shifted g s e (Down (uIcc s t) b) := by
  let c (d) (u) := (ray g s e u).1 + d
  let v (u) := tang (g (tx u (ray g s e u).1)) (ray g s e u).2
  have hc (d) (u) (hu : u ∈ uIcc s t) :
      ContinuousAt (fun x => rad (c d x)) u :=
    continuous_rad.continuousAt.comp ((hl.sub hu).deriv.continuousAt.fst.add continuousAt_const)
  have he (d) (u) (hu : u ∈ uIcc s t) (hb : rad (c d u) = b) :
      HasDerivAt (fun x => rad (c d x)) (grad radius (tx u (c d u)) ⬝ᵥ v u) u :=
    radial_deriv (by rw [hb]; assumption)
      ((hasDerivAt_id' u).tx ((hl.sub hu).deriv.fst.add_const d))
  have hn (u) : v u ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hv (d) (hd : ∀ r x, g (tx r (x+d)) = g (tx r x)) (u) (hu : u ∈ uIcc s t) :
      (Cone.ofSlice (g (tx u (c d u)))).causal (v u) := by
    unfold c
    rw [hd]
    exact tang_causal (hl.sub hu).finish.1.sliced (hl.sub hu).finish.2
  rcases h with up|dn
  · left
    intro d hd i j hi hj hij hi'
    have sub : Icc i j ⊆ uIcc s t := Icc_subset_Icc hi.1 hj.2
    apply sub_pos.mp
    refine crossing (f := fun u => rad (c d u) - b) hij
      (fun u hu => (hc _ _ (sub hu)).sub continuousAt_const) ?_ (sub_nonneg.mpr hi')
    intro u hu h0
    have h1 := sub_eq_zero.mp h0
    exact ⟨_, up (tx u (c d u)) (by rwa [sp_tx]) _ (hv d hd u (sub hu)) (hn u),
      (he d u (sub hu) h1).sub_const _⟩
  · right
    intro d hd i j hi hj hij hi'
    have sub : Icc i j ⊆ uIcc s t := Icc_subset_Icc hi.1 hj.2
    apply sub_pos.mp
    refine crossing (f := fun u => b - rad (c d u)) hij
      (fun u hu => continuousAt_const.sub (hc _ _ (sub hu))) ?_ (sub_nonneg.mpr hi')
    intro u hu h0
    have h1 := (sub_eq_zero.mp h0).symm
    have k := dn (tx u (c d u)) (by rwa [sp_tx]) _ (hv d hd u (sub hu)) (hn u)
    rw [neg_dotProduct] at k
    exact ⟨_, k, (he d u (sub hu) h1).const_sub _⟩

lemma Face.outer {u : ℝ} (hb : 0 < b) (h : Face g b)
    (hl : Lives g s e t) (hs : rad e.1 ≤ b) (ht : rad (ray g s e t).1 ≤ b)
    (hu : u ∈ uIoo s t) :
    rad (ray g s e u).1 < b := by
  let c (r) := (ray g s e r).1
  have endpoints (r) (hr : r = s ∨ r = t) : rad (c r) ≤ b :=
    hr.elim (by rintro rfl; simpa [c]) (fun h => h ▸ ht)
  have hu' : u ∈ uIcc s t := ⟨hu.1.le,hu.2.le⟩
  rcases h.turn hb hl with up|dn
  · exact lt_of_not_ge (fun k => (up.zero hu' (right_mem_Icc.mpr inf_le_sup) hu.2 k).not_ge
      (endpoints _ (max_choice s t)))
  · exact dn.zero (left_mem_Icc.mpr inf_le_sup) hu' hu.1 (endpoints _ (min_choice s t))

lemma Face.inner {u : ℝ} (hb : 0 < b) (h : Face g b)
    (hl : Lives g s e t) (hs : b ≤ rad e.1) (ht : b ≤ rad (ray g s e t).1)
    (hu : u ∈ uIoo s t) :
    b < rad (ray g s e u).1 := by
  let c (r) := (ray g s e r).1
  have endpoints (r) (hr : r = s ∨ r = t) : b ≤ rad (c r) :=
    hr.elim (by rintro rfl; simpa [c]) (fun h => h ▸ ht)
  have hu' : u ∈ uIcc s t := ⟨hu.1.le,hu.2.le⟩
  rcases h.turn hb hl with up|dn
  · exact up.zero (left_mem_Icc.mpr inf_le_sup) hu' hu.1 (endpoints _ (min_choice s t))
  · exact lt_of_not_ge (fun k => (dn.zero hu' (right_mem_Icc.mpr inf_le_sup) hu.2 k).not_ge
      (endpoints _ (max_choice s t)))

public section

lemma Basin.inside {u : ℝ} (h : Basin g K) (hl : Lives g s e t)
    (hs : e.1 ∈ K) (ht : (ray g s e t).1 ∈ K) (hu : u ∈ uIoo s t) :
    (ray g s e u).1 ∈ interior K := by
  obtain ⟨a, b, ha, hb, _, rfl, f, g'⟩ := h
  exact interior_shell (fun hn =>
    (f hn).inner (ha.lt_of_ne (Ne.symm hn)) hl hs.1 ht.1 hu)
    (g'.outer (ha.trans_lt hb) hl hs.2 ht.2 hu)

lemma Basin.through (h : Basin g K) (hl : Lives g s e t)
    (hs : e.1 ∈ K) (ht : (ray g s e t).1 ∈ K) :
    Through g (sp ⁻¹' K) s e t := by
  refine ⟨hl, fun u hu => ?_⟩
  rw [mem_preimage, sp_tx]
  have hend : u = s ∨ u = t → (ray g s e u).1 ∈ K := by
    rintro (rfl | rfl)
    · simpa
    · assumption
  rcases hu.1.eq_or_lt with h₁|h₁
  · exact hend (h₁ ▸ min_choice s t)
  rcases hu.2.eq_or_lt with h₂|h₂
  · exact hend (h₂.symm ▸ max_choice s t)
  exact interior_subset (h.inside hl hs ht ⟨h₁,h₂⟩)

/-- A segment connecting to a spatial translate forces a small translation.
Thus it must vanish if in the period lattice. -/
lemma Basin.no_shift {d : V 3} (h : Basin g K) (hl : Lives g s e t)
    (hd : ∀ r x, g (tx r (x+d)) = g (tx r x))
    (hs : e.1 ∈ K) (ht : (ray g s e t).1 + d ∈ K) :
    ‖d‖ < 1 := by
  obtain ⟨a, b, ha, hab, hb, rfl, _, f⟩ := h
  let c (r) := (ray g s e r).1
  have small (r) (h : rad (c r) ≤ b) (h' : rad (c r + d) ≤ b) : ‖d‖ < 1 := by
    have k := rad_sub_le (c r + d) (c r)
    rw [add_sub_cancel_left] at k
    rarith [h, h', k, hb, norm_le_rad d]
  have l := left_mem_uIcc (a := s) (b := t)
  have r := right_mem_uIcc (a := s) (b := t)
  have p : rad (c s) ≤ b := by simpa [c] using hs.2
  have q : rad (c t + d) ≤ b := ht.2
  have m := f.turn (ha.trans_lt hab) hl
  rcases lt_trichotomy s t with h | rfl | h
  · rcases m with up|dn
    · exact small s p (le_of_not_gt fun k => (up d hd l r h k.le).not_ge q)
    · exact small t (dn.zero l r h p).le q
  · exact small _ p q
  · rcases m with up|dn
    · exact small t (le_of_not_gt fun k => (up.zero r l h k.le).not_ge p) q
    · exact small s p (dn d hd r l h q).le

lemma Basin.all (h : Basin g K)
    (hl : ∀ u : ℝ, ∃ r < u, Lives g s e r ∧ (ray g s e r).1 ∈ K)
    (hr : ∀ u : ℝ, ∃ r > u, Lives g s e r ∧ (ray g s e r).1 ∈ K) :
    ∀ t, Through g (sp ⁻¹' interior K) s e t := by
  have both (u) : Lives g s e u ∧ (ray g s e u).1 ∈ interior K := by
    obtain ⟨l, hl, ll, ml⟩ := hl u
    obtain ⟨r, hr, lr, mr⟩ := hr u
    have through := ll.changeStart lr
    have hu : u ∈ uIoo l r :=
      ⟨(inf_le_left.trans_lt hl), hr.trans_le le_sup_right⟩
    have lu := ll.trans (through.sub ⟨hu.1.le, hu.2.le⟩)
    refine ⟨lu, ?_⟩
    rw [← ll.comp lu]
    exact h.inside through ml (by rwa [ll.comp lr]) hu
  exact fun t => ⟨(both t).1, fun u _ => by rw [mem_preimage, sp_tx]; exact (both u).2⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

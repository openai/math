module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Pass.SeamOperators
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Solve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcTighten

/-!
# Filling in a profile column

From real leading profile to a WKB column.

See `Operators` for notation.

Proof:
* `stem`: localize the leading profile by a transported window,
  multiply by appropriate constant, getting an exact `T` solution.
* Except for shear columns, use usual WKB correction (`regular`).
  For a gauge column this gives a potential, then apply `J`.
* For shear columns we instead correct to solve for `D` and projected `Q`
  to negligible errors. Right inverse construction (`cancel`) for the
  principal pair `(S, πT)`: lift `S`, then solve `T` for the remaining
  `πT` target, retaining `S = 0` (`solve`).
  Applied to errors of size r−mesh and r respectively, the correction
  amplitude is of size r; resulting errors drop by m−2mesh.
  Thus `improve_all` by saturation.
* Readings for these columns are immediate from the leading estimates.
  We have all remaining requirements by differential compatibility
  (`gauge_solution`, `shear_solution` from `Operators`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Pass

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance ER.PolyEst ER.PolyRel.Tactic Price

variable [Epoch] {R : Region} {A : Pass R}
open ER Filter Topology
open Ep (K)

public theorem bump_tame (A : Pass R) (y : ℋ (X 3)) :
    K.Tame y R.mesh 0 (R.grid.bump A.tile.1) := by
  refine ⟨.all (R.grid.bump_smooth _).contDiffAt, ?_⟩
  simp only [Real.rpow_zero]
  exact (Grid.bump_sym _ _ _ _).cost (fun i => (R.grid_mag i).bd.dom)

public theorem bump_box (A : Pass R) [Cur] {y : X 3} (h : R.grid.bump A.tile.1 y ≠ 0) :
    y ∈ A.lot.D :=
  R.grid.bump_tsupp _ (subset_tsupport _ h)

open WKB

omit [Epoch] in
private theorem t_map {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type} [Fintype ι] {u : X 4 → ι → F} {x : X 4}
    (P : Wave.LinearEq ι) (φ : X 4 → ℝ)
    (hu : DifferentiableAt ℝ u x) (L : F →L[ℝ] G) :
    WKB.T P φ (fun x => lift L (u x)) x = lift L (WKB.T P φ u x) := by
  simp only [WKB.T, WKB.trans, pd_clm _ _ hu, map_sub, map_add, map_sum, map_smul]
  congr 1
  funext i
  have h (v : ι → F) (j : ι) : lift L v j = L (v j) := rfl
  simp only [h, map_sum, map_smul]

/-! ## Window localization -/

variable (A) {x : ℋ (X 4)}

private theorem window_zero (hx : A.Core x) (hn : Ev (x ∉ A.lot.tube)) : Ev (A.window x = 0) := by
  evt [A.slim.coords_tube hx, hn] with t hn
  by_contra h
  exact hn (t.mpr (A.bump_box h))

private theorem window_tame (hx : A.Core x) : K.Tame x R.mesh 0 A.window :=
  have h := A.slim.coords hx
  (A.bump_tame (A.lot.coords x).1).comp (f := fun x => (A.lot.coords x).1) (h.1.mono fun h => h.fst)
    (h.2.clm (.fst ..))

private theorem window_trans (hx : A.Core x) :
    Ev (fderiv ℝ A.window x (A.l x) = 0) := by
  evt [(A.slim.coords hx).1, A.validity hx] with c v
  have df := fderiv_comp x ((R.grid.bump_smooth A.tile.1).differentiable (by simp) _)
    (c.fst.differentiableAt (by simp))
  change fderiv ℝ A.window x = _ at df
  have dt : fderiv ℝ (fun x => (A.lot.coords x).1) x (A.l x) = 0 := by
    rw [← A.vel]
    exact v.trans
  rw [df, ContinuousLinearMap.comp_apply, dt, map_zero]

section
variable {A} {k : Shape} {b : k.Block} {u : ℋ (X 4 → RootV k b)}

private def wrap (A : Pass R) [Cur] {ι : Type} (u : X 4 → ι → ℝ) (x : X 4) :=
  A.window x • u x

private theorem wrap_amp (h : A.Profile k b u) : A.Amp 0 (A.wrap u) := by
  apply A.slim.amp
  · intro x hx
    have c := A.slim.core_tube hx
    simpa only [zero_add] using!
      (A.window_tame c).smul ((h.broad.tame _ c.1).weaken (soft R) le_rfl)
  · intro x hx hn
    by_cases hb : Ev (x ∈ A.wide.tube)
    · evt [A.window_zero (A.broad.core_tube hb) hn] with e
      rw [wrap, e, zero_smul]
    · evt [h.broad.localize x hx (Ev.not_iff.mpr hb)] with e
      rw [wrap, e.self_of_nhds, Pi.zero_apply, smul_zero]

private theorem wrap_t (h : A.Profile k b u) (hx : Ev (x ∈ A.lot.all)) :
    Ev (WKB.T (waveEq R (driver k b)) A.lot.φ (A.wrap u) x = 0) := by
  by_cases ht : Ev (x ∈ A.lot.tube)
  · have c := A.slim.core_tube ht
    evt [A.front c, A.window_trans c, (h.broad.tame x hx).smooth, (A.window_tame c).smooth,
      h.solution, hx] with f w d s t hx
    unfold wrap
    rw [A.t_window f _ (d.differentiableAt (by simp)) (s.differentiableAt (by simp)) w,
      t hx, Pi.zero_apply, smul_zero]
  · evt [(wrap_amp h).localize _ hx (Ev.not_iff.mpr ht)] with e
    exact WKB.trans_vanish _ _ _ e

/-- Leading narrow amplitude before correction; μ sets the normalization. -/
private def stem (A : Pass R) [Cur] {ι : Type} (u : X 4 → ι → ℝ) (μ : ℂ) (x : X 4) :=
  μ • up (A.window x • u x)

private theorem Profile.stem (h : A.Profile k b u) {μ : ℋ ℂ} {r : ℝ} (hm : K.Bd r μ) :
    A.Amp r (A.stem u μ) ∧
    Ev (Set.EqOn (A.T (driver k b) (A.stem u μ)) 0 A.lot.all) := by
  constructor
  · simpa only [add_zero] using! ((wrap_amp h).clm up).const_smul hm
  · refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    evt [wrap_t h hx, ((wrap_amp h).tame _ hx).smooth] with t s
    let L : ℝ →L[ℝ] ℂ := μ • Complex.ofRealCLM
    change WKB.T _ _ (fun x => lift L (A.wrap u x)) x = 0
    rw [t_map _ _ (s.differentiableAt (by simp)), t, map_zero]

end

/-! ## Correcting a shear amplitude -/

variable {r : ℝ}
variable {f : ℋ (X 4 → Ten ℂ)}

/-- Solve principal transport in the constraint kernel. -/
private theorem solve (h : A.Amp r f)
    (hf : Ev (∀ x ∈ A.lot.all, A.S x (f x) = 0)) :
    ∃ v : ℋ (X 4 → Ten ℂ), A.Amp r v ∧
      Ev (Set.EqOn (A.T .red v) f A.lot.all) ∧
      Ev (∀ x ∈ A.lot.all, A.S x (v x) = 0) := by
  obtain ⟨v, a, s, t⟩ := (A.pilot .red).solve_T Pack.zero h
  refine ⟨v, a, t, ?_⟩
  -- Apply preservation of `S = 0` to real and imaginary parts.
  have seen (L : ℂ →L[ℝ] ℝ)
      (hl : Ev (∀ x ∈ A.lot.all, A.S₀ x (lift L (f x)) = 0)) :
      Ev (∀ x ∈ A.lot.all, A.S₀ x (lift L (v x)) = 0) := by
    have b := a.clm (lift L)
    refine A.preserve b.smooth ?_ ?_ ?_
    · evt [b.support, A.contains_tube] with h c
      exact fun _ hx hn => h _ hx (fun e => hn (c e))
    · evt [t, a.smooth, hl] with t m hl
      intro x hx
      rw [t_map _ _ ((m x hx).differentiableAt (by simp)), t hx]
      exact hl x hx
    · evt [s]
      intro y
      have n : v (X.cons A.s y) = 0 := congrFun s y
      rw [n, map_zero, map_zero]
  simp only [s_zero] at hf ⊢
  evt [seen Complex.reCLM (hf.mono fun h x hx => (h x hx).1),
    seen Complex.imCLM (hf.mono fun h x hx => (h x hx).2)] with r i
  exact fun x hx => ⟨r x hx, i x hx⟩

private theorem split_good {p : ℋ (X 4 → Four ℂ)} (h : A.Amp r p) :
    Ev (∀ x ∈ A.lot.all, A.S x (A.L x (p x)) = p x) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  by_cases ht : Ev (x ∈ A.lot.tube)
  · evt [A.front (A.slim.core_tube ht)] with f
    exact f.sl _
  · evt [h.localize x hx (Ev.not_iff.mpr ht)] with e
    rw [e.self_of_nhds, Pi.zero_apply, map_zero, map_zero]

private theorem proj_good (h : A.Amp r f) :
    Ev (∀ x ∈ A.lot.all, A.S x (A.π x (f x)) = 0) := by
  evt [A.split_good (A.amp_s h)] with p
  intro x hx
  rw [π_eq, map_sub, p x hx, sub_self]

/-- Right inverse for the principal pair (we take negative of input).
The second target must already be in the kernel of `S`. -/
private theorem cancel {p : ℋ (X 4 → Four ℂ)} (hp : A.Amp (r-R.mesh) p)
    (hf : A.Amp r f)
    (valid : Ev (∀ x ∈ A.lot.all, A.S x (f x) = 0)) :
    ∃ d : ℋ (X 4 → Ten ℂ), A.Amp r d ∧
      Ev (∀ x ∈ A.lot.all, A.S x (d x) = -p x ∧ A.π x (A.T .red d x) = -f x) := by
  let d₀ : ℋ (X 4 → Ten ℂ) := fun x => -(A.L x (p x))
  have a₀ : A.Amp (r-R.mesh) d₀ := (A.amp_l hp).neg
  have t₀ : A.Amp r (A.T .red d₀) := by simpa only [sub_add_cancel] using A.amp_T (k := .red) a₀
  have force : A.Amp r (fun x => -f x - A.π x (A.T .red d₀ x)) :=
    hf.neg.sub (A.amp_pi t₀)
  have ker : Ev (∀ x ∈ A.lot.all, A.S x (-f x - A.π x (A.T .red d₀ x)) = 0) := by
    evt [valid, A.proj_good t₀] with v z
    intro x hx
    rw [map_sub, map_neg, v x hx, z x hx, sub_zero, neg_zero]
  obtain ⟨d₁, a₁, t₁, h₁⟩ := A.solve force ker
  refine ⟨d₀+d₁, (a₀.weaken (by price only [R.mesh_pos])).add a₁, ?_⟩
  evt [t₁, h₁, ker, A.split_good hp, a₀.smooth, a₁.smooth] with t₁ h₁ ker s m₀ m₁
  intro x hx
  constructor
  · rw [Pi.add_apply, map_add, h₁ x hx, add_zero]
    unfold d₀
    rw [map_neg, s x hx]
  · have e : A.T .red (d₀+d₁) x = A.T .red d₀ x + A.T .red d₁ x :=
      WKB.T_add _ _ ((m₀ x hx).lower le_top) ((m₁ x hx).lower le_top)
    rw [e, map_add, t₁ hx]
    conv_lhs => rhs; rw [π_eq, ker x hx, map_zero, sub_zero]
    exact add_sub_cancel ..

/-- `r` pays both errors: it's the size for the projected wave error;
the constraint error must cost one `mesh` less. -/
private def Error (r : ℝ) (v : ℋ (X 4 → Ten ℂ)) :=
  A.Amp (r-R.mesh) (A.D v) ∧ A.Amp r (A.defect v)

variable {v : ℋ (X 4 → Ten ℂ)} {b : ℝ}

-- After exact cancellation at principal level (or at initialization),
-- both errors take the form of lower-order terms on the last correction d.

private theorem remainder {d : ℋ (X 4 → Ten ℂ)} (a : A.Amp r d)
    (eqs : Ev (∀ x ∈ A.lot.all,
      A.D v x = A.iM⁻¹ • linC R d x ∧
      A.defect v x = A.π x (A.Q .red d x - A.T .red d x))) :
    A.Error (r - (A.m - 2*R.mesh)) v := by
  have c := (A.amp_c a).const_smul A.iMag.inv.bd
  have q := A.amp_pi ((A.pilot .red).q_sub_t a A.mag)
  exact ⟨(c.weaken (by price only)).congr A.slim.open_all
      (eqs.mono fun e _ hx => (e _ hx).1.symm),
    (q.weaken (by price only)).congr A.slim.open_all
      (eqs.mono fun e _ hx => (e _ hx).2.symm)⟩

private theorem improve (h : A.Amp b v) (e : A.Error r v) :
    ∃ d : ℋ (X 4 → Ten ℂ), A.Amp r d ∧ A.Error (r - (A.m - 2*R.mesh)) (v+d) := by
  obtain ⟨d, a, k⟩ := A.cancel e.1 e.2 (A.proj_good (A.amp_Q (k := .red) h))
  refine ⟨d, a, A.remainder a ?_⟩
  evt [k, h.smooth, a.smooth] with k m n
  intro x hx
  have mv := m x hx
  have md := n x hx
  constructor
  · rw [A.d_add (mv.lower le_top) (md.lower le_top), D.eq_def A d,
      (k x hx).1, add_neg_cancel_left]
  · have f : A.Q .red (v+d) x = A.Q .red v x + A.Q .red d x :=
      WKB.Q_add _ _ _ (mv.lower le_top) (md.lower le_top)
    rw [map_sub, (k x hx).2, defect, defect, f, map_add, sub_neg_eq_add, add_comm]

private theorem sat_amp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℋ ((X 4 → Ten ℂ) → X 4 → F)) :
    Sat (fun v => A.Amp r (f v)) :=
  Pack.sat (fun _ => A.lot.all) (fun _ => A.lot.tube) f

private theorem improve_all (h : A.Amp b v) (g : r ≤ b) (e : A.Error r v) :
    ∃ w : ℋ (X 4 → Ten ℂ), A.Amp b w ∧ A.Amp r (w-v) ∧ ∀ s, A.Error s w := by
  let Test (s : ℝ) (w : ℋ (X 4 → Ten ℂ)) :=
    A.Amp b w ∧ A.Amp r (w-v) ∧ A.Error s w
  suffices ∃ w : ℋ (X 4 → Ten ℂ), ∀ s, Test s w by
    exact this.imp fun w hw => ⟨(hw 0).1, (hw 0).2.1, fun s => (hw s).2.2⟩
  apply Sat.tighten Test (b := r) (sub_pos.mpr A.gap)
  · exact fun _ => (A.sat_amp id).and ((A.sat_amp (fun w => w-v)).and
      ((A.sat_amp A.D).and (A.sat_amp A.defect)))
  · rintro _ _ _ ⟨a, d, c, q⟩ le
    exact ⟨a, d, c.weaken (by price only [le]), q.weaken le⟩
  · exact ⟨v, h, by simp only [sub_self]; exact Pack.zero, e⟩
  · rintro s w le ⟨a, d, f⟩
    obtain ⟨z, c, k⟩ := A.improve a f
    refine ⟨w+z, a.add (c.weaken (le.trans g)), ?_, k⟩
    simpa only [add_sub_right_comm] using d.add (c.weaken le)

private theorem constrained (h : A.Amp b v) (e : ∀ s, A.Error s v) :
    A.Null (linC R (A.wave v)) := by
  refine Pack.null (σ := A.m) (T := A.lot.tube) fun s => ?_
  have a := (e (s-A.m+R.mesh)).1.const_smul A.iMag.bd
  have w := A.slim.wave a A.mag.bd A.mpm
  refine (w.weaken (by price only)).congr A.slim.open_all ?_
  evt [A.conjugate h] with g
  exact fun x hx => (g x hx).symm

private theorem shear (h : A.Amp r v)
    (t : Ev (Set.EqOn (A.T .red v) 0 A.lot.all))
    (s : Ev (∀ x ∈ A.lot.all, A.S x (v x) = 0)) :
    ∃ w : ℋ (Spacetime .red), A.Amp r w ∧ A.Amp (r+2*R.mesh-A.m) (w-v) ∧
      A.Null (linC R (A.wave w)) ∧ A.Null (A.defect w) := by
  have e : A.Error (r - (A.m - 2*R.mesh)) v := by
    refine A.remainder h ?_
    evt [t, s]
    intro x hx
    simp [D, s x hx, defect, t hx]
  obtain ⟨w, a, d, e⟩ := A.improve_all h (by price only [A.gap]) e
  refine ⟨w, a, d.weaken (by price only), A.constrained a e, ?_⟩
  exact Pack.null (σ := R.mesh) (T := A.lot.tube)
    (fun c => (e c).2)

/-! ## Returning columns -/

private theorem tiny {k : Shape} {f : ℋ (Spacetime k)} (h : A.Null f) : A.Tiny f :=
  fun x hx _ _ => (h.bd _).of_val x (A.span hx (by norm_num))

private theorem Profile.regular {A : Pass R} {k : Shape} {j : k.Block} {u : ℋ (X 4 → RootV k j)}
    (h : A.Profile k j u) {μ : ℋ ℂ} (hm : K.Bd r μ) :
    ∃ v : ℋ (Spacetime (driver k j)), A.Amp r v ∧
      A.Amp (r+2*R.mesh-A.m) (v - A.stem u μ) ∧
      A.Null (P R (driver k j) (A.wave v)) := by
  obtain ⟨w, t⟩ := h.stem hm
  have p := A.pilot (driver k j)
  obtain ⟨v, a, _, d, n⟩ := p.correct A.mag A.gap w t
  exact ⟨v, a, d, p.null_single_wave a A.mag A.mpm n⟩

private def weight₀ [Cur] : ℂ := (↑((√A.a.M)⁻¹) : ℂ)

private theorem weight₀_bd : K.Bd (-A.m/2) A.weight₀ := by
  unfold weight₀
  dominance only [A.pos, A.mag]

private theorem raw {ι : Type} [Fintype ι] {u : ℋ (X 4 → ι → ℝ)} {w : ℋ (X 4 → ι → ℂ)}
    (hx : Ev (x ∈ A.lot.all)) (d : A.Amp r (w - A.stem u A.weight₀)) :
    K.Bd r (A.wave w x - A.G x • (√A.a.M)⁻¹ • A.window x • up (u x)) := by
  simpa only [WKB.wave, Pi.sub_apply, stem, weight₀, smul_sub, map_smul, Complex.coe_smul]
    using! ((A.slim.wave d A.mag.bd A.mpm).tame _ hx).val

private theorem constraint_lead {u : ℋ (X 4 → Ten ℝ)}
    (hx : Ev (x ∈ A.lot.all)) (h : A.Amp (-1.5*A.m) v)
    (d : A.Amp (-1.5*A.m+2*R.mesh-A.m) (v - A.stem u (A.iM⁻¹ * A.weight₀))) :
    K.Bd (-A.m) (linC R (A.wave v) x - A.G x • (√A.a.M)⁻¹ • A.window x • up (A.S₀ x (u x))) := by
  let base : ℋ (X 4 → Ten ℂ) := A.stem u (A.iM⁻¹ * A.weight₀)
  suffices b : K.Bd (-A.m) (A.G x • (A.iM • A.S x (v x - base x) + linC R v x)) by
    refine b.congr ?_
    evt [A.conjugate h, hx, A.iMag.lo.ne_zero] with m hx n
    have e : A.iM • A.S x (base x) =
        (√A.a.M)⁻¹ • A.window x • up (A.S₀ x (u x)) := by
      change A.iM • A.S x ((A.iM⁻¹ * A.weight₀) • up (A.window x • u x)) = _
      rw [map_smul, s_up, map_smul, map_smul,
        mul_smul, smul_inv_smul₀ n, weight₀, Complex.coe_smul]
    rw [m x hx, D, smul_add A.iM, smul_inv_smul₀ n, map_sub, smul_sub, e,
      sub_add_eq_add_sub, smul_sub]
  have d' : K.Bd _ (A.S x (v x - base x)) := ((A.amp_s d).tame _ hx).val
  dominance only [d', ((A.amp_c h).tame _ hx).val, A.ratio, R.mesh_pos,
    A.iMag, A.carrier_bd x]

omit [Epoch] in
private theorem read_bd {e : ℋ (Basis2 ℂ)} {v : ℋ (Ten ℂ)} (he : K.Bd r e)
    (hv : K.Bd b v) :
    K.Bd (b+2*r) (Raw.readTT e v) := by
  let s : ℋ ℂ := ↑(K.val ^ (-b))
  have hs : K.Mag (-b) s := by unfold s; dominance only
  have hz : K.Bd 0 (s • v) := by dominance only [hv, hs]
  have h : K.Bd (2*r) (Raw.readTT e (s • v)) := by polyest [he, hz] at r
  simp only [(Raw.readTT_linear _).map_smul] at h
  dominance only [h, hs]

omit [Epoch] in
private theorem read_up (e : Basis2 ℝ) (v : Ten ℝ) :
    Raw.readTT (lift up e) (up v) = up (Raw.readTT e v) := by
  symm
  funext i
  rw [up_apply]
  polygraph Complex.ofRealHom

private theorem shear_lead {u : ℋ (X 4 → Ten ℝ)} {e : ℋ (Basis2 ℝ)}
    (hx : Ev (x ∈ A.lot.all)) (he : K.Bd blur e)
    (d : A.Amp (-A.m/2+2*R.mesh-A.m) (v - A.stem u A.weight₀)) :
    K.Bd (-A.m) (Raw.readTT (lift up e) (A.wave v x) -
      A.G x • (√A.a.M)⁻¹ • A.window x • up (Raw.readTT e (u x))) := by
  have eh : K.Bd blur (lift up e) := .of_dom (he.dom.clm _)
  refine ((read_bd eh (A.raw hx d)).mono (by price only [A.ratio, A.scale.2, R.mesh_pos])).congr ?_
  evt []
  have lin := Raw.readTT_linear (lift up e)
  simp only [← Complex.coe_smul, lin.map_sub, lin.map_smul, read_up]

/-- Correct a leading profile to a WKB column for a single copy. -/
public theorem Profile.correct {A : Pass R} {k : Shape} {b : k.Block} {u : ℋ (X 4 → RootV k b)}
    (h : A.Profile k b u) :
    ∃ v : ℋ (X 4 → k.Idx → ℂ), ∃ z : ℋ (X 4 → Four ℂ), A.Filled k b u v z := by
  have cost : -A.m/2 ≤ A.m := by price only [A.ratio, R.mesh_pos]
  have close : -A.m/2+2*R.mesh-A.m ≤ -A.m := by price only [A.ratio, R.mesh_pos]
  induction k, b using Shape.visit with
  | c | x =>
    obtain ⟨v, av, d, n⟩ := h.regular A.weight₀_bd
    exact ⟨v, 0, av.weaken cost, A.tiny n, trivial, fun _ _ hx _ =>
      (A.raw hx d).mono close⟩
  | constraint =>
    have c : K.Bd (-1.5*A.m) (A.iM⁻¹ * A.weight₀) := by
      dominance only [A.iMag, A.weight₀_bd]
    obtain ⟨v, av, d, n⟩ := h.regular c
    refine ⟨v, 0, av.weaken (by price only [cost]), A.tiny n, trivial, fun _ _ hx _ => ?_⟩
    -- Reduce `readBlock` first to avoid unfolding the constraint operator.
    simp only [readBlock, Shape.visit, Fin.cases_zero]
    exact A.constraint_lead hx av d
  | shear =>
    obtain ⟨a, t⟩ := h.stem A.weight₀_bd
    have s : Ev (∀ x ∈ A.lot.all, A.S x (A.stem u A.weight₀ x) = 0) := by
      evt [h.valid] with v
      intro x hx
      change ℋ (X 4 → Ten ℝ) at u
      have e : A.S₀ x (u x) = 0 := v x hx
      change A.S x (A.weight₀ • up (A.window x • u x)) = 0
      rw [map_smul, s_up, map_smul, e, smul_zero, map_zero, smul_zero]
    obtain ⟨v, av, d, n, q⟩ := A.shear a t s
    exact ⟨v, 0, av.weaken cost, A.shear_solution av n q, ⟨av, n⟩, fun _ _ hx he =>
      A.shear_lead hx he d⟩
  | gauge =>
    obtain ⟨z, az, d, n⟩ := h.regular A.weight₀_bd
    obtain ⟨p, q⟩ := A.gauge_solution az n
    exact ⟨A.J z, z, (A.amp_j az).weaken (by price only [cost]), q,
      ⟨az, p, A.create az⟩, fun _ _ hx _ => (A.raw hx d).mono close⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Pass

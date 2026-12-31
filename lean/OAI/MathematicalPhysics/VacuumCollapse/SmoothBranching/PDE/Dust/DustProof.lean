module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust.DustTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.MeanValue

/-!
# WP for dusty systems

Apply the compact form of `VarSymAPI` along curves of nonlinearities,
obtaining solutions on a compact box. These trivially extend to
solutions on the slab, and by uniqueness the results don't depend on
the curve. This lets us infer convergence of the solutions under
general smooth convergence of the nonlinearities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

variable {ι : Type} [Fintype ι]

local notation "Field" => V 4 → ι → ℝ

/-- Smooth small solution up to a compact set. -/
structure Sheet (L : Law ι) (K : Set (V 4)) (τ : ℝ) (v : Field) : Prop where
  smooth : ∀ x ∈ K, ContDiffAt ℝ ∞ v x
  small : ∀ x ∈ K, ‖v x‖ < 1
  eqn : ∀ x ∈ K, ∑ i, L.A (x, v x) i *ᵥ pd i v x = L.f (x, v x)
  data : ∀ x ∈ K, x 0 = τ → v x = 0

def box (I : Set ℝ) (R : ℝ) : Set (V 4) :=
  {x ∈ slab I | ‖sp x‖ ≤ R + 1}

def extend (v : Field) (R : ℝ) (x : V 4) :=
  if ‖sp x‖ < R + 1 then v x else 0

namespace Sheet

variable {I : Set ℝ} {R τ : ℝ} {v : V 4 → ι → ℝ} {L : Law ι} {x : V 4}

lemma mono {K K' : Set (V 4)} (hv : Sheet L K τ v) (hs : K' ⊆ K) :
    Sheet L K' τ v :=
  ⟨fun _ hx => hv.smooth _ (hs hx), fun _ hx => hv.small _ (hs hx),
   fun _ hx => hv.eqn _ (hs hx), fun _ hx => hv.data _ (hs hx)⟩

lemma quiet (hv : Sheet L (box I R) τ v) (hl : Good L I R)
    (hx : x ∈ box I R) (far : R ≤ ‖sp x‖) : pd 0 v x = 0 := by
  have d : (x, v x) ∈ domain (ι := ι) I := ⟨hx.1, hv.small _ hx⟩
  obtain ⟨f,a⟩ := hl.far _ d far
  have p : Positive (L.A (x,v x) 0) := hl.pos _ d
  have eqn := hv.eqn x hx
  rw [f, Fin.sum_univ_succ] at eqn
  simp only [a _ (Fin.succ_ne_zero _), Matrix.zero_mulVec, Finset.sum_const_zero, add_zero] at eqn
  exact p.injective (by rw [map_zero]; exact eqn)

lemma far (hv : Sheet L (box I R) τ v) (hl : Good L I R) (ho : IsOpen I)
    (hc : I.OrdConnected) (ht : τ ∈ I) (hx : x ∈ slab I) (far : R ≤ ‖sp x‖) :
    extend v R x = 0 := by
  unfold extend
  split_ifs with n
  case neg => rfl
  have b t (h : t ∈ I) : tx t (sp x) ∈ box I R := ⟨h,n.le⟩
  let u t := v (tx t (sp x))
  have d t (h : t ∈ I) : HasDerivAt u 0 t := by
    simpa only [hv.quiet hl (b t h) far] using
      hasDerivAt_tx_left ((hv.smooth _ (b t h)).differentiableAt (by decide))
  calc
    v x = u (x 0) := by unfold u; rw [tx_sp]
    _ = u τ := ho.is_const_of_deriv_eq_zero hc.isPreconnected
      (fun _ h => (d _ h).differentiableAt.differentiableWithinAt)
      (fun _ h => (d _ h).deriv) hx ht
    _ = 0 := hv.data _ (b _ ht) rfl

omit [Fintype ι] in
lemma near (v : Field) (n : ‖sp x‖ < R + 1) : extend v R =ᶠ[𝓝 x] v :=
  (continuous_sp.norm.continuousAt.eventually (gt_mem_nhds n)).mono fun _ h => ite_eq_left h

lemma sol (hv : Sheet L (box I R) τ v) (hl : Good L I R) (ho : IsOpen I)
    (hc : I.OrdConnected) (ht : τ ∈ I) : Sol L I R τ (extend v R) := by
  let w := extend v R
  have f x (hx : x ∈ slab I) := hv.far hl ho hc ht hx
  have each x (hx : x ∈ slab I) :
      ContDiffAt ℝ ∞ w x ∧ ‖w x‖ < 1 ∧
      ∑ i, L.A (x, w x) i *ᵥ pd i w x = L.f (x, w x) := by
    rcases le_or_gt ‖sp x‖ R with n | n
    · have n' := n.trans_lt (lt_add_one _)
      have b : x ∈ box I R := ⟨hx,n'.le⟩
      have e : w =ᶠ[𝓝 x] v := near v n'
      rw [e.self_of_nhds]
      simp only [pd, e.fderiv_eq]
      exact ⟨(hv.smooth _ b).congr_of_eventuallyEq e, hv.small _ b, hv.eqn _ b⟩
    · have e : w =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_slab ho).mem_nhds hx,
          continuous_sp.norm.continuousAt (lt_mem_nhds n)] with y hy h
        exact f y hy h.le
      have z := (hl.far (x, 0) ⟨hx, by simp⟩ n.le).1
      exact ⟨contDiffAt_const.congr_of_eventuallyEq e,
        by simp [e.self_of_nhds], by simp [e.self_of_nhds, pd, e.fderiv_eq, z]⟩
  refine ⟨fun _ hx => (each _ hx).1.contDiffWithinAt, fun _ hx => (each _ hx).2.1,
    fun _ hx => (each _ hx).2.2, f, fun x hx => ?_⟩
  unfold extend
  split_ifs with n
  · exact hv.data x ⟨show x 0 ∈ I by rwa [hx], n.le⟩ hx
  · rfl

end Sheet
variable {L : Law ι} {u : V 4 → ι → ℝ} {I : Set ℝ} {R τ : ℝ}
  {α : Type} {l : Filter α} {M : α → Law ι}

def canonical (I : Set ℝ) (R τ : ℝ) (L : Law ι) : Field :=
  Classical.epsilon (Sol L I R τ)

def Works (k : ℕ∞ω) (l : Filter α) (M : α → Law ι)
    (I : Set ℝ) (R τ : ℝ) (u : Field) : Prop :=
  TendsCOn k l (fun i => canonical I R τ (M i)) u (slab I) ∧
  ∀ᶠ i in l, Sol (M i) I R τ (canonical I R τ (M i))

lemma Works.of_sheet {k : ℕ∞ω} {w : α → Field}
    (ho : IsOpen I) (hc : I.OrdConnected) (ht : τ ∈ I) (hu : Sol L I R τ u)
    (hg : ∀ᶠ i in l, Good (M i) I R)
    (tw : TendsCOn k l w u (box I R))
    (hw : ∀ᶠ i in l, Sheet (M i) (box I R) τ (w i)) :
    Works k l M I R τ u := by
  let v i := canonical I R τ (M i)
  have he : ∀ᶠ i in l, Sol (M i) I R τ (extend (w i) R) := by
    filter_upwards [hg, hw] with i hi hwi using hwi.sol hi ho hc ht
  have hv : ∀ᶠ i in l, Sol (M i) I R τ (v i) :=
    he.mono fun _ h => Classical.epsilon_spec ⟨_,h⟩
  refine ⟨fun x hx => ?_, hv⟩
  rcases le_or_gt ‖sp x‖ R with n | n
  · have n' := n.trans_lt (lt_add_one _)
    refine (tw x ⟨hx,n'.le⟩).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually (hg.and (he.and hv)),
      tendsto_snd ((isOpen_slab ho).mem_nhds hx),
      tendsto_snd (continuous_sp.norm.continuousAt (gt_mem_nhds n'))]
      with z h hz nz
    exact (Sheet.near _ nz).self_of_nhds.symm.trans (unique ho hc ht h.1 h.2.1 h.2.2 hz)
  · have nh := ((isOpen_slab ho).eventually_mem hx).and
      (continuous_sp.norm.continuousAt.eventually (lt_mem_nhds n))
    refine (contDiffAt_const (c := (0 : ι → ℝ))).tendsCAt.congr ?_
      (nh.mono fun _ h => (hu.far _ h.1 h.2.le).symm)
    filter_upwards [tendsto_fst.eventually hv, tendsto_snd.eventually nh]
      with z hz h using (hz.far _ h.1 h.2.le).symm

lemma Works.of_seq (ho : IsOpen I) (hu : Sol L I R τ u)
    (seq : ∀ k : ℕ, 6 ≤ k → ∀ P : ℕ → α → Prop, (∀ n, ∃ᶠ i in l, P n i) →
      ∃ i : ℕ → α, (∀ n, P n (i n)) ∧ Works k atTop (fun n => M (i n)) I R τ u) :
    Works ∞ l M I R τ u := by
  let v i := canonical I R τ (M i)
  have sol : ∀ᶠ i in l, Sol (M i) I R τ (v i) := by
    by_contra! fr
    obtain ⟨_,p,_,s⟩ := seq 6 le_rfl _ (fun _ => fr)
    obtain ⟨n,h⟩ := s.exists
    exact p n h
  refine ⟨fun x hx => ⟨hu.cd ho hx, fun hk _ => ?_, fun k _ D hD => ?_⟩, sol⟩
  · filter_upwards [tendsto_fst.eventually sol, tendsto_snd ((isOpen_slab ho).mem_nhds hx)]
      with _ s h using (s.cd ho h).of_le hk
  change ∀ᶠ z in l ×ˢ 𝓝 x, iteratedFDeriv ℝ k (v z.1) z.2 ∈ D
  by_contra bad
  obtain ⟨U, b⟩ := (𝓝 x).exists_antitone_basis
  let P n i := ¬∀ y ∈ U n, iteratedFDeriv ℝ k (v i) y ∈ D
  have fr n : ∃ᶠ i in l, P n i := by
    intro h
    exact bad (eventually_prod_iff.mpr ⟨_,h,_,b.mem n, fun h' y => not_not.mp h' y⟩)
  obtain ⟨i,p,t,_⟩ := seq (max k 6) (le_max_right ..) P fr
  obtain ⟨_,a,_,c,d⟩ := eventually_prod_iff.mp
    (((t x hx).tendsto_jet k (by exact_mod_cast le_max_left k 6)).eventually
      (eventually_mem_set.mpr hD))
  obtain ⟨n,nh⟩ := b.eventually_iff.mp c
  obtain ⟨m,mh,nm⟩ := (a.and (eventually_ge_atTop n)).exists
  exact p m (fun _ h => d mh (nh.2 (b.antitone nm h)))
/-! ## Solving along a ribbon -/

namespace Ribbon

variable {law : ℝ → Law ι} {T : Set (V 4 × (ι → ℝ))}

lemma solve [VarSymAPI] (r : Ribbon law T)
    {K : Set (V 4)} (kc : IsCompact K) (ho : IsOpen I) (ks : K ⊆ slab I)
    (ts : T ⊆ domain I)
    (hu : Sol (law 0) I R τ u) (inT : ∀ x ∈ K, (x, u x) ∈ T)
    {t : ℕ → ℝ} (tt : Tendsto t atTop (𝓝 0))
    {N : ℕ → Law ι} (agree : ∀ n, EqOn (law (t n)).pack (N n).pack T)
    {k : ℕ} (hk : 6 ≤ k) :
    ∃ w, TendsCOn k atTop w u K ∧ ∀ᶠ n in atTop, Sheet (N n) K τ (w n) := by
  classical
  have input : r.system.LocalInputs True k atTop K τ (stamp 0) u
      (fun n => stamp (t n)) (fun _ _ => 0) (fun _ _ => 0) := by
    refine ⟨kc,inT,fun _ h => (hu.cd ho (ks h)).of_le (WithTop.coe_le_coe.mpr le_top),
      fun _ _ => ⟨.of_forall fun _ => (tendsCAt_const tt).prodMk tendsCAt_id,
        fun _ => .of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id⟩,
      fun _ _ => (StrongAt.fixed (.of_forall fun _ => contDiffAt_const)).congr_limit
        (.of_forall fun _ => (hu.data _ rfl).symm),
      fun x h => (StrongAt.fixed (.of_forall fun _ => contDiffAt_const)).congr_limit ?_⟩
    filter_upwards [(continuousAt_id.prodMk (hu.cd ho (ks h)).continuousAt)
      (r.ho.mem_nhds (inT x h))] with y hy
    exact ((r.resid 0 hy).mpr (hu.eqn y (ts hy).1)).symm
  obtain ⟨w,out⟩ := r.system.local_solve hk ⟨id,tendsto_id⟩ input
  refine ⟨w, fun x h => (out.conv x h).tends, ?_⟩
  have sol : ∀ᶠ n in atTop, ∀ x ∈ K, (x,w n x) ∈ T ∧
      r.system.resid (stamp (t n)) (w n) x = 0 := kc.eventually_all out.solves
  have sm : ∀ᶠ n in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (w n) x :=
    kc.eventually_all (fun x h => (out.conv x h).smooth trivial)
  have data : ∀ᶠ n in atTop, ∀ x ∈ K, x 0 = τ → w n x = 0 := by
    refine kc.eventually_all (fun x h => ?_)
    by_cases e : x 0 = τ
    · have q := out.data (sp x) (by rwa [←e, tx_sp])
      filter_upwards [(tendsto_id.prodMap continuous_sp.continuousAt).eventually q] with z hz ez
      change w z.1 (tx τ (sp z.2)) = 0 at hz
      rw [← ez, tx_sp] at hz
      exact hz
    · filter_upwards [tendsto_snd.eventually ((continuous_apply _).continuousAt.eventually_ne e)]
        with _ h e using (h e).elim
  filter_upwards [sol,sm,data] with n hl hs hd
  refine ⟨hs, fun x h => (ts (hl x h).1).2, fun x h => ?_, hd⟩
  obtain ⟨mem,e⟩ := hl x h
  have eq := (r.resid _ mem).mp e
  have pair := agree n mem
  unfold Law.pack at pair
  obtain ⟨a,b⟩ := Prod.mk.inj pair
  rwa [a,b] at eq

end Ribbon

theorem proof [VarSymAPI] : API where
  unique o c t _ g _ _ u v := unique o c t g u v
  support o i _ g _ u _ p := support o i g u p
  solve {ι _ I R τ a b} ho hi ht {L} hl {u} hu {α l M} hg ha hf := by
    let K := box (Icc a b) R
    have kc : IsCompact K := compact_ball isCompact_Icc _
    have ks : K ⊆ slab I := fun _ h => hi h.1
    let C := (fun x => (x, u x)) '' K
    have cc : IsCompact C :=
      kc.image_of_continuousOn (continuousOn_id.prodMk (hu.smooth.continuousOn.mono ks))
    have cs : C ⊆ domain I := image_subset_iff.mpr fun x h => ⟨ks h, hu.small x (ks h)⟩
    have hs := Ioo_subset_Icc_self.trans hi
    have bs : box (Ioo a b) R ⊆ K := fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩
    refine ⟨_, Works.of_seq isOpen_Ioo (hu.mono hs) ?_⟩
    intro k hk P fr
    obtain ⟨i, good, t, tt, law, T, sub, ts, r, rfl, agree⟩ :=
      ribbon ho cc cs hl hg ha hf P fr
    obtain ⟨w,tw,hw⟩ := r.solve kc ho ks ts hu (fun x h => sub ⟨x,h,rfl⟩) tt agree hk
    exact ⟨i, fun n => (good n).1, Works.of_sheet isOpen_Ioo ordConnected_Ioo ht (hu.mono hs)
      (.of_forall fun n => (good n).2.mono hs) (fun _ h => tw _ (bs h))
      (hw.mono fun _ h => h.mono bs)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Dust.proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust

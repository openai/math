module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Motion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak

/-!
# Room: stability

Weak ray comparison suffices for convergence of the relevant screen
determinant: the Jacobi fields use **vertical** variations at the cone vertex.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

set_option autoImplicit false

open Cone.Extensions SmoothBranching.Extensions

open _root_.Set _root_.Filter Bichar Geometry
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

variable {ι : Type} {l : Filter ι} {G : ι → Met} {C : ι → Corr}
  {g : Met} {U : Set (V 4)}
  {s t b : ℝ} {S T : ι → ℝ}

private lemma vert {e : Phase} (h : Lives g s e t) (w : V 3) :
    fderiv ℝ (fun p => (ray g s (e.1, p) t).1) e.2 w = (phaseD (ray g) s e t (0, w)).1 := by
  have h1 : DifferentiableAt ℝ (fun y => ray g s y t) e :=
    (h.cd1.differentiableAt one_ne_zero).comp (f := fun y => (s, y, t)) e (by fun_prop)
  have h2 := h1.hasFDerivAt.comp (f := fun x => (e.1, x)) e.2
    ((hasFDerivAt_const e.1 e.2).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun h2.fst.fderiv w

private lemma cone_limit {e : Phase} {E : ι → Phase}
    (lim : Weak l G C g U) (th : Through g U s e t)
    (he : Tendsto E l (𝓝 e)) (w) :
    Tendsto (fun i => coneDet (G i) s (E i) w t) l (𝓝 (coneDet g s e w t)) := by
  have rayLim := lim.tendsto_ray th tendsto_const_nhds he tendsto_const_nhds
  have pointLim := tendsto_tx₄ tendsto_const_nhds rayLim.fst_nhds (s := t)
  have vertLim (v) :
      Tendsto (fun i => tx 0 (phaseD (ray (G i)) s (E i) t (0, v)).1) l
        (𝓝 (tx 0 (phaseD (ray g) s e t (0, v)).1)) := by
    apply tendsto_tx₄ tendsto_const_nhds
    rw [← vert th.lives]
    have h := lim.ray_vertical th tendsto_const_nhds tendsto_const_nhds he.fst_nhds
    have hv := (h.fderiv_right (m := 0) le_rfl).tendsto_apply he.snd_nhds
    refine (clm_ap hv tendsto_const_nhds).congr' ?_
    filter_upwards [lim.tends_through th tendsto_const_nhds he tendsto_const_nhds]
      with i hi using vert hi.lives _
  exact continuous_id.matrix_det.continuousAt.tendsto.comp (tendsto_matrix.2 fun _ _ =>
    Filter.Tendsto.bil (((lim.metric _ th.finish).tendsto_apply pointLim).const_smul _)
      (vertLim _) (vertLim _))

public lemma ConeRise.persists {e : Phase} {E : ι → Phase}
    (h : ConeRise g s e t) (lim : Weak l G C g U) (th : Through g U s e t)
    (hs : Tendsto S l (𝓝 s)) (he : Tendsto E l (𝓝 e)) (ht : Tendsto T l (𝓝 t)) :
    ∀ᶠ i in l, ConeRise (G i) (S i) (E i) (T i) := by
  obtain ⟨u, u', v, w, hu, huu', hv, hv', h⟩ := h
  have thru := th.sub (mem_uIcc_of_le hu.le ((huu'.trans hv).trans hv').le)
  have thru' := th.sub (mem_uIcc_of_le (hu.trans huu').le (hv.trans hv').le)
  have thrv := th.sub (mem_uIcc_of_le ((hu.trans huu').trans hv).le hv'.le)
  have vertex := lim.tendsto_ray thrv hs he tendsto_const_nhds
  have det := cone_limit lim (thrv.changeStart thru) vertex w
  have det' := cone_limit lim (thrv.changeStart thru') vertex w
  filter_upwards [det.eventually_lt det' h, hs.eventually (gt_mem_nhds hu),
    ht.eventually (lt_mem_nhds hv')] with i hi hiu hiv
  exact ⟨_, _, _, _, hiu, huu', hv, hiv, hi⟩

private lemma tube_compact {a b : ℝ} : IsCompact (tube a b (Icc s t)) := by
  have hk : IsCompact {x : V 3 | rad x ∈ Icc a b} :=
    (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ hx => hx.2)
  exact (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr
    ((show IsCompact (Icc s t) from isCompact_Icc).prod hk)

private lemma tube_upper {a b : ℝ} (hs : Tendsto S l (𝓝 s)) (ht : Tendsto T l (𝓝 t))
    (p : V 4) (hp : p ∉ tube a b (Icc s t)) :
    ∀ᶠ y in l ×ˢ 𝓝 p, y.2 ∉ tube a b (Icc (S y.1) (T y.1)) := by
  let K := {q : V 4 × ℝ × ℝ | q.1 ∈ tube a b (Icc q.2.1 q.2.2)}
  have hc : IsClosed K := by
    have h0 : Continuous (fun q : V 4 × ℝ × ℝ => q.1 0) := by fun_prop
    exact ((isClosed_le (by fun_prop) h0).inter (isClosed_le h0 (by fun_prop))).inter
      (isClosed_Icc.preimage (continuous_rad.comp (by unfold sp; fun_prop)))
  have hl : Tendsto _ (l ×ˢ 𝓝 p) (𝓝 (p, s, t)) :=
    tendsto_snd.prodMk_nhds ((hs.prodMk_nhds ht).comp tendsto_fst)
  exact hl.eventually (hc.isOpen_compl.mem_nhds hp)

private lemma ray_step (h : Spacious g s t) (hst : s ≤ t)
    (lim : Weak l G C g U) (sub : tube 0.135 0.184 (Icc s t) ⊆ U)
    {E : ι → Phase} {e : Phase} (hne : e.2 ≠ 0)
    (hs : Tendsto S l (𝓝 s)) (he : Tendsto E l (𝓝 e)) (ht : Tendsto T l (𝓝 t)) :
    ∀ᶠ i in l, Through (G i) narrow (S i) (E i) (T i) →
      ConeRise (G i) (S i) (E i) (T i) := by
  by_cases hf : ∃ᶠ i in l, Through (G i) narrow (S i) (E i) (T i)
  · have hmin := hs.min ht
    have hmax := hs.max ht
    rw [min_eq_left hst] at hmin
    rw [max_eq_right hst] at hmax
    have th := lim.through_upper (Ki := fun i => tube 0.135 0.184 (uIcc (S i) (T i)))
      tube_compact sub (tube_upper hmin hmax) hs he ht hne
      (hf.mono fun _ hi => ⟨hi.lives, fun u hu =>
        ⟨by simpa using hu, hi.mem u hu⟩⟩)
    have rise := h _ (th.mono fun _ h => h.2)
    exact (rise.persists lim (th.mono sub) hs he ht).mono fun _ hi _ => hi
  · exact (not_frequently.mp hf).mono fun _ hi hi' => (hi hi').elim
public lemma Spacious.persists (h : Spacious g s t) (hst : s ≤ t)
    (lim : Weak l G C g U) (sub : tube 0.135 0.184 (Icc s t) ⊆ U)
    (hs : Tendsto S l (𝓝 s)) (ht : Tendsto T l (𝓝 t)) :
    ∀ᶠ i in l, Spacious (G i) (S i) (T i) := by
  let K : Set Phase := {x | rad x ≤ 0.184} ×ˢ {v | rad v = 1}
  have hk : IsCompact K := (isCompact_rad_le _).prod (isCompact_rad_eq _)
  have ev : ∀ᶠ i in l, ∀ e ∈ K, Through (G i) narrow (S i) e (T i) →
      ConeRise (G i) (S i) e (T i) := by
    apply eventually_forall_compact hk
    intro e he
    have hne : e.2 ≠ 0 := rad_pos_iff.mp (he.2.symm ▸ zero_lt_one)
    exact ray_step h hst (lim.reindex tendsto_fst) sub hne
      (hs.comp tendsto_fst) tendsto_snd (ht.comp tendsto_fst)
  filter_upwards [ev] with i hi
  intro e th
  have hp := rad_pos_iff.mpr th.lives.start.2
  have heK : rescale (rad e.2)⁻¹ e ∈ K := by
    have hh : rad (sp (tx (S i) e.1)) ≤ _ := th.start.2
    rw [sp_tx] at hh
    refine ⟨hh, ?_⟩
    change rad ((rad e.2)⁻¹ • e.2) = 1
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  exact (rescale_coneRise_iff (inv_pos.mpr hp)).mp
    (hi _ heK ((through_rescale (inv_pos.mpr hp)).mpr th))

public lemma SlowExit.persists (h : SlowExit g s t b)
    (lim : BaseLimit l G g U) (sub : tube 0.135 0.184 (Icc s t) ⊆ U)
    (hs : Tendsto S l (𝓝 s)) (ht : Tendsto T l (𝓝 t)) :
    ∀ᶠ i in l, SlowExit (G i) (S i) (T i) b := by
  obtain ⟨a, ha⟩ := exists_lt s
  obtain ⟨d, hd⟩ := exists_gt t
  have ev : ∀ᶠ i in l, ∀ p ∈ tube 0.183 0.184 (Icc a d),
      p ∈ tube 0.183 0.184 (Icc (S i) (T i)) → ∃ v : V 3,
      (Cone.ofSlice (G i p)).time (tx 1 v) ∧ rad v < 0.0002/b := by
    apply eventually_forall_compact tube_compact
    intro p _
    by_cases hp : p ∈ tube 0.183 0.184 (Icc s t)
    · obtain ⟨v, hv, hr⟩ := h p hp
      have hpU := sub (a := p) ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2⟩
      have hl := (lim.metric _ hpU).tendsto.cone_ofSlice (lim.regular _ hpU).sliced
        ((lim.eventually_regular _ hpU).mono fun _ r => r.sliced.1.1)
      exact (hl.eventually_time_const hv).mono fun _ hy _ => ⟨v, hy, hr⟩
    · exact (tube_upper hs ht p hp).mono fun _ hy hy' => (hy hy').elim
  filter_upwards [ev, hs.eventually (le_mem_nhds ha), ht.eventually (ge_mem_nhds hd)] with
    i hi h₀ h₁
  exact fun p hp => hi p (tube_mono (Icc_subset_Icc h₀ h₁) hp) hp

public lemma RoomAt.persists (h : RoomAt g t b)
    (lim : Weak l G C g U) (sub : tube 0.135 0.184 (Icc t (t+3*b)) ⊆ U)
    (ht : Tendsto T l (𝓝 t)) :
    ∀ᶠ i in l, RoomAt (G i) (T i) b := by
  have hb := h.pos
  have l₁ := ht.add_const b
  have l₂ := ht.add_const (2*b)
  have l₃ := ht.add_const (3*b)
  have sub₁ := (tube_mono (Icc_subset_Icc le_rfl (show t+b ≤ t+3*b by linarith))).trans sub
  have sub₂ := (tube_mono (Icc_subset_Icc (show t ≤ t+b by linarith)
    (show t+2*b ≤ t+3*b by linarith))).trans sub
  filter_upwards [h.slow.persists lim.toBaseLimit sub ht l₃,
    h.first.persists (by linarith) lim sub₁ ht l₁,
    h.second.persists (by linarith) lim sub₂ l₁ l₂] with i hi hi' hi''
  exact ⟨hb, hi, hi', hi''⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

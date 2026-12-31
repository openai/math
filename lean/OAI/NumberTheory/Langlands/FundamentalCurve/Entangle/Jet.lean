module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V} {S : Set (State V)} {s t : State V} {x y : V}


variable {I : Type*} {l : Filter I} [l.NeBot] {f p : I → State V}

lemma legal_limit (hs : Tendsto f l (𝓝 s)) (hf : ∀ᶠ i in l, Legal K (f i)) :
    Legal K s := by
  have hw x : Tendsto (fun i => (f i).w x) l (𝓝 (s.w x)) :=
    ((State.w_cont x).tendsto _).comp hs
  have hr x : Tendsto (fun i => (f i).r x) l (𝓝 (s.r x)) :=
    ((State.r_cont x).tendsto _).comp hs
  constructor
  · exact fun hx => tendsto_nhds_unique (hw _) (tendsto_const_nhds.congr'
      (hf.mono fun i fi => (fi.off hx).symm))
  · exact fun x => ge_of_tendsto
      (Form.tendsto_iff.mp ((State.g_cont.tendsto _).comp hs) _ _)
      (hf.mono fun i fi => fi.g_pos x)
  · exact fun hx hy => ge_of_tendsto
      (Form.tendsto_iff.mp ((State.h_cont.tendsto _).comp hs) _ _)
      (hf.mono fun i fi => fi.h_pos hx hy)
  · exact fun hx ha => tendsto_nhds_unique (hw _) (((hw _).const_mul _).congr'
      (hf.mono fun i fi => (fi.w_smul hx ha).symm))
  · exact fun hx => ge_of_tendsto (hr _) (hf.mono fun i fi => fi.r_pos hx)
  · exact fun hx hy ha hb hab => le_of_tendsto_of_tendsto (hr _)
      (((hr _).const_mul _).add ((hr _).const_mul _)) (hf.mono fun i fi =>
        fi.convex hx hy ha hb hab)
  · exact fun hx hy => le_of_tendsto_of_tendsto ((hr _).add
      ((Form.tendsto_iff.mp ((State.b_cont.tendsto _).comp hs) _ _).const_mul _))
      (hr _) (hf.mono fun i fi => fi.euler hx hy)

lemma refines_limit (hs : Tendsto f l (𝓝 s)) (ht : Tendsto p l (𝓝 t))
    (hf : ∀ᶠ i in l, Refines K (f i) (p i)) : Refines K s t := by
  constructor
  · exact tendsto_nhds_unique ((State.e_cont.tendsto _).comp hs)
      (((State.e_cont.tendsto _).comp ht).congr' (hf.mono fun i fi => fi.e_eq.symm))
  · exact fun x => le_of_tendsto_of_tendsto (((State.w_cont x).tendsto _).comp hs)
      (((State.w_cont x).tendsto _).comp ht) (hf.mono fun i fi => fi.w_le x)
  · exact fun x => le_of_tendsto_of_tendsto
      (Form.tendsto_iff.mp ((State.g_cont.tendsto _).comp hs) x x)
      (Form.tendsto_iff.mp ((State.g_cont.tendsto _).comp ht) x x)
      (hf.mono fun i fi => fi.g_le x)
  · exact fun hx hy => le_of_tendsto_of_tendsto
      (Form.tendsto_iff.mp ((State.h_cont.tendsto _).comp hs) _ _)
      (Form.tendsto_iff.mp ((State.h_cont.tendsto _).comp ht) _ _)
      (hf.mono fun i fi => fi.h_le hx hy)

lemma Graded.legal_cl (gr : Graded K S) (hs : s ∈ closure S) : Legal K s := by
  obtain ⟨u,hS,hl⟩ := mem_closure_iff_ultrafilter.mp hs
  exact legal_limit (show Tendsto id (u : Filter _) (𝓝 s) from hl)
    ((eventually_mem_set.mpr hS).mono fun i hi => gr.legal hi)

variable [FiniteDimensional ℝ V]

structure Flat (K : Set V) (s : State V) (x : V) (t : State V) : Prop extends Refines K s t where
  eq : t.w x = s.w x
  zero : t.r x = 0

private lemma choose_ul (c : Cone K) (gr : Graded K S) {u : Ultrafilter I}
    (hs : Tendsto f (u : Filter I) (𝓝 s))
    {X : I → V} (hx : Tendsto X (u : Filter I) (𝓝 x)) (xi : x ∈ interior K)
    {ε : I → ℝ} (hε : Tendsto ε (u : Filter I) (𝓝 0))
    (hp : ∀ᶠ i in (u : Filter I), Legal K (f i) ∧ p i ∈ closure S ∧
      Refines K (f i) (p i) ∧ (p i).w (X i) ≤ (f i).w (X i) + ε i ∧ (p i).r (X i) ≤ ε i) :
    ∃ t ∈ closure S, Tendsto p (u : Filter I) (𝓝 t) ∧ Flat K s x t := by
  let l : Filter I := u
  have hi := hx.eventually (mem_interior_iff_mem_nhds.mp xi)
  have wf := state_w_limit c (hp.mono fun i h => h.1) hs hx (interior_subset xi) hi
  have lg : ∀ᶠ i in l, Legal K (p i) := hp.mono fun i h => gr.legal_cl h.2.1
  have we := wf.add hε
  rw [add_zero] at we
  obtain ⟨t,ht⟩ := state_ul_limit c lg
    (((State.e_cont.tendsto _).comp hs).congr' (hp.mono fun i h => h.2.2.1.e_eq))
    hx xi ((hp.and (we.eventually_lt_const (lt_add_one _))).mono fun i h => h.1.2.2.2.1.trans h.2.le)
  have rf := refines_limit hs ht (hp.mono fun i h => h.2.2.1)
  refine ⟨t,isClosed_closure.mem_of_tendsto ht (hp.mono fun i h => h.2.1),ht,rf,
    le_antisymm ?_ (rf.w_le x), le_antisymm ?_
    ((legal_limit ht lg).r_pos (interior_subset xi))⟩
  · exact le_of_tendsto_of_tendsto (state_w_limit c lg ht hx (interior_subset xi) hi)
      we (hp.mono fun i h => h.2.2.2.1)
  · exact le_of_tendsto_of_tendsto (state_r_limit c lg ht hx (interior_subset xi) hi)
      hε (hp.mono fun i h => h.2.2.2.2)

lemma Graded.flat (gr : Graded K S) (c : Cone K)
    (hs : s ∈ closure S) (xi : x ∈ interior K) :
    ∃ t ∈ closure S, Flat K s x t := by
  let L := (𝓝[S] s) ×ˢ (𝓝[>] (0:ℝ))
  have : (𝓝[S] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs
  let u := Ultrafilter.of L
  have fst : Tendsto Prod.fst (u : Filter (State V × ℝ)) (𝓝[S] s) :=
    Tendsto.mono_left (show Tendsto Prod.fst L (𝓝[S] s) from tendsto_fst) (Ultrafilter.of_le L)
  have snd : Tendsto Prod.snd (u : Filter (State V × ℝ)) (𝓝[>] (0:ℝ)) :=
    Tendsto.mono_left (show Tendsto Prod.snd L _ from tendsto_snd) (Ultrafilter.of_le L)
  have he : ∀ᶠ i in (u : Filter (State V × ℝ)), ∃ v : State V, Legal K i.1 ∧ v ∈ closure S ∧
      Refines K i.1 v ∧ v.w x ≤ i.1.w x + i.2 ∧ v.r x ≤ i.2 := by
    filter_upwards [fst.eventually eventually_mem_nhdsWithin,
      snd.eventually eventually_mem_nhdsWithin] with i hi hi'
    obtain ⟨v,hv,h⟩ := gr.refine hi xi hi'
    exact ⟨v, gr.legal hi, subset_closure hv,h⟩
  obtain ⟨p,hp⟩ := eventually_iff_exists_mem.mp he
  let : Nonempty (State V) := ⟨s⟩
  choose! v hv using hp.2
  obtain ⟨t,ht,_,fq⟩ := choose_ul c gr (p := v)
    (fst.mono_right nhdsWithin_le_nhds) tendsto_const_nhds xi
    (snd.mono_right nhdsWithin_le_nhds) (mem_of_superset hp.1 hv)
  exact ⟨t,ht,fq⟩

lemma Graded.close (gr : Graded K S) (c : Cone K) : Graded K (closure S) := by
  refine ⟨fun h => gr.legal_cl h, ?_⟩
  intro s x ε hs hx he
  obtain ⟨t,ht,h⟩ := gr.flat c hs hx
  exact ⟨t,ht,h.toRefines, by rw [h.eq]; linarith, by rw [h.zero]; exact he.le⟩

private lemma flat_ul (c : Cone K) (gr : Graded K S) {u : Ultrafilter I}
    (hs : s ∈ closure S) {X : I → V} (hx : Tendsto X (u : Filter I) (𝓝 x))
    (xi : x ∈ interior K)
    (hp : ∀ᶠ i in (u : Filter I), p i ∈ closure S ∧ Flat K s (X i) (p i)) :
    ∃ t ∈ closure S, Tendsto p (u : Filter I) (𝓝 t) ∧ Flat K s x t := by
  refine choose_ul c gr tendsto_const_nhds hx xi tendsto_const_nhds ?_
  filter_upwards [hp] with i h
  exact ⟨gr.legal_cl hs,h.1,h.2.toRefines,by rw [h.2.eq,add_zero], h.2.zero.le⟩

private lemma flat_max (gr : Graded K S) (c : Cone K) (hs : s ∈ closure S)
    (xi : x ∈ interior K) :
    ∃ t ∈ closure S, Flat K s x t ∧
      ∀ p ∈ closure S, Flat K t x p → ∀ z, p.g z z = t.g z z := by
  let T := {t | t ∈ closure S ∧ Flat K s x t}
  have ht : IsCompact T := by
    apply isCompact_iff_ultrafilter_le_nhds.mpr
    intro u hu
    obtain ⟨t,ct,limt,ft⟩ := flat_ul c gr hs (u := u) (p := id)
      tendsto_const_nhds xi (le_principal_iff.mp hu)
    exact ⟨t,⟨ct,ft⟩,limt⟩
  let b := Module.finBasis ℝ V
  let v (p : State V) := ∑ i, ∑ j, p.g (b i+b j) (b i+b j)
  have vc : Continuous v := by
    unfold v
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (Form.cont _ _).comp State.g_cont
  obtain ⟨t,⟨ct,ft⟩,mx⟩ := ht.exists_isMaxOn (gr.flat c hs xi) vc.continuousOn
  refine ⟨t,ct,ft,?_⟩
  intro p cp fp z
  have hle : v p ≤ v t := mx (show p ∈ T from
    ⟨cp,ft.toRefines.trans fp.toRefines,fp.eq.trans ft.eq,fp.zero⟩)
  have hh i j : p.g (b i+b j) (b i+b j) = t.g (b i+b j) (b i+b j) := by
    by_contra h
    apply hle.not_gt
    refine Finset.sum_lt_sum (fun _ _ => Finset.sum_le_sum fun _ _ => fp.g_le _)
      ⟨i,Finset.mem_univ _,?_⟩
    exact Finset.sum_lt_sum (fun _ _ => fp.g_le _)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (fp.g_le _) (Ne.symm h)⟩
  have eq i j : p.g (b i) (b j) = t.g (b i) (b j) := by
    have hi := hh i i
    have hj := hh j j
    have he := hh i j
    simp only [Form.add1,Form.add2, p.g.sym (b j) (b i),t.g.sym (b j) (b i)] at hi hj he
    linarith
  rw [← b.sum_repr z]
  simp only [Form.sum1,Form.sum2,Form.smul1,Form.smul2,eq]

/-- Simultaneous Hessian majorization. The local upper jet comes from
one maximally-central state over the optimizer. -/
theorem Graded.jet_cl (gr : Graded K S) (c : Cone K)
    (hs : s ∈ closure S) (xi : x ∈ interior K) :
    ∃ t ∈ closure S, Jet K s x t := by
  obtain ⟨t,ct,ft,mx⟩ := flat_max gr c hs xi
  refine ⟨t,ct,ft.toRefines,by rw [← ft.eq,sub_eq_zero.mp ft.zero],ft.zero,?_⟩
  intro ε hε
  by_contra hc
  have fr : ∃ᶠ y in 𝓝 x, y ∈ interior K ∧ ε*‖y-x‖^2 < t.r y := by
    apply Frequently.and_eventually
      (show ∃ᶠ y in 𝓝 x, ε*‖y-x‖^2 < t.r y by simpa [not_eventually] using hc)
      (isOpen_interior.eventually_mem xi) |>.mono
    exact fun y h => h.symm
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_ultrafilter.mp (mem_closure_iff_frequently.mpr fr)
  have ev : ∀ᶠ y in (u : Filter V), y ∈ interior K ∧ ε*‖y-x‖^2 < t.r y := hu
  let z y := ‖y-x‖⁻¹ • (y-x)
  obtain ⟨Z,_,hz⟩ := ul_bounded_limit (isCompact_closedBall (0 : V) 1) (f := z) (l := u)
    (Eventually.of_forall fun y => by
      simp only [Metric.mem_closedBall,dist_zero_right,z,norm_smul,norm_inv,Real.norm_of_nonneg
        (norm_nonneg _)]
      exact inv_mul_le_one)

  choose! p cp fp using fun y hy => gr.flat c ct (x := y) hy
  obtain ⟨P,cP,hP,fP⟩ := flat_ul c gr (p := p) ct (show Tendsto id (u : Filter V) (𝓝 x) from hl)
    xi (ev.mono fun y h => ⟨cp y h.1,fp y h.1⟩)
  have lim := (Form.tendsto ((State.g_cont.tendsto _).comp hP) hz hz).sub
    (Form.tendsto (tendsto_const_nhds (x := t.g)) hz hz)
  rw [mx P cP fP,sub_self] at lim
  obtain ⟨y,⟨hy,yr⟩,dy⟩ := (ev.and (lim.eventually_lt_const hε)).exists
  have cur := Legal.curvature_bound (gr.legal_cl ct) (gr.legal_cl (cp y hy)) c
    (fp y hy).toRefines (interior_subset xi) hy ft.zero (fp y hy).zero (fp y hy).eq
  have ze : y-x = ‖y-x‖ • z y := by
    by_cases h : y-x = 0
    · simp [h]
    · simp [z,h]
  rw [ze,Form.smul1,Form.smul2,t.g.smul1,t.g.smul2] at cur
  simp only [Function.comp_apply] at dy
  linarith [mul_le_mul_of_nonneg_left dy.le (sq_nonneg ‖y-x‖)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

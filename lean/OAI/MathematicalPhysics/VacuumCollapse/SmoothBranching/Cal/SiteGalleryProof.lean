module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteGallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header.SiteStrongMarks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteEchoes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Visiting every intended segment (Hc3.3)

1. Ends on an open gallery. Sampling shows repeated calls there.
2. Uniform horizon and stability: at unit directions in a compact
   disk/time window, bridge past limits to *some* bridge past. This
   uses outflow, graph dichotomy and open sheet attraction.
3. The gallery upgrade. Start with patches good after sufficiently
   long repetition (clearance by a bound on meeting index). Choose
   period also beating the uniform horizon. Tile with **all**
   intermediate echoes so the visit doesn't depend on residue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

open SmoothBranching.Extensions Ultra.Extensions

open _root_.Set _root_.Filter Geometry Bichar Ultra
open scoped Topology

variable {E : Env} {b : Bool} {s : Site} {G : Gallery}

/-- A visit to G, allowing echoes. -/
def Calls (s : Site) (G : Gallery) (t : ℝ) (e : Phase) (u : ℝ) : Prop :=
  ∃ k : ℤ, ∃ p, (tx u (ray s.i t e u).1 + tx (k * s.P) 0, p) ∈ G

def CallsAll (E : Env) (s : Site) (G : Gallery) : Prop :=
  ∀ i ∈ E.circuit.nodes, ∃ u p, (s.program.bridgePoint s.i i u, p) ∈ G

variable [SiteCore]

section
variable [Hb.EndAPI]

lemma callsAll [Hb.DAGAPI] (d : Display E b s) (g : Grand E b s G) :
    CallsAll E s G := by
  intro i hi
  have cl := d.dag.closedRay hi
  have ends (w) := cl.end_self w 0
  simp only [cl.zero] at ends
  have hr := (d.dag.whole hi (ends _) 0).start
  obtain ⟨u, _, k, p, hp⟩ := g.segment i hi (ends _) (by simpa using hr.2)
  refine ⟨u + k * s.P, p, ?_⟩
  rw [← tx_add, add_zero] at hp
  have he := cl.periodic_ray.zsmul k u
  rw [zsmul_eq_mul] at he
  rw [← he] at hp
  exact hp

lemma CallsAll.tail (ha : CallsAll E s G) (d : Display E b s)
    (ho : IsOpen G) (i) (hi : i ∈ E.circuit.nodes)
    {w : Hb.End} {t : ℝ} {e : Phase} (he : Hb.EndsAt s.i w (s.program.bridge i) t e) :
    ∃ᶠ u in w.limit, Calls s G t e u := by
  obtain ⟨u, p, hp⟩ := ha i hi
  have hz := ((d.dag.closedRay hi).endsAt_sample u |>.mp he).2.fst_nhds
  have ht : Tendsto (fun k : ℤ => u + k * s.P) w.towards w.limit := by
    cases w with
    | stable =>
        exact tendsto_atTop_add_const_left _ u
          (tendsto_intCast_atTop_atTop.atTop_mul_const d.dag.pos)
    | unstable =>
        exact tendsto_atBot_add_const_left _ u
          ((tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const d.dag.pos)
  have : w.towards.NeBot := by cases w <;> unfold Hb.End.towards <;> infer_instance
  apply ht.frequently
  apply Eventually.frequently
  have hx : Tendsto (fun k : ℤ => (tx u (ray s.i t e (u + k * s.P)).1, p))
      w.towards (𝓝 (s.program.bridgePoint s.i i u, p)) :=
    (((txCLE 3).continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hz)).prodMk_nhds tendsto_const_nhds
  filter_upwards [hx.eventually (ho.eventually_mem hp)] with k hk
  refine ⟨-k, p, ?_⟩
  rwa [← tx_add, add_zero, Int.cast_neg, neg_mul, add_neg_cancel_right]

end

/-! ## Transfer of visiting horizons -/

def Returning (E : Env) (s : Site) (t : ℝ) (e : Phase) : Prop :=
  ∃ i ∈ E.circuit.nodes, Hb.EndsAt s.i .unstable (s.program.bridge i) t e

def Visits (E : Env) (s : Site) (G : Gallery) (L : ℝ) : Prop :=
  ∀ t e, Returning E s t e → rad e.1 ≤ Sector.R →
    ∃ u ∈ Ioo (t - L) t, Calls s G t e u

lemma visits_reduce [Hb.EndAPI] (d : Display E b s) {L : ℝ}
    (test : ∀ t e, Returning E s t e → t ∈ Icc 0 s.P → e ∈ Hb.seamSet Sector.R →
      ∃ u ∈ Ioo (t - L) t, Calls s G t e u) :
    Visits E s G L := by
  rintro t e ⟨i, hi, he⟩ hr
  have he' : normed e ∈ Hb.seamSet Sector.R :=
    ⟨hr, rad_normed (he.lives t le_rfl).start.2⟩
  obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ico d.dag.pos t 0
  rw [zsmul_eq_mul, zero_add] at hj
  obtain ⟨u, hu, k, p, hp⟩ :=
    test _ _ ⟨i, hi, he.normalized.echo (d.dag.closedRay hi) j⟩ (Ico_subset_Icc_self hj) he'
  refine ⟨u - j * s.P, ⟨?_, sub_lt_iff_lt_add.mpr hu.2⟩, j + k, p, ?_⟩
  · linarith only [hu.1]
  have hey := pRay_shift (j*s.P) s.i t e (u - j*s.P)
  have hshift : shift (j*s.P) s.i = s.i := d.header.echo_i j
  rw [hshift, sub_add_cancel] at hey
  rw [← tx_add, add_zero, ← pRay_fst, pRay_normed, ← hey] at hp
  rwa [← tx_add, add_zero, ← pRay_fst, Int.cast_add, add_mul, ← add_assoc,
    sub_add_cancel]

lemma Returning.iff [Hb.DAGAPI] [DiskPastAPI] (d : Display E b s)
    {e : Phase} (he : e ∈ Hb.seamSet Sector.R) (t : ℝ) :
    Returning E s t e ↔ ¬ s.shell.sheet.Approaches s.i t e := by
  constructor
  · rintro ⟨_, hi, h⟩
    exact d.dag.not_approaches hi h
  · intro h
    have hne : e.2 ≠ 0 := rad_pos_iff.mp (he.2.symm ▸ one_pos)
    exact (d.dag.past t e he.2 (fun _ hu =>
      d.dag.setting.setup.disk_past he.1 hne hu)).resolve_left h

section
variable [Hb.DAGAPI] [Hb.EndAPI] [Hb.SeamAPI] [DiskPastAPI] [Hb.GraphPersistenceAPI]
    [HeaderFace] [HeaderStrong]

lemma transfer_visits (d : Display E b s)
    {s' : Hy Site} (d' : Ev (Display E b s'))
    (h : StrongShell E.farm uf (fun _ => s'.shell) s.shell)
    (ho : IsOpen G) {L : Hy ℝ}
    (vis : ∀ t e, Returning E s t e → rad e.1 ≤ Sector.R →
      ∀ t' : Hy ℝ, Near (𝓝 t) t' → ∃ u < t, Calls s G t e u ∧ Ev (t'-L < u)) :
    Ev (Visits E s' G L) := by
  refine Ev.mp ?_ (d'.mono fun hd => visits_reduce hd)
  refine ev_forall.mpr fun t' => ev_forall.mpr fun e' => ev_imp.mpr fun ret' =>
    ev_imp.mpr fun win' => ev_imp.mpr fun seam' => ?_
  have hP : Ev (s'.P = s.P) := h.same_P
  have wint : Ev (t' ∈ Icc 0 s.P) := (win'.and hP).mono fun ⟨h₁, h₂⟩ => h₂ ▸ h₁

  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_near wint
  obtain ⟨e, seam, he⟩ := (Hb.isCompact_seamSet _).exists_near seam'
  have n := (d.header.graphStrong h).neighbor d.header.graphSetup
  have ret : Returning E s t e := by
    apply (Returning.iff d seam t).mpr
    intro ha
    have ha' := (n.approaches ht he seam' ha).1
    refine ev_const.mp ?_
    filter_upwards [ret', ha', d', seam'] with i hr ha hd he
    exact (Returning.iff hd he _).mp hr ha
  obtain ⟨u, hu, ⟨k, p, hp⟩, hu'⟩ := vis t e ret seam.1 t' ht
  have hut := ht.ev (lt_mem_nhds hu)
  have path : Ev (Through s'.i (shell 0 Sector.R) t' e' u) := by
    filter_upwards [hut, d', seam'] with i hut hd he
    exact hd.dag.setting.setup.disk_past he.1 (rad_pos_iff.mp (he.2.symm ▸ one_pos)) hut.le
  have hx := (n.through ht (tendsto_const_nhds (x := u)) he seam' path).2.tendsto.fst_nhds
  have hit : Ev ((tx u (ray s'.i t' e' u).1 + tx (k * s.P) 0, p) ∈ G) :=
    ((((txCLE 3).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)).add_const
      _ |>.prodMk_nhds tendsto_const_nhds).eventually (ho.eventually_mem hp)
  filter_upwards [hut, hu', hit, hP] with i ht hu hi hP
  exact ⟨u, ⟨hu, ht⟩, k, p, by rwa [hP]⟩

lemma visits_long (d : Display E b s) (ha : CallsAll E s G) (ho : IsOpen G) :
    ∀ᶠ n : ℕ in atTop, Visits E s G (n * s.P) := by
  refine eventually_iff_near.mpr fun n hn =>
    transfer_visits d (ev_const.mpr d) d.header.coated.strong_const ho ?_
  rintro t e ⟨i, hi, he⟩ _ t' ht
  have hf := ha.tail d ho i hi he
  obtain ⟨u, hu, hut⟩ := (hf.and_eventually (eventually_lt_atBot t)).exists
  refine ⟨u, hut, hu, ?_⟩
  have hL := (tendsto_natCast_atTop_atTop.comp hn.tendsto).atTop_mul_const d.dag.pos
  filter_upwards [ht.ev (gt_mem_nhds (lt_add_one t)),
    hL.eventually (eventually_gt_atTop (t + 1 - u))] with j ht hL
  exact sub_lt_comm.mp ((sub_lt_sub_right ht u).trans hL)

end

/-! ## Tile the longer period -/

section
variable {n : ℕ}

/-- Good after repetition to `t`. -/
def Sound (E : Env) (b : Bool) (t : Site) (x : V 4 × V 3) : Prop :=
  rad (sp x.1) < E.farm.rho ∧ Beam E.farm t.shell x.1 x.2 ∧ ClearX (cap b) t.shell x.1 x.2

omit [SiteCore] in
lemma Grand.sound (g : Grand E b s G) : ∀ x ∈ closure G, Sound E b s x :=
  fun _ hx => ⟨g.tube hx, g.beam hx, g.clear hx⟩

omit [SiteCore] in
lemma Sound.rep {x : V 4 × V 3} (h : Sound E b s x) (hn : 0 < n) :
    Sound E b (s.rep n) x :=
  ⟨h.1, beam_rep.mpr h.2.1, h.2.2.rep hn⟩

lemma Sound.shift_rep [BeamAPI] (d : Display E b s) {x : V 4 × V 3}
    (h : Sound E b (s.rep n) x) (k : ℤ) :
    Sound E b (s.rep n) (x.1 + tx (k*s.P) 0, x.2) := by
  have hb := d.header.beams
  refine ⟨by simpa [sp_add] using h.1,
    beam_rep.mpr ((hb.beam_shift k).mpr (beam_rep.mp h.2.1)), ?_⟩
  intro m y
  obtain ⟨w, rfl⟩ : ∃ w, Real.exp (-(k*s.P)) • w = y :=
    ⟨_, smul_inv_smul₀ (Real.exp_pos _).ne' _⟩
  rw [smul_comm _ _ w]
  exact fun ha hc => h.2.2 ((hb.reachX_shift k).mp ha) ((hb.reachX_shift k).mp hc)

omit [SiteCore] in
lemma Calls.more {t u : ℝ} {e : Phase} (h : Calls s G t e u) (hn : 0 < n) :
    Calls (s.rep n) (G.more s.P n) t e u := by
  obtain ⟨k, p, hp⟩ := h
  -- Choose residue -k mod n, so k+j = m*n
  obtain ⟨j, m, hj⟩ : ∃ j : Fin n, ∃ m : ℤ, k + j.val = m * n := by
    have hl := Int.emod_nonneg (-k) (by omega : (n : ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos (-k) (by omega : (0 : ℤ) < n)
    refine ⟨⟨(-k % (n : ℤ)).toNat, by omega⟩, -(-k / n), ?_⟩
    simp only [Int.toNat_of_nonneg hl, neg_mul]
    rw [mul_comm (-k / (n : ℤ))]
    have := Int.emod_add_mul_ediv (-k) (n : ℤ)
    omega
  refine ⟨m, p, mem_iUnion.mpr ⟨j, _, hp, ?_⟩⟩
  have hm : (k : ℝ) + j.val = m * (n : ℝ) := by exact_mod_cast hj
  dsimp only [Site.P, Site.rep_shell]
  rw [add_assoc, ← tx_add, add_zero, ← add_mul, hm, mul_assoc, Shell.rep_P]
  rfl

def CallsLinks (E : Env) (s : Site) (G : Gallery) : Prop :=
  ∀ l ∈ E.circuit.links, ∃ p, (s.program.event (.link l), p) ∈ G

omit [SiteCore] in
lemma of_sound (ho : IsOpen G) (hc : IsCompact (closure G))
    (hs : ∀ x ∈ closure G, Sound E b s x)
    (hv : Visits E s G s.P) (hl : CallsLinks E s G) :
    Grand E b s G :=
  ⟨ho, hc, fun h => (hs _ h).1, fun h => (hs _ h).2.1, fun h => (hs _ h).2.2,
    fun _ hi _ _ he => hv _ _ ⟨_, hi, he⟩, hl⟩

lemma tile [BeamAPI] (d : Display E b s) (hn : 0 < n)
    (ho : IsOpen G) (hc : IsCompact (closure G))
    (hs : ∀ x ∈ closure G, Sound E b (s.rep n) x)
    (hv : Visits E s G (n*s.P)) (hl : CallsLinks E s G) :
    Grand E b (s.rep n) (G.more s.P n) := by
  let f (j : Fin n) : V 4 × V 3 ≃ₜ V 4 × V 3 :=
    (Homeomorph.addRight (tx (j.val*s.P) 0)).prodCongr (Homeomorph.refl _)
  have he : G.more s.P n = ⋃ j, f j '' G := rfl
  have hc' : closure (G.more s.P n) = ⋃ j, f j '' closure G := by
    simp only [he, closure_iUnion_of_finite, Homeomorph.image_closure]
  apply of_sound
  · exact isOpen_iUnion fun j => (f j).isOpenMap _ ho
  · rw [hc']
    exact isCompact_iUnion fun j => hc.image (f j).continuous
  · intro x hx
    rw [hc'] at hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hx
    change Sound _ _ _ (y.1 + tx (j.val*s.P) 0, y.2)
    simpa only [Int.cast_natCast] using (hs y hy).shift_rep d (j.val : ℤ)
  · intro t e hr he
    obtain ⟨u, hu, h⟩ := hv t e hr he
    exact ⟨u, by rw [Site.P, Site.rep_shell, Shell.rep_P]; exact hu, h.more hn⟩
  · intro l h
    obtain ⟨p, hp⟩ := hl l h
    refine ⟨p, mem_iUnion.mpr ⟨⟨0, hn⟩, _, hp, ?_⟩⟩
    simp

omit [SiteCore] in
lemma Grand.visits (g : Grand E b s G) {L} (hL : s.P ≤ L) : Visits E s G L := by
  rintro t e ⟨i, hi, he⟩ hr
  obtain ⟨u, hu, hc⟩ := g.segment i hi he hr
  exact ⟨u, ⟨(sub_le_sub_left hL t).trans_lt hu.1, hu.2⟩, hc⟩

lemma repeat_grand [BeamAPI] (g : Grand E b s G) (d : Display E b s) (hn : 0 < n) :
    Grand E b (s.rep n) (G.more s.P n) :=
  tile d hn g.op g.compact (fun x hx => (g.sound x hx).rep hn)
    (g.visits (le_mul_of_one_le_left d.dag.pos.le (by exact_mod_cast hn))) g.link

end

/-! ## A long enough period makes whole patches clear -/

variable [BeamAPI] [PortAPI] [HeaderWeak]

def depot (E : Env) (b : Bool) (s : Site) (N : ℕ) : Gallery :=
  {x | ∀ n ≥ N, Sound E b (s.rep n) x}

lemma patch (d : Display E b s) {x : V 4 × V 3} (hx : Beam E.farm s.shell x.1 x.2)
    (hr : rad (sp x.1) < E.farm.rho) :
    ∀ᶠ N in atTop, x ∈ interior (depot E b s N) := by
  obtain ⟨M, A, hA, B, hB, h⟩ := d.header.joints (I := fun _ => univ) (U := fun _ => univ)
    hx hx (by simp) (by simp)
  have ht : ∀ᶠ y in 𝓝 x, rad (sp y.1) < E.farm.rho :=
    (continuous_rad.comp (continuous_sp.comp continuous_fst)).continuousAt.eventually
      (gt_mem_nhds hr)
  filter_upwards [eventually_gt_atTop M] with N hN
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht, hA, hB, d.header.beams.beam_nhds hx] with y hy ha hb hm n hn
  have hc := hm hy.le
  refine ⟨hy, beam_rep.mpr hc, ?_⟩
  rintro k w hw hw'
  by_contra hk
  have hwj : w ∈ jointX (cap b) s.shell y y (k * n) := by
    refine ⟨hw, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, mul_assoc, ← Shell.rep_P]
    exact hw'
  have hle := ((h y ha y hb hc.sight hc.sight).x hwj).1
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hle
  exact (hN.trans_le hn).not_ge ((le_mul_of_one_le_left (Nat.zero_le _)
    (Int.natAbs_pos.mpr hk)).trans hle)

lemma patches {ι : Type} [Finite ι] (d : Display E b s) {z : ι → V 4}
    (hz : ∀ i, Port E.farm s.shell (z i)) :
    ∃ G : Gallery, IsOpen G ∧ IsCompact (closure G) ∧ (∀ i, ∃ p, (z i, p) ∈ G) ∧
      ∀ᶠ n in atTop, ∀ x ∈ closure G, Sound E b (s.rep n) x := by
  choose p hp using fun i => d.header.beams.port_beam (hz i)
  have he : ∀ᶠ N in atTop, ∀ i, (z i, p i) ∈ interior (depot E b s N) :=
    eventually_all.mpr fun i => patch d (hp i) (hz i).1
  obtain ⟨N, hN⟩ := he.exists
  have hr : range (fun i => (z i, p i)) ⊆ interior (depot E b s N) :=
    range_subset_iff.mpr hN
  obtain ⟨G, ho, hi, hs, hc⟩ := exists_open_between_and_isCompact_closure
    (finite_range _).isCompact isOpen_interior hr
  refine ⟨G, ho, hc, fun i => ⟨_, hi (mem_range_self i)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  exact interior_subset (hs hx) n hn

variable [Hb.DAGAPI] [Hb.EndAPI] [Hb.SeamAPI] [DiskPastAPI] [Hb.GraphPersistenceAPI]
    [HeaderFace] [HeaderStrong]

lemma upgrade_grand (d : Display E b s) (hits : Hits E.farm E.circuit s.shell s.program) :
    ∀ᶠ n : ℕ in atTop, ∃ G, Grand E b (s.rep n) G := by
  choose t ht using fun i : E.circuit.nodes => hits.bridge i i.property
  let z : E.circuit.nodes ⊕ E.circuit.links → V 4 :=
    Sum.elim (fun i => s.program.bridgePoint s.i i (t i))
      (fun l => s.program.event (.link l))
  have hz : ∀ i, Port E.farm s.shell (z i) := by
    rintro (i|l)
    · exact ht i
    · exact hits.link l l.property
  obtain ⟨G, ho, hc, hi, hs⟩ := patches d hz
  have ha : CallsAll E s G := fun i h => ⟨_, hi (.inl ⟨i, h⟩)⟩
  have hl : CallsLinks E s G := fun l h => hi (.inr ⟨l, h⟩)
  filter_upwards [eventually_gt_atTop 0, hs, visits_long d ha ho] with n hn hs hv
  exact ⟨_, tile d hn ho hc hs hv hl⟩

/-! ## Stability -/

lemma grand_ultra (g : Grand E b s G) (d : Display E b s)
    {s' : Hy Site} (d' : Ev (Display E b s'))
    (h : StrongShell E.farm uf (fun _ => s'.shell) s.shell)
    (hd : Ev (s'.shell.dirty ⊆ s.shell.dirty)) (hl : Ev (CallsLinks E s' G)) :
    Ev (Grand E b s' G) := by
  have hv : Ev (Visits E s' G s'.P) := by
    apply transfer_visits d d' h g.op
    intro t e ret hr t' ht
    obtain ⟨u, hu, hc⟩ := g.visits le_rfl t e ret hr
    refine ⟨u, hu.2, hc, ?_⟩
    filter_upwards [(ht.tendsto.sub_const s.P).eventually (gt_mem_nhds hu.1),
      show Ev (s'.P = s.P) from h.same_P] with i hi e
    rwa [e]
  have ht := (d.header.strongLimit h).ports
  have hs : Ev (∀ x ∈ closure G, Sound E b s' x) := by
    refine ev_forall.mpr fun x' => ev_imp.mpr fun hx' => ?_
    obtain ⟨x, hx, hxlim⟩ := g.compact.exists_near hx'
    obtain ⟨_, hb, hc⟩ := g.sound x hx
    have hr := Reserves.of_disjoint hd (W := ink E.farm s.shell x.1 x.2)
      (disjoint_left.mpr fun _ hy => (d.header.beams.visionI hb.sight).clean hy.1)
    have hz := hxlim.tendsto.fst_nhds
    have hp := hxlim.tendsto.snd_nhds
    have ha := ht.sight hb.sight hr hz hp (hx'.mono fun h => (g.tube h).le)
    filter_upwards [hx', ht.beam hb ha hz hp, ht.clear hb hc hz hp ha] with i hi bi ci
    exact ⟨g.tube hi, bi, ci⟩
  filter_upwards [hs, hv, hl] with i hs hv hl
  exact of_sound g.op g.compact hs hv hl

public theorem galleryProvider : GalleryAPI where
  bridge g d := callsAll d g
  tail g d i hi _ _ _ he := (callsAll d g).tail d g.op i hi he
  upgrade := upgrade_grand
  rep := repeat_grand
  strong {ι l E b s' s G} g d d' h hd hπ := by
    have hl : ∀ᶠ i in l, CallsLinks E (s' i) G := by
      obtain ⟨hk, _, hr, _⟩ := Hb.Program.tendsto_iff.mp hπ
      refine (eventually_all_finset E.circuit.links).mpr fun x hx => ?_
      have hz : Tendsto (fun i => (s' i).program.event (.link x)) l
          (𝓝 (s.program.event (.link x))) :=
        ((txCLE 3).continuous.tendsto _).comp
          ((hk (.linkTime x)).prodMk_nhds (hr (.link x)).fst_nhds)
      obtain ⟨p, hp⟩ := g.link x hx
      exact ((hz.prodMk_nhds tendsto_const_nhds).eventually
        (g.op.eventually_mem hp)).mono fun _ hi => ⟨p, hi⟩
    obtain ⟨L, _, hle, h, d', hd, hl⟩ :=
      (h.coarsen.and (d'.coarsen.and (hd.coarsen.and hl.coarsen))).exists
    exact hle (eventually_iff_near.mpr fun _ hi => grand_ultra g d
      (hi.ev d') (h.reindex hi.tendsto) (hi.ev hd) (hi.ev hl))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.galleryProvider

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

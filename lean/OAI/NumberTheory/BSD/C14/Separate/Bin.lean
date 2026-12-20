module

public import OAI.NumberTheory.BSD.C14.Separate.Finish
public import OAI.NumberTheory.BSD.C14.Separate.Gaussian
public import OAI.NumberTheory.ShaFiniteness.Arch.Snap
import OAI.NumberTheory.ShaFiniteness.Flags.Rare
import OAI.NumberTheory.BSD.C14.Separate.Absorb

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR RankCircuits.EC

abbrev Lens := Pt ≃+ Pt

variable {u : Param} {n d : ℕ} (e : Lens)

def see : u.Γ →+ Pt := e.toAddMonoidHom.comp
  ((grid u.D).subtype.comp Grid.ofPair.toAddMonoidHom)

lemma auto_grid (x : Grid n) : e x ∈ grid n := by
  rw [mem_grid, ← map_nsmul, Grid.val_killed, map_zero]

def project : Grid n ≃+ Grid n where
  toFun x := ⟨e x, auto_grid e x⟩
  invFun x := ⟨e.symm x, auto_grid e.symm x⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.map_add x y)

def scene : u.Γ ≃+ Grid u.D := Grid.ofPair.trans (project e)

lemma see_def (x : u.Γ) : see e x = scene e x := rfl

lemma see_inj : Function.Injective (see (u := u) e) :=
  fun _ _ h => (scene e).injective (Subtype.ext h)

def zoom (h : n ∣ u.D) : Grid n →+ u.Γ :=
  (scene e).symm.toAddMonoidHom.comp (Grid.inc h)

lemma scene_zoom (h : n ∣ u.D) (x : Grid n) :
    scene e (zoom e h x) = Grid.inc h x := (scene e).apply_symm_apply _

lemma see_zoom (h : n ∣ u.D) (x : Grid n) : see e (zoom e h x) = x := by
  rw [see_def, scene_zoom]; rfl

lemma zoom_killed (h : n ∣ u.D) (x : Grid n) : n • zoom e h x = 0 := by
  rw [← map_nsmul, Grid.killed, map_zero]

lemma all_killed (x : u.Γ) : u.D • x = 0 := by
  apply Grid.ofPair.injective
  rw [map_nsmul, Grid.killed, map_zero]

section Bin
variable [NeZero n] (h : n ∣ u.D)

/-- Lens-bin. -/
def bin (x : u.Γ) : Grid n := Photon.snap h (scene e x)

lemma bin_add (x : u.Γ) (z : Grid n) :
    bin e h (x + zoom e h z) = bin e h x + z := by
  rw [bin, map_add, scene_zoom, Photon.snap_add, bin]

lemma zoom_bin (x : u.Γ) (hx : n • x = 0) : zoom e h (bin e h x) = x := by
  let z : Grid n := ⟨see e x, by rw [mem_grid, ← map_nsmul, hx, map_zero]⟩
  have eq : scene e x = Grid.inc h z := rfl
  apply (scene e).injective
  rw [scene_zoom, bin, eq, Photon.snap_inc]

lemma bin_finer [NeZero d] (g : d ∣ n) (x y : u.Γ) (hb : bin e h x = bin e h y) :
    bin e (g.trans h) x = bin e (g.trans h) y := by
  simpa only [bin, Photon.snap_snap] using congrArg (Photon.snap g) hb

lemma bin_dist (x : u.Γ) :
    dist (see e x) (see e (zoom e h (bin e h x))) ≤ 1 / n := by
  rw [see_zoom]; exact Photon.snap_dist ..

lemma bin_close (x y : u.Γ) (hb : bin e h x = bin e h y) :
    dist (see e x) (see e y) ≤ 1 / n := by
  rw [see_def, see_def]
  exact Photon.snap_close (h := h) hb

end Bin

/-- Position has full orbit under translations by the `n`-grid. -/
structure Spins (n : ℕ) (f : TapeBits → u.Γ) : Prop where
  loc : Local f
  move (z : u.Γ) : n • z = 0 → ∃ g : Gate, ∀ w, f (g w) = f w + z

variable {f f' : TapeBits → u.Γ}

lemma killed_of_dvd {x : u.Γ} (h : d ∣ n) (hx : d • x = 0) : n • x = 0 := by
  obtain ⟨k,rfl⟩ := h; rw [mul_comm, mul_smul, hx, smul_zero]

lemma Spins.mono (hf : Spins n f) (h : d ∣ n) : Spins d f :=
  ⟨hf.loc, fun z hz => hf.move z (killed_of_dvd h hz)⟩

lemma spins_of_balanced (hf : Balanced f) : Spins n f := by
  refine ⟨hf.isLocal, fun z _ => ?_⟩
  exact hf.exists_gate (hf.equiv (Equiv.addRight z))

lemma Spins.bal [NeZero n] (hf : Spins n f) (h : n ∣ u.D) :
    Balanced (bin e h ∘ f) := by
  apply balanced_of_prob_constant (hf.loc.map _)
  intro a b
  obtain ⟨g,hg⟩ := hf.move _ (zoom_killed e h (a-b))
  refine prob_gate_congr g fun w => ?_
  rw [hg, bin_add, ← eq_sub_iff_add_eq, sub_sub_cancel]

lemma Spins.prob_bin [NeZero n] [NeZero d] (hf : Spins n f)
    (h : n ∣ u.D) (g : d ∣ n)
    {r : ℝ} (hff : ∀ w, dist (see e (f w)) (see e (f' w)) ≤ r) :
    prob (fun w => bin e (g.trans h) (f w) ≠ bin e (g.trans h) (f' w)) ≤
      18 * d * (r + 3/n) := by
  classical
  have hr : 0 ≤ r := dist_nonneg.trans (hff default)
  let p : Grid n → Prop := fun i => i ∈ Photon.edge g (r + 2/n)
  refine le_trans (b := prob fun w => p ((bin e h ∘ f) w)) (prob_mono fun w hne => ?_) ?_
  · exact of_not_not fun hw => hne
      (Photon.agree_via_snap g h (scene e _) (scene e _) r hw (hff w))
  rw [(hf.bal e h).prob_eq_frac p, frac_card, div_le_iff₀ (by positivity)]
  have hc := Photon.edge_card g (r + 2/n) (by positivity)
  rw [show Finset.univ.filter p = Photon.edge g (r + 2/n) by ext; simp [p]]
  rw [Nat.card_eq_fintype_card] at hc
  exact hc.trans_eq (by ring)

variable {σ : Type*} {B : Bank σ} {s : Seed} (m : Gauge B)
variable {I : Finset ℕ}

open Real

lemma Spins.dist_read [NeZero n] [NeZero d] (hf : Spins n f) (hf' : Spins n f')
    (h : n ∣ u.D) (g : d ∣ n) {r : ℝ}
    (hff : ∀ w, dist (see e (f w)) (see e (f' w)) ≤ r) :
    dist (m.read (bin e (g.trans h) ∘ f)) (m.read (bin e (g.trans h) ∘ f')) ≤
      100 * log ((d : ℝ)^2) * √√(18 * d * (r + 3/n)) := by
  apply (m.tensor.dist_read_le ((hf.mono g).bal e _) ((hf'.mono g).bal e _)
    (hf.prob_bin e h g hff)).trans
  rw [B.rate_eq, sqrt_one, mul_one, Nat.card_eq_fintype_card, Grid.card, Nat.cast_pow]

section Flash
variable (s) {α : Type*} {r : TapeBits → α}

lemma gaussian_normRead (hr : Balanced r) : Gaussian 0 (normRead s m r) := by
  apply Gaussian.single_dil _ (by money only) (by money only)
  rw [Gaussian, m.toMeter.law_read hr, dist_origin_left, m.toMeter.size_read_sq hr,
    B.rate_eq, ENNReal.ofReal_one, one_smul, one_mul]

def flash (r : TapeBits → α) : B.X := clip (normRead s m r) (-1) 1

lemma flash_candidate (hr : Balanced r) (h : DependsOn r I) :
    Candidate B I (flash s m r) :=
  ⟨((normRead_on s m hr h).inf (B.on_anchor _ _)).sup (B.on_anchor _ _),
    ((normRead_neutral s m _).inf (B.neutral_anchor _)).sup (B.neutral_anchor _),
    ⟨le_sup_right, sup_le inf_le_right (anchor_mono (by norm_num))⟩,
    (gaussian_normRead s m hr).clip_len⟩

lemma act_flash (hr : Balanced r) (g : Gate) :
    B.act g (flash s m r) = flash s m (fun w => r (g⁻¹ w)) := by
  rw [flash, clip, B.act_sup, B.act_inf, act_normRead s m hr, B.act_anchor, B.act_anchor]
  rfl

private lemma clip_call_le {X : Type*} [Flags X] {t : ℝ} (ht : 0 ≤ t)
    (x y : X) (a b : ℝ) :
    call (clip x a b) (clip y a b) t ≤ call x y t := by
  refine le_trans ((le_add_of_nonneg_left (call_nonneg ..)).trans (call_sort ..)) ?_
  rw [call_self_nonneg _ ht, add_zero]
  refine le_trans ((le_add_of_nonneg_right (call_nonneg ..)).trans (call_sort ..)) ?_
  rw [call_self_nonneg _ ht, add_zero]

lemma flash_call (r r' : TapeBits → α) {t : ℝ} (ht : 0 ≤ t) :
    call (flash s m r) (flash s m r') t ≤ call (m.read r) (m.read r') t := by
  have hb : s.β⁻¹ ≤ 1 := by money only
  apply (clip_call_le ht ..).trans
  apply le_trans _ (mul_le_of_le_one_left (call_nonneg ..) hb)
  rw [← call_dil _ _ (by money only)]
  exact gap_mono le_rfl (shift_le_shift le_rfl (mul_le_of_le_one_left ht hb))

lemma normRead_refinement {p : TapeBits → Grid s.m} {q : TapeBits → Grid s.H}
    (hp : Balanced p) (hq : Balanced q) (h : ∀ w w', p w = p w' → q w = q w') :
    dist (normRead s m p) (normRead s m q) ≤ 0.00001 := by
  have sq := m.toMeter.dist_read_sq hp hq h
  rw [B.rate_eq, Nat.card_eq_fintype_card, Grid.card, Nat.card_eq_fintype_card, Grid.card] at sq
  rw [normRead, normRead, dist_dil (by money only)]
  unfold Seed.β
  unfold Seed.m Seed.H at sq ⊢
  simp only [dy_eq, Nat.cast_pow, log_pow] at sq ⊢
  unfold Seed.start at sq ⊢
  push_cast at sq ⊢
  ring_nf at sq
  money only [sq]

end Flash

variable (hs : s.Active u)

def beacon (f : TapeBits → u.Γ) : B.X := flash s m (bin e hs.H_dvd ∘ f)

lemma beacon_candidate (hf : Spins s.H f) (h : DependsOn f I) :
    Candidate B I (beacon e m hs f) :=
  flash_candidate s m (hf.bal e _) (h.map _)

lemma act_beacon (hf : Spins s.H f) (g : Gate) :
    B.act g (beacon e m hs f) = beacon e m hs (fun w => f (g⁻¹ w)) :=
  act_flash s m (hf.bal e _) _

lemma beacon_close (hf : Spins s.H f) {p : TapeBits → Grid s.m}
    (hp : Balanced p) (h : ∀ w w', p w = p w' → f w = f w') :
    dist (flash s m p) (beacon e m hs f) ≤ 0.00001 :=
  (dist_clip_le ..).trans (normRead_refinement s m hp (hf.bal e _) fun _ _ eq =>
    congrArg (bin e _) (h _ _ eq))

include hs in
private lemma bin_cost :
    100 * log ((s.H : ℝ)^2) * √√(18 * s.H * (1 / s.m + 3/u.D)) ≤ 0.00001 := by
  money (budget := 1000000) only [hs]

private lemma fix_zoom (y : Reg u.Γ) (c : Probe u) (hd : Disjoint y.bits c.J)
    (a : c.α → Grid s.m) :
    let x := cadd (c.score s m) (normRead s m (bin e hs.m_dvd ∘ y))
    B.act (y.subGate fun w => zoom e hs.m_dvd (a (c.r w))) x = x := by
  have h := c.bal.prod ((spins_of_balanced y.balanced).bal e hs.m_dvd)
    c.dep (y.dep.map (bin e hs.m_dvd)) (Finset.disjoint_coe.mpr hd.symm)
  dsimp only [Probe.score]
  rw [← normRead_prod s m h, normRead, B.act_dil]
  congr 1
  apply m.bank_act_read _ h h
  intro w w'
  have hc := Reg.control hd c.dep
  have ct := hc.map (fun z => zoom e hs.m_dvd (a z))
  rw [hc.eq_subGate, hc.eq_subGate]
  dsimp only [Function.comp_apply]
  rw [ct.apply_subGate, ct.apply_subGate]
  simp only [sub_eq_add_neg, ← map_neg, bin_add, Prod.mk.injEq]
  by_cases hb : c.r w = c.r w'
  · simp [hb]
  · simp [hb]

private lemma gate_close (y : Reg u.Γ) (g k : Gate)
    (h : ∀ w, dist (see e (y (g⁻¹ w))) (see e (y (k⁻¹ w))) ≤ 1 / s.m) :
    let x := normRead s m (bin e hs.H_dvd ∘ y)
    dist (B.act g x) (B.act k x) ≤ 0.00001 := by
  have b := (spins_of_balanced y.balanced).bal e hs.H_dvd
  dsimp only
  rw [act_normRead _ _ b, act_normRead _ _ b, normRead, normRead, dist_dil (by money only)]
  apply (mul_le_of_le_one_left dist_nonneg (by money only)).trans
  exact ((spins_of_balanced (y.balanced.gate g⁻¹)).dist_read e m
    (spins_of_balanced (y.balanced.gate k⁻¹)) (dvd_refl _) hs.H_dvd h).trans (bin_cost hs)

lemma stable_beacon (y : Reg u.Γ) :
    Stable s m y y.bits (beacon e m hs y) 0.0001 := by
  intro c hd
  let x := cadd (c.score s m) (normRead s m (bin e hs.H_dvd ∘ y))
  let z := cadd (c.score s m) (normRead s m (bin e hs.m_dvd ∘ y))
  have b := (spins_of_balanced y.balanced).bal e hs.H_dvd
  rw [cadd_comm, Probe.gate]
  apply (dist_clip_external (disjoint_bits.mpr hd.symm) (c.score_on s m)
    (normRead_on s m b (y.dep.map _)) (c.act_fix s m hd _) ..).trans
  change dist x (B.act _ x) ≤ _
  -- Compare the controls before and after rounding to the fine grid.
  let f := fun w => zoom e hs.m_dvd (bin e hs.m_dvd (c.ctrl w))
  have hf : y.Control f := (c.control hd).map (zoom e hs.m_dvd ∘ bin e hs.m_dvd)
  have close : dist (B.act (y.subGate c.ctrl) x) (B.act (y.subGate f) x) ≤ 0.00001 := by
    rw [show x = cadd _ _ from rfl, B.act_cadd, B.act_cadd,
      c.act_fix s m hd, c.act_fix s m hd]
    apply (dist_cadd_le ..).trans
    rw [dist_self, zero_add]
    apply gate_close e m hs
    intro w
    rw [(c.control hd).apply_subGate_inv, hf.apply_subGate_inv, map_add, map_add, dist_add_left]
    exact bin_dist ..
  -- The refined reading plus probe is fixed by the rounded shift.
  have fix : B.act (y.subGate f) z = z := fix_zoom e m hs y c hd (bin e hs.m_dvd ∘ c.f)
  have fine : dist z x ≤ 0.00001 := by
    apply (dist_cadd_le ..).trans
    rw [dist_self, zero_add]
    exact normRead_refinement s m ((spins_of_balanced y.balanced).bal e _) b
      (fun _ _ => bin_finer e hs.m_dvd s.H_dvd_m _ _)
  apply (dist_triangle4 _ z (B.act (y.subGate f) x) _).trans
  rw [dist_comm x, show dist z (B.act (y.subGate f) x) = dist z x by
    simpa only [fix] using B.dist_act (y.subGate f) z x, dist_comm (B.act _ _)]
  linarith only [fine,close]

/-! ### Nearby budgets -/

variable {w a b r : ℝ}

lemma beacon_edge (fit : Fits s u n d w a b r)
    (hf : Spins n f) (hf' : Spins n f') {k : ℕ} (hk : dy k ≤ n)
    (h : ∀ t, dist (see e (f t)) (see e (f' t)) ≤ d * b * rad s w k) :
    call (beacon e m hs f) (beacon e m hs f') (ask r k) ≤ maxCall r d k := by
  have : NeZero n := ⟨fit.npos.ne'⟩
  have hb := (hf.mono fit.H_dvd).bal e hs.H_dvd
  have hb' := (hf'.mono fit.H_dvd).bal e hs.H_dvd
  have edge := Gaussian.edge (show Gaussian _ _ from m.displ_read hb hb')
    fit.big fit.dpos k
    ((hf.dist_read e m hf' fit.divides fit.H_dvd h).trans (fit.edge k hk))
  have ht : 0 ≤ ask r k := by unfold ask; positivity
  apply (flash_call _ _ _ _ ht).trans
  apply le_trans _ edge
  exact gap_mono le_rfl (shift_le_shift le_rfl (half_le_self ht))

private lemma card_grid (d n : ℕ) [NeZero n] :
    Fintype.card (Fin d → Grid n) = n ^ (2*d) := by
  rw [Fintype.card_fun, Grid.card, Fintype.card_fin, pow_mul]

private lemma card_sites [NeZero n] (S : Finset (Site u d))
    (h : ∀ z ∈ S, ∀ i, n • z i = 0) : S.card ≤ n ^ (2*d) := by
  rw [← Fintype.card_coe, ← card_grid]
  refine Fintype.card_le_of_injective (fun z i => ⟨(Grid.ofPair (z.val i) : Pt), ?_⟩) ?_
  · rw [mem_grid, ← AddSubgroup.coe_nsmul, ← map_nsmul, h _ z.property, map_zero]
    rfl
  · intro x y he
    exact Subtype.ext (funext fun i => Grid.ofPair.injective
      (Subtype.ext (congrArg (fun z : Grid n => (z : Pt)) (congrFun he i))))

private lemma pulse_bound {x : TapeBits → Fin d → ℕ} (hx : ∀ t i, (x t i : ℝ) ≤ b)
    (f : TapeBits → u.Γ) {z z' : Site u d} (h : Close e r z z') (t : TapeBits) :
    dist (see e ((f + pulse x z) t)) (see e ((f + pulse x z') t)) ≤ d * b * r := by
  simp only [Pi.add_apply, pulse, map_add, dist_add_left, map_sum, map_nsmul]
  apply (dist_sum_sum_le ..).trans
  conv_rhs => rw [mul_assoc, ← Fintype.card_fin d, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [dist_eq_norm, ← smul_sub]
  apply norm_nsmul_le.trans
  rw [← dist_eq_norm]
  have bp : 0 ≤ b := (Nat.cast_nonneg _).trans (hx t i)
  exact mul_le_mul (hx t i) (h i) dist_nonneg bp

variable {V : Type*} (M : Market B V)

/-- Nearby budget criterion for all three comparisons. -/
lemma beacon_budget (fit : Fits s u n d w a b r) (hn : ∃ k, n = dy k)
    {S : Finset (Site u d)} (hS : ∀ z ∈ S, ∀ i, (2*n) • z i = 0)
    {x : TapeBits → Fin d → ℕ} (hx : ∀ t i, (x t i : ℝ) ≤ b)
    (f : TapeBits → u.Γ) (hf : ∀ z, Spins n (f + pulse x z))
    {p : Site u d → V → B.X} (hp : ∀ z v, Candidate B I (p z v))
    (calls : ∀ z z' v t, call (p z v) (p z' v) t ≤
      call (beacon (M.lens v) m hs (f + pulse x z))
        (beacon (M.lens v) m hs (f + pulse x z')) t) :
    Listed M I (2*s.C / √w) (1/r) S (fun z v => quant u (p z v)) := by
  refine ⟨fun z v => step_quant u (hp z v).on_bits (hp z v).neutral,
          fun _ _ => boxed_quant .., ?_⟩
  intro v t ht htS near
  -- Pay before rounding (which rounds down).
  apply (len_mono (Finset.sup'_mono_fun fun z _ => (hp z v).boxed.quant_le u)).trans
  have : NeZero n := ⟨fit.npos.ne'⟩
  apply chain ht _ d n (by money only [fit.big]) B.rate_eq _ hn
    (card_sites _ (fun z hz => hS z (htS hz)))
  · intro k hk
    have hd : dy k ∣ u.D := dy_dvd_D (by
      have le := hk.trans (Nat.le_of_dvd u.D_pos fit.divides)
      rw [← dy_last, dy_eq, dy_eq] at le
      exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp le)
    refine ⟨Fin d → Grid (dy k), inferInstance, fun z i => bin (M.lens v) hd (z i),
      by rw [Nat.card_eq_fintype_card, card_grid], ?_⟩
    intro z hz z' hz' he
    have close : Close (M.lens v) (rad s w k) z z' :=
      fun i => le_min (near z hz z' hz' i)
        (bin_close (M.lens v) hd (z i) (z' i) (congrFun he i))
    exact (calls z z' v _).trans (beacon_edge _ _ _ fit (hf z) (hf z') hk
      (pulse_bound _ hx _ close))
  · exact fun z _ => (hp z v).trace.le.trans (by positivity)

/-- Budget after stabilization. -/
lemma beacon_listed {J : Finset ℕ} {y : Reg u.Γ} (hy : y.bits ⊆ I)
    {p : V → B.X} (hp : ∀ v, Feasible s m y (beacon (M.lens v) m hs y) I (p v))
    (hd : Disjoint I J) (fit : Fits s u u.D d w a b r)
    {x : TapeBits → Fin d → ℕ} (hx : DependsOn x J) (hb : ∀ t i, (x t i : ℝ) ≤ b) :
    Listed M (I ∪ J) (2*s.C / √w) (1/r) Finset.univ
      (fun z : Site u d => fun v => B.act (y.subGate (pulse x z)) (quant u (p v))) := by
  simp_rw [← quant_act]
  have eq (z : Site u d) : (y : TapeBits → _) + pulse x z =
      (fun t => y ((y.subGate (pulse x z))⁻¹ t)) :=
    (funext (Reg.control (hd.mono_left hy) (pulse_dep hx z)).apply_subGate_inv).symm
  apply beacon_budget m hs M fit ⟨last u, (dy_last u).symm⟩
    (fun z _ i => killed_of_dvd (dvd_mul_left ..) (all_killed _)) hb y
  · intro z
    rw [eq z]
    exact spins_of_balanced (y.balanced.gate _)
  · intro z v
    have hg : (y.subGate (pulse x z)).On (↑(I ∪ J : Finset ℕ)) :=
      Reg.subGate_on (fun _ i => Finset.mem_union_left _ (hy i))
        ((pulse_dep hx z).mono Finset.subset_union_right)
    exact ⟨((hp v).on_bits.mono (bits_mono Finset.subset_union_left)).act hg le_rfl,
      (hp v).neutral.act _, (hp v).boxed.act _, (B.len_act ..).trans (hp v).trace⟩
  · intro z z' v t
    have spin : Spins s.H y := spins_of_balanced y.balanced
    rw [eq z, eq z', ← act_beacon _ _ hs spin, ← act_beacon _ _ hs spin]
    exact (hp v).calls hd (pulse_dep hx z) (pulse_dep hx z') _

end OAI.NumberTheory.BSD.C14.Separate

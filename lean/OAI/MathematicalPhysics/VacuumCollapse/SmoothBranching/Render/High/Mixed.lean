module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Sob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderTameMix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityEstimates

/-!
# Lower order estimates with discounted high norm

Internal estimates for V.C2, Ma2. The estimates needed to treat
the lower order terms in the parametrix error are elementary at
a smooth background; but we also need to allow rough fields for
the top coefficients, and to recover regularity above that of the
reference family.

Here we work with two-level gauges. At a low regularity level
the data and metric increment have ordinary control. At a high
level there is a discount, a possibly tiny weight in front of
the norm. This is robust for nonlinear expressions by tame
estimates. We use such control both for the (modified) linear
operator on general increments, and to estimate lower-order
contributions to the parametrix error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Filter Set Matrix EAlg WJ Gravity Chart Damping
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

variable {c : Mode} {p k : ℕ} {K : Set Data} {d : Hy Data} {j j' : Hy Tensor}
  {δ r : Hy ℝ} {a s : ℝ}

local notation "T" => V 4

attribute [local irreducible] GBound

structure MixBand (k : ℕ) (δ : Hy ℝ) (a s : ℝ) : Prop where
  low : a ∈ Icc 20 (baseLevel + 30 : ℝ)
  high : s ∈ Icc a (k : ℝ)
  pos : Ev (0 < δ)
  small : δ ≲ 1

/-- Setting for the discounted estimates. -/
structure Fair (c : Mode) (p k : ℕ) (K : Set Data) (d : Hy Data) (j : Hy Tensor)
    (δ : Hy ℝ) (a s : ℝ) : Prop extends Field c p k K d j, MixBand k δ a s where
  setup : Setup c p k K
  j_bound : j ≲g[metricMix δ a s] 1
  data : δ • d ≲g[dataC c (8 + ⌈s⌉₊)] 1

lemma ev_metric : EvValid (metricMix δ a s) :=
  hMix_ev ..

lemma ev_ctrl {l : ℕ} : EvValid (ctrlMix c l δ a s) :=
  .of_forall (mixG_valid ctrlH_valid ctrlH_valid)

lemma ev_force : EvValid (forceMix c δ a s) :=
  .of_forall (mixG_valid forceH_valid forceH_valid)

lemma ev_cH {l : ℕ} : EvValid (ctrlH c l s) := ctrlH_valid.evValid

lemma ev_fH : EvValid (forceH c s) := forceH_valid.evValid

lemma ev_tH : EvValid (tilesH s) := tilesH_valid.evValid

local notation "ℬ" => Budget.base
variable {R : Hy ℝ → Hy ℝ → Prop}

lemma ctrl_iff [GRel R ℬ] {x : Hy Ctrl} {l : ℕ} :
    GBound R (ctrlMix c l δ a s) x r ↔
    GBound R (ctrlH c l a) x r ∧ GBound R (ctrlH c l s) (δ • x) r :=
  gbound_mixG ev_cH ev_cH

lemma force_iff [GRel R ℬ] {f : Hy Force} :
    GBound R (forceMix c δ a s) f r ↔
    GBound R (forceH c a) f r ∧ GBound R (forceH c s) (δ • f) r :=
  gbound_mixG ev_fH ev_fH

section
variable {E : Type} [NormedAddCommGroup E]

lemma cap_iff {p : Gauge (T → E)} {α : ℝ} {x : Hy (T → E)} :
    GBound R (capG α p) x r ↔ Ev (Cap α x) ∧ GBound R p x r := by
  constructor
  · intro h
    exact ⟨h.mem.mono fun ⟨_, hx⟩ => hx.1, h.map (.of_forall fun _ hx => hx.2)⟩
  · rintro ⟨hc, hx⟩
    exact hx.map (filter_all _ => fun _ hx => ⟨¡hc, hx⟩)

end

lemma forceH_iff [GRel R ℬ] {f : Hy Force} :
    GBound R (forceH c s) f r ↔
    GBound R (hLoc s) f.1 r ∧ Ev (Cap c.α f.2) ∧ GBound R (hLoc (s-1)) f.2 r :=
  ((loc_evValid _).prod_iff (capG_valid hLoc_valid).evValid).trans
    (and_congr_right' cap_iff)

lemma forceMix_iff [GRel R ℬ] {f : Hy Force} :
    GBound R (forceMix c δ a s) f r ↔
    GBound R (hMix δ a s) f.1 r ∧ Ev (Cap c.α f.2) ∧
    GBound R (hMix δ (a-1) (s-1)) f.2 r := by
  rw [force_iff, forceH_iff, forceH_iff, hMix_iff, hMix_iff]
  constructor
  · exact fun ⟨⟨p, q, t⟩, p', _, t'⟩ => ⟨⟨p, p'⟩, q, t, t'⟩
  · exact fun ⟨⟨p, p'⟩, q, t, t'⟩ => ⟨⟨p, q, t⟩, p', filter_all _ => (¡q).smul δ, t'⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : Hy (T → E)} [DilationAPI]

lemma rj1_loc [GRel R ℬ] (hx : GBound R (hLoc (s+1)) x r) (hc : Ev (IsCd 1 x)) :
    GBound R (hLoc s) (rj1 x) r := by
  obtain ⟨C, _, h⟩ := rj1_loc_bound (E := E) s
  exact hx.map_const_factor C (filter_all _ => fun _ => h ¡hc)

lemma rj1_mix [GRel R ℬ] (hx : GBound R (hMix δ (a+1) (s+1)) x r) (hc : Ev (IsCd 1 x)) :
    GBound R (hMix δ a s) (rj1 x) r :=
  hMix_iff.mpr ⟨rj1_loc hx.mix_low hc,
    (rj1_loc hx.mix_high (filter_all _ => (¡hc).const_smul δ)).congr
      (.of_forall (rj1_linear.smul ..))⟩

lemma rj2_loc [GRel R ℬ] (hx : GBound R (hLoc (s+2)) x r) (hc : Ev (IsCd 2 x)) :
    GBound R (hLoc s) (rj2 x) r := by
  obtain ⟨C, _, h⟩ := rj2_loc_bound (E := E) s
  exact hx.map_const_factor C (filter_all _ => fun _ => h ¡hc)

lemma rj2_mix [GRel R ℬ] (hx : GBound R (hMix δ (a+2) (s+2)) x r) (hc : Ev (IsCd 2 x)) :
    GBound R (hMix δ a s) (rj2 x) r :=
  hMix_iff.mpr ⟨rj2_loc hx.mix_low hc,
    (rj2_loc hx.mix_high (filter_all _ => (¡hc).const_smul δ)).congr
      (.of_forall (rj2_linear.smul ..))⟩

end

local notation "G" => Ten ℝ

/-- The range lies in a common closed subset of the nondegenerate set. -/
def Tempered (g : Hy Tensor) : Prop :=
  ∃ S : Set G, IsClosed S ∧ (∀ y ∈ S, (mat y).det ≠ 0) ∧
    Ev (∀ t, t ≠ 0 → g t ∈ S)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {x y : Hy (T → E)} [DilationAPI] [Micro.MoserAPI]

lemma compose_safe (hm : Mixing δ a s) (hx : x ≲g[hMix δ a s] 1)
    (p : E → G) (hp : Continuous p) (ht : Tempered (fun t => p (x t)))
    (f : E → F) (hf : ∀ y, (mat (p y)).det ≠ 0 → ContDiffAt ℝ ∞ f y) :
    puncture (fun t => f (x t)) ≲g[hMix δ a s] 1 := by
  obtain ⟨S, hs, hn, he⟩ := ht
  exact hx.mix_comp hm (hs.preimage hp)
    (fun y hy => (hf y (hn _ hy)).of_le (WithTop.coe_le_coe.mpr le_top)) he

lemma compose_any (hm : Mixing δ a s) (hx : x ≲g[hMix δ a s] 1)
    (f : E → F) (hf : ∀ y, ContDiffAt ℝ ∞ f y) :
    puncture (fun t => f (x t)) ≲g[hMix δ a s] 1 :=
  hx.mix_comp hm isClosed_univ (fun y _ => (hf y).of_le (WithTop.coe_le_coe.mpr le_top))
    (.of_forall fun _ _ => trivial)

lemma compose_diff [Micro.TorBoxAPI] [GRel R ℬ] (hm : Mixing δ a s)
    (hx : x ≲g[hMix δ a s] 1) (hy : y ≲g[hMix δ a s] 1)
    (hd : GBound R (hMix δ a s) (x - y) r)
    (p : E → G) (hp : Continuous p)
    (ht : Tempered (fun t => p (x t))) (hu : Tempered (fun t => p (y t)))
    (f : E → F) (hf : ∀ z, (mat (p z)).det ≠ 0 → ContDiffAt ℝ ∞ f z) :
    GBound R (hMix δ a s) (puncture (fun t => f (x t)) - puncture (fun t => f (y t))) r := by
  obtain ⟨S, hs, hn, he⟩ := ht
  obtain ⟨U, hu, hn', he'⟩ := hu
  refine (hx.mix_comp_diff hy hd hm ((hs.union hu).preimage hp) (fun z hz =>
    (hf z (hz.elim (hn _) (hn' _))).of_le (WithTop.coe_le_coe.mpr le_top))
    (he.mono fun h t ht => Or.inl (h t ht)) (he'.mono fun h t ht => Or.inr (h t ht))).congr ?_
  filter_upwards [hx.mix_low.loc_at_zero, hy.mix_low.loc_at_zero] with _ hx hy
  funext t
  by_cases ht : t = 0
  · simp [ht, hx, hy]
  · rw [Pi.sub_apply, puncture_eq _ ht, puncture_eq _ ht]

end

lemma Field.tempered [SpaceHAPI] (h : Field c p k K d j) (hs : Setup c p k K) :
    Tempered (d.1.1 + j) := by
  obtain ⟨S, hS⟩ := scene hs
  let f : Pixel → G := fun q => q.1 + q.2.1
  refine ⟨f '' S, (hS.compact.image (by unfold f; fun_prop)).isClosed, ?_,
    (h.pixel_eventually hs hS.contains).mono fun hx t ht => ⟨_, hx t ht, rfl⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (Fiber.valid (hS.color hq).2.1 (hS.color hq).2.2).nd

lemma Field.base_tempered [SpaceHAPI] (h : Field c p k K d j) (hs : Setup c p k K) :
    Tempered d.1.1 := by
  simpa only [add_zero] using (field_zero h.near).tempered hs

lemma Field.tune [TransferAPI] [Gas.StabilityAPI] (h : Field c p k K d j)
    (hs : Setup c p k K) : Ev (Tune c d) :=
  hs.tune (by have := hs.le_baseReg; omega) h.near

/-! The gas gain, also below the energy threshold. -/

/-- The smoothing estimate needed of the gas (or replacement). -/
structure Chill (c : Mode) (k : ℕ) (gas : Hy (Seed → Tensor)) : Prop where
  gain {R : Hy ℝ → Hy ℝ → Prop} [GRel R ℬ] {s : ℝ} {r : Hy ℝ}
    {x : Hy Seed} (hm : Ev ((seedC c 12).mem x))
    (hl : s ∈ Icc (1/2 : ℝ) (k : ℝ))
    (hx : GBound R (hLoc (s+1-1/1000)) x.1 r)
    (hb : GBound R (launchC c (30+k)) x.2 r) :
    GBound R (hLoc s) (gas x) r

lemma Field.chill [TransferAPI] [Gas.SmoothingAPI]
    (h : Field c p k K d j) (hs : Setup c p k K) :
    Chill c k (Gas.dStressSeed d.1) := by
  constructor
  intro R inst s r x hm hl hx hb
  let t := s - 1/1000
  have ht : ⌈t⌉₊ ≤ k := Nat.ceil_le.mpr (by dsimp [t]; linarith [hl.2])
  have bd := h.near.fst.bound
  cases hc : c.gas with
  | false =>
    refine (loc_evValid _).zero.congr ?_
    filter_upwards [bd.mem] with _ hd
    rw [seedC_eq_vac hc hd, Gas.dStressSeed_zero]
  | true =>
    have hc' := (hs.climate (by have := hs.le_baseReg; omega) h.near).gentle hc
    have hg : Gas.SobGate t d.1 :=
      .of_higher (by dsimp [t]; linarith [hl.1]) hc' (seedC_srcG.gbound bd)
        (gasBudget_mono ht) (by simp only [baseReg, hc, ↓reduceIte]; omega)
    have hlaunch := (launchC_drop (m := ⌈t⌉₊ + 15) (by omega)).gbound hb
    have hx' : GBound R (Gas.srcH t) x r :=
      ((loc_evValid _).prod_iff Gas.phaseGauge_valid.evValid).mpr
        ⟨hx.loc_of_le (by dsimp [t]; linarith), hlaunch.map (.of_forall fun _ h => h.2)⟩
    unfold GBound at hx'
    obtain ⟨v, hv, hv'⟩ := hx'
    have hgas := hg.linear (hm.mono seedC_srcG.mem) (.of_ball hv)
    exact (hgas.trans_rel hv').loc_of_le (by dsimp [t]; linarith)

lemma ctrl_met {x : Hy Ctrl} (hx : x ≲g[ctrlMix c (30+k) δ (a+1) (s+1)] 1) :
    x.1.1 ≲g[hMix δ (a+2) (s+2)] 1 := by
  rw [show (2:ℝ) = 1+1 by norm_num, ← add_assoc, ← add_assoc]
  exact hx.map (.of_forall fun _ h => ⟨h.1.1.1, h.2.1.1⟩)

namespace MixBand

variable (h : MixBand k δ a s) {t : ℝ}
include h

lemma mix : Mixing δ a s :=
  ⟨by linarith [h.low.1], h.high.1, h.small⟩

lemma nz : Ev (δ ≠ 0) := h.pos.mono fun h => h.ne'

lemma directional : dir ≲g[hMix δ a s] 1 := by
  have he : Echo 1 (dir (n := 4)) := fun x => dir_smul (by positivity) x
  have hd := (cdGauge_valid ⌈s⌉₊).bound_const (he.cd_mem zero_lt_one ⟨dir_zero, contDiffAt_dir⟩)
  exact (hd.cd_loc.loc_of_le (Nat.le_ceil s)).mix_of_high h.high.1 (Budget.base.of_bound h.small)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : Hy (T → E)} [DilationAPI]

lemma first (hx : x ≲g[hMix δ (a+1) (s+1)] 1) : rj1 x ≲g[hMix δ a s] 1 :=
  rj1_mix hx (by exact_mod_cast (hx.mix_low.loc_isCd (k := 1) (by linarith [h.low.1])))

lemma second (hx : x ≲g[hMix δ (a+2) (s+2)] 1) : rj2 x ≲g[hMix δ a s] 1 :=
  rj2_mix hx (by exact_mod_cast (hx.mix_low.loc_isCd (k := 2) (by linarith [h.low.1])))

lemma first_plus (hx : x ≲g[hMix δ (a+2) (s+2)] 1) : rj1 x ≲g[hMix δ (a+1) (s+1)] 1 := by
  refine rj1_mix (hx.mix_of_le (by linarith) (by linarith)) ?_
  exact_mod_cast (hx.mix_low.loc_isCd (k := 1) (by linarith [h.low.1]))

end

lemma bilin [DilationAPI] [Micro.TorBoxAPI] [GRel R ℬ] {E F V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {x : Hy (T → E)} {y : Hy (T → F)}
    (hx : GBound R (hMix δ (min t 6) t) x r) (hy : y ≲g[hMix δ a s] 1)
    (ht : t ∈ Icc (-1) s) (L : E →L[ℝ] F →L[ℝ] V) :
    GBound R (hMix δ (min t 6) t) (fun u => L (x u) (y u)) r := by
  have ha := h.low.1
  rcases le_total t 6 with h'|h'
  · rw [min_eq_left h'] at *
    have hp : Micro.SobProd 4 t a t :=
      .inl ⟨by linarith [ht.1], le_rfl, by linarith, by push_cast; linarith⟩
    simpa only [mul_one] using (hx.mix_low.loc_bilin hy.mix_low L hp).mix_of_high
      le_rfl (Budget.base.of_bound h.small)
  · rw [min_eq_right h'] at *
    simpa only [mul_one] using hx.mix_bilin (hy.mix_of_le (by linarith) ht.2)
      L ⟨by norm_num, h', h.small⟩

lemma mix_iff [GRel R ℬ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy (T → E)} {u : ℝ} :
    GBound R (hMix δ u t) x r ↔
    GBound R (hLoc u) x r ∧ GBound R (hLoc t) x (r * δ⁻¹) := by
  rw [hMix_iff, (loc_evValid _).smul_inv_iff h.nz]
  simp only [hLoc, mul_comm]

local notation "X" => ctrlMix c (30+k) δ (a+1) (s+1)

variable [SpaceHAPI] {x : Hy Ctrl}

lemma drop_ctrl : Drop (ctrlH c (30+k) (a+1)) (ctrlC c 12) :=
  drop_ctrlH_C (by push_cast; linarith [h.low.1]) (fun _ => by omega)

lemma ctrl_sep : Ev (X).Separated :=
  .of_forall fun hx => (ctrlH_solid (by linarith [h.low.1])).separated hx.1

lemma gas_mix {gas : Hy (Seed → Tensor)} (hg : Chill c k gas) (hx : x ≲g[X] 1) :
    gas x.1 ≲g[hMix δ a s] 1 := by
  obtain ⟨l, u⟩ := ctrl_iff.mp hx
  have hm := (h.drop_ctrl.gbound l).mem.mono fun hz => (mem_ctrlC.mp hz).1
  have claim {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) (k : ℝ))
      {b : Hy ℝ} (hb : x ≲g[ctrlH c (30+k) (t+1)] b) :
      gas x.1 ≲g[hLoc t] b :=
    hg.gain hm ht
      (hb.map (.of_forall fun _ hz => hLoc_mono (by linarith) hz.1.1))
      (hb.map (.of_forall fun _ hz => hz.1.2))
  have ha : (1/2:ℝ) ≤ a := by linarith [h.low.1]
  exact hMix_iff.mpr ⟨claim ⟨ha, h.high.1.trans h.high.2⟩ l,
    ((loc_evValid _).smul_inv_iff h.nz).mpr
      (claim ⟨ha.trans h.high.1, h.high.2⟩ ((ev_cH.smul_inv_iff h.nz).mp u))⟩

end MixBand

namespace Fair
variable (h : Fair c p k K d j δ a s)
include h

lemma data_low : d ≲g[dataC c (8 + ⌈a⌉₊)] 1 := by
  have ha : ⌈a⌉₊ ≤ baseLevel + 30 := Nat.ceil_le.mpr (by push_cast; exact h.low.2)
  exact (dataC_drop (by have := h.setup.le_baseReg; omega)).gbound h.near.bound

lemma cap : Ev (Cap c.α d.2.1) :=
  h.near.bound.mem.mono fun ⟨_, hd⟩ => hd.2.1.1

private lemma any_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (proj : Data → T → E)
    (hb : ∀ n z v, dataC c n z v → cdGauge n (proj z) v)
    (hs : ∀ (r : ℝ) z, proj (r • z) = r • proj z) :
    proj d ≲g[hMix δ (a+2) (s+2)] 1 := by
  have l := h.data_low.map (.of_forall (hb _ _))
  have u := h.data.map (.of_forall (hb _ _))
  simp only [hs] at u
  refine hMix_iff.mpr ⟨l.cd_loc.loc_of_le ?_, u.cd_loc.loc_of_le ?_⟩
  · push_cast; linarith only [Nat.le_ceil a]
  · push_cast; linarith only [Nat.le_ceil s]

lemma g2 : d.1.1 ≲g[hMix δ (a+2) (s+2)] 1 :=
  h.any_data (·.1.1) (fun _ _ _ h => h.1.1) (fun _ _ => rfl)

lemma b2 : d.2.2 ≲g[hMix δ (a+2) (s+2)] 1 :=
  h.any_data (·.2.2) (fun _ _ _ h => h.2.2) (fun _ _ => rfl)

lemma met : d.1.1 + j ≲g[hMix δ a s] 1 :=
  (hMix_ev ..).add (h.g2.mix_of_le (by linarith) (by linarith))
    (h.j_bound.mix_of_le (by linarith) (by linarith))

lemma block : d.2.2 ≲g[hMix δ a s] 1 :=
  h.b2.mix_of_le (by linarith) (by linarith)

lemma stress : d.2.1 ≲g[hMix δ a s] 1 :=
  (h.any_data (·.2.1) (fun _ _ _ h => h.2.1.2) (fun _ _ => rfl)).mix_of_le
    (by linarith) (by linarith)

lemma zero : Fair c p k K d 0 δ a s :=
  { h with toField := field_zero h.near, j_bound := ev_metric.zero }

lemma g1 : d.1.1 ≲g[hMix δ (a+1) (s+1)] 1 :=
  h.g2.mix_of_le (by linarith) (by linarith)

lemma b1 : d.2.2 ≲g[hMix δ (a+1) (s+1)] 1 :=
  h.b2.mix_of_le (by linarith) (by linarith)

/-! ## Modified operator -/

section
open SmoothBranching.Extensions
variable [DilationAPI] [Micro.MoserAPI]

private lemma c_bound {z : Hy Tensor} (hz : z ≲g[hMix δ (a+2) (s+2)] 1) :
    gaugeC d.2.2 z ≲g[hMix δ (a+1) (s+1)] 1 := by
  have hm : Mixing δ (a+1) (s+1) :=
    ⟨by linarith [h.mix.low], by linarith [h.mix.high], h.small⟩
  simp only [gaugeC]
  exact compose_any hm ((h.first_plus h.b2).mix_prod (h.first_plus hz))
    (fun u => cJet u.1 u.2) (fun _ => cJet_cd contDiffAt_fst contDiffAt_snd)

private lemma z_bound {u : Hy VField} (hu : u ≲g[hMix δ (a+1) (s+1)] 1) :
    gaugeZ d.2.2 u ≲g[hMix δ a s] 1 := by
  simp only [gaugeZ]
  exact compose_any h.mix (h.directional.mix_prod (h.block.mix_prod (h.first hu)))
    (fun v => zJet v.1 v.2.1 v.2.2)
    (fun _ => zJet_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd)

variable [SpaceHAPI] {z : Hy Tensor}

private lemma grav_bound (hz : z ≲g[hMix δ (a+2) (s+2)] 1) :
    gravLin d.1.1 z ≲g[hMix δ a s] 1 := by
  simp only [gravLin]
  exact compose_safe h.mix ((h.second h.g2).mix_prod (h.second hz))
    (·.1.1.1) (by fun_prop) (h.base_tempered h.setup)
    (fun v => fderiv ℝ (ein 0) v.1 v.2)
    (fun _ hd => (ein_fderiv_cd contDiffAt_fst hd).clm_apply contDiffAt_snd)

private lemma prin_bound (hz : z ≲g[hMix δ (a+2) (s+2)] 1) :
    gravPrin (d.1.1 + j) z ≲g[hMix δ a s] 1 := by
  simp only [gravPrin]
  exact compose_safe h.mix (h.met.mix_prod (h.second hz))
    Prod.fst continuous_fst (h.tempered h.setup)
    (fun v => prin v.1 v.2.2) (fun _ => prin_cd contDiffAt_fst contDiffAt_snd.snd)

private lemma prin_diff [GRel R ℬ] [Micro.TorBoxAPI] (hz : z ≲g[hMix δ (a+2) (s+2)] 1)
    (h' : Fair c p k K d j' δ a s) (hd : GBound R (hMix δ a s) (j - j') r) :
    GBound R (hMix δ a s) (gravPrin (d.1.1 + j) z - gravPrin (d.1.1 + j') z) r := by
  have hy := h.second hz
  simp only [gravPrin]
  refine compose_diff h.mix (h.met.mix_prod hy) (h'.met.mix_prod hy) ?_
    Prod.fst continuous_fst (h.tempered h.setup) (h'.tempered h.setup)
    (fun v => prin v.1 v.2.2) (fun _ => prin_cd contDiffAt_fst contDiffAt_snd.snd)
  refine (hd.mix_prod (hMix_ev ..).zero).congr (.of_forall ?_)
  intro; funext t
  simp

private lemma div_bound (hz : z ≲g[hMix δ (a+1) (s+1)] 1) :
    divert d.1.1 z ≲g[hMix δ a s] 1 := by
  simp only [divert]
  exact compose_safe h.mix (h.directional.mix_prod ((h.first h.g1).mix_prod (h.first hz)))
    (·.2.1.1) (by fun_prop) (h.base_tempered h.setup)
    (fun v => dJet v.1 v.2.1 v.2.2)
    (fun _ hd => dJet_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hd)

private lemma dl_bound (hz : z ≲g[hMix δ (a+2) (s+2)] 1) :
    divertLin d.1.1 z d.2.1 ≲g[hMix δ a s] 1 := by
  have hz' : _ ≲g[hMix δ (a+1) (s+1)] 1 := hz.mix_of_le (by linarith) (by linarith)
  simp only [divertLin]
  exact compose_safe h.mix ((h.first h.g1).mix_prod ((h.first hz').mix_prod h.stress))
    (·.1.1) (by fun_prop) (h.base_tempered h.setup)
    (fun v => fderiv ℝ chr v.1 v.2.1 *ᵥ v.2.2)
    (fun _ hd => ((chr_fderiv_cd contDiffAt_fst hd).clm_apply contDiffAt_snd.fst).matrix_mulVec
      contDiffAt_snd.snd)

end

end Fair

lemma normal_form {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {x : E} {r : ℝ}
    (hp : p.Valid) (hs : p.Separated) (hx : p x r) :
    p (r⁻¹ • x) 1 ∧ r • r⁻¹ • x = x := by
  rcases (hp.nonneg hx).eq_or_lt with h | h
  · subst r
    rw [hs hx, smul_zero, smul_zero]
    exact ⟨hp.mono hp.zero zero_le_one, rfl⟩
  · refine ⟨?_, smul_inv_smul₀ h.ne' x⟩
    simpa only [abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'] using hp.smul r⁻¹ hx

lemma g_normal_form {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Hy (Gauge E)} {x : Hy E} (hp : EvValid p) (hs : Ev p.Separated)
    (hx : x ≲g[p] r) :
    ∃ (v : Hy ℝ) (y : Hy E), v ≲[ℬ] r ∧ y ≲g[p] 1 ∧ Ev (v • y = x) := by
  unfold GBound at hx
  obtain ⟨v, hx, hv⟩ := hx
  exact ⟨v, v⁻¹ • x, hv, .of_ball (filter_all _ => (normal_form ¡hp ¡hs ¡hx).1),
    filter_all _ => (normal_form ¡hp ¡hs ¡hx).2⟩

namespace Fair
variable (h : Fair c p k K d j δ a s) {x : Hy Ctrl}
include h

local notation "X" => ctrlMix c (30+k) δ (a+1) (s+1)

variable [SpaceHAPI]

private lemma mod_smul [TransferAPI] [Gas.StabilityAPI] (hx : x ≲g[X] 1) (v : Hy ℝ) :
    Ev (modOp d j (v • x) = v • modOp d j x) := by
  have hx := ((ctrlC_drop (show 8 ≤ 12 by decide)).gbound
    (h.drop_ctrl.gbound (ctrl_iff.mp hx).1)).mem
  filter_upwards [hx, h.tune h.setup] with _ hx ht using (ht.modOp_linear j).smul _ hx

variable [DilationAPI] [Micro.MoserAPI] [TransferAPI]

private lemma unit_bound [Gas.SmoothingAPI] (hx : x ≲g[X] 1) :
    modOp d j x ≲g[forceMix c δ a s] 1 := by
  have hz := ctrl_met hx
  have hv : x.2.1 ≲g[hMix δ (a+1) (s+1)] 1 :=
    hx.map (.of_forall fun _ h => ⟨h.1.2.1.2, h.2.2.1.2⟩)
  have hu : x.2.2 ≲g[hMix δ (a+1) (s+1)] 1 :=
    hx.map (.of_forall fun _ h => ⟨hLoc_mono (by linarith) h.1.2.2, hLoc_mono (by linarith) h.2.2.2⟩)
  have hc := hx.mem.mono fun ⟨_, h⟩ => h.1.2.1.1
  refine forceMix_iff.mpr ⟨?_, filter_all _ => cap_modOp ¡(h.cap) ¡hc _, ?_⟩
  · simp only [modOp, linOp, stressLin, Prod.fst_add, driver]
    have hp := h.zero.prin_bound hz
    simp only [add_zero] at hp
    have H := hMix_ev (E := G) δ a s
    exact H.add (H.add (H.sub (H.sub (h.grav_bound hz) (h.gas_mix (h.chill h.setup) hx))
      (hv.mix_of_le (by linarith) (by linarith)))
      (h.z_bound ((hMix_ev ..).sub (h.c_bound hz) hu))) (H.sub (h.prin_bound hz) hp)
  · simp only [modOp, linOp, Prod.snd_add, add_zero]
    exact ((hMix_ev ..).add (h.div_bound hv) (h.dl_bound hz)).mix_of_le
      (by linarith) (by linarith)

variable [Gas.StabilityAPI]

lemma mod_bound [Gas.SmoothingAPI] (hx : x ≲g[X] r) :
    modOp d j x ≲g[forceMix c δ a s] r := by
  obtain ⟨v, y, hv, hy, he⟩ := g_normal_form ev_ctrl h.ctrl_sep hx
  have hu := ev_force.smul hv (h.unit_bound hy)
  simp only [mul_one] at hu
  refine hu.congr ?_
  filter_upwards [he, h.mod_smul hy v] with _ he hy
  rw [← hy, he]

lemma mod_lip [Micro.TorBoxAPI] [GRel R ℬ] {b : Hy ℝ}
    (h' : Fair c p k K d j' δ a s) (hd : GBound R (hMix δ a s) (j - j') b)
    (hx : x ≲g[X] r) :
    GBound R (forceMix c δ a s) (modOp d j x - modOp d j' x) (b * r) := by
  obtain ⟨v, y, hv, hy, he⟩ := g_normal_form ev_ctrl h.ctrl_sep hx
  have hu : GBound R (forceMix c δ a s) (modOp d j y - modOp d j' y) b := by
    simp only [modOp, add_sub_add_left_eq_sub, Prod.mk_sub_mk, sub_sub_sub_cancel_right, sub_self]
    exact forceMix_iff.mpr ⟨h.prin_diff (ctrl_met hy) h' hd, .of_forall .zero, (hMix_ev ..).zero⟩
  simpa only [mul_comm] using (ev_force.smul hv hu).congr (y := modOp d j x - modOp d j' x) (by
    filter_upwards [he, h.mod_smul hy v, h'.mod_smul hy v] with _ he hy hy'
    rw [smul_sub, ← hy, ← hy', he])

end Fair

lemma twenty_base : (20:ℝ) ≤ baseLevel := by rw [baseLevel_eq]; norm_num

lemma Weighted.fair (h : Weighted c p k K d δ a s) (hs : Setup c p k K)
    (hj : j ≺₀g[metricMix δ a s] 1) : Fair c p k K d j δ a s where
  setup := hs
  near := ambient_of h.near
  tiny := hj.mix_low.loc_of_le (by linarith [h.low.1])
  low := ⟨twenty_base.trans h.low.1, h.low.2⟩
  high := h.high
  pos := h.pos
  small := h.tiny.bound
  j_bound := hj.bound
  data := h.top.bound

lemma grow_weight {E : Type} [AddCommGroup E] [Module ℝ E] {x : Hy E} {p : Gauge E}
    (hp : p.Valid) (hx : δ • x ≺₀g[p] 1) (hd : δ ≺ 1) (hd' : Ev (0 < δ)) :
    ∃ σ : Hy ℝ, Ev (0 < σ) ∧ σ ≲ 1 ∧ δ ≺ σ ∧ σ • x ≲g[p] 1 := by
  unfold GBound at hx
  obtain ⟨v, hb, hv⟩ := hx
  let w : Hy ℝ := δ + v
  have hv' : v ≺₀ 1 := Budget.little_base.mp hv
  have hw : w ≺ 1 := (hd.little.add hv').strict (.of_forall one_ne_zero)
  have he : Ev (δ ≤ w) :=
    hb.mono fun h => le_add_of_nonneg_right (hp.nonneg h)
  have hw' : Ev (0 < w) := filter_all _ => lt_of_lt_of_le ¡hd' ¡he
  have hh : δ ≲ w := .of_le (hd'.mono fun h => h.le) he
  refine ⟨w⁻¹ * δ, filter_all _ => mul_pos (inv_pos.mpr ¡hw') ¡hd', ?_, ?_, ?_⟩
  · exact ((Bound.refl _).mul hh).congr (.of_forall rfl)
      (filter_all _ => inv_mul_cancel₀ (¡hw').ne')
  · have hn : Ev (w⁻¹ * δ ≠ 0) :=
      filter_all _ => (mul_pos (inv_pos.mpr ¡hw') ¡hd').ne'
    have hl := hw.little.mul_bound (.refl (w⁻¹ * δ))
    simp only [one_mul] at hl
    refine fun h => hl.strict hn (h.congr (.of_forall rfl)
      (filter_all _ => (mul_inv_cancel_left₀ (¡hw').ne' _).symm))
  · simp only [mul_smul]
    refine .of_ball ?_
    filter_upwards [hb, hd', hw'] with _ hb hd hw
    have hb := hp.smul w⁻¹ (hp.mono hb (show v ≤ w from le_add_of_nonneg_left hd.le))
    rwa [abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne'] at hb

lemma Weighted.enlarge (h : Weighted c p k K d δ a s) (hs : Setup c p k K)
    (hj : j ≺₀g[metricMix δ a s] 1) :
    ∃ σ : Hy ℝ, δ ≺ σ ∧ Fair c p k K d j σ a s := by
  have ht : δ • (d, j) ≺₀g[(dataC c (8+⌈s⌉₊)).prod (metricH s)] 1 :=
    (dataC_solid.valid.evValid.prod_iff hLoc_valid.evValid).mpr ⟨h.top, hj.mix_high⟩
  obtain ⟨σ, pos, small, hσ, he⟩ := grow_weight (dataC_solid.valid.prod hLoc_valid) ht h.tiny h.pos
  obtain ⟨data, high⟩ := (dataC_solid.valid.evValid.prod_iff hLoc_valid.evValid).mp he
  exact ⟨σ, hσ, { h.fair hs hj with
    pos, small, data
    j_bound := hMix_iff.mpr ⟨hj.bound.mix_low, high⟩ }⟩

lemma Field.flat_fair (h : Field c p k K d j) (hs : Setup c p k K)
    (hsk : s ≤ k)
    (hd : d ≲g[dataC c (8+⌈max 20 s⌉₊)] 1)
    (hj : j ≲g[metricH (max 20 s)] 1) :
    Fair c p k K d j 1 20 (max 20 s) where
  setup := hs
  toField := h
  low := ⟨le_rfl, by linarith [twenty_base]⟩
  high := ⟨le_max_left .., max_le (by
    have hk := hs.hk; rw [densityLevel_eq'] at hk
    exact_mod_cast (show 20 ≤ k by omega)) hsk⟩
  pos := .of_forall zero_lt_one
  small := .refl _
  j_bound := hj.mix_of_high (add_le_add_left (le_max_left ..) _) (.refl _)
  data := by simpa only [one_smul]

lemma Field.fair (h : Field c p k K d j) (hs : Setup c p k K)
    (hl : s ≤ 1000 + baseLevel)
    (hj : j ≲g[metricH (max baseLevel s)] 1) :
    Fair c p k K d j 1 20 (max 20 s) := by
  have hk := hs.hk
  rw [densityLevel_eq'] at hk
  refine h.flat_fair hs (hl.trans ?_) ((dataC_drop ?_).gbound h.near.bound)
    (hj.loc_of_le (add_le_add_left (max_le_max_right _ twenty_base) _))
  · exact_mod_cast (show 1000 + baseLevel ≤ k by omega)
  · have hu : ⌈max 20 s⌉₊ ≤ 1000 + baseLevel :=
      Nat.ceil_le.mpr (by push_cast; exact max_le (by linarith [twenty_base]) hl)
    have := hs.le_baseReg
    omega

/-! ## Coefficients on patches -/

lemma page_A (Y : SceneCard) (l : ℤ) (i k : Slot) :
    (Y.focus l).A i k = scroll l (Y.surface.A i k) := by
  funext x
  change _ = Y.surface.A i k (dy l x)
  by_cases hx : x = 0
  · simp [hx, Page.A]
  rw [Page.A, Page.A, puncture_eq _ hx, puncture_eq _ (show dy l x ≠ 0 by simpa)]; rfl

lemma page_B (Y : SceneCard) (l : ℤ) (i : Slot) :
    (Y.focus l).B i = scroll l (Y.surface.B i) := by
  funext x
  change _ = Y.surface.B i (dy l x)
  by_cases hx : x = 0
  · simp [hx, Page.B]
  rw [Page.B, Page.B, puncture_eq _ hx, puncture_eq _ (show dy l x ≠ 0 by simpa)]
  rw [Y.coeffB_focus]

variable {t : ℝ}

lemma dPrice_of {Y : Hy SceneCard} [DilationAPI]
    (ha : ∀ i k, Y.surface.A i k ≲g[hLoc t] r)
    (hb : ∀ i, Y.surface.B i ≲g[hLoc t] r) (cfg : Config) (l : Hy ℤ) :
    DPrice ((Y.focus l).diff cfg) t r := by
  constructor
  · intro i k
    simp only [Page.diff_a, page_A]
    exact ((ha i k).loc_recenter l).loc_look (mask_coat _) _
  · intro k
    simp only [Page.diff_b, page_B, page_A]
    have hv := (Micro.torGauge_valid (n := 4) (E := RM) (Micro.sob t)).evValid
    exact hv.add (((hb k).loc_recenter l).loc_look (mask_div _) _)
      (hv.sum fun i _ => ((ha i k).loc_recenter l).loc_look ((mask_coat _).pd i) _)

namespace Fair
variable [SpaceHAPI] [DilationAPI] [Micro.MoserAPI]
variable (h : Fair c p k K d j δ a s)
include h

private lemma A (i l : Slot) :
    (basePage d j).A i l ≲g[hMix δ a s] 1 :=
  compose_safe h.mix (h.met.mix_prod h.block)
    Prod.fst continuous_fst (h.tempered h.setup) (fun u => linA u.1 u.2 i l)
    (fun _ hd => contDiffAt_pi.mp
      (contDiffAt_pi.mp (linA_cd contDiffAt_fst contDiffAt_snd hd) i) l)

private lemma B (i : Slot) :
    (basePage d j).B i ≲g[hMix δ a s] 1 :=
  compose_safe h.mix ((h.first h.g1).mix_prod (h.first h.b1))
    (·.1.1) (by fun_prop) (h.base_tempered h.setup) (fun u => linB u.1 u.2 i)
    (fun _ hd => contDiffAt_pi.mp (linB_cd contDiffAt_fst contDiffAt_snd hd) i)

lemma dPrice8 (cfg : Config) (l : Hy ℤ) :
    DPrice (((ordinary d j).focus l).diff cfg) 8 1 :=
  let ha : 8 ≤ a := by linarith [h.low.1]
  dPrice_of (fun i k => (h.A i k).mix_low.loc_of_le ha)
    (fun i => (h.B i).mix_low.loc_of_le ha) cfg l

lemma dPrice (ht : t ≤ s) (cfg : Config) (l : Hy ℤ) :
    DPrice (((ordinary d j).focus l).diff cfg) t δ⁻¹ := by
  refine dPrice_of (fun i k => ?_) (fun i => ?_) cfg l
  · simpa only [mul_one, ordinary] using ((loc_evValid _).smul_inv_iff h.nz).mp
      ((h.A i k).mix_high.loc_of_le ht)
  · simpa only [mul_one, ordinary] using ((loc_evValid _).smul_inv_iff h.nz).mp
      ((h.B i).mix_high.loc_of_le ht)

end Fair

/-! ## Lower-order contributions of the high operator -/

namespace Fair
variable (h : Fair c p k K d j δ a s)
include h

variable [DilationAPI] [Micro.TorBoxAPI] [GRel R ℬ]

variable [SpaceHAPI] [Micro.MoserAPI]
variable {z : Hy Tensor}

set_option synthInstance.maxSize 512 in
lemma haze_bound (hz : GBound R (hMix δ (min t 6) t) z r) (ht : t ∈ Icc (-1) s) :
    GBound R (hMix δ (min t 6) t) (haze d z) r := by
  have hc := compose_safe h.mix (h.directional.mix_prod
    ((h.second h.g2).mix_prod (h.second h.b2)))
    (·.2.1.1.1) (by fun_prop) (h.base_tempered h.setup)
    (fun u => linC u.1 u.2.1 u.2.2)
    (fun _ hd => linC_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hd)
  refine (h.bilin hz hc ht mulVecB.flip).congr ?_
  filter_upwards [hz.mix_low.loc_at_zero] with _ hz0
  funext u
  by_cases hu : u = 0
  · simp [hu, hz0, haze]
  · rw [puncture_eq _ hu]; rfl

lemma dl_lower (hz : GBound R (hMix δ (min t 6 + 1) (t+1)) z r) (hc : Ev (IsCd 1 z))
    (ht : t ∈ Icc (-1) s) :
    GBound R (hMix δ (min t 6) t) (divertLin d.1.1 z d.2.1) r := by
  have hg := compose_safe h.mix (h.first h.g1)
    (·.1) continuous_fst (h.base_tempered h.setup)
    (fderiv ℝ chr) (fun _ hd => chr_fderiv_cd contDiffAt_id hd)
  have hl := h.bilin (rj1_mix hz hc) hg ht (.apply ..)
  refine (h.bilin hl h.stress ht mulVecB).congr (.of_forall ?_)
  intro; funext u
  by_cases hu : u = 0
  · simp [hu]
  · rw [puncture_eq _ hu, divertLin, puncture_eq _ hu]; rfl

lemma div_lower (hz : GBound R (hMix δ (min t 6) t) z r) (ht : t ∈ Icc (-1) s) :
    GBound R (hMix δ (min t 6) t) (divert d.1.1 z - divert 0 z) r := by
  have hg := compose_safe h.mix (h.first h.g1)
    (·.1) continuous_fst (h.base_tempered h.setup)
    (fun y => chr y - chr 0) (fun _ hd => (chr_cd contDiffAt_id hd).sub contDiffAt_const)
  refine (h.bilin hz hg ht mulVecB.flip).congr (.of_forall ?_)
  intro; funext u
  by_cases hu : u = 0
  · simp [hu]
  · rw [puncture_eq _ hu, Pi.sub_apply, divert, puncture_eq _ hu, divert, puncture_eq _ hu,
      rj1_linear.zero]
    change (chr _ - chr 0) *ᵥ z u = _
    simp [dJet, dvg, sub_mulVec]

end Fair

open Micro

def Legible (z : Tiles) : Prop := ∀ i, Fits (vsob 3) (z i)

lemma tiles_drop (ht : t ≤ s) : Drop (tilesH s) (tilesH t) :=
  Drop.of_ball tilesH_valid tilesH_valid fun _ _ hz =>
    tilesH_ball.mpr fun i => (tilesH_ball.mp hz i).wmono (vsob_mono ht)

lemma legible {z : Tiles} (hs : 3 ≤ s) (hz : (tilesH s).mem z) : Legible z :=
  let ⟨_, hz⟩ := (tiles_drop hs).mem hz
  fun i => (tilesH_ball.mp hz i).fits

lemma lay_bound [DilationAPI] {χ : T → ℝ} (hχ : Mask χ) (s : ℝ) :
    ∃ C > 0, ∀ z r, Legible z → tilesH s z r → hLoc s (lay χ z) (C * r) :=
  let ⟨C, hc, h⟩ := patchSum_loc_bound (E := G) hχ s
  ⟨C, hc, fun _ _ hm hz => h (fun i => tb_realize (tilesH_ball.mp hz i) (hm i))⟩

lemma lay_gbound [DilationAPI] [GRel R ℬ] {z : Hy Tiles} {χ : T → ℝ}
    (hχ : Mask χ) (hm : Ev (Legible z)) (hz : GBound R (tilesH s) z r) :
    GBound R (hLoc s) (lay χ z) r :=
  let ⟨C, _, h⟩ := lay_bound hχ s
  hz.map_const_factor C (filter_all _ => fun _ => h _ _ ¡hm)

lemma lay_op [DilationAPI] {χ : T → ℝ} (hχ : Mask χ) (hs : 3 ≤ s) :
    BoundOp (tilesH s) (hLoc s) (lay χ) := by
  obtain ⟨C, hC, h⟩ := lay_bound hχ s
  exact .linear tilesH_valid hLoc_valid _ ⟨C, hC.le, fun _ _ hz => h _ _ (legible hs ⟨_, hz⟩) hz⟩

variable {P : Pipe} {l : ℕ}

lemma inject_op :
    BoundOp ((metricH s).prod (capG c.α (hLoc s))) (ctrlH c l s) inject :=
  .of_ball (hLoc_valid.prod (capG_valid hLoc_valid)) ctrlH_valid _ fun _ _ hu =>
    let hr := hLoc_valid.nonneg hu.1
    ⟨⟨hu.1, launchC_valid.mono launchC_valid.zero hr⟩, hu.2, hLoc_valid.mono hLoc_valid.zero hr⟩

lemma pipe_op (hp : Cap.Pipe c.α P) (s : ℝ) :
    BoundOp (hLoc (s-1)) (hLoc s) P := by
  have h := hp.bound (s-1)
  rw [sub_add_cancel] at h
  exact .linear hLoc_valid hLoc_valid _ h

lemma pour_op (hp : Cap.Pipe c.α P) (s : ℝ) : BoundOp (forceH c s) (hLoc s) (poured P) := by
  obtain ⟨C, hC, h⟩ := (pipe_op hp s).bound
  refine .linear forceH_valid hLoc_valid _ ⟨1+C, by positivity, fun f r hf => ?_⟩
  rw [poured_apply, add_mul, one_mul]
  exact hLoc_valid.add hf.1 (h hf.2.2)

lemma mem_rhs {f : Force} (hm : (forceH c s).mem f) :
    Cap c.α f.2 ∧ (hLoc (s-1)).mem f.2 :=
  let ⟨_, hb⟩ := hm
  ⟨hb.2.1, _, hb.2.2⟩

lemma pipe_cap_op (hp : Cap.Pipe c.α P) (s : ℝ) :
    BoundOp (capG c.α (hLoc (s-1))) (capG c.α (hLoc s)) P :=
  (pipe_op hp s).restrict (capG_valid hLoc_valid) (capG_valid hLoc_valid)
    fun _ ⟨_, hb⟩ => hp.cap (LocBall.isCd hb)

/-- Contribution of the high operator given its tiles. -/
def contribution (P : Pipe) (w : ℕ) : Tiles × Force →ₗ[ℝ] Ctrl :=
  inject ∘ₗ (lay (γ w)).prodMap (P ∘ₗ LinearMap.snd ..)

lemma contribution_apply (P : Pipe) (w : ℕ) (z : Tiles) (f : Force) :
    contribution P w (z,f) = inject (lay (γ w) z, P f.2) := rfl

lemma rhs_op (hp : Cap.Pipe c.α P) (s : ℝ) :
    BoundOp (forceH c s) (capG c.α (hLoc s)) (fun f => P f.2) :=
  (pipe_cap_op hp s).comp (.snd hLoc_valid (capG_valid hLoc_valid))

lemma contribution_op [DilationAPI] (hp : Cap.Pipe c.α P) (hs : 3 ≤ s + 1) (w l : ℕ) :
    BoundOp ((tilesH (s+1)).prod (forceH c s)) (ctrlH c l s) (contribution P w) :=
  inject_op.comp ((lay_op (mask_γ _) hs).prod (rhs_op hp s))

variable {f : Hy Force} {z : Hy Tiles}

lemma contribution_gbound [DilationAPI] [GRel R ℬ]
    (hp : Cap.Pipe c.α P) (w l : ℕ)
    (hm : Ev (Legible z)) (hz : GBound R (tilesH (s+1)) z r)
    (hf : GBound R (forceH c s) f r) :
    GBound R (ctrlH c l s) (contribution P w (z,f)) r :=
  inject_op.gbound (((loc_evValid _).prod_iff (capG_valid hLoc_valid).evValid).mpr
    ⟨lay_gbound (mask_γ _) hm hz, (rhs_op hp s).gbound hf⟩)

namespace Fair
variable [GRel R ℬ]
variable (h : Fair c p k K d j δ a s)
include h

variable [DilationAPI] [Micro.TorBoxAPI] [SpaceHAPI] [Micro.MoserAPI]

lemma pipe_bound (ht : t ∈ Icc (1/2 : ℝ) s) (hp : Cap.Pipe c.α P)
    (hm : Ev ((forceH c 20).mem f))
    (hl : GBound R (forceH c (min (t-1) 6)) f r)
    (hu : GBound R (forceH c (t-1)) f (r * δ⁻¹)) :
    GBound R (hLoc (t-1)) (f.2 - divert d.1.1 (P f.2)) (r * δ⁻¹) := by
  have he := (forceH_iff.mp hu).2.2
  have hy := h.mix_iff.mpr ⟨(pipe_op hp _).gbound (forceH_iff.mp hl).2.2, (pipe_op hp _).gbound he⟩
  have hd := h.div_lower hy ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C, _, hb⟩ := hp.smoothing (t-1-1) (t-1)
  have hx : GBound R (hLoc (t-1)) (divert 0 (P f.2) - f.2) (r * δ⁻¹) :=
    he.map_const_factor C (filter_all _ => fun _ hy =>
      hb ((hLoc_drop (by norm_num)).mem (mem_rhs ¡hm).2) hy)
  simpa only [sub_add_sub_cancel, neg_sub] using (loc_evValid _).neg
    ((loc_evValid _).add (h.mix_iff.mp hd).2 hx)

variable [Micro.ParaAPI] [TransferAPI] [Gas.SmoothingAPI] [Gravity.API]

lemma lower (ht : t ∈ Icc (1/2 : ℝ) s) (hp : Cap.Pipe c.α P)
    {cfg : Config} {q e : Hy Tiles}
    (he : Ev (Sew P cfg (ordinary d j) f z e q))
    (hm : Ev ((forceH c 20).mem f)) (hz : Ev ((tilesH 20).mem z))
    (hl : GBound R (forceH c (min (t-1) 6)) f r)
    (hu : GBound R (forceH c (t-1)) f (r * δ⁻¹))
    (hzl : GBound R (tilesH (min t 8)) z r)
    (hzu : GBound R (tilesH (t+1-1/1000)) z (r * δ⁻¹)) :
    GBound R (forceH c t) (flawed P cfg (ordinary d j) f z q - (lay (ret cfg.w) e, 0)) (r * δ⁻¹) := by
  have hleg : Ev (Legible z) := hz.mono (legible (by norm_num))
  have hmask := mask_γ cfg.w
  have hy := h.mix_iff.mpr ⟨lay_gbound hmask hleg hzl, lay_gbound hmask hleg hzu⟩
  have hgas := (h.chill h.setup).gain (x := (lay (γ cfg.w) z, 0)) ?_
    ⟨ht.1, ht.2.trans h.high.2⟩ (h.mix_iff.mp hy).2 launchC_valid.evValid.zero
  rotate_left
  · filter_upwards [hz] with _ hz
    refine mem_seedC.mpr ⟨(SpaceHAPI.drop_hLoc_cd (by norm_num)).mem
      ((lay_op hmask (by norm_num)).mem hz), ⟨_, launchC_valid.zero⟩⟩
  have hhaze := h.haze_bound (hy.mix_of_le (min_le_min le_rfl (by norm_num))
    (by linarith)) ⟨by linarith [ht.1], ht.2⟩
  have hsnag := lay_gbound (mask_ret cfg.w) (snag_fit (h.dPrice8 cfg) hleg)
    (snag_bound cfg (by linarith [ht.1]) (h.dPrice8 cfg) (h.dPrice (max_le ht.2
      (by linarith [h.low.1, h.high.1])) cfg) hzl ((tiles_drop (by linarith)).gbound hzu))
  have hdl := h.dl_lower (t := t-1) (hy.mix_of_le
    (by rw [← min_add_add_right]; apply min_le_min <;> linarith) (by linarith))
    (he.mono fun he => he.cd.of_le (by norm_num)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine forceH_iff.mpr ⟨?_, ?_, ?_⟩
  · exact ((loc_evValid _).sub ((loc_evValid _).add (h.mix_iff.mp hhaze).2 hgas)
      hsnag).congr (filter_all _ => (congrArg Prod.fst (¡he).error).symm)
  · filter_upwards [h.cap, hm] with _ hd hm
    simp only [flawed, Prod.snd_sub, sub_zero]
    refine (mem_rhs hm).1.sub (cap_modOp hd ?_ j)
    obtain ⟨_, hc, _⟩ := (rhs_op hp 20).mem hm
    exact hc
  · exact ((loc_evValid _).sub (h.pipe_bound ht hp hm hl hu) (h.mix_iff.mp hdl).2).congr
      (filter_all _ => (congrArg Prod.snd (¡he).error).symm)

end Fair

/-! ## The high operator -/

abbrev Changes := ℤ → Change

structure Machine where
  cfg : Config
  pipe : Pipe

namespace Machine
section
variable (M : Machine) (Y : SceneCard) (Δ : Changes)

def tile : Force →ₗ[ℝ] Tiles :=
  tiles M.cfg Y Δ ∘ₗ poured M.pipe

def terminal : Force →ₗ[ℝ] Tiles :=
  leftover M.cfg Y Δ ∘ₗ poured M.pipe

def warped : Force →ₗ[ℝ] Tiles :=
  warp M.cfg Y Δ ∘ₗ M.tile Y Δ

def raw : Force →ₗ[ℝ] Ctrl :=
  contribution M.pipe M.cfg.w ∘ₗ (M.tile Y Δ).prod LinearMap.id

lemma raw_apply (f : Force) :
    M.raw Y Δ f = contribution M.pipe M.cfg.w (M.tile Y Δ f, f) := rfl

lemma warped_apply (f : Force) (i : ℤ) :
    M.warped Y Δ f i = (Y.focus i).L M.cfg (Δ i) (M.tile Y Δ f i) :=
  warp_apply ..

def surcharge : Force →ₗ[ℝ] SmoothBranching.Render.Force :=
  (lay (ret M.cfg.w) ∘ₗ tweak Δ ∘ₗ M.tile Y Δ).prod 0

def flaw (f : Force) : Force :=
  flawed M.pipe M.cfg Y f (M.tile Y Δ f) (tweak Δ (M.tile Y Δ f))

lemma flaw_apply (f : Force) :
    M.flaw Y Δ f = f - Y.op (M.raw Y Δ f) - M.surcharge Y Δ f := rfl

lemma tile_real (f : Force) (i : ℤ) :
    vflipConj (M.tile Y Δ f i) = M.tile Y Δ f i :=
  tiles_real ..

end

lemma surcharge_zero (M : Machine) (Y : SceneCard) (f : Force) :
    M.surcharge Y 0 f = 0 := by
  have e : tweak 0 = 0 := by ext; rfl
  simp [surcharge, e]

lemma flaw_zero (M : Machine) (Y : SceneCard) (f : Force) :
    M.flaw Y 0 f = f - Y.op (M.raw Y 0 f) := by
  rw [flaw_apply, surcharge_zero, sub_zero]

end Machine

lemma scroll_poured (hp : Cap.Pipe c.α P) (i : ℤ) (f : Force) :
    poured P (scroll i f) = scroll i (poured P f) := by
  rw [poured_apply, poured_apply, map_add, ← hp.scroll_eq]; rfl

variable {M : Machine}

lemma Machine.tile_loops (hp : Cap.Pipe c.α M.pipe) {Y : SceneCard}
    {Δ : Changes} {f : Force}
    (hd : Aligned Y Y (p : ℤ)) (hΔ : Function.Periodic Δ (p : ℤ)) (hf : Loops p f) :
    Function.Periodic (M.tile Y Δ f) (p : ℤ) :=
  loops_tiles M.cfg (x := poured M.pipe f) hd hΔ (by rw [Loops, ← scroll_poured hp, hf.eq])

lemma Machine.raw_scroll (hp : Cap.Pipe c.α M.pipe) {Y Z : SceneCard} {i : ℤ}
    (ha : Aligned Y Z i) (f : Force) :
    M.raw Z 0 (scroll i f) = scroll i (M.raw Y 0 f) := by
  simp only [raw_apply, tile, LinearMap.comp_apply, scroll_poured hp, slide_tiles ha,
    contribution_apply, ← scroll_lay i (mask_γ _), inject_apply]
  have : M.pipe (scroll i f).2 = scroll i (M.pipe f.2) := hp.scroll_eq i f.2
  rw [this]
  rfl

lemma feed_op [DilationAPI] (w : ℕ) (t : ℝ) : BoundOp (hLoc t) (tilesH t) (feed w) := by
  obtain ⟨C, hc, hb⟩ := look_loc_bound (E := G) (mask_src w) t
  refine .linear hLoc_valid tilesH_valid _ ⟨20*C, by positivity, fun _ _ hx => ?_⟩
  rw [mul_assoc]
  exact tilesH_ball.mpr fun i => tb_encode (hb hx i)

lemma lay_feed_of_mem [DilationAPI] (w : ℕ) {x : Tensor} (hx : (hLoc 3).mem x) :
    lay (ret w) (feed w x) = x :=
  let ⟨_, hx⟩ := hx
  let ⟨_, _, hb⟩ := look_loc_bound (E := G) (mask_src w) 3
  lay_feed w hx.1 (fun i => ⟨_, hb hx i⟩)

lemma Field.congr (h : Field c p k K d j) {d' : Hy Data}
    (he : Ev (d = d' ∧ j = j')) : Field c p k K d' j' :=
  ⟨h.near.congr (he.mono fun h => h.1), h.tiny.congr (he.mono fun h => h.2)⟩

lemma Field.data (h : Field c p k K d j) (hs : Setup c p k K) :
    d ≲g[dataC c 50001] 1 := by
  have hb := hs.le_baseReg
  have := baseLevel_eq
  exact (dataC_drop (by omega)).gbound h.near.bound

/-! ## Interface to background-specific estimates

A theatre describes where one shall run the parametrix. At each
parameter/data choice it provides a scene (through an internal
map), plus two domains, one slightly enlarged. Casting specifies
estimates available throughout. A tier specifies two-level
estimates, optionally available (toward restoration of higher
regularity). This lets us treat also variants of the system with a
custom frame, first-order coefficients or lower-order terms.
-/

structure Theatre where
  castMap : Hy (Data → Tensor → SceneCard)
  plays : Hy Data → Hy Tensor → Prop
  near : Hy Data → Prop

/-- Estimates required in the broad domain. -/
structure Layer (c : Mode) (Y : Hy SceneCard) : Prop where
  linear : Ev (LinOn (ctrlC c 8) Y.op)
  regular : Ev (Good Y.surface.g ∧ IsCd 2 Y.surface.b)
  price8 (cfg : Config) (i : Hy ℤ) : DPrice ((Y.focus i).diff cfg) 8 1
  nominal {cfg : Config} (h : cfg.Valid) (i : Hy ℤ) : Nominal (Y.focus i) cfg

structure Tier (c : Mode) (k : ℕ) (W : Theatre)
    (d : Hy Data) (j : Hy Tensor) (δ : Hy ℝ) (a s : ℝ) : Prop where
  plays : W.plays d j
  at_least : 20 ≤ s
  nz : Ev (δ ≠ 0)
  small : δ ≲ 1
  op_bound {x : Hy Ctrl} (hx : x ≲g[ctrlMix c (30+k) δ (a+1) (s+1)] 1) :
    (W.castMap d j).op x ≲g[forceMix c δ a s] 1
  op_diff {x : Hy Ctrl} (hj : 0 - j ≺₀g[hMix δ a s] 1)
    (hx : x ≲g[ctrlMix c (30+k) δ (a+1) (s+1)] 1) :
    (W.castMap d 0).op x - (W.castMap d j).op x ≺₀g[forceMix c δ a s] 1
  /-- Gain needed for the patch error (after removing the terminal
  residual). Used for little-o of this lower-order remainder on high
  input, and also for big-O on differences. -/
  lower {R : Hy ℝ → Hy ℝ → Prop} [GRel R ℬ] {r : Hy ℝ}
    {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) s) {P : Pipe} (hp : Cap.Pipe c.α P)
    {cfg : Config} {f : Hy Force} {z q e : Hy Tiles}
    (he : Ev (Sew P cfg (W.castMap d j) f z e q))
    (hm : Ev ((forceH c 20).mem f)) (hz : Ev ((tilesH 20).mem z))
    (hl : GBound R (forceH c (min (t-1) 6)) f r)
    (hu : GBound R (forceH c (t-1)) f (r * δ⁻¹))
    (hzl : GBound R (tilesH (min t 8)) z r)
    (hzu : GBound R (tilesH (t+1-1/1000)) z (r * δ⁻¹)) :
    GBound R (forceH c t)
      (flawed P cfg (W.castMap d j) f z q - (lay (ret cfg.w) e, 0)) (r * δ⁻¹)

/-- For passing to a standard threshold by underspill. -/
structure ShellTest (W : Theatre) (t : ℝ → Data → Prop) : Prop where
  outer {d : Hy Data} : W.near d → ∀ ε > (0:ℝ), Ev (t ε d)
  inner {d : Hy Data} {j : Hy Tensor} {ε : Hy ℝ} : ε ≺ 1 → Ev (t ε d) →
    j ≺₀g[metricH baseLevel] 1 → W.plays d j

structure Casting (c : Mode) (k : ℕ) (W : Theatre) : Prop where
  enter {d : Hy Data} {j : Hy Tensor} (hd : W.near d)
    (hj : j ≺₀g[metricH baseLevel] 1) : W.plays d j
  shell : ∃ t, ShellTest W t
  layer {d : Hy Data} {j : Hy Tensor} (hf : W.plays d j) :
    Layer c (W.castMap d j)
  tier {d : Hy Data} {j : Hy Tensor} {s : ℝ} (hf : W.plays d j)
    (hl : s ≤ 1000 + baseLevel)
    (hj : j ≲g[metricH (max baseLevel s)] 1) :
    Tier c k W d j 1 20 (max 20 s)
  pair {cfg : Config} (hv : cfg.Valid)
    {d d' : Hy Data} {j j' : Hy Tensor} {b : Hy ℝ}
    (hf : W.plays d j) (hf' : W.plays d' j')
    (hd : d - d' ≲g[dataC c 50001] b) (hj : j - j' ≲g[metricH baseLevel] b)
    (l : Hy Step) (hl : Long b l) (i : Hy ℤ) :
    SqNominal (edge l) (flipCube ((W.castMap d j).focus i)
      ((W.castMap d' j').focus i)) cfg

/-- Ordinary instantiation. -/
abbrev house (c : Mode) (p k : ℕ) (K : Set Data) : Theatre :=
  ⟨ordinary, Field c p k K, NearData c p k K⟩

lemma Fair.tier
    [SpaceHAPI] [DilationAPI] [MoserAPI] [TransferAPI] [Gas.StabilityAPI]
    [ParaAPI] [TorBoxAPI] [Gas.SmoothingAPI] [Gravity.API]
    (h : Fair c p k K d j δ a s) :
    Tier c k (house c p k K) d j δ a s where
  plays := h.toField
  at_least := h.low.1.trans h.high.1
  nz := h.nz
  small := h.small
  op_bound hx := h.mod_bound hx
  op_diff hj hx := by simpa only [mul_one, house, ordinary] using (h.zero.mod_lip h hj hx)
  lower ht _ hp := h.lower ht hp

lemma casting
    [SpaceHAPI] [DilationAPI] [MoserAPI] [TransferAPI] [Gas.StabilityAPI]
    [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI]
    [ParaAPI] [TorBoxAPI] [Gas.SmoothingAPI] [Gravity.API]
    (hs : Setup c p k K) : Casting c k (house c p k K) where
  enter hd hj := ⟨ambient_of hd, hj⟩
  shell :=
    let ⟨_, he⟩ := envelope hs
    ⟨_, he.outer, fun hε hd hj => ⟨he.inner hε hd, hj⟩⟩
  tier hf hl hj := (Field.fair hf hs hl hj).tier
  layer h := by
    change Field _ _ _ _ _ _ at h
    have hfair := h.fair (s := 20) hs (by linarith [twenty_base])
      (by rw [max_eq_left twenty_base]; exact h.tiny.bound)
    exact {
      linear := (h.tune hs).mono fun ht => ht.modOp_linear _
      regular := (h.tune hs).mono fun ht =>
        ⟨ht.harmony.good, cd_of_mem (mem_dataC.mp ht.mem).2.2 (by decide)⟩
      price8 := hfair.dPrice8
      nominal hv := h.nominal hs hv
    }
  pair {_} hv {d d' j j' _} h h' hd hj l hl i := by
    change Field c p k K d j at h
    change Field c p k K d' j' at h'
    change SqNominal _ (flipCube (page d j i) (page d' j' i)) _
    have e : (fun [UIdx] [CIdx] => flipCube (page d j i) (page d' j' i)) =
        (fun [UIdx] [CIdx] => page (flipCube d d') (flipCube j j') i) := by
      funext _ _
      unfold flipCube
      split <;> rfl
    rw [e]
    refine pages_sqNominal hs ?_ (.of_forall (dim_edge _).le)
      (hl.flip dataC_solid.valid.evValid (h.data hs) (h'.data hs) hd)
      (hl.flip hLoc_valid.evValid h.tiny.bound h'.tiny.bound hj) hv i
    intro v _
    change Field _ _ _ _ (if 0 ∈ v then d else d') (if 0 ∈ v then j else j')
    by_cases hv : Ev (0 ∈ v)
    · exact h.congr (hv.mono fun hv => by simp [hv])
    · exact h'.congr ((ev_not.mpr hv).mono fun hv => by simp [hv])

/-! ## Running the high part -/

variable {W : Theatre}

structure Desk (c : Mode) (k : ℕ) (W : Theatre) (M : Machine) : Prop where
  casting : Casting c k W
  valid : M.cfg.Valid
  hp : Cap.Pipe c.α M.pipe

structure Run (c : Mode) (k : ℕ) (W : Theatre) (M : Machine)
    (d : Hy Data) (j : Hy Tensor) (Δ : Hy Changes) (m : ℕ) (s : ℝ) : Prop
    extends Desk c k W M where
  plays : W.plays d j
  baseline : Primed M.cfg (W.castMap d j) Δ m 20
  primed : Primed M.cfg (W.castMap d j) Δ m s

variable {Δ : Hy Changes} {m : ℕ}

lemma Desk.run
    (h : Desk c k W M) (hf : W.plays d j) (m : ℕ) (s : ℝ) :
    Run c k W M d j 0 m s :=
  let hnom := (h.casting.layer hf).nominal h.valid
  let prim (t : ℝ) : Primed M.cfg (W.castMap d j) 0 m t := ⟨hnom, fun i => (hnom i).tested⟩
  ⟨h, hf, prim 20, prim s⟩

namespace Run
variable (h : Run c k W M d j Δ m s)
include h

lemma layer : Layer c (W.castMap d j) := h.casting.layer h.plays

lemma base : Run c k W M d j Δ m 20 :=
  ⟨h.toDesk, h.plays, h.baseline, h.baseline⟩

variable [DilationAPI]

lemma bounds [GRel R ℬ] (hf : GBound R (forceH c s) f r) :
    GBound R (tilesH (s+1)) (M.tile (W.castMap d j) Δ f) r ∧
    GBound R (tilesH s) (M.terminal (W.castMap d j) Δ f) r :=
  tiles_bounds h.primed.active ((feed_op _ _).gbound ((pour_op h.hp _).gbound hf))

lemma below [GRel R ℬ] (hf : GBound R (forceH c (s-1)) f r) :
    GBound R (tilesH s) (M.tile (W.castMap d j) Δ f) r ∧
    GBound R (tilesH (s-1)) (M.terminal (W.castMap d j) Δ f) r := by
  have H := tiles_bounds h.primed.below ((feed_op _ _).gbound ((pour_op h.hp _).gbound hf))
  rw [sub_add_cancel] at H
  exact H

lemma warped_bound [GRel R ℬ] [ParaAPI] (hf : GBound R (forceH c s) f r) :
    GBound R (tilesH s) (M.warped (W.castMap d j) Δ f) r :=
  (h.primed.bounds ((feed_op _ _).gbound ((pour_op h.hp _).gbound hf))).2

lemma mem (hf : Ev ((forceH c 20).mem f)) :
    Ev ((tilesH 20).mem (M.tile (W.castMap d j) Δ f)) ∧
      Ev ((tilesH 20).mem (M.terminal (W.castMap d j) Δ f)) := by
  have hf' : f ≲g[forceH c 20] (forceH c 20).norm f :=
    ev_fH.iff.mpr ⟨hf, .refl _⟩
  obtain ⟨h1, h2⟩ := h.base.bounds hf'
  exact ⟨h1.mem.mono (tiles_drop (by norm_num)).mem, h2.mem⟩

lemma read (hf : Ev ((forceH c 20).mem f)) :
    Ev (Legible (M.tile (W.castMap d j) Δ f)) :=
  (h.mem hf).1.mono (legible (by norm_num))

lemma raw_bound [GRel R ℬ] (hm : Ev ((forceH c 20).mem f))
    (hf : GBound R (forceH c s) f r) (l : ℕ) :
    GBound R (ctrlH c l s) (M.raw (W.castMap d j) Δ f) r :=
  contribution_gbound h.hp _ _ (h.read hm) (h.bounds hf).1 hf

lemma raw_C [SpaceHAPI] (hm : Ev ((forceH c 20).mem f)) :
    Ev ((ctrlC c 8).mem (M.raw (W.castMap d j) Δ f)) := by
  have hf : f ≲g[forceH c 20] (forceH c 20).norm f :=
    ev_fH.iff.mpr ⟨hm, .refl _⟩
  exact (h.base.raw_bound hm hf 8).mem.mono
    (drop_ctrlH_C (by norm_num) (fun _ => le_rfl)).mem

lemma source_mem (hf : Ev ((forceH c 20).mem f)) :
    Ev ((tilesH 20).mem (feed M.cfg.w (poured M.pipe f))) :=
  hf.mono fun hf => (feed_op _ _).mem ((pour_op h.hp _).mem hf)

lemma cropped (hf : Ev ((forceH c 20).mem f)) :
    Ev (∀ i, Cropped M.cfg.w (M.tile (W.castMap d j) Δ f i)) :=
  ev_forall.mpr fun i =>
    tiles_cropped (by norm_num) (h.baseline.active i) ((h.source_mem hf).mono
      fun ⟨_, hz⟩ => (tilesH_ball.mp hz i).fits)

lemma sew [ParaAPI] (hf : Ev ((forceH c 20).mem f)) :
    Ev (Sew M.pipe M.cfg (W.castMap d j) f (M.tile (W.castMap d j) Δ f)
      (M.terminal (W.castMap d j) Δ f)
      (tweak Δ (M.tile (W.castMap d j) Δ f))) := by
  refine h.baseline.sew (by norm_num) h.layer.regular (h.layer.price8 _) (h.source_mem hf) ?_
  exact hf.mono fun hf => lay_feed_of_mem _ ((hLoc_drop (by norm_num)).mem
    ((pour_op h.hp _).mem hf))

lemma flaw_smul [SpaceHAPI] (hm : Ev ((forceH c 20).mem f)) (v : Hy ℝ) :
    Ev (M.flaw (W.castMap d j) Δ (v • f) = v • M.flaw (W.castMap d j) Δ f) := by
  filter_upwards [h.layer.linear, h.raw_C hm] with _ ht hm
  simp only [Machine.flaw_apply, map_smul, smul_sub, ht.smul _ hm]

end Run

lemma Legible.sub {u v : Tiles} (hu : Legible u) (hv : Legible v) : Legible (u - v) :=
  fun i => (hu i).sub (hv i)

namespace Run
variable [DilationAPI] [ParaAPI]
variable (h : Run c k W M d j Δ m s)
include h

lemma lip {d' : Hy Data} {Δ' : Hy Changes} {b : Hy ℝ}
    (h' : Run c k W M d' j' Δ' m s)
    (hd : d - d' ≲g[dataC c 50001] b) (hj : j - j' ≲g[metricH baseLevel] b)
    (hΔ : Ev (∀ i, Small s b (Δ i - Δ' i)))
    (hm : Ev ((forceH c 20).mem f)) (hf : f ≲g[forceH c (s+1)] r) :
    M.tile (W.castMap d j) Δ f - M.tile (W.castMap d' j') Δ' f ≲g[tilesH (s+1)] (b*r) ∧
    M.warped (W.castMap d j) Δ f - M.warped (W.castMap d' j') Δ' f ≲g[tilesH s] (b*r) ∧
    M.terminal (W.castMap d j) Δ f - M.terminal (W.castMap d' j') Δ' f ≲g[tilesH s] (b*r) ∧
    ∀ l : ℕ, M.raw (W.castMap d j) Δ f - M.raw (W.castMap d' j') Δ' f ≲g[ctrlH c l s] (b*r) := by
  have hxy := h.primed.lip h'.primed
    ((feed_op _ _).gbound ((pour_op h.hp _).gbound hf)) hΔ ?_
  · obtain ⟨hx, hy, he⟩ := hxy
    refine ⟨hx, hy, he, fun l => ?_⟩
    simp only [Machine.raw_apply, ← map_sub, Prod.mk_sub_mk, sub_self]
    exact contribution_gbound h.hp _ _
      (filter_all _ => (¡(h.read hm)).sub ¡(h'.read hm)) hx ev_fH.zero
  exact h.casting.pair h.valid h.plays h'.plays hd hj

lemma lip_flaw [SpaceHAPI] {Δ' : Hy Changes} {b : Hy ℝ}
    (h' : Run c k W M d j Δ' m s)
    (hfai : Tier c k W d j 1 20 (max 20 s))
    (hs : 1/2 ≤ s) (hΔ : Ev (∀ i, Small s b (Δ i - Δ' i)))
    (hm : Ev ((forceH c 20).mem f)) (hf : f ≲g[forceH c (s+1)] r) :
    M.flaw (W.castMap d j) Δ f - M.flaw (W.castMap d j) Δ' f ≲g[forceH c s] (b*r) := by
  obtain ⟨hz, _, he, _⟩ := h.lip h' (by simpa only [sub_self] using dataC_solid.valid.evValid.zero)
    (by simpa only [sub_self] using hLoc_valid.evValid.zero) hΔ hm hf
  have hd := ((h.sew hm).and (h'.sew hm)).mono fun h => h.1.sub h.2
  simp only [sub_self] at hd
  have hx := hfai.lower ⟨hs, le_max_right ..⟩ h.hp hd
    (.of_forall forceH_valid.zero_mem)
    (filter_all _ => tilesH_valid.sub_mem ¡((h.mem hm).1) ¡((h'.mem hm).1))
    ev_fH.zero ev_fH.zero ((tiles_drop (by linarith [min_le_left s 8])).gbound hz)
    (by simpa only [inv_one, mul_one] using (tiles_drop (by linarith)).gbound hz)
  simp only [inv_one, mul_one] at hx
  have hleg : Ev (Legible (M.terminal (W.castMap d j) Δ f - M.terminal (W.castMap d j) Δ' f)) :=
    filter_all _ => legible (s := 20) (by norm_num)
      (tilesH_valid.sub_mem ¡((h.mem hm).2) ¡((h'.mem hm).2))
  refine (ev_fH.add hx ((forceH_iff (f := (_,0))).mpr
    ⟨lay_gbound (mask_ret M.cfg.w) hleg he, .of_forall .zero, (loc_evValid _).zero⟩)).congr ?_
  filter_upwards [h.raw_C hm, h'.raw_C hm, h.layer.linear] with _ h1 h2 ht
  rw [sub_add_cancel, flawed, Machine.flaw_apply, Machine.flaw_apply]
  rw [← contribution_apply]
  have ep (z z' : Tiles) : (z - z', 0) = (z, f) - (z', f) := by simp
  rw [ep, map_sub, ← Machine.raw_apply, ← Machine.raw_apply, ht.sub h1 h2]
  rw [show (lay (ret M.cfg.w)
      (tweak Δ (M.tile (W.castMap d j) Δ f) - tweak Δ' (M.tile (W.castMap d j) Δ' f)), 0) =
      M.surcharge (W.castMap d j) Δ f - M.surcharge (W.castMap d j) Δ' f
      from by simp [Machine.surcharge]]
  abel

end Run

/-! ## Smooth dependence -/

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F} {b : Hy SqBox} {x : Hy (Cu E)}

private lemma box_map {L : E →ₗ[ℝ] F} (h : BoundOp p q L)
    (hx : x ≲g[p.box b] r) : L x ≲g[q.box b] r := by
  obtain ⟨C, _, hb⟩ := h.bound
  exact hx.map_const_factor C (.of_forall fun _ hx => Gauge.box_map hx L (fun _ h => hb h))

private lemma box_drop {p' : Gauge E} (h : Drop p p') (hx : x ≲g[p.box b] r) :
    x ≲g[p'.box b] r :=
  box_map (L := LinearMap.id) (.of_drop h) hx

private lemma box_base (hp : EvValid p) {y : Hy E}
    (hx : x - y ≺₀g[p.box b] 1) (hy : y ≲g[p] r) (hr : 1 ≲[ℬ] r) :
    x ≲g[p.box b] r := by
  exact ((hp.box b).add (hx.bound.trans hr) (hy.const_box hp b)).congr
    (.of_forall (funext fun _ => sub_add_cancel ..))

end

abbrev rawInput (c : Mode) (k : ℕ) (s : ℝ) : Gauge ((Data × Tensor) × Force) :=
  ((dataC c (baseReg c k)).prod (metricH baseLevel)).prod (forceH c s)

lemma rawInput_valid : (rawInput c k s).Valid :=
  (dataC_solid.valid.prod hLoc_valid).prod forceH_valid

lemma Desk.smooth [SpaceHAPI] [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI] [DilationAPI]
    (h : Desk c k (house c p k K) M) (hsetup : Setup c p k K)
    (hd : NearData c p k K d) (hj : j ≺₀g[metricH baseLevel] 1)
    (hs : 20 ≤ s) (n : ℕ) (hf : Ev ((forceH c (s+n)).mem f)) (l : ℕ) :
    Ev ((rawInput c k (s+n)).SmoothNear (ctrlH c l s) n
      (fun x => M.raw (ordinary x.1.1 x.1.2) 0 x.2) ((d,j),f)) := by
  let N : Hy ℝ := 1 + |(forceH c (s+n)).norm f|
  have hN : 1 ≲[ℬ] N := .of_le (.of_forall zero_le_one)
    (.of_forall (le_add_of_nonneg_right (abs_nonneg _)))
  have hF : f ≲g[forceH c (s+n)] N := ev_fH.iff.mpr ⟨hf, .of_abs_le
    (.of_forall ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)))⟩
  have hd' := dataC_solid (c := c) (k := baseReg c k)
  have hdp := (hd'.valid.prod (hLoc_valid (E := G) (n := 4) (s := baseLevel + 1))).evValid
  refine rawInput_valid.evValid.smoothNear ev_cH ?_ N ?_
  · apply GBound.mem
    exact (hdp.prod_iff ev_fH).mpr ⟨(hd'.valid.evValid.prod_iff hLoc_valid.evValid).mpr
      ⟨hd.bound.trans hN, hj.bound.trans hN⟩, hF⟩
  intro b hb y hy
  obtain ⟨hy, yf⟩ := (hdp.box_prod_iff ev_fH).mp hy
  obtain ⟨yd, yj⟩ := (hd'.valid.evValid.box_prod_iff hLoc_valid.evValid).mp hy
  simp only [Prod.fst_sub, Prod.snd_sub] at yd yj yf
  have bd := box_base hd'.valid.evValid yd hd.bound (.refl _)
  have bj := box_base hLoc_valid.evValid yj hj.bound (.refl _)
  have bf := box_base ev_fH yf hF hN
  have hv (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ b.axes)) :
      Field c p k K (vertex v y).1.1 (vertex v y).1.2 := by
    refine ⟨ambient_of (hd.perturb hd' (yd.vertex hv)), ?_⟩
    exact (hLoc_valid.evValid.add (yj.vertex hv) hj).congr (.of_forall (sub_add_cancel ..))
  have hlow : 50001 ≤ baseReg c k := by have := hsetup.le_baseReg; have := baseLevel_eq; omega
  refine box_map (contribution_op h.hp (by linarith) M.cfg.w l)
    ((ev_tH.box_prod_iff ev_fH).mpr ⟨?_, box_drop (forceH_drop (by linarith)) bf⟩)
  exact tiles_box (Y := ordinary y.1.1 y.1.2) hb
    (pages_sqNominal hsetup hv hb (box_drop (dataC_drop hlow) bd) bj h.valid)
    (fun v vv => (hv v vv).nominal hsetup h.valid)
    (box_map (feed_op _ _) (box_map (pour_op h.hp _) bf))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

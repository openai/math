module
public import OAI.NumberTheory.BSD.C04.G.I.Estimates
public import OAI.NumberTheory.BSD.C04.G.S.MaxTailFinite
public import OAI.NumberTheory.BSD.C04.G.A.Main
public import OAI.NumberTheory.BSD.C04.G.B.Recovery
public import OAI.NumberTheory.BSD.C04.X.Search
import OAI.NumberTheory.BSD.C04.X.Tower
import OAI.NumberTheory.BSD.C04.G.P.BinFacts
import OAI.NumberTheory.BSD.C04.G.I.Rich
import OAI.NumberTheory.BSD.C04.Diagonal.High
import OAI.NumberTheory.BSD.C04.B.Complete.Field
import OAI.NumberTheory.ShaFiniteness.Green.Height

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.G.Round

private lemma exists_large (b : GRW) {d : ℕ} (hd : 0 < d) {mu nu : ℝ}
    (hm : 0 < mu) (hm' : mu ≤ 1) (hn : 0 < nu) (hn' : nu ≤ 1)
    (k₀ : ℕ) :
    ∃ r : Round b, k₀ ≤ r.k ∧ r.d = d ∧ r.mu = mu ∧ r.nu = nu := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (1e60) + k₀ + d +
    ((b.D:ℝ) + b.R + b.W + mu⁻¹ + nu⁻¹) ^ (2000:ℝ))
  let n := 2 ^ (k^2)
  let N := n ^ (2*n^2)
  refine ⟨{
    k := k
    n := n
    N := N
    T := N ^ (100*b.D)
    d := d
    mu := mu
    nu := nu
    k_big := by money
    data_small := by money
    mu_bounds := by money
    nu_bounds := by money
    d_bounds := by money
    n_def := rfl
    N_def := rfl
    T_def := rfl
  }, show k₀ ≤ k by money, rfl, rfl, rfl⟩

private lemma tor_le {b : GRW} (r : Round b) : r.tor ≤ r.N ^ (100*b.D + 1) := by
  rw [pow_succ, ← r.T_def]
  money

end OAI.NumberTheory.BSD.C04.G.Round

namespace OAI.NumberTheory.BSD.C04.G
open HeckeWeil.AR ShaFiniteness RankCircuits RankCircuits.EC C02 Filter
open scoped Round Topology

/-! ## Parameters before arithmetics are supplied -/

private def Mark (E : Geo) (K : NF) : Prop :=
  ∃ V ∈ Defined E K.field, 0 < height E V

private lemma mark_eventually {N : Type} {u : Ultrafilter N} {K : N → NF}
    (h : Exhausts u K) (E : Geo) :
    ∀ᶠ n in u.toFilter, Mark E (K n) := by
  obtain ⟨V, hV, hv⟩ := BSD.High.exists_positive E
  obtain ⟨F, _, hF⟩ := exists_defined hV
  filter_upwards [h F] with n hn using ⟨V, Defined.mono hn hF, hv⟩

private lemma Mark.mono {E : Geo} {F K : NF} (h : Mark E F) (hFK : F ≤ K) :
    Mark E K := by
  obtain ⟨V, a, b⟩ := h
  exact ⟨V, Defined.mono hFK a, b⟩

private structure Site (b : GRW) (S : Finset Geo) where
  Fx : NF
  r : Round b
  d : r.d = Fx.deg
  mu' : r.mu = mu b.D
  nu' : r.nu = nu b.D
  K : NF
  le : Fx ≤ K
  complex : IField ≤ K
  R : K.R ≤ r.N
  tors (E) (hE : E ∈ S) : grid r.tor ≤ Defined E K.field
  mark (E) (hE : E ∈ S) : Mark E K

variable {b : GRW} {S : Finset Geo} {E : Geo}

private def Site.game (s : Site b S) (hE : E ∈ S) {c : ℝ} (hc : 0 ≤ c)
    {A B : CA s.K} (p : Pair A B) (z : Probes b A.L) (hz : ProbeLaw E c b A z) :
    Game E b c where
  r := s.r
  K := s.K
  Fx := s.Fx
  Fx_le := s.le
  d_eq := s.d
  mu_eq := s.mu'
  nu_eq := s.nu'
  R_le := s.R
  tor_ok := s.tors E hE
  fallback := (s.mark E hE).choose
  fallback_ok := (s.mark E hE).choose_spec.1
  fallback_pos := (s.mark E hE).choose_spec.2
  fallback_not_grid hm := (s.mark E hE).choose_spec.2.ne' (height_grid E hm)
  unram_aux _ hp := ⟨IField, s.complex, unram_IField hp.ne'⟩
  A := A
  B := B
  lift := p
  probes := z
  C_nonneg := hc
  law := hz

/-- With small Galois field F fixed, choose a sufficiently large round that K can
contain F and all the simultaneous torsion at the new order. -/
private lemma exists_site (b : GRW) (S : Finset Geo) (F : NF)
    (hc : IField ≤ F) (hm : ∀ E ∈ S, Mark E F) (k : ℕ) :
    ∃ s : Site b S, s.Fx = F ∧ k ≤ s.r.k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (large_gridTower S F (100*b.D+1))
  obtain ⟨r, hk, hd, hm', hn'⟩ := Round.exists_large b F.deg_pos
    (mu_pos b.D) (mu_le_one _) (nu_pos b.D) (nu_le_one _) (max k N₀)
  obtain ⟨K, le, R, tor⟩ := hN₀ r.N (by money) r.tor r.tor_pos r.tor_le
  exact ⟨⟨F, r, hd, hm', hn', K, le, hc.trans le, R, tor, fun E hE => (hm E hE).mono le⟩,
    rfl, (le_max_left ..).trans hk⟩

/-- Let the small fields exhaust; take them also to contain high-height
points to use as fallback labels. -/
private lemma exists_sites (b : GRW) (S : Finset Geo) :
    ∃ (N : Type) (ss : N → Site b S) (u : Ultrafilter N),
      Exhausts u (fun n => (ss n).Fx) ∧
      Tendsto (fun n => (ss n).r.k) u.toFilter atTop := by
  obtain ⟨F, l, hc, hf⟩ := exists_exhausting IField
  obtain ⟨i, hi⟩ := (show ∀ᶠ i in l.toFilter, ∀ E ∈ S, Mark E (F i) from
    (eventually_all_finset S).mpr (fun E _ => mark_eventually hf E)).exists
  choose ss hF hk using fun n : NF × ℕ =>
    exists_site b S (F n.1 ⊔ F i) ((hc _).trans le_sup_right)
      (fun E hE => (hi E hE).mono le_sup_right) n.2
  let f : Filter (NF × ℕ) := l.toFilter ×ˢ atTop
  refine ⟨_, ss, Ultrafilter.of f, ?_, ?_⟩
  · intro K _
    apply Ultrafilter.of_le
    filter_upwards [tendsto_fst.eventually (hf K)] with n hn
    rw [hF]
    exact hn.trans (NF.le_def.mp le_sup_left)
  · exact (tendsto_atTop_mono hk tendsto_snd).mono_left (Ultrafilter.of_le f)

/-! ## After arithmetics supplied, for one curve -/

section

variable {N : Type} {c : ℝ} (g : N → Game E b c) (l : Ultrafilter N)

private abbrev I := Σ n, (g n).r.J

private abbrev U : Ultrafilter (I g) := rich l.toFilter (fun n => (g n).r.J)

private lemma tendsto_base : Tendsto Sigma.fst (U g l).toFilter l.toFilter := rich_fst ..

private lemma ev_base {p : N → Prop}
    (h : ∀ᶠ i in (U g l).toFilter, p i.1) :
    ∀ᶠ n in l.toFilter, p n := by
  by_contra h'
  have h'' : ∀ᶠ n in l.toFilter, ¬ p n := Ultrafilter.eventually_not.mpr h'
  obtain ⟨_, hi, hj⟩ := (h.and ((tendsto_base g l).eventually h'')).exists
  exact hj hi

private abbrev H (i : I g) : F (g i.1).A.L → F (g i.1).B.L := (g i.1).H i.2

private abbrev a0 (i : I g) : ℝ := (g i.1).r.a i.2 0

variable (x : N → Finset ℝ)

private def P (z : ℝ) (i : I g) : (g i.1).B.L :=
  (g i.1).join i.2 ((g i.1).r.initialFamily (x i.1)) z

/-- Initial centers depend only on base. One family in each round must
work simultaneously for the scales (for the cheap-height condition). -/
private structure Starts : Prop where
  card (n) : (x n).card = (g n).r.count 0
  sep (n) : ∀ x' ∈ x n, ∀ y ∈ x n, x' ≠ y → 1 ≤ |x'-y|
  low (i : I g) :
    (g i.1).B.ht (P g x 0 i) ≤ ↑(len (P g x 0 i) * ((g i.1).r.k : ℝ)⁻¹ : ℝ)

variable [EstimatesGap]

private lemma exists_starts : ∃ x, Starts g x := by
  choose x h1 h2 h3 using fun n => EstimatesGap.cheap (g n)
    (show 0 < ((g n).r.k : ℝ)⁻¹ by money)
  exact ⟨x, h1, h2, fun i => h3 i.1 i.2⟩

variable {g l x}
variable (hk : Tendsto (fun n => (g n).r.k) l.toFilter atTop) (hx : Starts g x)
include hx

private lemma P_pos (z : ℝ) (i : I g) : 0 < len (P g x z i) :=
  ((g i.1).est i.2).len_pos ((g i.1).initial_good (hx.card i.1)) _

include hk

private lemma good_cuts :
    GoodCuts (U g l) (fun i => (g i.1).B) (fun i => ((g i.1).r.lam i.2)⁻¹) (P g x 0) where
  s_pos i := by money
  len_pos i := P_pos hx _ _
  finite i := ((hx.low i).trans_lt (WithTop.coe_lt_top _)).ne
  small := by
    have h : Tendsto (fun i : I g => (↑(((g i.1).r.k:ℝ)⁻¹) : WithTop ℝ))
        (U g l).toFilter (𝓝 0) :=
      (WithTop.continuous_coe.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (hk.comp (tendsto_base g l))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · intro i
      exact WT.mul_nonneg (by money [P_pos hx 0 i]) ((g i.1).B.arith.nonneg _)
    · intro i
      have hp := P_pos hx 0 i
      refine (WT.mul_le (by money) (hx.low i)).trans ?_
      rw [← WithTop.coe_mul, WithTop.coe_le_coe]
      money

private lemma neg_tail (z : ℝ) :
    NegTail (L := fun n => (g n).A.L) (U g l) Sigma.fst (H g) (P g x z) (a0 g) := by
  intro a b' hab ε hε
  let k₀ := max (max (-a) b') (max (Real.exp |z|) ε⁻¹)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp
    (hk.comp (tendsto_base g l))).eventually (eventually_ge_atTop k₀)]
    with i hi f hf
  change k₀ ≤ (g i.1).r.k at hi
  refine (((g i.1).est i.2).negative ((g i.1).initial_good (hx.card i.1))
    (by money) (hf.mono (by money) (by money)) hf.1).trans ?_
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by money) ((g i.1).r.a_pos ..).le

/-! ## Lower bound from finite search -/

variable [MaxTailFinite]

omit [EstimatesGap] in
/-- Given base-indexed tests, outside a small-probability set
of scale choices, the finite error is small. This works for *each*
pair of tests with the same ultrafilter and the same cuts; no
countability assumption or uniformity over the pairs is needed. -/
private lemma max_tail (z : ℝ) :
    MaxTail (L := fun n => (g n).A.L) (U g l) Sigma.fst (H g) (P g x z) (a0 g) z := by
  intro f f' B hB hcap ε hε
  have hl : ∀ᶠ n in l.toFilter, InCap (-B) B (f n) ∧ InCap (-B) B (f' n) :=
    ev_base g l hcap
  let δ := ε / (Real.exp (-z) * (2*B))
  apply rich_ev _ _ (show 0 < δ by money)
  intro η hη
  let k₀ := max (max B (Real.exp |z|)) ((2/η)^(100:ℕ))
  filter_upwards [hl, (tendsto_natCast_atTop_atTop.comp hk).eventually
    (eventually_ge_atTop k₀)] with n hn hkn
  change k₀ ≤ (g n).r.k at hkn
  obtain ⟨err, he, hav, hall⟩ := MaxTailFinite.bound (g n) (hx.card n) (hx.sep n)
    (z := z) (by money) hB (by money) hn.1 hn.2
  refine ⟨err, he, hav.trans_lt (by money), ?_⟩
  intro j hj
  refine le_trans ?_ (hall j)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ((g n).r.a_pos j 0).le
  rw [mul_sub _ _ (2*B*err j)]
  exact sub_le_sub_left (by money) _

/-! ## Force propagation and recover -/

variable [ReverseMain] [RecoveryGap]

private lemma restriction_ok (he : Exhausts l (fun n => (g n).Fx)) :
    RestrictionOK (L := fun n => (g n).A.L) (U g l) Sigma.fst (H g) (P g x 0)
      (Specified (Filter.map Sigma.fst (U g l).toFilter)
        (fun n (a : ProbeGen E b) => (g n).probes.eval a)) := by
  have hmax := max_tail hk hx
  have ht : ∀ᶠ i in (U g l).toFilter, total (g i.1).A.L = 1 :=
    .of_forall (fun i => (g i.1).lift.rank_left)
  have hh := hk.comp (tendsto_base g l)
  have he' : Exhausts (U g l) (fun i => (g i.1).Fx) :=
    fun K _ => (tendsto_base g l).eventually (he K)
  obtain ⟨hratio, hrev⟩ := ReverseMain.run (U g l) (fun i => g i.1) (fun i => i.2)
    (fun i => x i.1) he' hh (.of_forall (fun i => hx.card i.1))
    (fun z => (hmax z).lower ht)
  let d : RecoveryRun E b c N (I g) := {
    u := U g l
    π := Sigma.fst
    g := g
    H := H g
    C := P g x
    r := a0 g
    free := ⟨_, hh⟩
    exhaust K := (he' K.field).mono fun i hi => (NF.le_def.mpr hi).trans (g i.1).Fx_le
    low z := {
      tot := ht
      lift := .of_forall (fun i => ((g i.1).est i.2).isLift)
      pos := .of_forall (fun i => (g i.1).r.a_pos ..)
      ratio := hratio z
      neg := neg_tail hk hx z
      max := hmax z
    }
    reverse := hrev
  }
  exact RecoveryGap.OK d 0

end

/-! ## Search -/

public theorem search [EstimatesGap] [MaxTailFinite] [ReverseMain] [RecoveryGap] : Search where
  run b S := by
    obtain ⟨N, ss, l, he, hk⟩ := exists_sites b S
    let J := fun n => (ss n).r.J
    let r : SearchRun := {
      N := N
      I := Sigma J
      π := Sigma.fst
      u := rich l.toFilter J
      K n := (ss n).K
      s i := ((ss i.1).r.lam i.2)⁻¹
      pos i := by money
      exhausts := fun K _ =>
        ((rich_fst l.toFilter J).eventually (he K)).mono
          (fun i hi => hi.trans (NF.le_def.mp (ss i.1).le))
    }
    refine ⟨r, ?_⟩
    intro E hE c hc A B p z hz
    let g : N → Game E b c :=
      fun n => (ss n).game hE hc (p n) (z n) (hz n)
    obtain ⟨x, hx⟩ := exists_starts g
    exact ⟨P g x 0, good_cuts (g := g) hk hx, restriction_ok (g := g) hk hx he⟩

end OAI.NumberTheory.BSD.C04.G

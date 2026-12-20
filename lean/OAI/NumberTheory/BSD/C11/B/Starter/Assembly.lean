module

public import OAI.NumberTheory.BSD.C11.B.Starter.Spec
public import OAI.NumberTheory.BSD.C11.B.Correction
public import OAI.NumberTheory.BSD.C11.B.Initial.Entry
public import OAI.NumberTheory.BSD.C11.E.Grid.Transfer
public import OAI.NumberTheory.BSD.C11.E.Grid.Spectator
public import OAI.NumberTheory.BSD.MRP.Parity.Flags

import OAI.NumberTheory.BSD.C11.B.Starter.Pencil
import OAI.NumberTheory.BSD.C11.B.Starter.Signs
import OAI.NumberTheory.BSD.C05.Flags.SectorTransfer
import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Law.Square
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C10.Scan.Blocks
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C05.Sep.Transfer
import OAI.NumberTheory.BSD.MRP.Catalyst.Ultra
import OAI.NumberTheory.BSD.Cat.Ultra.Mk

/-!
# Starting from variation

* Trace upper bound, via testing signs on either side and splitting
the law as a sum of row laws at those probes.
* Installing the grid, feeding spectator-only stability to the
pencil lemma.
* A single-pair letter and its variance bound. Use for correction.
* Assembly, fixing a working stage and transporting separation
data to that stage.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Starter

open C10 ShaFiniteness HeckeWeil.AR
open scoped Quaternion Matrix.Norms.Frobenius

/-! ## Horizontal upper bound -/

lemma sign_growth {T : Table} {L M : Type*} [RankLat L] [RankLat M]
    {D : QDegree T.Ax L} {d : Degree M} {e : L → M}
    {side} {x : QCol T.Ax} (hx : Signs side x)
    (he : Embed 1 e) (hd : d.Closed) (match_ : Matches e (D.probe x) d)
    (q : QHerm Bool)
    (top : D.d ⊤ = 0)
    (b : Blocks L T.Row)
    (reg : ∀ r, D.reg (b.block r))
    (row : ∀ r, D.d (b.block r) =
      T.sched.wt.weight r • (T.sched.mu q r - T.sched.center q))
    {η : ℝ} (hη : 0 ≤ η)
    (variance : ∀ r,
      (d.lawOn (e (b.block r))).Sq ∧
      (d.lawOn (e (b.block r))).second ≤ T.sched.wt.weight r * η * ∑ i, ‖x i ()‖ ^ 4) :
    (D.probe x).Growth √(η * T.count) := by
  let bp := b.viaEmbed he
  have zero (r) : d.d (bp.block r) = 0 := by
    change d.d (e (b.block r)) = _
    rw [(match_ _ (reg r)).2, QDegree.d_probe, row, QHerm.eval_smul,
      hx.centered, mul_zero]
  have splits : d.SplitsBlocks bp :=
    ⟨fun r => (match_ _ (reg r)).1, by
      simp_rw [zero, Finset.sum_const_zero]
      simpa [he.top, top] using (match_ _ D.reg_top).2⟩
  have sum_eq : d.law = ∑ r, d.lawOn (bp.block r) := by
    apply Degree.law_eq_of_call
    funext t
    rw [splits.call_eq_sum t, Law.call_sum]
    exact Finset.sum_congr rfl fun i _ => congrFun (hd.call_lawOn (splits.reg i)) t
  have sq (r) : (d.lawOn (bp.block r)).Sq := (variance r).1
  have sq' : d.law.Sq := by rw [sum_eq, Law.sq_sum]; exact fun _ _ => sq _
  have le : d.law.second ≤ η * T.count := by
    rw [sum_eq, Law.second_sum (fun _ _ => sq _)]
    refine (Finset.sum_le_sum (fun r _ => (variance r).2)).trans ?_
    simp_rw [hx.fourth, mul_assoc]
    simpa only [← smul_eq_mul, ← T.sched.wt.avg_univ, StrongArtin.Marked.Law.avg_const]
      using mul_le_mul_of_nonneg_left T.card_le hη
  have map : (D.probe x).GradeMap d e :=
    ⟨he.toGrade, fun hr => (match_ _ hr).1, fun hr => (match_ _ hr).2.ge,
      (he.top ▸ (match_ _ D.reg_top).2)⟩
  intro J hJ
  have fin := hd.finite_iff.mpr sq'
  rw [fin.second_law] at le
  have le' := (mul_le_mul_of_nonneg_left (map.energy_le fin) zero_le_two).trans le
  exact ((map.finite fin).growth J hJ).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le') (size_nonneg _))

lemma trace_upper {T : Table} {L : Type*} [RankLat L] {D : QDegree T.Ax L}
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 40 * √η ≤ ε)
    (growth : ∀ side x, Signs side x → (D.probe x).Growth √(η * T.count))
    {q : QHerm Bool} (amp : 1/40 ≤ Table.amplitude q)
    (J : F L) (simple : Simple J) (reg : ∀ t, D.reg (cut J t)) :
    T.htrace q D J ≤ ε * size J := by
  have h := trace_le_of_signs D simple
    (fun side x hx => growth side x hx J ⟨simple, reg⟩)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [T.scale_sq, Real.sqrt_mul hη, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (size_nonneg _)
  apply le_trans _ hε
  cash only [amp, T.count_pos]

open Stage Stage.Obj
section preparation
variable {N M : Stage}

/-! ## Single pair -/

section

def solo (N : Stage) [N.Tensor] : Letter N Unit Unit :=
  ⟨.single Unit, fun _ => N.unit⟩

variable [N.Tensor]

lemma solo_wt : (solo N).wt.weight () = 1 := by
  simpa using ((solo N).wt.avg_univ (fun _ => (1 : ℝ))).symm

lemma solo_good [N.TensorVol] : (solo N).Good := by
  have w : (solo N).weight = 1 := by simp [Letter.weight, solo]
  exact ⟨by rw [w]; exact zero_lt_one, fun _ => by
    rw [w, solo_wt, mul_one]
    exact TensorVol.vol_unit⟩

variable [N.Full] [M.Full] [M.Tensor] [M.TensorVol]

lemma solo_variance
    {s : Sites N} {b : Unit → M.Obj} {g : M.Obj}
    {p : Play s (solo N) b g} {P : Patch} {a η : ℝ}
    (hp : p.Good P a η) (hη : 0 ≤ η) (x : QCol (Unit × Bool)) :
    (p.A.bLaw (.one ..) x ⊥ ⊤).second ≤ 2 * η * ‖x‖ ^ 4 := by
  have m : ((solo N).schedule.mu P.q () - (solo N).schedule.center P.q).eval x = 0 := by
    simp [Schedule.center, solo]
  have sec : Play.sector b g () = ⊤ :=
    eq_of_len_eq le_top (by rw [hp.len_sector, solo_wt]; exact hp.vol.symm)
  have h := hp.variance () x
  rw [m, neg_zero, Law.shift, Law.dirac_zero, mul_one, Play.law, sec, solo_wt, one_mul] at h
  apply h.trans
  rw [mul_comm 2 η, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hη
  exact (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.norm_apply_le_frobenius x i ()) 4)).trans (by simp)

end

/-! ## Making the kit -/

/-- The error budget: choose variation tolerance η to achieve
the pre-pencil accuracy δ. -/
structure Budget (δ η : ℝ) : Prop where
  pos : 0 < η
  debit : 10 ^ 9 * η ≤ δ
  trace : 40 * √η ≤ δ

lemma budget {δ : ℝ} (hd : 0 < δ) : ∃ η, Budget δ η := by
  refine ⟨min (δ / 10 ^ 9) ((δ / 40)^2), by positivity, ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ (by norm_num)]
    exact min_le_left ..
  · rw [mul_comm, ← le_div_iff₀ (by norm_num)]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right ..⟩)

variable [N.Full] [N.Tensor] [M.Full] [M.Tensor]
  {s : Sites N} {T : Table} {c : T.Row → N.Obj}
  {b : T.Row → M.Obj} {g : M.Obj}

section
variable (p : Play s (T.letter c) b g)
  (u : PowGrid (M.pi b ⊗ₒ g) T.Ax T.Both T.Row)
  (P : Patch) (a η : ℝ)

/-- The corrected slate. -/
abbrev corrected : Slate (M.pi b ⊗ₒ g) T.Ax :=
  p.A.additive (T.sched.correct a (10 ^ 9 * η) P.q)

def kit (n : ℕ) : Kit M where
  tab := T
  X := M.pi b ⊗ₒ g
  slate := corrected p P a η
  grid := u
  lanes := fun r => b r ⊗ₒ g
  split := piTens b g
  q := P.q
  debit := 10 ^ 9 * η
  n := n

end

variable {p : Play s (T.letter c) b g}
  {u : PowGrid (M.pi b ⊗ₒ g) T.Ax T.Both T.Row}
  {P : Patch} {a η : ℝ}

lemma amplitude (h : P.Ready a η) : a / 40 ≤ Table.amplitude P.q := by
  -- as in C10.Pair.Matrix
  apply h.offdiag.trans
  simpa [Quaternion.inner_def, Table.amplitude] using real_inner_le_norm (P.q false true) 1

lemma amplitude' (h : P.Ready a η) (ha : 1 ≤ a) : 1 / 40 ≤ Table.amplitude P.q :=
  (div_le_div_of_nonneg_right ha (by norm_num)).trans (amplitude h)

lemma sector
    (proj : ∀ I, u.one.proj I = maskHom b I ⊗ₕ g.id) (r : T.Row) :
    u.one.sector {r} = Play.sector b g r := by
  rw [BSD.C11.D.Display.sector, proj, Hom.range_tens, Play.sector, Hom.range_id, sectors_block]

variable [M.TensorVol] [M.TensorFlat] {β : Set.Ioc (0 : ℝ) 1}

lemma growth
    (hη : 0 ≤ η) (hp : p.Good P a η)
    (hb : (corrected p P a η).Blue β)
    (proj : ∀ I, u.one.proj I = maskHom b I ⊗ₕ g.id)
    {side} {x : QCol T.Ax} (hx : Signs side x) :
    (p.degree.probe x).Growth √(η * T.count) := by
  obtain ⟨L, _, e, d, he, hd, match_, _, model⟩ := hb.law_spec.model (.one ..) x
  have block (r) : u.one.blocks.block r = Play.sector b g r := sector proj r
  refine sign_growth hx he hd match_ P.q (hb.top _ _) u.one.blocks
    (fun r => (block r).symm ▸ hp.reg_sector r)
    (fun r => (block r).symm ▸ hp.d_sector r) hη ?_
  intro r
  have eq : p.law r x = d.lawOn (e (Play.sector b g r)) :=
    (model _ _ p.degree.reg_bot (hp.reg_sector r) bot_le).trans
      (by rw [he.bot, Degree.lawBetween_bot])
  have var := hp.variance r x
  rw [hx.centered, neg_zero, Law.shift, Law.dirac_zero, mul_one] at var
  rw [block, ← eq]
  exact ⟨hp.law_sq .., var⟩

variable {n : ℕ} {σ : M.KLin Kalg} {K δ : ℝ}
  (ent : T.Enter s c n K δ) (hn : 0 < n)
  (ha : 1 ≤ a) (budget : Budget δ η) (ready : P.Ready a η)
  (hp : p.Good P a η)
  (hb : (corrected p P a η).Blue β)
  (hc : u.Coherent) (hi : u.Integral p.A.toScript) (hs : u.one.scal = σ.toScalars)
include ent hn ha budget ready hp hb hc hi hs

set_option backward.isDefEq.respectTransparency false in
lemma kit_good
    (proj : ∀ I, u.one.proj I = maskHom b I ⊗ₕ g.id) :
    (kit p u P a η n).Good σ a β δ where
  eps := T.loss_nonneg.trans ent.loss
  n_pos := hn
  loss := ent.loss
  amp := amplitude ready
  debit := ⟨mul_nonneg (by norm_num) budget.pos.le, budget.debit⟩
  blue := hb
  euler_eq := p.A.e_additive_one _
  coherent := hc
  integral := hi
  scal := hs
  vol r := by
    change (b _ ⊗ₒ g).vol = _
    rw [TensorVol.vol_tens, hp.vol_g, mul_one]
    exact hp.vol_b r
  mask I := by
    change (piTens b g).hom ∘ₒ u.one.proj I = _
    rw [proj]
    exact piTens_maskHom ..
  lane_reg r := (sector proj r).symm ▸ hp.reg_sector r
  lane_degree r := (sector proj r).symm ▸ hp.d_sector r
  htrace_upper := trace_upper budget.pos.le budget.trace
    (fun _ _ => growth budget.pos.le hp hb proj) (amplitude' ready ha) _

/-! ## Complete with the Seed and pencil -/

/-- From a variation play for the chosen table to an initial,
without replacing the corrected slate by any other.
We accept an arbitrary Store to keep track of this. -/
lemma make [M.Rational] {ε : ℝ} {n₀ : ℕ}
    (lay : u.Layered)
    (perm : Permit K ε δ n₀) (large : n₀ ≤ n)
    {S : Store M} (hS : S.has (corrected p P a η)) :
    ∃ i : Initial M, i.Good σ a β (post K) ε ∧ i.n = n ∧ S.has i.slate := by
  have hk := kit_good ent hn ha budget ready hp hb hc hi hs lay.proj
  obtain ⟨F, seed, stable⟩ := ent.seed hp.vol_g hk.h_top hp.estimates (amplitude' ready ha)
  have sh (t z) : (u.one.shift z).Stable (cut F t) := by
    obtain ⟨f, hf⟩ := lay.shift z
    rw [hf]
    exact stable t f
  have rh (t e) (he : D.Common e) : (u.one.ρ e).Stable (cut F t) := by
    obtain ⟨a, rfl⟩ := he
    obtain ⟨f, hf⟩ := lay.rho a
    rw [hf]
    exact stable t f
  obtain ⟨d, Y, h⟩ := perm.run hk large seed sh rh
  exact ⟨_, h, rfl, hS⟩

end preparation

/-! ## The working limit -/
open Filter
section working

lemma ind_free : UFree indFilter :=
  ⟨Prod.fst, tendsto_atTop.mpr fun n => eventually_indFilter.mpr
    ((eventually_ge_atTop n).filter_mono free_le |>.mono fun _ h => .of_forall fun _ => h)⟩

variable {C N : Stage}
  {P : Transport (fun _ : Ind => C) N} [P.Exact]
  (hu : P.Ultra indFilter)

include hu

lemma adm_constant_vol {X : Ind → C.Obj} {r : ℝ} (h : ∀ i, (X i).vol = r) :
    P.adm X :=
  hu.adm ⟨r, .of_forall fun i => by simp [h]⟩

lemma transfer_rich [Sep.Separation] [N.Full] [N.Rational] [C.Rational]
    (h : Sep.Admissible C) : Sep.Rich N := by
  obtain ⟨s, hg⟩ := h
  exact Sep.Separation.rich
    ⟨s, Sep.Good.transport hu.toLimit (fun _ => adm_constant_vol hu) (fun _ => hg)⟩

variable (hv : ∀ r : ℝ, 0 < r → ∃ X : C.Obj, X.vol = r)
include hv

lemma transfer_vol (r : ℝ) (hr : 0 < r) : ∃ X : N.Obj, X.vol = r := by
  obtain ⟨X, hX⟩ := hv r hr
  have h := hu.tendsto_vol (P.root (adm_constant_vol hu (X := fun _ => X) (fun _ => hX)))
  exact ⟨_, tendsto_nhds_unique h (by simp only [Pi.one_apply, one_mul, hX]; exact tendsto_const_nhds)⟩

variable [C.Tensor] [C.TensorFlat] [C.TensorVol] [N.Tensor] [N.TensorFlat] [N.TensorVol]
  [P.Monoidal]

attribute [local instance] ind_free

lemma transfer_catalyst : MRP.Catalyst N := by
  apply MRP.Catalyst.of_ultra hu
  obtain ⟨X, hX⟩ := transfer_vol hu hv (1/2) (by norm_num)
  exact ⟨X, by rw [hX]; norm_num⟩

lemma transfer_spectators [PowGrid.SpectatorAPI] [C.Full]
    {k : C.KLin Kalg} {k' : N.KLin Kalg}
    (lin : P.Linear (fun _ => k.toScalars) k'.toScalars) :
    PowGrid.HasSpectators k'.toScalars :=
  PowGrid.SpectatorAPI.has P hu UFree.exists_tendsto k k'.toScalars lin.rel_scalar hv

end working

attribute [local instance] ind_free

/-! ## Runs -/

def realStore {G : PhaseGroup} (D : Deck G) {I : Type} (E : D.Shop I)
    (β : Set.Ioc (0 : ℝ) 1) : Store E.M where
  has S := S.toScript.Spect ∧ Twins.Available E β S

variable {G : PhaseGroup} {D : Deck G} {story : D.Story}
  {β : Set.Ioc (0 : ℝ) 1}

section
variable [Correction]
  {N : Stage} [N.Full] [N.Tensor] {k : N.KLin Kalg}
  {s : Sites N} {g : N.Obj} {P : Patch} {a η : ℝ}

lemma pin (r : Run story k s (solo N) g P a η)
    (hb : β.val = a⁻¹) (hη : 0 ≤ η) (hp : P.Ready a η) : P.Pin a η :=
  Correction.pin r.warps r.good.vol r.nice r.good.width hb r.good.dual hη
    hp.toClose (solo_variance r.good hη)

variable {T : Table} {c : T.Row → N.Obj}
  (r : Run story k s (T.letter c) g P a η)

lemma correct (hb : β.val = a⁻¹) (q : P.Pin a η) :
    (corrected r.p P a η).Blue β ∧ (realStore D r.E β).has (corrected r.p P a η) := by
  obtain ⟨blue, bridge⟩ := Correction.correct r.warps r.good.vol r.nice
    r.good.width hb r.good.dual q
  refine ⟨blue, r.spect, r.T, r.twin, r.claims, ?_⟩
  constructor
  · exact fun w s f x z => bridge w s _ _ _ (r.check.unary w s f x z)
  · exact fun w v s f x z f' x' z' => bridge _ s _ _ _ (r.check.binary w v s f x z f' x' z')

lemma run [PowGrid.TransferAPI] [N.TensorFlat] [N.TensorVol]
    {K δ ε : ℝ} {n n₀ : ℕ}
    (perm : Permit K ε δ n₀) (budget : Budget δ η)
    (ha : 1 ≤ a) (hb : β.val = a⁻¹) (hp : P.Ready a η) (q : P.Pin a η)
    (ent : T.Enter s c n K δ) (hn : 0 < n) (large : n₀ ≤ n)
    {t : PowGrid g T.Ax T.Both Unit}
    (ht : t.Coherent) (hs : t.one.scal = k.toScalars) :
    ∃ i : Initial r.E.M, i.Good r.E.kM a β (post K) ε ∧ i.n = n ∧
      (realStore D r.E β).has i.slate := by
  obtain ⟨blue, real⟩ := correct r hb q
  obtain ⟨u, coh, int, scal, lay⟩ := PowGrid.TransferAPI.get
    (r.F.root g) ht r.E.kM (by rw [hs]; exact r.linear) r.warps
    r.good.integral_mask r.honors
  exact make ent hn ha budget hp r.good blue coh int scal lay perm large real

end

/-! ## Choice of letters and series -/

variable [BSD.C11.D.AtlasGap] [BSD.C11.D.PencilGap] [MRP.Parity.Estimate] [Entry]
  [PowGrid.TransferAPI] [Correction]

lemma one
    {a : ℕ} (ha : 0 < a) (hb : β.val = (a : ℝ)⁻¹)
    (v : Available story a)
    {N : Stage} [N.Full] [N.Bounded] [N.Tensor] [N.TensorFlat] [N.TensorVol]
    [N.Rational] [MRP.Catalyst N] {k : N.KLin Kalg}
    {P : Transport (fun _ : Ind => story.M) N} [P.Exact] [P.Monoidal]
    (hu : P.Ultra indFilter)
    (hl : P.Linear (fun _ => story.kM.toScalars) k.toScalars)
    (rich : Sep.Rich N)
    (spec : PowGrid.HasSpectators k.toScalars) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
      ∃ (I : Type) (E : D.Shop I) (i : Initial E.M),
        i.Good E.kM a β K ε ∧ m ≤ i.n ∧
        Nonempty (E.Flashback story) ∧ (realStore D E β).has i.slate := by
  obtain ⟨K, hK, choose⟩ := Entry.get rich
  refine ⟨post K, hK.trans (le_post hK), fun ε he m => ?_⟩
  obtain ⟨δ, hδ, n₀, perm⟩ := permit hK he
  obtain ⟨η, budget⟩ := budget hδ
  obtain ⟨s, P', hs, hp, go⟩ := v N k P hu hl η budget.pos
  -- Calibrate in the single-pair run; only P'.Pin is passed to the main run.
  have q : P'.Pin a η := by
    obtain ⟨r⟩ := go Unit Unit (solo N) solo_good N.unit TensorVol.vol_unit
    exact pin r hb budget.pos.le hp
  obtain ⟨n, hn, T, c, ent⟩ := choose s hs δ hδ (max (max n₀ m) 1)
  obtain ⟨⟨large, nm⟩, pos⟩ := And.imp_left max_le_iff.mp (max_le_iff.mp hn)
  obtain ⟨g, t, hg, ht, scal⟩ := spec T.Ax T.Both
  obtain ⟨r⟩ := go _ _ (T.letter c) ent.good g hg
  have ha' : 1 ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  obtain ⟨i, hi, n_eq, real⟩ := run r perm budget ha' hb hp q ent pos large ht scal
  exact ⟨_, _, i, hi, nm.trans_eq n_eq.symm, r.flashback, real⟩

public theorem start [Sep.Separation] [PowGrid.SpectatorAPI] : Start where
  obtain story a ha sep v β hb := by
    obtain ⟨N, _full, _bounded, _tensor, _flat, _vol, k, P, _exact, _mono, hu, hl⟩ :=
      Transport.exists_ultra_linear (fun _ => story.M) indFilter (fun _ => story.kM)
    let : N.Rational := ⟨⟨k.toScalars.restrict (algebraMap ℚ Kalg)⟩⟩
    let := transfer_catalyst hu story.all_vol

    obtain ⟨K, hK, supply⟩ := one ha hb v hu hl (transfer_rich hu sep)
      (transfer_spectators hu story.all_vol hl)
    choose I E i h using fun m => supply (1 / ((m : ℕ) + 1 : ℝ)) (by positivity) m
    exact ⟨I, E, ⟨i, K, _⟩, {
      a := Nat.one_le_cast.mpr ha
      beta := hb
      bound := hK
      stage m := (h m).1
      tendsto_err := tendsto_one_div_add_atTop_nhds_zero_nat
      tendsto_n := tendsto_atTop_mono (fun m => (h m).2.1) tendsto_id
    }, fun m => (h m).2.2⟩

end OAI.NumberTheory.BSD.C11.Starter

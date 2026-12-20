module
public import OAI.NumberTheory.BSD.RADCOM.C14.SimultaneousReturns
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Exit
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Resonance
import OAI.NumberTheory.BSD.RADCOM.C14.Pad.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Mix Sheet OAI.NumberTheory.ShaFiniteness Filter OAI.NumberTheory.HeckeWeil.AR

/-! ## Parameter bounds -/

private def η : ℝ := 1e-21 / 4

private def τ (p : Param) : ℝ := 1e30 / p.L

private def err (p : Param) : ℝ := 44 / p.T + 130 * τ p + 1 / p.L

private theorem err_vanish : Tendsto err large (nhds 0) := by
  have h : Tendsto τ large (nhds 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_L
  have i : Tendsto (fun p : Param => 44 / p.T) large (nhds 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_T
  have j : Tendsto (fun p : Param => 1 / p.L) large (nhds 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_L
  unfold err
  simpa only [mul_zero, add_zero] using (i.add (h.const_mul 130)).add j

private theorem eventually_large (o : Optics) : ∀ᶠ p in large, o.Large p := by
  filter_upwards [Param.tendsto_X.eventually
    (eventually_ge_atTop (8 * (o.ω : ℝ) * (o.m : ℝ)^2))] with p hp
  constructor
  · have d : p.X * p.d ≤ (p.A0 : ℝ) := by money
    have h := (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg p.d)).trans d
    exact_mod_cast h
  · unfold thin
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    money
  · unfold thin
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    money

private theorem eventually_digit (o : Optics) (B : ℕ) [NeZero B] :
    ∀ᶠ p : Param in large, ∀ i : o.Arm, ∀ a : ZMod B,
      |(((a.val : ℤ) * o.ray i : ℤ) : ℝ)| ≤ Real.sqrt p.P := by
  filter_upwards [Param.tendsto_P.eventually (eventually_ge_atTop ((B * (o.n : ℝ)) ^ 2))]
    with p hp i a
  refine le_trans ?_ (Real.le_sqrt_of_sq_le hp)
  have h : |(a.val : ℤ) * o.ray i| ≤ (B : ℤ) * o.n := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a.val)]
    exact mul_le_mul (by exact_mod_cast (ZMod.val_lt a).le) (o.ray_le i) (abs_nonneg _) (by positivity)
  exact_mod_cast h

/-! ## Center choice

Can choose input centers after outer parameter and arbitrarily
large: `Stage.Ranges` works for all `t`. -/

private theorem binary {d : ℕ} (e : Fin d → ℤ) (digit : ∀ j, |e j| ≤ 1)
    (van : ∑ j : Fin d, e j * 2 ^ j.val = 0) : e = 0 := by
  induction d with
  | zero => ext j; exact Fin.elim0 j
  | succ d ih =>
    rw [Fin.sum_univ_succ] at van
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      ← mul_assoc, ← Finset.sum_mul] at van
    have z : e 0 = 0 := by
      have := abs_le.mp (digit 0)
      omega
    have q : (fun j : Fin d => e j.succ) = 0 :=
      ih _ (fun j => digit _) (by rw [z, zero_add] at van; exact (mul_eq_zero.mp van).resolve_right (by decide))
    ext j
    refine Fin.cases z ?_ j
    exact fun i => congrFun q i

private theorem far (o : Optics) (p : Param) (D : ℝ) :
    ∃ t : Fin p.d → ℚ, ∀ e : Fin p.d → ℤ, IsEdge e →
      ∃ c : ℤ, o.tune e t = c ∧ D < (c : ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max D 1)
  refine ⟨fun j => 2 ^ j.val * N, fun e he => ?_⟩
  let k : ℤ := o.m * ∑ j : Fin p.d, e j * 2 ^ j.val
  refine ⟨k * N, ?_, ?_⟩
  · simp only [Optics.tune, k, Int.cast_mul, Int.cast_sum,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ← mul_assoc,
      ← Finset.sum_mul]
  · have hk : 1 ≤ |k| := Int.one_le_abs (mul_ne_zero o.m_pos.ne'
      (fun h => he.2 (binary _ he.1 h)))
    have hp : (N : ℝ) ≤ |((k * N : ℤ) : ℝ)| := by
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ) by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk)
    rw [← sq_abs]
    obtain ⟨h,h'⟩ := max_lt_iff.mp hN
    exact (h.trans_le hp).trans_le (le_self_pow₀ (h'.le.trans hp) (by decide))

private theorem crews {a : ℕ} (last : Post a) (d : ℕ) :
    ∃ k : Fin d → Post a, Translation.PostsOK k last.lane.1 ∧
      ∀ j, last.Apart (k j) := by
  refine ⟨fun j =>
    ⟨last.idx + j.val + 1, last.lane.1, last.lane.2 + j.val + 1⟩, ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro i j n
    simp [Post.apart_iff]
    omega
  · intro j
    rw [Post.apart_iff]
    refine ⟨?_, ?_⟩
    · change last.idx ≠ last.idx + j.val + 1
      omega
    · intro h
      have : last.lane.2 = last.lane.2 + j.val + 1 := congrArg Prod.snd h
      omega

/-! ## Motions and contrast -/

section

variable {W : Coh} [W.Metric] {p : Param} {G : Type} [AddCommGroup G] (g : Gadget W p G)
variable {B : ℕ} (b : g.book.Enc (ZMod B))

private def motion : Motion W G where
  B := b.box * g.sep
  X := g.probe b

variable [W.Strict] [W.TensorCompat] [BackAPI]

private theorem motion_good [Coh.Book.EncAPI]
    (sep : W.Register g.sep) (reg : W.Regular g.sep g.X) :
    (motion g b).Good := by
  let f (d : G) (i : ZMod B) := (i.val : ℤ) • d
  have r := b.register.mul sep
  refine ⟨r, ?_, ?_⟩
  · intro d
    change W.Regular (b.box * g.sep) _
    exact (b.register.bundle.regular_full.mul reg).map r.bundle
      (f := g.toPad.move b (f d)) (by wt)
  · intro d
    refine ⟨g.toPad.move b (f d), ?_, by wt, ?_⟩
    · change _ :ₒ (b.box * g.sep).back ⟶ (b.box * g.sep).back
      wt
    · intro h
      change (g.shift b (f d)).map ((g.shift b (f h)).map _) =
        (g.shift b (f (d+h))).map _
      rwₒ [← Arr.map_comp, ← Pad.shift_add]
      simp [f, smul_add]

end

private theorem visible {L : Type*} [ValLat L] {G : Type*}
    (Y : G → L) (g h : G) (F : L) {m θ : ℝ}
    (hf : len F ≤ m * (θ + 1e-21/2))
    (gain : m * (θ + 1e-21) ≤ len (Y g ⊔ Y h)) :
    ∃ u, η * m + len F ≤ len (F ⊔ Y u) := by
  have h1 : F ≤ (F ⊔ Y g) ⊓ (F ⊔ Y h) := le_inf le_sup_left le_sup_left
  have h2 : Y g ⊔ Y h ≤ (F ⊔ Y g) ⊔ (F ⊔ Y h) := sup_le_sup le_sup_right le_sup_right
  by_contra! fail
  unfold η at fail
  linarith [fail g, fail h, len_mono h1, len_mono h2, len_val (F ⊔ Y g) (F ⊔ Y h)]

section

variable {W : Coh} [BackAPI]

private theorem contrast [W.Metric] {p : Param} {G : Type} [AddCommGroup G] [Fintype G]
    {g : Gadget W p G} {B : ℕ} {b : g.book.Enc (ZMod B)}
    {L : Lens W G}
    (spark : g.Spark b) (detect : g.Detects b L.V L.patch)
    (mg : (motion g b).Good) (v : W.Register L.V) :
    Contrast L (motion g b) η (g.beam b L.patch) := by
  refine ⟨detect.affordable.toRegular, ?_, ?_⟩
  · exact fun t => Finset.le_sup (f := fun s => g.probe b s * L.patch s)
      (Finset.mem_univ t)
  · obtain ⟨t, sens⟩ := spark.sensitive
    refine visible _ 0 t _ detect.len ?_
    rw [← Cut.sup_mul_cut, Cut.len_mul (sup_le (mg.regular _).le
      (mg.regular _).le) le_rfl, Ob.len_full, Coh.rk_H, Coh.r_mul]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right sens v.pos.le

private theorem fee_bound {t : ℝ} {A X} (a : W.Register A) {h : ℝ} (hh : 0 < h)
    (tn : 0 ≤ t) (x : W.Affordable A t X) :
    W.fee h A X ≤ 2 * t / h := by
  have d := x.diff a.bundle.regular_bot bot_le
  rw [W.cost_bot, sub_zero, Cut.len_bot, sub_zero] at d
  have le : len X ≤ W.r A := by
    simpa only [Ob.len_full, Coh.rk_H] using len_mono x.le
  rw [Coh.fee, div_le_iff₀ (mul_pos hh a.pos), ← mul_assoc, div_mul_cancel₀ _ hh.ne']
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_left le tn)) (by norm_num)

end

/-! ## Price from collision -/

private theorem cheap_edge [Collision] [Simultaneous] [BackAPI]
    {W : Coh} [W.Here] {p : Param} {G : Type} [AddCommGroup G] [Fintype G]
    {g : Gadget W p G} {B : ℕ} {b : g.book.Enc (ZMod B)}
    {pr : Nat.Primes} {Z : Sector W (p.Labels G)}
    (norm : (W.place pr).Normal)
    (esc : (g.lodge Z).Escarp p pr)
    (spark : g.Spark b)
    {o : Optics} (digit : ∀ i : o.Arm, ∀ a : ZMod B,
      |(((a.val : ℤ) * o.ray i : ℤ) : ℝ)| ≤ Real.sqrt p.P) :
    ∃ e : Fin p.d → ℤ, IsEdge e ∧
      ∀ i, Z.price (W.place pr) p.T (motion g b).B
        (fun r => (motion g b).X (o.ray i • p.dotE e r)) ≤ err p := by
  have ht : 1 / p.L ≤ τ p :=
    div_le_div_of_nonneg_right (by norm_num) p.L_pos.le
  have h0 : 0 ≤ τ p := le_trans (div_nonneg zero_le_one p.L_pos.le) ht
  obtain ⟨e,ne,win⟩ := Collision.edge norm ht spark.good esc.toGood
    (Simultaneous.winPrice esc (by positivity))
  refine ⟨e,ne,fun i => ?_⟩
  have sep : W.Register g.sep := esc.sep
  have fee := fee_bound sep p.T_pos (by norm_num) spark.affordable
  have h := win b (fun a => (a.val : ℤ) * o.ray i) (digit i)
  simp only [mul_smul] at h
  refine le_trans h ?_
  change _ + (W.fee p.T g.sep g.X + _ + _) ≤ _
  unfold err
  simp only [div_eq_mul_inv] at fee ⊢
  linarith only [fee]

/-! ## Final choices -/

private theorem eventual_jet_fee {T : Tower} {W : Coh} [W.Coords]
    {a : ℕ} {M : Mix T W a} {o : Optics} (ready : o.Ready M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Param in large, ∀ g, W.fee p.T (o.Y M) (o.jet M g) ≤ ε := by
  have pos : 0 < W.r (o.Y M) := (ready.good (.id T.E.dyadic)).snd.pos
  have lim : Tendsto (fun p : Param => W.fee p.T (o.Y M) (o.jet M 0)) large (nhds 0) :=
    tendsto_const_nhds.div_atTop (Param.tendsto_T.atTop_mul_const pos)
  filter_upwards [lim.eventually (ge_mem_nhds hε)] with p hp g
  rw [Coh.fee, ready.cost]
  exact hp

private theorem detect {T : Tower} {W : Coh} [W.Coords] {a : ℕ} {M : Mix T W a}
    {o : Optics} (ready : o.Ready M) {p : Param} {g : Gadget W p (T.E.grid p.D)}
    {B : ℕ} {b : g.book.Enc (ZMod B)}
    (rays : Stage.Rays T.E g b o.f o.h₀) :
    g.Detects b (o.lens M (T.E.stageLabel p)).V (o.lens M (T.E.stageLabel p)).patch := by
  simp only [Optics.lens, ready.header, ready.patch_eq, Curve.val_stageLabel]
  exact rays vIx

public theorem conclusion
    [BackAPI] [Coh.Book.EncAPI] [StageExit] [Simultaneous] [Collision]
    [Readout] [Interference] [Resonance] : Mix.ReturnsThm := by
  constructor
  intro T _ _ _ W _ _ _ Ps _ a M _ _ _ _ _ cfg pr hp C post dir
  -- Fix optics, then error budget ε.
  have norm : (W.place pr).Normal := ⟨W.extended _, W.place_weight _⟩
  obtain ⟨B,f,h₀,Bpos,fpos,range,supply⟩ :=
    StageExit.exit M Ps cfg.sat cfg.book (fun _ => cfg.good) pr hp
  have : NeZero B := ⟨Bpos.ne'⟩
  obtain ⟨o,rfl,rfl,ok⟩ := Optics.exists_valid f h₀ fpos range
  have ready := Interference.ready M ok
  obtain ⟨ε,hε,test⟩ := Readout.test o.ray (η := η)
    (by unfold η; norm_num) ok.fraction_pos δ_pos

  have pay : Tendsto (fun p : Param => 2 * 3 / p.T) large (nhds 0) :=
    tendsto_const_nhds.div_atTop Param.tendsto_T
  have dummy : ∀ᶠ p : Param in large, ∀ i, o.dummyCost M (post i) < δ * p.T :=
    eventually_all.mpr fun i =>
      (Param.tendsto_T.const_mul_atTop δ_pos).eventually (eventually_gt_atTop _)
  have rate : Tendsto o.rate large atTop :=
    Param.tendsto_T.atTop_div_const (by exact_mod_cast ok.ω_pos)

  -- One stage parameter and rate, all directions.
  suffices h : ∀ᶠ p : Param in large, C < o.rate p ∧ ∀ i, ∃ c : ℤ,
      C * o.rate p < (c : ℝ)^2 ∧ M.Returns (W.place pr) (o.rate p) c (post i) by
    obtain ⟨p,largeR,per⟩ := h.exists
    exact ⟨_,largeR,fun i => (per i).choose,fun i => (per i).choose_spec⟩
  filter_upwards [supply, eventually_large o, eventually_digit o B,
    err_vanish.eventually (ge_mem_nhds hε), eventual_jet_fee ready hε,
    pay.eventually (ge_mem_nhds hε), dummy, rate.eventually (eventually_gt_atTop C)]
    with p stage size digit err_ok jet_fee pay_ok dummy_ok high
  refine ⟨high, fun i => ?_⟩
  obtain ⟨g,b,spark,rays,ranges⟩ := stage
  obtain ⟨t,far⟩ := far o p (C * o.rate p)
  obtain ⟨k,posts,apart⟩ := crews (post i) p.d
  have esc := ranges posts t

  -- Successful signed direction.
  obtain ⟨e,edge,price⟩ := cheap_edge norm esc spark digit

  -- Footprint and lens.
  have detect_ok := detect ready rays
  have lens := ready.good (T.E.stageLabel p)
  have move := motion_good g b esc.sep esc.regular
  have contrast_ok := contrast spark detect_ok move lens.fst
  have fee := (fee_bound (move.register.mul lens.fst) p.T_pos
    (by norm_num) detect_ok.affordable).trans pay_ok

  -- Cheap echo, then transfer.
  have echo := test norm p.T_pos _ _ _ (M.stageZ p k t) (p.dotE e)
    lens move contrast_ok esc.even esc.here (fun _ => jet_fee _)
    fee (fun i => (price i).trans err_ok)
  have ret := Resonance.fire M norm ok size edge (post i) k
    posts.spread apart posts.dir (dummy_ok i) t echo
  obtain ⟨c,eq,growth⟩ := far e edge
  rw [eq] at ret
  exact ⟨c,growth,ret⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Detect

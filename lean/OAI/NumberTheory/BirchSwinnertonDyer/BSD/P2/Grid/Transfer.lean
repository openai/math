module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Marginal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Scene.FieldAPI

/-!
# Transfer along reference expressions

Pairs of entries of reference lists in an expression-level cut
yield certificates for membership of operator images.
Here we fill the fixed tree and then get bills for the operator shares.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject Filter Topology
open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Homogeneous Engine
open scoped NNRat

variable {K : Type} [Fintype K] [DecidableEq K] {F : Level} {pens : K → Pencil}
  {B : Scene F pens} {p : Pole}

def Scene.pattern (B : Scene F pens) : Atom F pens p → Score (Subobject (B.room p))
  | .pin d .. => pinScore B.coords F (base p) d
  | .spot L k ad => (B.table L k ad).score

lemma Scene.bounded_pattern (B : Scene F pens) (i : Atom F pens p) : (B.pattern i).Bounded := by
  cases i
  · exact pinScore_bounded ..
  · exact Table.bounded _

section
open Real

def root (n : ℕ) : ℝ := √(mag n:ℝ)

lemma root_pos (n) : 0 < root n := sqrt_pos_of_pos (Rat.cast_pos.mpr (mag_pos n))

lemma root_top (u : Factorial) : Tendsto root u.f atTop :=
  tendsto_sqrt_atTop.comp (by simpa using u.tendsto_factorial_real :
    Tendsto (fun n ↦ (mag n:ℝ)) u.f atTop)

omit [Fintype K] [DecidableEq K] in
private lemma slope (B : Scene F pens) :
    Tendsto (fun n ↦ log (B.σ.s n) / root n) B.u.f (𝓝 0) := by
  have lim :=
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (root_top B.u)).const_mul
      ((Nat.card K+1 : ℕ) * (2:ℝ))).add
    ((tendsto_const_nhds (x := log F.degree)).div_atTop (root_top B.u))
  rw [mul_zero,add_zero] at lim
  apply lim.congr; intro n
  have pos : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [Function.comp_apply,id_eq,Scene.σ,Canvas.scale_s,
    mul_one, root, cast_mag,
    log_mul (pow_pos pos _).ne' (show (F.degree:ℝ) ≠ 0 by exact_mod_cast F.degree_pos.ne'),
    log_pow,log_sqrt pos.le]
  ring

private lemma power (B : Scene F pens) (c : ℝ) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∀ᶠ n in B.u.f, ∃ k : ℕ, Fintype.card (B.Box n) ≤ 2^k ∧ c + k*t ≤ ε * root n := by
  have lim := ((tendsto_const_nhds (x := c+t)).div_atTop (root_top B.u)).add
    ((slope B).const_mul (t / log 2))
  rw [mul_zero,add_zero] at lim
  filter_upwards [lim.eventually_le_const he,B.coords.small.eventually_le_const zero_lt_one,
    B.σ.s_top.eventually (eventually_ge_atTop 1)] with n h hn hn'
  have pos : 0 < log 2 := log_pos (by norm_num)
  let k := ⌈log (B.σ.s n) / log 2⌉₊
  refine ⟨k,?_,?_⟩
  · refine Nat.cast_le (α := ℝ) |>.mp (((div_le_one (B.σ.s_pos n)).mp hn).trans ?_)
    rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (B.σ.s_pos n) (by positivity),log_pow]
    exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  · rw [← mul_div_assoc,← add_div,div_le_iff₀ (root_pos n)] at h
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hn') pos.le)).le ht)) ?_
    exact le_trans (le_of_eq (by ring)) h

end

namespace Engine

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  {X : C} {G : Engine pens X}

def ExactAt (B : Scene F pens) (q : Pole) (n) (x : B.Row n) :=
  ∀ j, Count.Exact B.σ F q n (x j)

structure Pricing (G : Engine pens X) (B : Scene F pens) (p : Pole) (n) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  degrees : breadth pens (B.deg n) = mag n • B.a
  bound {x d} (hd : d.IsPin) (hx : ExactAt B (base p) n x)
    (hx' : ExactAt B (base p - d) n x) :
      G.Price (B.sec n x) (mag n • B.a) ((mag n:ℝ) • (b • Pole.H - d))

variable (G) in
lemma pricing (B : Scene F pens) (hp : 0 ≤ p.width) {ε} (he : 0 < ε) :
    ∀ᶠ n in B.u.f, G.Pricing B p n (p.width + ε*root n/mag n) := by
  obtain ⟨c,hc,hmono⟩ := Price.monomial G
  filter_upwards [B.eventually_mag,power B c G.toll_nonneg he]
    with n hdeg hn
  obtain ⟨k,hcard,hk⟩ := hn
  have hm : 0 < (mag n:ℝ) := by exact_mod_cast mag_pos n
  have rt := root_pos n
  refine ⟨by positivity,hdeg,fun {x d} hd hx hx' ↦ ?_⟩
  rw [Scene.sec,Canvas.inflate_def]
  have ha := smul_nonneg (mag_pos n).le B.wide.nonneg
  let q := (mag n:ℝ) • (base p - d)
  refine (Price.sum G (p := q + c • Pole.H) (n := k) ha (by simpa using hcard) ?_).mono ?_
  · intro j _
    have hz : q.Fits (x j) := by unfold q; rw [cast_mag]; exact (hx' j).2
    have hs := Price.scalar (G := G) (integral_of_exact (hx j)).2
      (((base_valid F p).1.sub hd).smul _) hz
    have hs := hs.mul (hmono (Canvas.mon pens (B.deg n) j))
    rwa [zero_add,← Algebra.smul_def,Canvas.weight_mon,hdeg] at hs
  · unfold q base
    rw [add_assoc, ← add_smul, smul_sub,smul_sub, sub_add_eq_add_sub,
      smul_smul,smul_smul,← add_smul,mul_add, mul_div_cancel₀ _ hm.ne']
    exact sub_le_sub (smul_le_smul_of_nonneg_right (by linarith) Pole.H_nonneg) le_rfl

variable {n : ℕ} {x : B.Row n} {b : ℝ}

lemma Pricing.cost (h : G.Pricing B p n b) {d} (hd : d.IsPin)
    (hx : ExactAt B (base p) n x) (hx' : ExactAt B (base p-d) n x) (m : ℚ≥0) :
    G.Cost (G.T (B.sec n x) (m/mag n)) ((m:ℚ) • B.a)
      (((m:ℝ)*b) • Pole.H - (m:ℝ) • d) := by
  have hm := mag_pos n
  have c := (h.bound hd hx hx').cost (div_nonneg m.coe_nonneg hm.le)
  rw [smul_smul,smul_smul,← Rat.cast_mul,div_mul_cancel₀ _ hm.ne',smul_sub,smul_smul] at c
  push_cast at c
  exact c

lemma Pricing.fits (h : G.Pricing B p n b) (hx : ExactAt B (base p) n x) (m : ℚ≥0) :
    (G.market B.a).fits m (m*b) (G.T (B.sec n x) (m/mag n)) := by
  change G.Cost ..
  simpa using h.cost (Pole.Valid.zero (F := F)).1 hx (by simpa) m

/-! ## Fixed trees from the source -/

def leaf (B : Scene F pens) (p : Pole) (n) : Atom F pens p → ℝ → B.Row n → Prop
  | .pin d .., z, x => ExactAt B (base p - z⁺ • d) n x
  | .spot L k (w := w) (c := c) _, z, x =>
    x = 0 ∨ z ≤ c ∧ L.Value (.single k w) (B.sec n x) (mag n * (w.val * z))

def Filled {e : Term (Atom F pens p)} {z} (T : Ticket e z) (x : B.Row n) : Prop :=
  T.Fill (ExactAt B (base p) n) (leaf B p n) x

theorem certify (e : Term (Atom F pens p)) {z t} (h : z < t) :
    ∃ T : Ticket e z, ∀ {J : Index} {x : B.Lists J},
      B.Fits p x → In (B.read p x) ((e.eval B.pattern).level t) →
        ∀ᶠ r in pairs B.σ J, Filled T (delta x r) := by
  obtain ⟨T,hT⟩ := Ticket.issue B.pattern (base_valid F p) B.bounded_pattern e h
  refine ⟨T, hT (ExactAt B (base p)) (leaf B p) (fun hx ↦ Scene.Fits.exact hx) ?_⟩
  intro i _ s t hst J x hx hin
  cases i with
  | pin d hd hd' =>
    exact (in_pinScore (c := B.coords) (base_valid F p) hd hd' hx s).mp
      (hin.mono (Score.antitone _ hst.le))
  | @spot L k w c ad =>
    obtain ht|ht := le_or_gt t c
    · exact (B.pairs_value L k ad hx hin ht hst).mono (fun _ hv ↦ .inr ⟨hst.le.trans ht,hv⟩)
    · exact ((show B.Fits p x from hx).pairs_zero
        (in_bot.mp (hin.mono ((B.table L k ad).bot ht).le))).mono (fun _ hz ↦ .inl hz)

lemma Filled.exact {e : Term (Atom F pens p)} {z} {T : Ticket e z} (h : Filled T x) :
    ExactAt B (base p) n x := by
  induction T with
  | void =>
    have hx : x = 0 := h
    subst x
    exact fun _ ↦ Count.Exact.zero
  | atom => exact h.1
  | const => exact h
  | inf _ _ i => exact i h.1
  | shift _ i => exact i h
  | scale _ _ i => exact i h
  | trivial => exact h
  | corner _ _ _ i => exact i h.1
  | split => exact h.1

variable [SubobjectComplete C] [SubobjectUpper C]

/-! ## From the tree to bills on shares -/

variable (G) in
/-- Certificate at rate fee c and rate threshold z. -/
def Stamp (e : Term (Atom F pens p)) (x : B.Row n) (c z : ℝ) :=
  ∀ m : ℚ≥0, Bill (G.meters B.a) e m (m*c) (m*z) (G.T (B.sec n x) (m/mag n))

variable {e : Term (Atom F pens p)} {c c' z z' : ℝ}

lemma Stamp.mono (h : G.Stamp e x c z) (hc : c ≤ c') (hz : z' ≤ z) :
    G.Stamp e x c' z' := fun m ↦ (h m).mono (by gcongr) (by gcongr)

lemma bill_one : Bill (G.meters B.a) e 0 0 0 1 := by
  simpa using bill (G := G) (m := 0) (b := 0) (by simpa using Chassis.Cost.one) e

lemma Stamp.zero : G.Stamp e (0 : B.Row n) c z := by
  intro m
  obtain rfl|hm := eq_or_ne m 0
  · simpa using bill_one
  rw [map_zero,G.T_zero_left (div_pos (by positivity) (mag_pos n))]
  exact Bill.zero

lemma Pricing.atom (h : G.Pricing B p n b) {i} (hx : ExactAt B (base p) n x)
    (hl : leaf B p n i z x) : G.Stamp (.atom i) x b z := by
  cases i with
  | pin d hd hd' =>
    intro m
    change G.Cost ..
    have hc := h.cost (hd.1.smul z⁺) hx hl m
    rwa [smul_smul, posPart_def, mul_max_of_nonneg _ _ (NNRat.cast_nonneg _),mul_zero] at hc
  | @spot L k w c ad =>
    obtain rfl|⟨hz,hv⟩ := hl
    · exact Stamp.zero
    intro m
    refine ⟨⟨h.fits hx m,.inl (mul_le_mul_of_nonneg_left hz (NNRat.cast_nonneg _))⟩,?_⟩
    have hm := mag_pos n
    have gain := G.gain_T L _ (Valid.of (Canvas.pure_inflate _ _ _)
      (B.natural hx).entire) (B.natural hx).level (Tilt.small_single _ _) hv
      (div_nonneg m.coe_nonneg hm.le)
    rw [h.degrees,smul_smul,div_mul_cancel₀ _ hm.ne',
      ← mul_assoc, ← Rat.cast_mul, div_mul_cancel₀ _ hm.ne'] at gain
    push_cast at gain
    rw [mul_left_comm]
    exact gain

/-- Binary Teich expansion at an addition node. Restore full share,
using the basic score for the placeholder (residual factor). -/
lemma Stamp.add {y : B.Row n}
    (hv : Valid (mag n • B.a) (B.sec n x)) (hv' : Valid (mag n • B.a) (B.sec n y))
    (h : G.Stamp e x c z) (h' : G.Stamp e y c z) (hc : 0 ≤ c) (hz : z' < z) :
    G.Stamp e (x+y) (c + G.toll/(mag n:ℝ)) z' := by
  intro m
  obtain rfl|hm := eq_or_ne m 0
  · simpa using bill_one
  have hn := mag_pos n
  obtain ⟨ε,hε,small⟩ := exists_small_at
    (mul_pos (show 0 < (m:ℝ) by positivity) (sub_pos.mpr hz))
    ((mag n:ℝ) * (z - low e))
  rw [map_add]
  refine G.split hv hv' (by positivity) hε (Bill (G.meters B.a) e m _ _)
    Bill.zero (fun _ _ hx hy ↦ (hx.add hy).mono (max_le le_rfl le_rfl) le_rfl) ?_
  intro i j d f hi hj hd hd' eq hf
  rw [smul_smul] at hf
  let u : ℚ≥0 := ⟨i * mag n, by positivity⟩
  let v : ℚ≥0 := ⟨j * mag n, by positivity⟩
  let a : ℚ≥0 := ⟨d * mag n, by positivity⟩
  have total : u+v+a = m := Subtype.ext (by
    change i * mag n + j * mag n + d * mag n = (m:ℚ)
    rw [← add_mul,← add_mul,eq, div_mul_cancel₀ _ hn.ne'])
  have bill := ((h u).mul (h' v)).mul (bill (m := a) hf e)
  rw [total,
    show (u:ℚ)/mag n = i from mul_div_cancel_right₀ _ hn.ne',
    show (v:ℚ)/mag n = j from mul_div_cancel_right₀ _ hn.ne'] at bill
  have t : (u:ℝ)+(v:ℝ)+(a:ℝ) = m := by exact_mod_cast total
  refine bill.mono ?_ ?_
  · push_cast
    rw [mul_add, ← mul_div_assoc, ← div_mul_eq_mul_div, ← t, add_mul, add_mul]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  · have deficit : (a:ℝ) * (z - low e) < (m:ℝ) * (z - z') := by
      have ea : (a:ℝ) = d * (mag n:ℝ) := by
        rw [← Rat.cast_mul]
        exact_mod_cast (show (a:ℚ) = d * mag n from rfl)
      rw [ea,mul_assoc]
      exact small d hd hd'
    linear_combination deficit.le - t*z

lemma Pricing.decode (prices : G.Pricing B p n b) {T : Ticket e z} (h : Filled T x)
    (hz : z' < z) (hc : b + T.depth * G.toll / mag n ≤ c) :
    G.Stamp e x c z' := by
  have hm := mag_pos n
  have toll := G.toll_nonneg
  induction T generalizing x c z' with
  | void =>
    have hx : x = 0 := h
    rw [hx]; exact Stamp.zero
  | atom =>
    exact (prices.atom h.1 h.2).mono (by simpa [Ticket.depth] using hc) hz.le
  | const ht =>
    refine Stamp.mono (c := b) ?_ (by simpa [Ticket.depth] using hc) le_rfl
    exact fun m ↦ ⟨prices.fits h m,.inl (mul_le_mul_of_nonneg_left (hz.le.trans ht)
      (NNRat.cast_nonneg _))⟩
  | inf _ _ i j =>
    rw [Ticket.depth] at hc
    intro m
    exact ⟨i h.1 hz (le_trans (by gcongr; exact le_max_left ..) hc) m,
      j h.2 hz (le_trans (by gcongr; exact le_max_right ..) hc) m⟩
  | @shift _ _ a _ i =>
    intro m
    have got := i h (sub_lt_sub_right hz a) hc m
    rw [mul_sub] at got
    exact Bill.shift.mpr got
  | scale _ ha i =>
    intro m
    have got := i h ((div_lt_div_iff_of_pos_right ha).mpr hz) hc m
    rw [Bill.scale ha,mul_div_assoc]
    exact got
  | trivial hz0 ha =>
    refine Stamp.mono (c := b) ?_ (by simpa [Ticket.depth] using hc) le_rfl
    exact fun m ↦ (Bill.scale_zero ha).mpr
      ⟨prices.fits h m,.inl (mul_le_mul_of_nonneg_left (hz.le.trans hz0)
        (NNRat.cast_nonneg _))⟩
  | @corner _ _ _ a d _ _ had i j =>
    obtain ⟨y,hy,ha⟩ := exists_between (show z'-d < a by linarith)
    rw [Ticket.depth] at hc
    intro m
    refine Bill.corner (i h.1 ha (le_trans (by gcongr; exact le_max_left ..) hc) m)
      (j h.2 (show z'-y < d by linarith)
        (le_trans (by gcongr; exact le_max_right ..) hc) m) ?_
    exact le_of_eq (by ring)
  | split s t i j =>
    obtain ⟨_,x,y,rfl,hx,hy⟩ := h
    obtain ⟨r,hr,hz⟩ := exists_between hz
    have valid {x} (hx : ExactAt B (base p) n x) :=
      (prices.bound (Pole.Valid.zero (F := F)).1 hx (by simpa)).valid
    rw [Ticket.depth, add_mul,one_mul, add_div,← add_assoc] at hc
    refine Stamp.mono ?_ hc le_rfl
    exact Stamp.add (valid (Filled.exact (T := s) hx)) (valid (Filled.exact (T := t) hy))
      (i hx hz (by gcongr; exact le_max_left ..))
      (j hy hz (by gcongr; exact le_max_right ..))
      (by have := s.depth_nonneg; have := prices.nonneg; positivity)
      hr

variable (G)

/-- Transfer: all shares billed, asymptotically. -/
theorem transfer (hp : 0 ≤ p.width)
    (e : Term (Atom F pens p)) {S ε z} (hz : z < S) (he : 0 < ε)
    {J : Index} {x : B.Lists J} (hx : B.Fits p x)
    (hin : In (B.read p x) ((e.eval B.pattern).level S)) :
    ∀ᶠ r in pairs B.σ J,
      G.Stamp e (delta x r) (p.width + ε*root r.n/mag r.n) z := by
  obtain ⟨t,hz,ht⟩ := exists_between hz
  obtain ⟨T,hT⟩ := certify (B := B) e ht
  filter_upwards [hT hx hin,(pairs_tendsto B.σ J).eventually (G.pricing B hp (half_pos he)),
    (pairs_tendsto B.σ J).eventually ((root_top B.u).eventually
      (eventually_ge_atTop (T.depth*G.toll / (ε/2))))]
    with r h prices fee
  refine prices.decode h hz ?_
  have := mag_pos r.n
  rw [add_assoc, ← add_div]
  gcongr
  linarith [(div_le_iff₀' (half_pos he)).mp fee]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine

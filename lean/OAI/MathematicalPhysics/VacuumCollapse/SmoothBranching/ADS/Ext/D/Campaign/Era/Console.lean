module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineSideways
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era.Economy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate

/-!
# Oracle console

A grammar in which we can operate the earlier elimination: with
passive indices and variables; closed under limits, trimmings,
the weather signals, echo and derivatives. Here we start with a
little algebra: get the inverse determinant and volume by expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Logic Filter

variable [Zoom]

private theorem prices {m n : KM} (hn : Background 0 n)
    {p : ℝ} (hp : 0 < p) (h : Price p (m - n)) :
    PairPay p (-0) m n := by
  have hn := hn.price
  exact ⟨by zprice [hn, h, hp], hn, by simpa⟩

theorem step {m n : KM} (hn : Background 0 n) (hm : m.IsSymm)
    {p : ℝ} (hp : 0 < p) (h : Price p (m - n)) :
    Background 0 m := by
  have b := prices hn hp h
  have hd := (b.det le_rfl).diff.re
  rw [KC.sub_re] at hd
  refine ⟨hm, b.left, ?_, by zprice [hd, hp, hn.lower]⟩
  by_contra! he
  have : Price (-(4 * 0) + p) n.det.re :=
    hd.of_abs_le (by rw [abs_of_neg hn.negative]; exact le_trans (by linarith) (le_abs_self _))
  zprice [hn.lower, hp, this]

structure Kitchen {β X R : Type} [Prices X] [Reps X R]
    (P : (β → X → KC) → Prop) : Prop extends Hull.Stable P where
  one : P 1
  mul {f g} : P f → P g → P (f * g)

namespace Kitchen
variable {β X R : Type} [Prices X] [Reps X R] {P : (β → X → KC) → Prop}
variable (s : Kitchen P)
include s

theorem const (a : KC) : P (fun _ _ => a) := by
  have e : (fun (_ : β) (_ : X) => a) = a • 1 := by funext b x; simp
  rw [e]
  exact s.smul a s.one

theorem prod {ι : Type} {u : Finset ι} {f : ι → β → X → KC}
    (h : ∀ i ∈ u, P (f i)) : P (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact s.one
  | insert i u hu ih =>
    rw [Finset.prod_insert hu]
    exact s.mul (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem det {m : β → X → KM}
    (h : ∀ i j, P (fun b x => m b x i j)) :
    P (fun b x => (m b x).det) := by
  let f := fun i j b x => m b x i j
  have e : (fun b x => (m b x).det) =
      ∑ σ : Equiv.Perm (Fin 4), (fun (_ : β) (_ : X) => ((σ.sign : ℤ) : KC)) * (∏ i, f (σ i) i) := by
    funext b x
    simp [Matrix.det_apply', f]
  rw [e]
  exact s.sum (fun _ _ => s.mul (s.const _) (s.prod fun _ _ => h _ _))

/-- Improve an approximation to any price. -/
private theorem make {p : ℝ} (hp : 0 < p) {y a : β → X → KC}
    (ha : P a) (h₀ : ∀ b x, Price p (a b x - y b x))
    (step : ∀ q, p ≤ q → ∀ u, P u → (∀ b x, Price q (u b x - y b x)) →
      ∃ v, P v ∧ ∀ b x, Price (q + p) (v b x - y b x)) : P y := by
  have any (n : ℕ) : ∃ u, P u ∧ ∀ b x, Price ((n + 1) * p) (u b x - y b x) := by
    induction n with
    | zero => exact ⟨a, ha, by simpa using h₀⟩
    | succ n ih =>
      obtain ⟨u, hu, h⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      exact step _ (by nlinarith) u hu h
  choose u hu h using any
  apply s.limNet (l := atTop) _ hu
  intro b r q
  obtain ⟨n, hn⟩ := exists_nat_gt (r/p)
  filter_upwards [eventually_ge_atTop n] with k hk x hx
  exact (h k b x).mono ((div_le_iff₀ hp).mp
    (hn.le.trans <| le_trans (Nat.cast_le.mpr hk) (by linarith)))

variable {m n : β → X → KM} {p : ℝ}
variable (hp : 0 < p) (h : ∀ b x, Price p (m b x - n b x))
variable (hm : ∀ b x, Background 0 (m b x)) (hn : ∀ b x, Background 0 (n b x))
variable (entries : ∀ i j, P (fun b x => m b x i j))
variable (inv : P (fun b x => (n b x).det⁻¹))
include hp h hm hn entries inv

theorem reciprocal : P (fun b x => (m b x).det⁻¹) := by
  let d := fun b x => (m b x).det
  apply s.make hp inv
  · intro b x
    simpa using ((prices (hn b x) hp (h b x)).det_inv le_rfl (hm b x) (hn b x)).diff.sub_symm
  intro q hq u hu appr
  refine ⟨u - (u*d - 1)*u, s.sub hu (s.mul (s.sub (s.mul hu (s.det entries)) s.one) hu), ?_⟩
  intro b x
  have hne : d b x ≠ 0 := (hm b x).det_ne
  change Price (q + p) (u b x - (u b x * d b x - 1)*u b x - (d b x)⁻¹)
  rw [show _ - _ = -(d b x) * (u b x - (d b x)⁻¹) * (u b x - (d b x)⁻¹) from ?_]
  · exact ((((hm b x).price_det le_rfl).neg.mul (appr b x)).mul (appr b x)).mono (by linarith)
  · field_simp
    ring

abbrev vol (M : KM) := KC.sqrt (-M.det)

theorem volume (hv : P (fun b x => vol (n b x))) : P (fun b x => vol (m b x)) := by
  let d := fun b x => (m b x).det
  apply s.make hp hv
  · intro b x
    simpa using ((prices (hn b x) hp (h b x)).root le_rfl (hm b x) (hn b x)).diff.sub_symm
  intro q hq u hu appr
  let I := fun b x => (d b x)⁻¹
  let r := fun (_ : β) (_ : X) => (2:KC)⁻¹
  refine ⟨u + (u*u + d)*u*I*r, ?_, ?_⟩
  · exact s.add hu (s.mul (s.mul (s.mul (s.add (s.mul hu hu) (s.det entries)) hu)
      (s.reciprocal hp h hm hn entries inv)) (s.const _))
  intro b x
  let y := vol (m b x)
  have hs : y^2 = -d b x := KC.sq_sqrt (hm b x).neg_det
  have hne : d b x ≠ 0 := (hm b x).det_ne
  change Price (q+p) (u b x + (u b x*u b x + d b x)*u b x*(d b x)⁻¹ * 2⁻¹ - y)
  rw [show _ - _ = (d b x)⁻¹ * 2⁻¹ * (u b x - y)^2 * (u b x + 2*y) from ?_]
  · have py : Price 0 y := by simpa using (hm b x).price_root le_rfl
    have di : Price 0 (d b x)⁻¹ := by simpa using (hm b x).price_inv_det
    have qu : Price q (u b x - y) := appr b x
    have pu : Price 0 (u b x) := by zprice [py, qu, hp, hq]
    zprice [di, pu, qu, py, hq]
  · field_simp
    rw [show d b x = -y^2 by rw [hs, neg_neg]]
    ring
end Kitchen

/-! ## Console -/

open DSL Crown

variable [Request] [Design] [Forecast]
variable {p : Plan} {σ β ρ : Type} {w : ℝ}

/-- An additional invariant of the run: true on air,
an algebra, closed under the moves. We can assume facts
along the base grammar in verifying this. -/
structure Console (a : Agency p σ β ρ) (w : ℝ)
    (P : Ground β ρ → Prop) : Prop where
  stable {Q} : Hull.Stable Q → (∀ ⦃f⦄, Q f → ∀ b, UniformZ w (f b)) →
    Hull.Stable (fun f => Q f ∧ P f)
  one : P 1
  mul {f g} : P f → P g → P (f*g)
  air {f} : a.air f → P f
  dx {f} : P f → (∀ b, UniformZ w (f b)) → ∀ i, P (Ground.dx i f)
  edge {m f} (i) : m.Legal (a.palette i).band →
    P f → (∀ b, UniformZ w (f b)) → P ((a.palette i).act m f)

namespace Console
variable {a : Agency p σ β ρ} {P : Ground β ρ → Prop} {G : a.Root}

abbrev withTest (G : a.Root) (P : Ground β ρ → Prop) : a.Root :=
  fun t n f => G t n f ∧ P f

theorem porch (c : Console a w P) (h : a.Porch G w) :
    a.Porch (withTest G P) w := by
  have width {t n f} (hn : n ∈ a.D) (hf : G t n f) :=
    h.width hn (h.ground.mono le_top hn hf)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hn hf => h.width hn hf.1⟩
  · intro t
    have ht := h.ground.alg t
    exact {
      down := ht.down
      stable hn := c.stable (ht.stable hn) (fun _ => width hn)
      one := ⟨ht.one, c.one⟩
      mul hn hf hg := ⟨ht.mul hn hf.1 hg.1, c.mul hf.2 hg.2⟩ }
  · exact fun hn hf i => ⟨h.ground.dx hn hf.1 i, c.dx hf.2 (width hn hf.1) i⟩
  · exact fun le hn hf => ⟨h.ground.mono le hn hf.1, hf.2⟩
  · exact fun ht hm hn hf =>
      ⟨h.ground.edge ht hm hn hf.1, c.edge _ hm hf.2 (width hn hf.1)⟩

theorem kitchen (h : a.Porch G w) : Kitchen (a.read G 0) := by
  have ht := h.ground.alg (a.ticket 0)
  refine ⟨ht.stable ht.down.zero, ht.one, ?_⟩
  intro f g hf hg
  simpa using ht.mul (show 0 + 0 ∈ a.D by simpa using ht.down.zero) hf hg

theorem full : Console a w (fun _ => True) where
  stable hs _ := by simpa using hs
  one := trivial
  mul _ _ := trivial
  air _ := trivial
  dx _ _ _ := trivial
  edge _ _ _ _ := trivial
end Console

open Score (Cases)

abbrev Bed (β ρ : Type) := Cases β ρ → MF
abbrev setField (g : Bed β ρ) := fun (b : β) (z : (ρ → K) × K4) => g (b, z.1) z.2

abbrev recognizes (P : Ground β ρ → Prop) (g : Bed β ρ) : Prop :=
  ∀ i j, P (fun b z => setField g b z i j)

structure Lit (g n : Bed β ρ) (r price : ℝ) : Prop where
  width (b) : UniformZ r (setField g b)
  symm (b x) : (g b x).IsSymm
  close (b) : Price price (g b - n b)

variable [Finite σ]

structure Wired (a : Agency p σ β ρ) (n : Bed β ρ) (r w : ℝ) :
    Prop extends a.Licensed where
  aura : a.terrain.Aura a.t
  visits : ¬p.visits
  rings : ¬p.rings
  lo : 16 * a.t.charge ≤ r
  hi : r + sip a.m.y ≤ w
  meters : 0 ≤ a.meter.w ∧ w ≤ a.meter.w ∧ 0 ≤ a.meter.ow
  rooms (i) : w ≤ (a.penRoom i).entry
  weather {f} : a.air f → ∀ b, UniformZ r (f b)
  venue (b x) : Background 0 (n b x)
  reciprocal : a.air (fun b z => (setField n b z).det⁻¹)
  vol : a.air (fun b z => Kitchen.vol (setField n b z))

variable {a : Agency p σ β ρ} {n : Bed β ρ} {r price : ℝ}
variable {P : Ground β ρ → Prop}

structure Display (u : User a) (P : Ground β ρ → Prop) (r w : ℝ) :
    Prop extends u.Booking where
  porch : a.Porch u.root w
  accepts {f} : (∀ b, UniformZ r (f b)) → P f → a.read u.root 0 f
  zero (n : MI σ) : n ∈ a.D → u.book n 0
  out {t d f} : u.root t d f → P f

namespace Wired
open Console
variable (h : Wired a n r w) (c : Console a w P)
include h c

theorem power [Finite ρ] [CupTheory] : ∃ u : User a, Display u P r w := by
  obtain ⟨G, g⟩ := h.toBasic.cup h.aura h.lo h.hi
  have hp := c.porch g.toPorch
  let u : User a := {
    root := withTest G P
    book := a.last (withTest G P) 0
    guest v := (h.visits v).elim
    tone t := (h.rings t).elim }
  refine ⟨u, ⟨?_, hp, fun hw he => ⟨g.mem _ _ hw, he⟩, ?zero, fun he => he.2⟩⟩
  case zero =>
    intro n hn
    exact ⟨0, ((hp.ground.alg 0).stable hn).zero, rfl⟩
  refine {
    terminal := hp.terminal h.meters.2.1 h.rooms
    booked := ?_
    holds := fun _ _ _ _ hf => hf
    guest := fun v => (h.visits v).elim
    tone := fun t => (h.rings t).elim
    guest_stays := fun v => (h.visits v).elim
    tone_stays := fun t => (h.rings t).elim
    pair := fun v => (h.visits v).elim }
  constructor
  · exact fun f hf => ⟨f, ⟨g.mem _ _ (h.weather hf), c.air hf⟩, rfl⟩
  · exact fun _ _ _ _ => ⟨1, ⟨g.mem _ _ (fun _ => .const 1), c.one⟩, rfl⟩

theorem header {u : User a} (d : Display u P r w)
    {g : Bed β ρ} (hp : 0 < price) (hg : Lit g n r price) (hP : recognizes P g) :
    a.Header u.root g := by
  have close (b z) : Price price (setField g b z - setField n b z) :=
    hg.close _ _
  have hn (b z) : Background 0 (setField n b z) := h.venue _ _
  have valid b z := step (hn b z) (hg.symm _ _) hp (close b z)
  have ok : recognizes (a.read u.root 0) g :=
    fun i j => d.accepts (fun b => (hg.width b).entry i j) (hP i j)
  have s := kitchen d.porch
  have inv := d.accepts (h.weather h.reciprocal) (c.air h.reciprocal)
  have vol := d.accepts (h.weather h.vol) (c.air h.vol)
  exact {
    ok := ok
    det := s.reciprocal hp close valid hn ok inv
    vol := s.volume hp close valid hn ok inv vol
    vac b x := (valid b.1 (b.2, x)).mono h.meters.1
    opt b x _ := (valid b.1 (b.2, x)).mono (by linarith [h.meters.2.2]) }
end Wired

/-! ## Wash

The zero-clock form of a tint: shade from angular coefficients times
a field invariant. This is the output guarantee for angular fields. -/

open Lucid

abbrev Color (A : Ether β ρ) (P : Ground β ρ → Prop) (f : Backdrop β ρ) : Prop :=
  ∃ c g, A c ∧ P g ∧ f = fun b z => c b z * g b (z.1, z.2.1)

abbrev Wash (Ω : Cases β ρ → Avg.Port) (A : Ether β ρ)
    (P : Ground β ρ → Prop) : Backdrop β ρ → Prop :=
  Shade (fun b => {z | z.2 ∈ Ω (b, z.1)}) (Hull (Color A P))

variable [HullTheory]

section
omit [Request] [Design] [Forecast]

/-- Transfer shade along pullback. -/
theorem wash_pull
    {γ X Y R S : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y S] [AddCommGroup S] [Module ℝ S] [RepsCart Y S]
    {P : (β → X → KC) → Prop} {Q : (γ → Y → KC) → Prop}
    {U V f} (hf : Shade U (Hull P) f)
    (i : γ → β) (g : γ → Y → X) (hg : ∀ c, Lifts (g c))
    (hm : ∀ c, Set.MapsTo (g c) (V c) (U (i c)))
    (transfer : ∀ k, P k → Q (fun c y => k (i c) (g c y))) :
    Shade V (Hull Q) (fun c y => f (i c) (g c y)) where
  bound := hf.bound.imp (fun _ h c y hy => h _ _ (hm c hy))
  approx p := by
    have t := Hull.normal_pull i hg
    obtain ⟨k, hk, he⟩ := hf.approx p
    exact ⟨_, hk.map t (fun l hl hgood => Hull.mem (transfer l hl) (t.good hgood)),
      fun c y hy => he _ _ (hm c hy)⟩

variable [Finite ρ]

theorem wash_sum {Ω A} {ι : Type} {s : Finset ι} {f : ι → Backdrop β ρ}
    (h : ∀ i ∈ s, Wash Ω A P (f i)) : Wash Ω A P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact Shade.of_mem (p := 0) Hull.stable.zero fun _ => .zero
  | insert i s e ih =>
    rw [Finset.sum_insert e]
    exact Shade.add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj)) (fun _ _ => Hull.stable.add)

/-- Restrict a tint to zero clock. -/
theorem rest
    {α : Type} [Finite α] {ι : α → Type} [∀ i, Finite (ι i)]
    {Ω A} {Q : Sheet β ι ρ → Prop} {f}
    (h : tint A Q Ω f) (hQ : ∀ g, Q g → P g.rest) :
    Wash Ω A P (fun b z => f (b, z.1) (0, z.2)) := by
  apply wash_pull h id (fun _ z => (0, z)) (fun _ => (LiftsOn.const _).pair .id) (fun _ _ hz => hz)
  rintro _ ⟨c, g, hc, hg, rfl⟩
  exact ⟨c, g.rest, hc, hQ g hg, rfl⟩
end

variable [Finite ρ]

abbrev LitField (w : ℝ) (P : Ground β ρ → Prop) : Ground β ρ → Prop :=
  fun f => (∀ b, UniformZ w (f b)) ∧ P f

structure Reads (a : Agency p σ β ρ) (w : ℝ) (P : Ground β ρ → Prop)
    (f : Cases β ρ → MF × OH) : Prop where
  e : recognizes (LitField w P) (fun b => (f b).1)
  ham : Wash a.Ω a.ether (LitField w P) (fun b z => (f (b, z.1)).2 z.2)

open Set

/-- Read the grammar on a zero-clock evaluated reply. -/
theorem Display.reads [Pen.Press] [Pen.Chief] [Score.Theory]
    {u : User a} (d : Display u P r w) (c : Console a w P)
    (cap : ∀ n ∈ MI.cap a.cap, n ∈ a.D)
    {plus f G k} (inst : u.Installed plus f G) (use : u.Use k) :
    Reads a w P (fun b => reply a.cap (u.score b) (u.ink f k b)) := by
  have correct := (inst.played use).correct
  have last : a.board.cuts G univ = (a.read u.root).raise := by
    rw [Score.Board.cuts, inst.last]; rfl
  have seen n (hn : n ∈ a.D) g (hg : a.board.cuts G univ n g) :
      LitField w P g.rest := by
    rw [last] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    exact ⟨d.porch.read hn hf, d.out hf⟩
  let s := a.hall.score (u.lines f)
  let I := u.ink f k
  rw [← show s = u.score from funext inst.score]
  constructor
  · intro i j
    have hs : Hull.Stable (LitField w P) :=
      c.stable (Hull.stable_uniform w) (fun _ h => h)
    let e (n) : Ground β ρ := fun b z =>
      (s (b, z.1)).e (I (b, z.1)) univ n (0, z.2) i j
    have he : LitField w P (∑ n ∈ MI.cap a.cap, e n) := by
      refine hs.sum fun n hn => ?_
      have hv := correct.e isLowerSet_univ isLowerSet_univ (subset_univ _) (cap n hn) i j
      exact seen n (cap n hn) _ hv
    convert he using 1
    funext b z
    simp [e, I, setField, reply, Series.eval, Matrix.sum_apply]
  · let field (n) : Backdrop β ρ := fun b z =>
      (s (b, z.1)).ham (I (b, z.1)) univ n (0, z.2)
    have hf : Wash a.Ω a.ether (LitField w P) (∑ n ∈ MI.cap a.cap, field n) := by
      refine wash_sum fun n hn => ?_
      have hv := (correct.ham isLowerSet_univ isLowerSet_univ (subset_univ _)).ok n (cap n hn)
      exact rest hv (seen n (cap n hn))
    convert hf using 1
    funext b z
    simp [field, I, reply, Series.eval]

section
omit [Request] [Design] [Forecast]

namespace Wash
variable {Ω : Cases β ρ → Avg.Port} {A : Ether β ρ} {f : Backdrop β ρ}
variable (h : Wash Ω A P f)
include h

theorem eq {b c : β} {x y : Screen ρ}
    (hx : x.2 ∈ Ω (b, x.1)) (hy : y.2 ∈ Ω (c, y.1))
    (ha : ∀ g, A g → g b x = g c y)
    (hp : ∀ g, P g → g b (x.1, x.2.1) = g c (y.1, y.2.1)) :
    f b x = f c y := by
  refine eq_of_price fun q => ?_
  obtain ⟨k, hk, hd⟩ := h.approx q
  have e : k b x = k c y := by
    refine (hk.elim (Hull.stable_eqAt b x c y) ?_).2
    rintro _ ⟨l, g, hl, hg, rfl⟩ good
    exact ⟨good, congrArg₂ (· * ·) (ha l hl) (hp g hg)⟩
  have p : Price q (f b x - k b x) := hd b _ hx
  rw [e] at p
  simpa using p.sub (show Price q (f c y - k c y) from hd c _ hy)

theorem lifts (b) : LiftsOn (f b) {z | z.2 ∈ Ω (b, z.1)} := by
  refine LiftsOn.limit fun q => ?_
  obtain ⟨k, hk, hd⟩ := h.approx q
  exact ⟨k b, (hk.good b).mono (subset_univ _), fun _ hz => (hd b _ hz).sub_symm⟩

theorem arc [ArcTheory] (b) {r : K → Screen ρ} (hr : Arc r)
    (hm : ∀ t ∈ delta, (r t).2 ∈ Ω (b, (r t).1))
    (ha : ∀ g, A g → Arc (fun t => g b (r t)))
    (hp : ∀ g, P g → Arc (fun t => g b ((r t).1, (r t).2.1))) :
    Arc (fun t => f b (r t)) := by
  choose k hk hd using h.approx
  have hq q : Arc (fun t => k q b (r t)) := by
    refine ((hk q).elim (Hull.stable_arc b hr) ?_).2
    rintro _ ⟨l, g, hl, hg, rfl⟩ good
    exact ⟨good, (ha l hl).mul (hp g hg)⟩
  apply arc_of_limZ (Eventually.of_forall hq) (l := atTop)
  intro t ht p
  filter_upwards [eventually_ge_atTop p] with q hq
  exact (hd q b _ (hm t ht)).sub_symm.mono hq
end Wash

theorem Wash.broad [ArcTheory] {Ω : Avg.Port} {A} {f}
    (h : Wash (fun _ => Ω) A (LitField w P) f) (hΩ : Avg.Wide w Ω)
    (ha : ∀ g, A g → BroadOn (fun _ => Ω) w g) :
    BroadOn (fun _ => Ω) w f := by
  rintro ⟨b, t⟩ z hz r hr hm
  refine h.arc b hr (fun _ hx => hΩ _ hz (High.snd (hm hx)))
    (fun _ hg => ha _ hg (b, t) z hz hr hm) ?_
  intro g hg
  refine (hg.1 b).hol (t, z.1) (hr.fst.pair hr.snd.fst)
    (fun _ hx => High.pair (High.fst (hm hx)) (High.fst (High.snd (hm hx))))
end

/-! ### Agreement at two spectator values -/

abbrev slice (b : Cases β ρ) (f : Ground β ρ) (x : K4) : KC := f b.1 (b.2, x)

abbrev Match (U : Set K4) (b c : Cases β ρ) (f : Ground β ρ) : Prop :=
  Set.EqOn (slice b f) (slice c f) U

omit [Request] [Design] [Forecast] [Finite ρ] [HullTheory] in
theorem slice_act (q : Palette β ρ) (m) (f) (b) :
    slice b (q.act m f) = m.op (q.rule b.1 b.2) (slice b f) := rfl

omit [Finite σ] in
theorem Console.pair {U b c} (hU : WideZ U)
    (hair : ∀ f, a.air f → Match U b c f)
    (hedge : ∀ i (m : Move), m.Legal (a.palette i).band → ∀ f g, Lifts f → Lifts g → EqOn f g U →
      EqOn (m.op ((a.palette i).rule b.1 b.2) f) (m.op ((a.palette i).rule c.1 c.2) g) U) :
    Console a w (Match U b c) where
  stable {Q} hs _ := by
    have := hs.and_forall (fun x : U =>
      Hull.stable_eqAt b.1 (b.2, x.val) c.1 (c.2, x.val))
    convert this using 1
    ext f
    exact ⟨fun h => ⟨h.1, fun x => ⟨hs.good h.1, h.2 x.prop⟩⟩,
      fun h => ⟨h.1, fun x hx => (h.2 ⟨x, hx⟩).2⟩⟩
  one := fun _ _ => rfl
  mul hf hg _ hx := congrArg₂ (· * ·) (hf hx) (hg hx)
  air hf := hair _ hf
  dx {f} hf _ i x hx := by
    have he : slice b f =ᶠ[nhdsZ x] slice c f :=
      mem_of_superset (mem_nhdsZ.mpr <| hU.near hx) (fun _ hy => hf hy)
    exact difZ_congr he (Pi.single i 1)
  edge {m f} i hm hf hw := by
    have lifts (c) : Lifts (slice c f) :=
      (hw c.1).lifts.comp ((LiftsOn.const _).pair .id) (fun _ _ => trivial)
    rw [Match, slice_act, slice_act]
    exact hedge i m hm _ _ (lifts b) (lifts c) hf

omit [Finite σ] in
theorem Reads.agree {f U b c} (h : Reads a w (Match U b c) f) :
    EqOn (f b).1 (f c).1 U ∧
    ∀ z ∈ a.Ω b, z ∈ a.Ω c → z.1 ∈ U →
    (∀ g, a.ether g → g b.1 (b.2, z) = g c.1 (c.2, z)) →
      (f b).2 z = (f c).2 z := by
  refine ⟨fun _ hx => Matrix.ext (fun i j => (h.e i j).2 hx), ?_⟩
  intro z hl hr hz he
  exact h.ham.eq (b := b.1) (c := c.1) (x := (b.2, z)) (y := (c.2, z))
    hl hr he (fun _ hg => hg.2 hz)

/-! ## Changing spectators

With credentials uniform in the sky and sky-posed terrains, we can
also run the elimination in reparametrized skies. Here is the
qualitative part of the change of spectator rule. -/

structure Camera (β ρ β' ρ' : Type) where
  i : β' → β
  π : β' → (ρ' → K) → ρ → K

section
omit [HullTheory]

namespace Camera
open scoped XPay
variable {β' ρ' : Type} (v : Camera β ρ β' ρ')

abbrev pose := casePull v.i v.π

abbrev gather {X} (f : β → (ρ → K) × X → KC) (b : β') (z : (ρ' → K) × X) : KC :=
  f (v.i b) (v.π b z.1, z.2)

def image {X} (A : (β → (ρ → K) × X → KC) → Prop) (f : β' → (ρ' → K) × X → KC) :
    Prop := ∃ g, A g ∧ f = v.gather g

def watch (a : Agency p σ β ρ) : Agency p σ β' ρ' where
  meter := a.meter
  stamps := a.stamps
  D := a.D
  Λ := a.Λ
  terrain := a.terrain.reindex v.pose
  air := v.image a.air
  wA := a.wA
  Ω b := a.Ω (v.pose b)
  ether := v.image a.ether
  relax := a.relax
  frugal := a.frugal
  noPay := a.noPay

abbrev Mild : Prop := ∀ b, Stave.Mild (v.π b)

omit [Finite σ] [Finite ρ] in
theorem palette (a : Agency p σ β ρ) (k) :
    (v.watch a).palette k = (a.palette k).relabel v.pose :=
  Terrain.palette_reindex (a.terrain.relax a.relax) _ _ _

variable {v} [ArcTheory] [Finite ρ']

omit [Request] [Design] [Forecast] in
theorem bandwidth {A : Ether β ρ} {Ω} (hv : v.Mild) (h : Bandwidth Ω w A)
    (hw : 0 ≤ w) :
    Bandwidth (fun b => Ω (v.pose b)) w (v.image A) := by
  have m (b) : Stave.Mild (fun z : Screen ρ' => (v.π b z.1, z.2)) :=
    ((hv b).comp Stave.Mild.id.fst).pair Stave.Mild.id.snd
  constructor
  · refine ⟨⟨1, h.fluid.one, rfl⟩, fun j => ⟨_, h.fluid.momentum j, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩
      exact ⟨_, h.fluid.mul hf hg, rfl⟩
    · rintro _ ⟨_, hf, rfl⟩ i
      exact ⟨_, h.fluid.dx hf i, rfl⟩
    · rintro _ ⟨_, hf, rfl⟩ i
      exact ⟨_, h.fluid.dp hf i, rfl⟩
    · obtain ⟨t, ht⟩ := h.fluid.width
      use max t 0
      rintro _ ⟨_, hf, rfl⟩ b
      exact (m b).pre (le_max_right ..) ((ht _ hf (v.i b)).mono' (le_max_left ..))
  · rintro _ ⟨_, hf, rfl⟩ b z hz
    exact (h.broad _ hf (v.pose b) z hz).comp
      (((m b.1).uniform.mono' hw).hol (b.2, z)) ((m b.1).maps_disc hw _)

omit [ArcTheory] [Finite ρ] in
theorem charge (h : a.Basic) : 0 ≤ a.t.charge := by
  refine le_trans ?_ h.meter.ok.toll.charge_min
  xpay a.meter.m.y.pos []

theorem licensed (hv : v.Mild) (h : a.Licensed) : (v.watch a).Licensed where
  meter := h.meter
  stamps := h.stamps
  down := h.down
  depth := h.depth
  lambda := h.lambda
  one := ⟨1, h.one, rfl⟩
  firm := h.firm.pull v.i v.π hv (fun _ hf => ⟨_, hf, rfl⟩)
  frugal := h.frugal
  missing := h.missing
  aperture := by
    have hc := charge h.toBasic
    have g := h.aperture
    refine {
      deserves := g.deserves.pull v.i v.π hv hc
      charge := g.charge
      budget := g.budget
      entry := g.entry
      ports := ⟨fun b => g.ports.price (v.pose b), fun b => g.ports.low (v.pose b),
        fun b => g.ports.wide (v.pose b)⟩
      bandwidth := bandwidth hv g.bandwidth (le_trans (by positivity) g.charge)
      takes := ?_ }
    rintro _ (⟨⟨i, j⟩, rfl⟩|⟨⟨i, j⟩, rfl⟩)
    · exact ⟨_, g.χ i j, rfl⟩
    · exact ⟨_, g.recip i j, rfl⟩

theorem wired (hv : v.Mild) (h : Wired a n r w) :
    Wired (v.watch a) (fun b => n (v.pose b)) r w where
  toLicensed := licensed hv h.toLicensed
  aura := h.aura.pull v.i v.π hv
  visits := h.visits
  rings := h.rings
  lo := h.lo
  hi := h.hi
  meters := h.meters
  rooms := h.rooms
  venue b := h.venue _
  reciprocal := ⟨_, h.reciprocal, rfl⟩
  vol := ⟨_, h.vol, rfl⟩
  weather := by
    rintro _ ⟨_, hf, rfl⟩ b
    have m : Stave.Mild (fun z : (ρ' → K) × K4 => (v.π b z.1, z.2)) :=
      ((hv b).comp Stave.Mild.id.fst).pair Stave.Mild.id.snd
    have hr : 0 ≤ r := by linarith [charge h.toBasic, h.lo]
    exact m.pre hr (h.weather hf (v.i b))
end Camera
end

open E.Engine (Air)

abbrev Tower (p : Plan) (σ : Type) := Agency p σ Unit (Fin 3)

/-- Cue and echoes transmitted to this sky. -/
def broadcast (a : Tower p σ) : Track Air where
  cue := {f | a.air (fun _ => Function.uncurry f)}
  move := {E | ∃ i, ∃ m : Move, m.Legal (a.palette i).band ∧
    E = fun v => m.op ((a.palette i).rule () v)}

def spectrum (a : Tower p σ) : E.Engine.Ether :=
  fun c => a.ether (fun _ => Function.uncurry c)

/-- The grammar guarantee for an effective snapshot algorithm F, in
any parametrization of skies. -/
def Scans (a : Tower p σ) (F : Air → MF → MF × OH)
    (R : Air → MF → Prop) (r w : ℝ) : Prop :=
  ∀ ⦃β ρ : Type⦄ [Finite ρ] (v : Camera Unit (Fin 3) β ρ)
    (_ : v.Mild) {P} (_ : Console (v.watch a) w P)
    (g : Bed β ρ),
    (∀ b, R (v.pose b).2 (g b)) → (∀ b, UniformZ r (setField g b)) →
    recognizes P g →
    Reads (v.watch a) w P (fun b => F (v.pose b).2 (g b))

namespace Scans
variable {t : Tower p σ} {F R}
variable (h : Scans t F R r w)
include h
omit [Finite σ]

theorem pair {v v' g g'} (hg : R v g) (hg' : R v' g')
    (hw : UniformZ r g) (hw' : UniformZ r g')
    {U} (hU : WideZ U) (he : EqOn g g' U)
    (cue : ∀ k ∈ (broadcast t).cue, EqOn (k v) (k v') U)
    (moves : ∀ E ∈ (broadcast t).move, ∀ l l', Lifts l → Lifts l' → EqOn l l' U →
      EqOn (E v l) (E v' l') U) :
    EqOn (F v g).1 (F v' g').1 U ∧
    ∀ z ∈ t.Ω ((), v), z ∈ t.Ω ((), v') → z.1 ∈ U →
      (∀ k, spectrum t k → k v z = k v' z) → (F v g).2 z = (F v' g').2 z := by
  let c : Camera Unit (Fin 3) Bool Empty := ⟨fun _ => (), fun b _ => cond b v' v⟩
  let b : Cases Bool Empty := (false,0)
  let b' : Cases Bool Empty := (true,0)
  have cp : Console (c.watch t) w (Match U b b') := by
    refine .pair hU ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact cue (Function.curry (k ())) hk
    · intro i m
      rw [c.palette]
      intro hm
      exact moves _ ⟨i, m, hm, rfl⟩
  let f : Bed Bool Empty := fun x => cond x.1 g' g
  have out := (h c (fun _ => .const _) cp f
    (by rintro ⟨_|_, x⟩; exact hg; exact hg')
    (by rintro (_|_); exact hw.pre_snd; exact hw'.pre_snd)
    (fun i j x hx => congrArg (fun m : KM => m i j) (he hx))).agree
  refine ⟨out.1, fun z hx hy hz heth => out.2 z hx hy hz ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact heth (Function.curry (k ())) hk
end Scans

abbrev Camera.id : Camera β ρ β ρ := ⟨fun b => b, fun _ z => z⟩

omit [Request] [Design] [Forecast] [HullTheory] [Finite ρ] in
theorem Camera.image_id {X} (Q : (β → (ρ → K) × X → KC) → Prop) :
    Camera.id.image Q = Q := by
  ext f
  exact ⟨by rintro ⟨_, hg, rfl⟩; exact hg, fun hf => ⟨f, hf, rfl⟩⟩

omit [HullTheory] [Finite σ] [Finite ρ] in
theorem Camera.watch_id : Camera.id.watch a = a := by
  unfold Camera.watch
  rw [Camera.image_id, Camera.image_id]
  rfl

namespace Scans
variable {t : Tower p σ} {F R}
variable (h : Scans t F R r w)
include h

omit [HullTheory] [Finite σ] in
theorem sky {P} (c : Console t w P) (g : Air → MF) (hg : ∀ b, R b (g b))
    (hw : UniformZ r (Function.uncurry g))
    (hP : recognizes P (fun b => g b.2)) :
    Reads t w P (fun b => F b.2 (g b.2)) := by
  have hh := @h Unit (Fin 3) _ Camera.id (fun _ => .id) P
  rw [Camera.watch_id] at hh
  exact hh c _ (fun b => hg _) (fun _ => hw) hP

theorem width [ArcTheory] (lic : t.Licensed) {Ω} (hΩ : t.Ω = fun _ => Ω)
    (hcost : t.wA ≤ w) (g : Air → MF) (hg : ∀ b, R b (g b))
    (hw : UniformZ r (Function.uncurry g)) :
    UniformZ w (fun z : Air × K4 => (F z.1 (g z.1)).1 z.2) ∧
    let H := fun z : Screen (Fin 3) => (F z.1 (g z.1)).2 z.2
    LiftsOn H (univ ×ˢ Ω) ∧
    ∀ b z, z ∈ Ω → Hol H (disc w (b, z)) := by
  have out := h.sky .full g hg hw (fun _ _ => trivial)
  have hW := out.ham
  have port := lic.aperture.ports.wide ((),0)
  have band := lic.aperture.bandwidth.mono hcost
  rw [hΩ] at hW port band
  refine ⟨?_, (hW.lifts ()).mono (fun _ hx => hx.2), fun b =>
    hW.broad (fun x hx => (disc_anti hcost).trans (port x hx)) band.broad ((), b)⟩
  exact UniformZ.matrix (fun i j => (out.e i j).1 ())
end Scans

/-! ## Inflated sky -/

open E.Engine (View Site Space Oracle TintAux Load)
variable [ArcTheory] {i : Type} [Finite i]

namespace Inflate
section
open Stave

omit [Request] [Design] [Forecast] [HullTheory]

abbrev Slots (ρ i : Type) := ρ ⊕ Fin 3 ⊕ i
abbrev Tall (ρ i : Type) := (ρ → K) × Site i
abbrev Image (ρ i : Type) := (ρ → K) × View i

abbrev packed (z : Tall ρ i) : (Slots ρ i → K) × K4 :=
  (Sum.elim z.1 (Sum.elim z.2.1 z.2.2.1), z.2.2.2)

abbrev projected (z : Image ρ i) : Screen (Slots ρ i) :=
  (Sum.elim z.1 (Sum.elim z.2.1 z.2.2.1), z.2.2.2)

abbrev sky (v : Slots ρ i → K) : Air := fun j => v (.inr (.inl j))

abbrev high : Camera Unit (Fin 3) Unit (Slots ρ i) :=
  ⟨id, fun _ => sky⟩

abbrev read (z : (Slots ρ i → K) × K4) : Tall ρ i :=
  ((fun j => z.1 (.inl j)), sky z.1, (fun j => z.1 (.inr (.inr j))), z.2)

theorem high_mild : Camera.Mild (high (ρ := ρ) (i := i)) :=
  fun _ => Mild.pi (fun _ => Mild.id.apply _)

theorem read_mild : Stave.Mild (read (ρ := ρ) (i := i)) :=
  Mild.pair (Mild.pi fun _ => Mild.id.fst.apply _) <|
    ((high_mild ()).comp Mild.id.fst).pair <|
      Mild.pair (Mild.pi fun _ => Mild.id.fst.apply _) Mild.id.snd

private theorem mild {X R : Type} [Prices X] [AddCommGroup X] [Module K X] [Arcs X]
    [Cart X] [Reps X R]
    [AddCommGroup R] [Module ℝ R] [RepsCart X R] :
    Stave.Mild (fun z : (ρ → K) × Air × (i → K) × X =>
      ((Sum.elim z.1 (Sum.elim z.2.1 z.2.2.1)), z.2.2.2)) := by
  refine Mild.pair (Mild.pi ?_) Mild.id.snd.snd.snd
  rintro (j|j|j)
  · exact Mild.id.fst.apply _
  · exact Mild.id.snd.fst.apply _
  · exact Mild.id.snd.snd.fst.apply _

theorem packed_mild : Stave.Mild (packed (ρ := ρ) (i := i)) := mild

theorem projected_mild : Stave.Mild (projected (ρ := ρ) (i := i)) := mild

abbrev fromGround (f : Ground Unit (Slots ρ i)) (z : Tall ρ i) : KC :=
  f () (packed z)

abbrev emit (q : Palette Unit (Fin 3)) (m : Move) (v : Air) :=
  m.op (q.rule () v)

omit [ArcTheory] [Finite ρ] [Finite i]
theorem act (q : Palette Unit (Fin 3)) (m : Move) (f : Ground Unit (Slots ρ i)) :
    fromGround ((q.relabel high.pose).act m f) =
      Oracle.echo (emit q m) (fromGround f) := by
  unfold fromGround Palette.act Oracle.echo emit
  rfl
end

omit [Finite σ] in
theorem console {P : Space (Tall ρ i)} {t : Tower p σ} {o : Oracle} {l : Load}
    (h : o.Aura l P) (hc : o.cue l = broadcast t) :
    Console (high.watch t) w (fun f => P (fromGround f)) where
  stable s _ :=
    s.comap h.stable
      ((Hull.normal_pull id (fun _ => packed_mild.uniform.lifts)).mono (fun _ => s.good))
  one := h.one
  mul := h.mul
  air := by
    rintro _ ⟨f, hf, rfl⟩
    have he : Function.curry (f ()) ∈ (o.cue l).cue := by rw [hc]; exact hf
    exact h.signal he
  dx hf _ j := h.dx hf _
  edge {m f} j := by
    rw [Camera.palette]
    intro hm hf _
    rw [act]
    apply h.echo _ hf
    rw [hc]
    exact ⟨j, m, hm, rfl⟩
end Inflate

open Inflate
omit [Finite σ] in
theorem Scans.preserve {P : Space (Tall ρ i)} {t : Tower p σ}
    {o : Oracle} {l : Load} (h : o.Aura l P) (h0 : 0 ≤ o.w)
    (hc : o.cue l = broadcast t) (he : o.ether l = spectrum t)
    (hΩ : t.Ω = fun _ => o.Ω)
    (s : Scans t (fun v g => (o.serve l v g, o.light l v g)) (o.Ready l) o.w w)
    {m} (hm : o.FrameReady l m) (hmP : P.Matrix m) :
    P.Matrix (o.densities l m) ∧ TintAux o.Ω (o.ether l) P (o.rays l m) := by
  let g : Bed Unit (Slots ρ i) := fun b x => m (Inflate.read (b.2, x))
  have out := s high high_mild (console h hc) g
    (fun b => hm (fun j => b.2 (.inl j)) _ (fun j => b.2 (.inr (.inr j))))
    (fun _ => read_mild.pre h0 (.matrix (fun j k => h.width (hmP j k)))) hmP
  refine ⟨fun j k => (out.e j k).2, ?_⟩
  have eq : (high (ρ := ρ) (i := i) |>.watch t).Ω = fun _ => o.Ω := by
    funext b
    change t.Ω _ = _
    rw [hΩ]
  have light := out.ham
  rw [eq] at light
  refine wash_pull light id (fun _ => projected) (fun _ => projected_mild.uniform.lifts)
    (fun _ _ hx => hx) ?_
  rintro _ ⟨k, f,⟨x, hx, rfl⟩, hf, rfl⟩
  refine ⟨Function.curry (x ()), fromGround f, ?_, hf.2, rfl⟩
  rw [he]
  exact hx

omit [Request] [Design] [Forecast] in
theorem normal [ChartTheory] {q : Palette Unit (Fin 3)} {m : Move} {η cost}
    (hq : q.Quality w η cost) (hm : m.Legal q.band) :
    Hull.IsNormal
      (fun (f : Unit → Tall ρ i → KC) (u : Unit) => Oracle.echo (emit q m) (f u)) := by
  let c : Camera Unit (Fin 3) Unit (Slots ρ i) := high
  have hw := (ChartTheory.vision (hq.relabel c.i c.π high_mild)).normal_act hm
  have hin : Hull.IsNormal
      (fun (f : Unit → Tall ρ i → KC) b z => f b (Inflate.read z)) :=
    Hull.normal_pull id (fun _ => read_mild.uniform.lifts)
  have ho : Hull.IsNormal
      (fun (f : Ground Unit (Slots ρ i)) (_ : Unit) => fromGround f) :=
    Hull.normal_pull (fun _ => ()) (fun _ => packed_mild.uniform.lifts)
  have ht := hw.comp hin (fun _ => hin.good)
  convert ho.comp ht (fun _ => ht.good) using 1
  funext f u
  rw [act]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era

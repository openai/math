module

import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Solver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.RadiantBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cord
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance

/-!
# Desk calculus

`Warm` is our basic analytic run specification. We sequence
it, always passing the *whole* environment and supplied proxy
option as inputs to each stage. Only profiles and auxiliary data
need transforming. Half-open agreement for proxy substitution is
key to this construction.

Also here: the proxy tape adapter (for an elementary operation),
time/price utilities.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketExpression
open LocalizedVorticity SDK Book Set
open scoped FastVector Finance

/-! ## Sequencing -/

variable {c : LocalizedVorticity.Caps} {E : ℝ}
  {S T : LocalizedVorticity.MotionSchedule} {A : Set R3} {a b : ℝ}

theorem Accept.mono {q I I'} (hq : Accept c I q) (h : I' ⊆ I) : Accept c I' q := by
  cases q
  · trivial
  · exact Caps.IsProxy.mono hq h

theorem Trial.mono {m q I I'} (hq : Trial m I q) (h : I' ⊆ I) : Trial m I' q := by
  rcases hq with rfl | ⟨v, rfl, hv⟩
  · exact .closed
  · exact .supply (hv.mono h)

variable {X Y Z : Type} {β U V W U' V' : Type*}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.Packet.Book.Consecutive.fst
    (j : Consecutive S T)
    {e} {f : X → LocalizedVorticity.VF} {q} (h : Pass c E (S.seq T) e f q) :
    Pass c E S e f q :=
  ⟨h.mild.mono j.left_subset, h.profiles, h.accept.mono j.left_subset⟩

theorem _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.Packet.Book.Consecutive.snd
    {L : Tip Y} (j : Consecutive L.score T)
    (hl : Polished c E L) {e} {f : X → LocalizedVorticity.VF} {q}
    (h : Pass c E (L.score.seq T) e f q) :
    Pass c E T e (L.profile e) q :=
  ⟨h.mild.mono j.right_subset, hl.profiles
    (Packet.Book.Consecutive.fst j h).mild, h.accept.mono j.right_subset⟩

def Report.seq (l : Report V) (r : Report V') (b : ℝ)
    (combine : V → V' → W) : Report W :=
  ⟨LocalizedVorticity.splice b l.J r.J, combine l.data r.data⟩

/-- Run two desks, feeding data forward. -/
def Desk.seq (L : Desk X Y β U V) (R : Desk Y Z β U' V')
    (send : V → U') (combine : V → V' → W) :
    Desk X Z β U W where
  toTip := R.toTip.pre L.score
  owner := LocalizedVorticity.splice L.score.b L.owner R.owner
  run e f q x :=
    let l := L.run e f q x
    l.seq (R.run e (L.profile e) q (send l.data)) L.score.b combine

variable {tu : GlassTest U} {tv : GlassTest V} {tu' : GlassTest U'} {tv' : GlassTest V'}
  {tw : GlassTest W} {ok : U → Prop} {ok' : U' → Prop}

section

variable {L : Desk X Y β U V} {R : Desk Y Z β U' V'}
  {send : V → U'} {combine : V → V' → W}

theorem Warm.seq [c.Funds] (j : Consecutive L.score R.score)
    (hl : Warm c E L ok tu tv) (hr : Warm c E R ok' tu' tv')
    (hs : ∀ {e f q x}, Pass c E L.score e f q → ok x → ok' (send (L.run e f q x).data))
    (ts : ∀ {m y}, tv m y → tu' m (fun z => send (y z)))
    (tc : ∀ {m y y'}, tv m y → tv' m y' → tw m (fun z => combine (y z) (y' z))) :
    Warm c E (L.seq R send combine) ok tu tw where
  toPolished := hr.toPolished.pre j
  plain h hx := (hl.plain (Packet.Book.Consecutive.fst j h) hx).seq
    (hr.plain (Packet.Book.Consecutive.snd j hl.toPolished h)
      (hs (Packet.Book.Consecutive.fst j h) hx)) j.eq
  pace h hx hk hb hp := pace_splice j.eq
    (hl.pace (Packet.Book.Consecutive.fst j h) hx hk hb (hp.mono j.left_subset))
    (hr.pace (Packet.Book.Consecutive.snd j hl.toPolished h)
      (hs (Packet.Book.Consecutive.fst j h) hx) hk hb (hp.mono j.right_subset))
  test te tf tq tx h hx := by
    have left z hz := Packet.Book.Consecutive.fst j (h z hz)
    obtain ⟨jl, yl⟩ := hl.test (te.mono j.left_subset) tf (tq.mono j.left_subset) tx left hx
    have ty := hl.test_profile (te.mono j.left_subset) (fun z hz => (left z hz).mild)
    obtain ⟨jr, yr⟩ := hr.test (te.mono j.right_subset) ty (tq.mono j.right_subset) (ts yl)
      (fun z hz => Packet.Book.Consecutive.snd j hl.toPolished (h z hz))
      (fun z hz => hs (left z hz) (hx z hz))
    exact ⟨tape_glue jl jr _, tc yl yr⟩
  plug {e f x q} h hx he := by
    let l := L.run e f none x
    let r := R.run e (L.profile e) none (send l.data)
    change EqOn q (c.proxyOf (splice L.score.b l.J r.J)) (L.score.seq R.score).J at he
    have el : EqOn q (c.proxyOf l.J) L.score.J :=
      fun _ ht => (he (j.leftJ ht)).trans (congrArg c.project (ite_eq_left ht.2))
    have er : EqOn q (c.proxyOf r.J) R.score.J :=
      fun _ ht => (he (j.rightJ ht)).trans
        (congrArg c.project (ite_eq_right (j.eq.le.trans ht.1).not_gt))
    simp only [Desk.seq]
    rw [hl.plug (Packet.Book.Consecutive.fst j h) hx el,
      hr.plug (Packet.Book.Consecutive.snd j hl.toPolished h)
      (hs (Packet.Book.Consecutive.fst j h) hx) er]
  same hv := by
    intros
    simp only [Desk.seq]
    rw [hl.same (hv.mono j.leftJ), hr.same (hv.mono j.rightJ)]

theorem Secure.seq {i o i' o' r}
    (hl : Secure L i o) (hr : Secure R i' o')
    (ss : ∀ {vis x y}, o vis x y → i' vis (send x) (send y))
    (sc : ∀ {vis x y x' y'}, o vis x y → o' vis x' y' →
      r vis (combine x x') (combine y y')) :
    Secure (L.seq R send combine) i r := by
  intro vis e f v x y h
  obtain ⟨l, jl⟩ := hl vis e f v h
  obtain ⟨r, jr⟩ := hr vis e (L.profile e) v (ss l)
  refine ⟨sc l r, ?_⟩
  intro t
  dsimp only [Desk.seq, Report.seq, LocalizedVorticity.splice]
  split
  · exact jl t
  · exact jr t

end

/-! ## Adapters -/

def Report.map (r : Report V) (post : V → V') : Report V' := ⟨r.J, post r.data⟩

variable {β' : Type*}

/-- Repurpose a desk for another use at the same stage (transform the auxiliary
computation interface; doesn't change score, profile or emission). -/
def Desk.map (L : Desk X Y β U V) (pre : U' → U) (post : V → V') (badge : β → β') :
    Desk X Y β' U' V' where
  toTip := L.toTip
  owner t := badge (L.owner t)
  run e f q x := (L.run e f q (pre x)).map post

theorem Warm.map {L : Desk X Y β U V} (hl : Warm c E L ok tu tv)
    {pre : U' → U} {post : V → V'} {badge : β → β'}
    (hp : ∀ {x}, ok' x → ok (pre x))
    (tp : ∀ {m x}, tu' m x → tu m (fun z => pre (x z)))
    (tv'proof : ∀ {m v}, tv m v →
      (∀ z ∈ disk, ∃ e f q x, Pass c E L.score e f q ∧ ok' x ∧
        v z = (L.run e f q (pre x)).data) →
      tv' m (fun z => post (v z))) :
    Warm c E (L.map pre post badge) ok' tu' tv' where
  toPolished := hl.toPolished
  plain h hx := hl.plain h (hp hx)
  pace h hx := hl.pace h (hp hx)
  test te tf tq tx h hx := by
    obtain ⟨j, y⟩ := hl.test te tf tq (tp tx) h (fun z hz => hp (hx z hz))
    exact ⟨j, tv'proof y (fun z hz => ⟨_, _, _, _, h z hz, hx z hz, rfl⟩)⟩
  plug h hx he := congrArg (·.map post) (hl.plug h (hp hx) he)
  same he := congrArg (·.map post) (hl.same he)

/-- Proxy passed to an individual instruction.
Clip also in closed mode, so even instructions reading
outside their interval are insensitive to what was supplied there. -/
def feed (c : LocalizedVorticity.Caps) (S : LocalizedVorticity.MotionSchedule)
    (q : Option Tape) (J : Tape) : Tape :=
  S.J.indicator (q.getD (c.proxyOf J))

theorem feed_agrees (c : LocalizedVorticity.Caps) (S : LocalizedVorticity.MotionSchedule) (J : Tape) :
    EqOn (feed c S none J) (c.proxyOf J) S.J :=
  fun _ ht => indicator_of_mem ht _

theorem feed_plug {q J : Tape} (h : EqOn q (c.proxyOf J) S.J) :
    feed c S (some q) J = feed c S none J :=
  indicator_congr h

theorem feed_same {q q' : Tape} (c : LocalizedVorticity.Caps) (h : EqOn q q' S.J) (J : Tape) :
    feed c S (some q) J = feed c S (some q') J :=
  indicator_congr h

theorem feed_proxy [c.Funds] (hp : Shield.ProxyLaw c) (he : c.Allows E)
    {q e J} (hq : Accept c S.I q) (hj : Radiant c E S e J) :
    c.Proxy S.I (feed c S q J) := by
  have : c.Proxy S.I (q.getD (c.proxyOf J)) := by
    cases q
    · exact hp.valid he.1 hj
    · exact hq
  exact (Caps.Proxy.indicator_Ico (this.mono Ico_subset_Icc_self)).mono (subset_univ _)

theorem feed_test (hp : Shield.ProxyLaw c)
    {m q} {e : ℂ → LocalizedVorticity.Env} {J}
    (hq : Trial m S.I q) (tj : TestTape m univ J)
    (hj : ∀ z ∈ disk, LocalizedVorticity.Radiant c E S (e z) (J z)) :
    TestTape m S.I (fun z => feed c S (q z) (J z)) := by
  have tv : TestTape m S.I (fun z => (q z).getD (c.proxyOf (J z))) := by
    rcases hq with rfl | ⟨v, rfl, hv⟩
    · exact fun _ ht => hp.test_slice hj ht (tj _ trivial)
    · exact hv
  exact (tape_box (tv.mono Ico_subset_Icc_self)).mono (subset_univ _)

/-! ## Padding the board with zero values -/

section Padding
open Function

/-- Trim inlet board, fetching padding profiles by `source`. -/
def Desk.trim (L : Desk Y Z β U V) (source : Y → X) :
    Desk X Z β U V where
  toTip := L.toTip
  owner := L.owner
  run e g := L.run e (g ∘ source)

theorem Pass.trim (source : Y → X) {e g q}
    (h : Pass c E S e g q) : Pass c E S e (g ∘ source) q :=
  ⟨h.mild, fun _ => h.profiles _, h.accept⟩

theorem Warm.trim {L : Desk Y Z β U V} (hl : Warm c E L ok tu tv) (source : Y → X) :
    Warm c E (L.trim source) ok tu tv where
  toPolished := hl.toPolished
  plain h := hl.plain (h.trim _)
  pace h := hl.pace (h.trim _)
  test te tf tq tx h := hl.test te (fun _ => tf _) tq tx (fun z hz => (h z hz).trim source)
  plug h := hl.plug (h.trim _)
  same he := hl.same he

theorem shadow_trim {f : X → Y} {source} (hs : LeftInverse source f)
    {B : LocalizedVorticity.Board Z} {pos : Y → R3} {e g p y J P G}
    (hh : LocalizedVorticity.Shadow c S (c.cut E pos) B e
      (encode (g ∘ source) (extend f p 0)) y J P G) :
    LocalizedVorticity.Shadow c S (c.cut E (pos ∘ f)) B e (encode g p) y J P G := by
  have hi := hs.injective
  let a := encode (g ∘ source) (extend f p 0)
  have hae : a ∘ f = encode g p := by
    funext i
    simp only [a, Function.comp_apply, encode, hi.extend_apply, hs i]
  rw [← hae, ← one_mul P]
  refine hh.pre (Cord.pad c (c.cut E pos) (y := a) hi ?_)
  intro i h
  change extend f p 0 i • _ = _
  rw [extend_apply' _ _ _ h, Pi.zero_apply, zero_smul]

end Padding

/-! ## Duration and pricing -/

variable {k n w : ℕ} {z : R3}

abbrev tick (c : LocalizedVorticity.Caps) := c.N ^ (-100 : ℝ)

/-- Small number of steps; e.g., we can afford the product of that many shadow prices. -/
def Few (c : LocalizedVorticity.Caps) (k : ℕ) := (k : ℝ) ≤ c.M ^ (1e-10 : ℝ)

section
variable [c.Funds]

theorem Bench.few (hb : Bench c E A z w n) (hk : k ≤ n + 1) : Few c k := by
  have hl : ((n + 1 : ℕ) : ℝ) ≤ c.M ^ (1e-10 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; pay [hb.lanes]
  exact (Nat.cast_le.mpr hk).trans hl

theorem Few.price (hk : Few c k) (u v : ℕ) (huv : u < v) :
    (c.u u) ^ k ≤ c.u v := by
  unfold Few at hk
  rw [← Real.rpow_natCast]
  exact (c.pow_u_bump u 1 (by pay [hk])).trans (c.u_mono huv)

theorem Few.ticks (hk : Few c k) (hl : b - a ∈ Icc (beat c) 1) :
    Steps (tick c) k a b := by
  unfold Few at hk
  exact ⟨le_trans (by pay [hk]) hl.1, hl.2⟩

theorem Few.beats (hk : Few c k) (hl : Duration c a b) :
    Steps (beat c) k a b := by
  unfold Few at hk
  exact ⟨le_trans (by pay [hk]) hl.1, hl.2⟩

theorem Duration.beat (hl : Duration c a b) : b - a ∈ Icc (beat c) 1 :=
  ⟨le_trans (by pay []) hl.1, hl.2⟩

end

/-! ## Disk runs and estimates -/

theorem Warm.hol {D : Desk X Y β U V} (hd : Warm c E D ok tu tv)
    {e f q x} (h : Pass c E D.score e f q) (tx : tu .hol x)
      (hx : ∀ z ∈ disk, ok (x z)) :
    TestTape .hol univ (fun z => (D.run e f q (x z)).J) ∧
      tv .hol (fun z => (D.run e f q (x z)).data) := by
  have tq : Trial .hol D.score.I (fun _ => q) := by
    cases q
    · exact .closed
    · exact .supply (fun _ _ => TestVF.hol_const)
  exact hd.test TestEnv.hol_const
    (fun _ => TestVF.hol_const) tq tx (fun _ _ => h) hx

variable {F : Fam} {x y : Value F} {r ρ M : ℝ}

/-- Two close inputs: disk through both. -/
theorem apart_disk (hr : 0 < r) (h : ApartBy (ρ * r) x y) :
    ∃ p, p (r : ℂ) = x ∧ p 0 = y ∧ TestValue .hol p ∧ ∀ z ∈
      disk, ApartBy ρ (p z) y := by
  let p (z : ℂ) : Value F := fun i j => y i j + z * (x i j - y i j) / r
  refine ⟨p, ?_, by funext; simp [p], ?_, ?_⟩
  · funext
    unfold p
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne'), add_sub_cancel]
  · exact fun _ _ => DifferentiableOn.add (differentiableOn_const _)
      ((differentiableOn_id.mul_const _).div_const _)
  · intro z hz i j
    unfold p
    rw [add_sub_cancel_left, norm_div, norm_mul, Complex.norm_of_nonneg hr.le, div_le_iff₀ hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le).trans (h i j)

theorem schwarz [NormedAddCommGroup U] [NormedSpace ℂ U]
    {f : ℂ → U} (hr : r ∈ Ico 0 1) (t : DifferentiableOn ℂ f disk)
    (h : ∀ z ∈ disk, ‖f z‖ ≤ M) : ‖f r - f 0‖ ≤ (M + M) * r := by
  have h1 : (r : ℂ) ∈ disk :=
    mem_ball_zero_iff.mpr ((Complex.norm_of_nonneg hr.1).trans_lt hr.2)
  have k := Holo.dist_le zero_lt_one t h h1
  rwa [dist_zero_right, Complex.norm_of_nonneg hr.1, dist_eq_norm_sub, div_one, two_mul] at k

end StableCascade.PacketExpression

end

end OAI.MathematicalPhysics.NavierStokes

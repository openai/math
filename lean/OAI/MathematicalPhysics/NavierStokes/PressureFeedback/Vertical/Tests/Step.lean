module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Tests.Profiles
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.PrioriEstimates


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Application to candidates

Probe weights are key. In the final estimate we price with 1 for mean and
δ for oscillation. At the endpoints of the possible range of δ, the ratio
between prices can be too large for absorbing probe-dependent coefficient
errors. So for testing we use slightly larger weights, with a better bound
on the ratio, still such that we can apply the frozen stability estimates.
-/

noncomputable section
namespace PressureFeedback.Vertical.Tests

open Relay PressureFeedback Analysis.AsymptoticField Set Sieve
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]
variable [param : Params]

variable {g : Deck} {e : Ship} {x : AsymptoticVector3} {b : ℝ}
open Real (exp)

/-- The oscillation price is proportional to the rise. -/
@[expose] public def Linked (e : Ship) (g : Deck) :=
  ∃ c > 0, ∀ t ∈ g.span, ∀ x, g.delta (t, x) = c * exp (e.rise t x)

public lemma linked (a : e.Grows g) : Linked e g := by
  refine ⟨exp (-(Expo.gain/2)), Real.exp_pos _, fun t _ x => ?_⟩
  rw [a.delta t x, sub_eq_add_neg, Real.exp_add, mul_comm]

public lemma linked_skim (a : e.Grows g) : Linked e (g.skim e.early) := by
  refine ⟨1, zero_lt_one, fun t ht x => ?_⟩
  rw [one_mul, a.low x t ht.2, Real.exp_zero]
  rfl

lemma rescale {δ w w' m f h} (s : Sound.Stable e g x m δ w f)
    (p : 0 < h) (eq : ∀ t ∈ g.span, w' t = h * w t) :
    Sound.Stable e g x m δ w' f := by
  have soft {a d} : Sound.Soft g w' a d ↔ Sound.Soft g w a (d*h) := by
    unfold Sound.Soft
    refine forall₂_congr fun t ht => ?_
    rw [eq t ht, mul_assoc]

  intro ξ hh a q va vq d hd b c
  rw [soft, soft, mul_assoc]
  refine s ξ hh va vq _ (mul_nonneg hd p.le) (soft.mp b) fun t ht => ?_
  rw [mul_assoc, ← eq t ht]
  exact c t ht

abbrev noneCut : Sound.Discount := fun _ _ => 1

/-- Slackened prices with balanced mean/oscillation ratio. -/
def weights (g : Deck) (x : AsymptoticVector3) : Weight :=
  fun m t => if m = 0 then max 1 (exp (2 * param.B 850 - Expo.gain/2) * g.delta (t, x))
    else ShearAmplifier.cap 850 * g.delta (t, x)

variable [Separated param]

omit [Separated param] in
lemma same (r : Range e g b) {y} (hy : y ∈ tube x) (t : 𝓡) :
    g.delta (t, y) = g.delta (t, x) :=
  r.locality x y (close hy) t

lemma weights_ratio (r : Range e g b) (x)
    (m k : 𝓡) (t) :
    tau * weights g x k t ≤ loss * weights g x m t := by
  obtain ⟨lo, hi⟩ := r.spread t x
  unfold weights tau loss
  split_ifs <;> trop [lo, hi]

lemma rates (r : Range e g b) (hx : x ∈ g.W) (link : Linked e g)
    (stable : ∀ x ∈ g.W, Sound.Standard e g x) :
    Rates e g (tube x) standard noneCut (weights g x) 0 := by
  have low (m) : ∀ t ∈ g.span, exp (-(Expo.gain/2)) ≤ weights g x m t := by
    intro t ht
    unfold weights
    split <;> trop [(r.spread t x).1]
  have mono (m) : MonotoneOn (weights g x m) g.span := by
    intro _ ht _ hu h
    have d := r.mono x h
    unfold weights
    split
    · exact max_le_max le_rfl (mul_le_mul_of_nonneg_left d (Real.exp_pos _).le)
    · exact mul_le_mul_of_nonneg_left d (Real.exp_pos _).le
  refine {
    recover := recover_standard
    cut := fun _ _ => ⟨NearlyInternalOn.const _, fun _ _ => norm_one.le⟩
    min := ⟨_, Real.exp_pos _, fun m _ => low m⟩
    mono := fun m _ => mono m
    ratio := fun m _ k _ t _ => weights_ratio r x m k t
    stable := ?_ }
  intro m hm y hy
  have yw := inside r.toYard.wide hx hy
  by_cases h : m = 0
  · subst m
    exact (stable y yw).mean _ (fun t ht => (Real.exp_pos _).trans_le (low 0 t ht)) (mono 0)
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨c, p, l⟩ := link
  refine rescale ((stable y yw).osc i)
    (mul_pos (show 0 < ShearAmplifier.cap 850 from Real.exp_pos _) p) (fun t ht => ?_)
  rw [weights, ite_eq_right h, ← same r hy t, l t ht y, mul_assoc]

/-! ### Defect estimate -/

variable {ξ L : 𝓡} {d : ℝ}

lemma defect_cheap (r : Range e g b) (hx : x ∈ g.W) (fit : Fits 0 ξ L)
    {f : RealField} (s : ∀ t ∈ g.span, Slice (tube x) t f)
    (hd : 0 ≤ d) {f' : RealField} (eq : EqOn f f' g.here) (cost : g.Costs f' d) :
    Cheap g (tube x) standard (weights g x) ξ L (parts f) d := by
  intro t ht i m hm φ h p hp
  have ok := r.ok t ht x hx
  refine (openBox fit.1).test h ((s t ht).partsNI i) (fun q hq => ?_) hp
  refine ((s t ht).proj_bound (A := d) (B := g.delta (t, x) * d)
    ?_ (recover_standard.int hm) i hq).trans ?_
  · intro y hy
    have yw := inside r.toYard.wide hx hy.1
    rw [← same r hy.1 t,
      show Deck.cycle f (t, y) = Deck.cycle f' (t, y) from funext fun _ => eq ⟨ht, yw, trivial⟩,
      eq (x := (t, y)) ⟨ht, yw, trivial⟩]
    exact cost t ht _ yw _
  · unfold weights
    split <;> trop [ok, hd]

lemma pulse_zero (r : Range e g b) (fit : Fits 0 ξ L)
    {v : RealField} {b'} (j : g.Symbol b' Ship.boom v)
    {t} (ht : t ∈ g.span) {φ} (h : Window φ) (i m) :
    EqOn (Y ξ L φ m (parts v t i)) 0 (Box g.W) := by
  obtain ⟨_, c⟩ := coarseJet (j.apply i) ht
  have z : EqOn (W ξ L φ (parts v t i)) 0 (Box g.W) :=
    fun _ hp => W_zero h (c.along fit.1 r.toYard.wide hp) (by trop [fit.1, fit.2])
  intro p hp
  rw [Y_apply, (proj m).congr z hp, map_zero]

variable {c : Call} {h : ℝ} {post : Post} {l : Leaf}

abbrev balance (g : Deck) (l : Leaf) := lhs g noneCut l.a (l.grad g)

omit param [Separated param] in
lemma balance_eq (p : Pt) :
    balance g l p = l.k p + g.B p *ᵥ intervalIntegral g.start p.1 (fun t => l.a (t, p.2)) := by
  simp [balance, lhs, Leaf.grad, Leaf.v, noneCut]

lemma outer (r : Range e g b) (hx : x ∈ g.W) (out : x ∉ g.core) (fit : Fits 0 ξ L)
    (v : Candidate g b h post l) :
    Cheap g (tube x) standard (weights g x) ξ L (parts (balance g l)) 0 := by
  intro t ht i m _ φ win p hp
  have z : EqOn (parts (balance g l) t i) 0 (Box (tube x)) := by
    intro y hy
    have yw := inside r.toYard.wide hx hy.1
    have lab := g.here_labels b (show (t, y) ∈ g.here from ⟨ht, yw, trivial⟩)
    have outside := inside r.core.compl out hy.1
    rw [parts, balance_eq, v.core _ lab outside, r.flux _ lab,
      r.supported _ ⟨yw, fun h => outside (r.active_core h)⟩]
    simp
  rw [(openBox fit.1).congr win z hp, map_zero, Pi.zero_apply, norm_zero, zero_mul]

lemma balance_price (r : Range e g b) (hx : x ∈ g.W) (fit : Fits 0 ξ L)
    (va : g.Weft h l.a) (vq : g.Weft h (l.grad g)) (hd : 0 ≤ d)
    (vert : Vertically g c) (cost : g.Costs (l.defect g c.pulse) d) :
    Cheap g (tube x) standard (weights g x) ξ L (parts (balance g l)) d := by
  obtain ⟨_, f, j, eq⟩ := vert
  have sub := inside r.toYard.wide hx
  have k : Cheap g (tube x) standard (weights g x) ξ L (parts (balance g l - f)) d :=
    defect_cheap r hx fit (fun t ht =>
      (lhsSlice r sub va vq ht (.const _)).sub (slice j.weft sub ht)) hd
      (fun p hp => by rw [Pi.sub_apply, balance_eq, eq hp]; rfl) cost
  intro t ht i m hm φ win p hp
  have e : parts (balance g l - f) t i = parts (balance g l) t i - parts f t i := by
    ext; simp [parts]
  have z := pulse_zero r fit j ht win i m (show p ∈ Box g.W from ⟨sub hp.1, trivial⟩)
  have b := k t ht i m hm φ win p hp
  rwa [e, map_sub, Pi.sub_apply, z, Pi.zero_apply, sub_zero] at b

/-! ### Tails -/

def Tight (g : Deck) (x : AsymptoticVector3) (ξ L : 𝓡) (a : RealField) (d : ℝ) :=
  Valid g standard (tube x) (parts a) ∧
  Cheap g (tube x) standard (weights g x) ξ L (parts a) (amp * d) ∧
  (x ∉ g.core → Cheap g (tube x) standard (weights g x) ξ L (parts a) (amp * 0))

lemma tail (r : Range e g b) {a : RealField} (hd : 0 ≤ d)
    (k : ∀ x ∈ g.W, ∀ ξ L, Fits 0 ξ L → Tight g x ξ L a d) : Tail g d a := by
  intro ξ L fit φ win
  constructor
  · intro t ht x hx θ
    obtain ⟨v, p, _⟩ := k x hx ξ L fit
    have de := r.ok t ht x hx
    have n : 0 ≤ ShearAmplifier.cap 855 * d := mul_nonneg (Real.exp_pos _).le hd
    refine test_cost v (openBox fit.1) win ht recover_standard p
      (p := (x, θ)) ⟨center, trivial⟩ n (mul_nonneg de n) ⟨0, by simp⟩ ?_ ?_
    · rw [weights, ite_eq_left rfl]
      unfold amp
      trop [de, hd, (r.spread t x).2]
    · intro m _ ne
      rw [weights, ite_eq_right ne]
      unfold amp
      trop [de, hd]
  · rintro ⟨t, x, θ⟩ ⟨ht, hx, _⟩ out
    obtain ⟨v, _, p⟩ := k x hx ξ L fit
    exact norm_le_zero_iff.mp (test_bound v (openBox fit.1) win ht recover_standard
      (p out) (p := (x, θ)) ⟨center, trivial⟩ le_rfl (by simp))

/-- Frozen stability for candidates gives packet testing at high frequencies. -/
public theorem tails [FinalInsertion.Master.Law] (r : Range e g b) (link : Linked e g)
    (stable : ∀ x ∈ g.W, Sound.Standard e g x) :
    Tails g b := by
  intro c vertically h rate post l v d hd cost
  suffices k : ∀ x ∈ g.W, ∀ ξ L, Fits 0 ξ L →
      Tight g x ξ L l.a d ∧ Tight g x ξ L (l.grad g) d from
    ⟨tail r hd fun _ hx _ _ f => (k _ hx _ _ f).1,
      tail r hd fun _ hx _ _ f => (k _ hx _ _ f).2⟩
  intro x hx ξ L fit
  have sub := inside r.toYard.wide hx
  have q := v.grad (r.F.mono le_rfl (le_trans (by separate) rate)) r.tame
  have a := vector v.a sub
  have qv := vector q sub
  have ja := v.a.toSymbol.weft
  have jq := q.toSymbol.weft
  have divcurl := constraints r.toYard sub ja jq
    (fun θ t ht => v.div θ t (g.span_subset_sea b ht))
    (fun θ t ht => v.curl θ t (g.span_subset_sea b ht))
  have app := fun d => local_real (d := d) (setup r hx fit.1)
    (rates r hx link stable) fit a qv divcurl
  obtain ⟨p, p'⟩ := app d hd (balance_price r hx fit ja jq hd vertically cost)
  have z := fun out => app _ le_rfl (outer r hx out fit v)
  exact ⟨⟨a, p, fun h => (z h).1⟩, qv, p', fun h => (z h).2⟩

/-!
## Application to high modes and conclusion of packet testing
-/

variable {m : 𝓡}

theorem single_rates (a : e.Ready g) (xmem : x ∈ g.lanes)
    (st : ∀ x ∈ g.lanes, Sound.Large e g x)
    (i : m ∈ cInt) (lo : 2 ≤ m) (hi : m ≤ ShearAmplifier.sp 1.28) :
    Rates e g (tube x) {m, -m} (discount m (e.focus (x 2)))
      (fun _ _ => 1) (ShearAmplifier.cap 812) := by
  have pos : 0 < m := lt_of_lt_of_le (by norm_num) lo
  have recov := recover_pair i (neg_mem i)
  refine {
    recover := recov
    cut := ?_
    min := ⟨1, zero_lt_one, fun _ _ _ _ => le_rfl⟩
    mono := fun _ _ _ _ _ _ _ => le_rfl
    ratio := fun _ _ _ _ _ _ => by simp only [mul_one]; unfold tau loss; trop
    stable := ?_ }
  · intro t ht
    have k := ShearAmplifier.Cell.Amplification.discount_high lo (e.focus (x 2))
    rw [uIcc_of_le ht.1]
    exact ⟨k.ni_discount.comp (f := fun u => (t, u)) (.prod (.const t) .id) (fun _ hz => hz.2),
      fun _ hz => k.discount hz.2⟩
  · intro k hk y hy
    have eq : |k| = m := by
      rcases show k = m ∨ k = -m from hk with rfl | rfl <;> simp [abs_of_pos pos]
    have b := st y (inside a.lanes xmem hy) k (recov.int hk)
    rw [eq, a.level x xmem _ (close hy)] at b
    exact b lo hi

variable {u : RealField}

lemma off (a : e.Ready g) (out : x ∉ g.lanes)
    (sub : tube x ⊆ g.W) (hL : Enough L)
    (j : g.Mode h m u) {t} (ht : t ∈ g.span) (φ θ) :
    test ξ L φ u (t, x, θ) = 0 := by
  have hp : (x, θ) ∈ Box (tube x) := ⟨center, trivial⟩
  unfold test
  refine intervalIntegral_eq_zero_of_uIcc (fun s hs => ?_)
  have mem := (openBox hL).lines hp (path_sub hs)
  rw [point_line, j.inside (t, line L (x, θ) s) ⟨ht, sub mem.1, trivial⟩
    (inside a.lanes.compl out mem.1), smul_zero]

variable [FinalInsertion.Master.Law]

/-- Frozen stability for high modes gives packet testing at all frequencies. -/
public theorem tested (a : e.Ready g) (r : Range e g b)
    (st : ∀ x ∈ g.lanes, Sound.Large e g x) :
    Tested g (fun x => e.focus (x 2)) := by
  intro m i lo hi h _ u v j d hd price
  simp only [Slices, Deck.Small, ← forall_and]
  rintro ξ L fit φ win ⟨t, x, θ⟩ ⟨ht, hx, _⟩
  have sub := inside r.toYard.wide hx
  have n : 0 ≤ ShearAmplifier.cap 855 * d := mul_nonneg (Real.exp_pos _).le hd
  by_cases out : x ∉ g.lanes
  · rw [off a out sub fit.1 j.mode_a ht, off a out sub fit.1 j.mode_q ht, norm_zero]
    exact ⟨n, n⟩

  have xmem := of_not_not out
  have rt := single_rates a xmem st i lo hi
  have ja := mode i j.mode_a sub
  have jq := mode i j.mode_q sub

  -- Pay the tested left-hand side by the bound on the defect.
  have pay : Cheap g (tube x) {m, -m} (fun _ _ => 1) ξ L
      (parts (lhs g (discount m (e.focus (x 2))) u v)) d := by
    intro s hs j' k _ ψ hψ p hp
    have ni := (lhsSlice r sub j.mode_a.sym j.mode_q.sym hs (rt.cut s hs).1).partsNI j'
    rw [mul_one]
    refine (openBox fit.1).test hψ ni (fun _ hq => (proj k).norm ni hq fun z _ => ?_) hp
    have hz := turn_mem hq z
    change ‖parts _ _ _ (turn _ z)‖ ≤ _
    rw [parts, norm_algebraMap', ← a.level x xmem _ (close hz.1)]
    exact (norm_le_pi_norm _ _).trans (price (s, _) ⟨hs, sub hz.1, trivial⟩)

  obtain ⟨cu, cv⟩ := local_real (setup r hx fit.1) rt fit ja jq
    (constraints r.toYard sub j.mode_a.sym j.mode_q.sym j.div j.curl)
    hd pay
  have hp : (x, θ) ∈ Box (tube x) := ⟨center, trivial⟩
  have b : amp * d * 1 ≤ ShearAmplifier.cap 855 * d := by trop [hd]
  exact ⟨test_bound ja (openBox fit.1) win ht rt.recover cu hp n (fun _ _ => b),
    test_bound jq (openBox fit.1) win ht rt.recover cv hp n (fun _ _ => b)⟩

end PressureFeedback.Vertical.Tests

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Launching the sampler on a good tube

Annulus placement step. We establish a liftable base at which the
velocity boxes, moment inverses, and optical calibration are already
good. This uses the extended momentum system. Its full rank somewhere
is given by a ticket, and we can find full rank inside the boxes without
losing prices by a small interpolation. None of these base constructions
involves polynomial tests from outside.

Then we pass from the momentum tube to the full chamber using
one more test (band trial), giving interfaces for the genericity
transfers. As a first application we prove the Surface result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
namespace Fairground

open Filter Dim
open scoped Matrix
variable [Zoom]

section
open Ultra

variable {C B I : Type} [Reps C B]

/-- Simultaneous choice for price-bounded searches with
detectable failure. Input representatives should be essentially
unique. -/
theorem select [DiscreteZ C] [Finite I] {P : C → (I → K) → Prop}
    (h : DetectOn Set.univ (fun w : C × (I → K) => ¬P w.1 w.2))
    (s : ℝ) (ok : ∀ c, ∃ x, Price s x ∧ P c x) :
    ∃ f, Lifts f ∧ ∀ c, P c (f c) := by
  obtain ⟨d, detect, mono⟩ := h.tests_mono
  obtain ⟨l, hl, -⟩ := overspill (fun _ => True) (fun _ => Ev.of_forall trivial)
  let q : Hy (B → ℕ → (I → ℝ) → Prop) :=
    fun b n x => (∀ i, |x i| < stepR (s - 1)) ∧ ¬ d n (b, x)
  let g : Hy (B → (I → ℝ)) := fun b => Render.pick l (q b)
  have sat (c : C) : ∀ n, Ev (q (rep c) n (g (rep c))) := by
    obtain ⟨x, hx, px⟩ := ok c
    apply Render.pick_ev (fun n => hl.tendsto.eventually (eventually_gt_atTop n))
    intro n
    have nd : Ev (¬d n (rep c, rep x)) := ev_not.mpr fun e =>
      (detect trivial ((Reads.rep c).pair (Reads.rep x))).mpr ⟨n, e⟩ px
    have box : Ev (∀ i, |rep x i| < stepR (s - 1)) :=
      eventually_all.mpr fun i => ((Reads.rep x).apply i).abs.ev_lt (.mon _)
        (((hx i).high (by linarith)).abs_lt_mon)
    exact (box.and nd).mono fun h => ⟨rep x, fun _ le => ⟨h.1, mt (mono _ le) h.2⟩⟩
  have val (c : C) (i : I) : ∃ x : K, Reads x (g (rep c) i) :=
    Moderate.exists_value (moderate_iff.mpr ⟨_, (sat c 0).mono fun h => (h.1 i).le⟩)
  choose f hf using val
  have rf c : Reads (f c) (g (rep c)) := hf c
  refine ⟨f, ⟨g, fun {c} _ {_} hx =>
    (rf c).congr (((Reads.rep c).ev_eq hx).mono fun e => congrArg _ e)⟩, fun c => ?_⟩
  by_contra h
  obtain ⟨n, hn⟩ := (detect trivial ((Reads.rep c).pair (rf c))).mp h
  exact ev_not.mp (sat c n).right hn

end

open Finset

/-- Exact transfer of a Low 0 witness into a box. -/
private theorem in_box {I : Type} [Fintype I] {f : (I → K) → K} {n}
    (curve : Curve n f)
    (center radius : I → K) (hc : Price 0 center)
    (rad : ∀ i, 0 < radius i ∧ Low 0 (radius i))
    (w : I → K) (hw : Price 0 w) (unit : f w = 1) :
    ∃ x, Price 0 x ∧ (∀ i, |x i - center i| ≤ radius i) ∧ Low 0 (f x) := by
  -- interpolate among n+1 points. bound factor using sum |delta|/radius.
  let step : K := (n + 1) * (1+∑ i, |w i - center i|/radius i)
  have pos (i) : 0 ≤ |w i - center i|/radius i := div_nonneg (abs_nonneg _) (rad i).1.le
  have step_one : 1 ≤ step := one_le_mul_of_one_le_of_one_le (by simp)
    (le_add_of_nonneg_right (sum_nonneg (fun _ _ => pos _)))
  have step_pos : 0 < step := zero_lt_one.trans_le step_one
  have small : Price 0 step := by
    have : Price 0 (∑ i, |w i - center i|/radius i) :=
      Price.sum fun i _ => by zprice [hc i, hw i, (rad i).2]
    unfold step; zprice [this]
  have low : Low 0 step := by zprice + sign [step_one]
  let dir i := (w i - center i) / step
  let x (a : K) i := center i + dir i * a
  obtain ⟨j, _, max⟩ := exists_max_image univ (fun j : Fin (n + 1) => |f (x j.val)|) univ_nonempty
  refine ⟨x j.val, fun i => ?_, fun i => ?_, ?_⟩
  · unfold x dir; zprice [hc i, hw i, low]
  · simp only [x, dir, add_sub_cancel_left, abs_mul, abs_div, abs_of_pos step_pos,
      abs_of_nonneg (show 0 ≤ (j.val : K) by positivity)]
    have : (j.val : K) * (|w i - center i|/radius i) ≤ step := mul_le_mul
      (by exact_mod_cast j.isLt.le)
      ((single_le_sum (fun a _ => pos a) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
      (pos i) (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ step_pos]
    rwa [mul_comm, mul_comm (radius _), ← div_le_iff₀ (rad i).1, mul_div_assoc]
  · rintro ⟨p, hp, h⟩
    have val (i : Fin (n + 1)) : Price p (f (x i.val)) := by
      zprice + sign [max i (mem_univ _), h]
    have ex : Price (p - n * (0 : ℝ)) (f (x step)) :=
      (curve center dir).extend val le_rfl (by simpa using small)
    have e : x step = w := by funext; simp [x, dir, step_pos.ne']
    rw [e, unit] at ex; zprice [hp, ex]

end Fairground

namespace Dim
open Fairground
open scoped Matrix
variable [Zoom] {r s : ℝ}
variable {d : Dim} {k : Kind}

lemma via_price {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {M : Matrix A B K} {T : Matrix B A K}
    (hm : Price 0 M) (ht : Price 0 T) (low : Low s (M * T).det) : Price (-s) (via M T) := by
  simpa [via] using ht.matMul ((hm.matMul ht).matrix_invZ low)

lemma span_price {h : K} {x z : d.Leg k → K}
    (hh : Price 0 h) (hx : Price r x) (hz : Price r z) (hr : r ≤ 0) (γ) :
    Price (r + r) (spanMat h x z γ) := by
  rintro ⟨a, j⟩ i; rw [spanMat, Matrix.of_apply]
  split
  · fin_cases j <;> simp [note] <;> zprice [hx i, hz i, hh, hr]
  · exact .zero

lemma mat_price {h : K} {x z : d.Leg k → K}
    (hh : Price 0 h) (hx : Price r x) (hz : Price r z) (hr : r ≤ 0) (γ) :
    Price (r + r) (mat h x z γ) := fun _ _ => span_price hh hx hz hr γ _ _

lemma shutter_price {u : d.Leg k → K} (hu : Price r u) (γ) :
    Price r (shutter γ u) := by intro; unfold shutter; split; exact hu _; exact .zero

lemma band_price {x : d.Leg k → K} {w : d.Channel → d.Leg k → K}
    (hx : Price r x) (hw : Price s w) (hr : r ≤ 0) :
    Price (s + Fintype.card d.Peak * r) (band x w) := by
  intro a i; rw [band, Voice.chords, Matrix.of_apply]
  split
  · change Price _ (w _ _ * (-x _) ^ _)
    rw [Fintype.card_fin]
    apply (Price.mul (hw a.1.2 i) ((hx i).neg.pow a.2.val)).mono
    apply add_le_add le_rfl; apply mul_le_mul_of_nonpos_right _ hr; exact_mod_cast a.2.isLt.le
  · rw [zero_mul]; exact .zero

namespace Deck
variable {p : d.Deck k K}

structure Budget (s : ℝ) (p : d.Deck k K) : Prop where
  x : Price s p.x
  z : Price s p.z
  f : Price s p.f
  t : Price s p.t
  turn : Price s p.turn
  r : Price s p.r
  a : Price s p.a
  u : Price s p.u
  note : Price s p.note

theorem Budget.price (h : Budget s p) : Price s p.pack
  | .x _ => h.x _
  | .z _ => h.z _
  | .f _ _ => h.f _ _
  | .t _ _ _ => h.t _ _ _
  | .turn _ => h.turn _
  | .r _ _ => h.r _ _
  | .a _ => h.a _
  | .u _ => h.u _
  | .note _ _ _ => h.note _ _ _

theorem budget {u : d.Chart k K} (h : Price s u) : Budget s (unpack u) :=
  ⟨fun i => h (.x i), fun i => h (.z i), fun _ _ => h _, fun _ _ _ => h _, fun _ => h _,
   fun _ _ => h _, fun _ => h _, fun _ => h _, fun _ _ _ => h _⟩

lemma Budget.mat (hp : Budget 0 p) {h} (hh : Price 0 h) (γ) :
    Price 0 (p.M h γ) :=
  (mat_price hh hp.x hp.z le_rfl _).mono (by simp)

lemma Budget.fee (hp : Budget 0 p) {h} (hh : Price 0 h) (γ) :
    Price 0 (p.fee h γ) :=
  ((hp.mat hh γ).matMul (hp.t γ)).detZ.mono (by simp)

/-- Standard budget, trial fees low. -/
structure Open (h : K) (p : d.Deck k K) : Prop extends Budget 0 p where
  priceH : Price 0 h
  low (γ) : Low 0 (p.fee h γ)

variable {h : K}

namespace Open

lemma matrix (hp : Open h p) (γ) : Price 0 (p.M h γ) :=
  hp.toBudget.mat hp.priceH γ

lemma nz (hp : Open h p) (γ) : p.fee h γ ≠ 0 := (hp.low γ).ne_zero

lemma right (hp : Open h p) (γ) : p.M h γ * p.key h γ = 1 :=
  via_mul (hp.nz γ)

lemma keyPrice (hp : Open h p) (γ) : Price 0 (p.key h γ) := by
  simpa [Deck.key] using via_price (hp.matrix γ) (hp.t γ) (hp.low γ)

lemma bill (hp : Open h p) (s) : Price 0 (p.bill h s) := by
  have := Price.prod (s := s) (P := fun _ => 0) (fun γ _ => hp.toBudget.fee hp.priceH γ)
  simpa [Deck.bill] using this

lemma bill_ne (hp : Open h p) (s) : p.bill h s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => hp.nz _

variable {g : d.Due k K}

lemma wtPrice (hp : Open h p) (hg : Price 0 g) :
    Price 0 (p.wt h g) := by
  intro γ
  apply shutter_price
  zprice [hg γ, hp.f γ, hp.keyPrice γ, hp.matrix γ]

lemma wt_gap (hp : Open h p) (hg : Price r g) (γ) :
    Price r (p.wt h g γ - p.wt h 0 γ) := by
  have e : p.wt h g γ - p.wt h 0 γ = shutter γ (p.key h γ *ᵥ g γ) := by
    funext i
    simp only [Pi.sub_apply, Deck.wt, shutter]
    split
    · simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_zero]
      abel
    · simp
  rw [e]; exact shutter_price (((hp.keyPrice γ).mulVec (hg γ)).mono (by simp)) _

lemma bandPrice (hp : Open h p) (hg : Price 0 g) :
    Price 0 (p.bandMat h g) :=
  (band_price hp.x (hp.wtPrice hg) le_rfl).mono (by simp)

lemma tollPrice (hp : Open h p) (hg : Price 0 g) :
    Price 0 (p.toll h g) :=
  ((hp.bandPrice hg).matMul hp.r).detZ.mono (by simp)

lemma ladderPrice (hp : Open h p) (hg : Price 0 g) (low : Low s (p.toll h g)) :
    Price (-s) (p.ladder h g) :=
  via_price (hp.bandPrice hg) hp.r low

end Open
end Deck

/-- Tickets starting with some reserved parts. -/
theorem reserve [Lace] (wide : d.Wide) (S : Finset d.Part) (hs : S.card ≤ 100)
    (x₀ z₀ : d.Leg k → K) (hx : Price 0 x₀) (hz : Price 0 z₀) :
    ∃ x z, Nonempty (Ticket .clear x z) ∧ Price 0 x ∧ Price 0 z ∧
      ∀ i, d.part i ∈ S → x i = x₀ i ∧ z i = z₀ i := by
  obtain ⟨x, z, t, h⟩ := issue wide .clear (fun _ => rfl) S hs x₀ z₀
  refine ⟨x, z, t, ?_, ?_, fun i hi => (h i).resolve_right (fun h => h.2.1 hi)⟩
  · intro i; rcases h i with h|⟨_, _, ⟨_, eq⟩, _⟩
    · rw [h.1]; exact hx i
    · rw [← eq]; exact .real _
  · intro i; rcases h i with h|⟨_, _, _, _, eq⟩
    · rw [h.2]; exact hz i
    · rw [← eq]; exact .real _

theorem blank [Lace] (wide : d.Wide) (k : Kind) :
    ∃ x z : d.Leg k → K, Nonempty (Ticket .clear x z) ∧ Price 0 x ∧ Price 0 z := by
  obtain ⟨x, z, t, hx, hz, -⟩ := reserve (k := k) wide ∅ (by simp) 0 0 .zero .zero
  exact ⟨x, z, t, hx, hz⟩

/- Full extended trials within velocity boxes. -/

open Finset in
private theorem full_box [Lace] (wide : d.Wide) (h : K) (hh : Price 0 h)
    (c r : d.Leg k → K) (hc : Price 0 c) (hr : ∀ i, 0 < r i ∧ Low 0 (r i)) :
    ∃ x z, Price 0 x ∧ Price 0 z ∧ (∀ i, |x i - c i|≤r i) ∧
      ∀ γ, ∃ T : Matrix (d.Leg k) (d.Stand k) K,
        spanMat h x z γ * T = 1 ∧ Price 0 T := by
  obtain ⟨w, z, ⟨t⟩, hw, hz⟩ := blank wide k
  have rank γ : ∃ T : Matrix (d.Leg k) (d.Stand k) K, spanMat h w z γ * T = 1 ∧ Price 0 T := by
    apply safeRight purse_one
    intro y hy
    obtain ⟨v, hv, p, -⟩ := t.span clean h γ y hy (fun _ h => False.elim h)
    exact ⟨v, hv, p⟩
  choose T inv fee using rank
  let f x γ := (spanMat h x z γ * T γ).det
  have ink γ : Ink (A := Unit) (Fintype.card (d.Stand k) * (2 + 0)) (fun p => f p.2 γ) := by
    apply Writes.white
    apply Writes.det
    exact Writes.mm (Writes.span (x := fun p => p.2) (z := fun _ => z)
      (fun _ => .coord _) (fun _ => .const _) h γ) (fun _ _ => .const _)
  have unit:∏ γ, f w γ = 1 := prod_eq_one fun _ _ => by simp [f, inv]
  obtain ⟨x, hx, box, low⟩ :=
    in_box ((Page.ink_prod (s := univ) ink).curve ()) c r hc hr w hw unit
  have mat γ : Price 0 (spanMat h x z γ) := (span_price hh hx hz le_rfl γ).mono (by simp)
  have cheap γ : Price 0 (f x γ) := ((mat γ).matMul (fee γ)).detZ.mono (by simp)
  refine ⟨x, z, hx, hz, box, fun γ => ?_⟩
  have val : Low 0 (f x γ) := by
    change Low 0 (∏ i, f x i) at low
    have rest : Price 0 (∏ i ∈ univ.erase γ, f x i) :=
      (Price.prod (P := fun _ => 0) (fun i _ => cheap i)).mono (by simp)
    rw [← mul_prod_erase _ _ (mem_univ γ)] at low
    zprice [rest, low]
  exact ⟨_, via_mul val.ne_zero, (via_price (mat γ) (fee γ) val).mono (by simp)⟩

/-! ## The launch tube -/

namespace Deck

/-- Extended head pitch receipts prior to momentum solve. -/
def start (p : d.Deck k K) (h : K) :=
  spanMat h p.x p.z .head *ᵥ p.f .head

/-- Extended pitch receipts for the homogeneous pilot. -/
def pilotBox (p : d.Deck k K) (h : K) :=
  spanMat h p.x p.z .head *ᵥ p.wt h 0 .head

def Aim (h : K) (c r : d.Leg k → K) (goal : d.Stand k → K) (p : d.Deck k K) :=
  (∀ i, |p.x i - c i| ≤ r i / 2) ∧ (∀ γ, Low 0 (p.fee h γ)) ∧
  p.start h = goal

structure Launch (s : ℝ) (h : K) (c radius : d.Leg k → K) (goal : d.Stand k → K)
    (p : d.Deck k K) : Prop extends Open h p where
  box (i) : |p.x i - c i| < radius i
  aim : Price s (p.pilotBox h - goal)

variable {h : K} {c r : d.Leg k → K} {goal : d.Stand k → K}

private theorem aim [Lace] (wide : d.Wide) (hh : Price 0 h)
    (hc : Price 0 c) (hr : ∀ i, 0 < r i ∧ Low 0 (r i)) (hg : Price 0 goal) :
    ∃ u : d.Chart k K, Price 0 u ∧ Aim h c r goal (unpack u) := by
  obtain ⟨x, z, hx, hz, box, rank⟩ := full_box wide h hh c (fun i => r i / 2) hc
    (fun i => by zprice + sign [hr i])
  choose T inv fee using rank
  have inj : Function.Injective (@Row.full d k) := by
    rintro (⟨_, _⟩|_) (⟨_, _⟩|_) eq <;> cases eq <;> rfl
  let p : d.Deck k K := {
    (0 : d.Deck k K) with
    x, z
    t γ := (T γ).submatrix id Row.full
    f γ := T γ *ᵥ goal
  }
  refine ⟨p.pack, Budget.price ⟨hx, hz, fun γ => ((fee γ).mulVec hg).mono (by simp),
    fun γ i j => fee γ i _, ?_, ?_, ?_, ?_, ?_⟩,
    (show Aim _ _ _ _ p from ⟨box, fun γ => ?_, ?_⟩)⟩
  · exact .zero
  · exact .zero
  · exact .zero
  · exact .zero
  · exact .zero
  · have e : p.M h γ * p.t γ = 1 := by
      ext i j
      change (spanMat h x z γ * T γ) (Row.full i) (Row.full j) = _
      rw [inv, Matrix.one_apply, Matrix.one_apply]
      exact if_congr inj.eq_iff rfl rfl
    rw [Deck.fee, e, Matrix.det_one]; zprice []
  · change spanMat h x z _ *ᵥ (T _ *ᵥ goal) = _
    rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]

private lemma ink_start (h : K) {A B : Type} [Reps A B] (j) :
    Ink (A := A) (I := d.Handle k) 3 (fun w => (unpack w.2).start h j) :=
  (Writes.mv (Writes.span (x := fun w => (unpack w.2).x) (z := fun w => (unpack w.2).z)
    (fun _ => .coord _) (fun _ => .coord _) h .head)
    (x := fun w => (unpack w.2).f .head) (fun _ => .coord _) j).white

private theorem aim_detect (h : K) {A B : Type} [Reps A B]
    {c r : A → d.Leg k → K} {g : A → d.Stand k → K}
    (lc : ∀ i, Lifts (fun a => c a i)) (lr : ∀ i, Lifts (fun a => r a i))
    (lg : ∀ i, Lifts (fun a => g a i)) :
    DetectOn Set.univ (fun w : A × d.Chart k K =>
      ¬(Price 0 w.2 ∧ Aim h (c w.1) (r w.1) (g w.1) (unpack w.2))) := by
  simp only [Aim, not_and_or, not_forall, not_le, funext_iff, price_pi_iff]
  apply DetectOn.or (.exists_countable (fun i => .not_priceK (LiftsOn.id.snd.apply i) _))
  apply DetectOn.or
  · apply DetectOn.exists_countable; intro i; apply DetectOn.lt
    · exact (LiftsOn.id.fst.post (lr i)).div (.const _) (by simp)
    apply LiftsOn.abs; apply LiftsOn.sub
    · exact LiftsOn.id.snd.apply (Handle.x i)
    exact LiftsOn.id.fst.post (lc i)
  apply DetectOn.or
  · simp only [Low, not_not]; apply DetectOn.exists_countable
    exact fun _ => .highK (ink_fee ..).lift _
  · exact .exists_countable (fun j => .neK (ink_start _ _).lift (LiftsOn.id.fst.post (lg j)))

private lemma start_price {p : d.Deck k K} (hp : Budget 0 p) (hh : Price 0 h) :
    Price 0 (p.start h) :=
  ((span_price hh hp.x hp.z le_rfl _).mulVec (hp.f .head)).mono (by norm_num)

/-- Small launch error also after momentum solve: it comes from
subtracting a small residual via the trial inverse. -/
private theorem residual {p : d.Deck k K} (hp : Open h p)
    (close : Price s (p.start h - goal)) (clean : ∀ i, goal (Row.full i) = 0) :
    Price s (p.pilotBox h - goal) := by
  have small : Price s (p.M h .head *ᵥ p.f .head) := by
    intro i; have := close (Row.full i)
    rw [Pi.sub_apply, clean, sub_zero] at this
    exact this
  let correction := p.key h .head *ᵥ (0 - p.M h .head *ᵥ p.f .head)
  have fee : Price s correction :=
    ((hp.keyPrice .head).mulVec (Price.zero.sub small)).mono (by simp)
  have w : p.wt h 0 .head = p.f .head + correction := by
    funext i; rw [wt, shutter, ite_eq_left (show d.Holds (d.part i) .head from trivial)]
    rfl
  rw [pilotBox, w, Matrix.mulVec_add, add_sub_right_comm]
  exact close.add (((span_price hp.priceH hp.x hp.z le_rfl _).mulVec fee).mono (by simp))

private theorem takeoff (hs : 0 < s) (hh : Price 0 h)
    (hr : ∀ i, 0 < r i ∧ Low 0 (r i)) (clean : ∀ i, goal (Row.full i) = 0)
    {u v : d.Chart k K} (hu : Price 0 u) (aim : Aim h c r goal (unpack u))
    (delta : Price s (v - u)) :
    Launch s h c r goal (unpack v) := by
  have pv : Price 0 v := by simpa using (delta.mono hs.le).add hu
  have op : Open h (unpack v) := by
    refine ⟨budget pv, hh, fun γ => ?_⟩
    have d := ((ink_fee h γ).curve ()).lip (fun _ hx => (budget hx).fee hh γ) hu hs.le delta
    change Price _ ((unpack v).fee h γ - (unpack u).fee h γ) at d
    zprice [hs, d, aim.2.1 γ]
  refine ⟨op, fun i => ?_, residual op ?_ clean⟩
  · have dx : |(unpack v).x i - (unpack u).x i| < r i / 2 := by
      have d : Price s ((unpack v).x i - (unpack u).x i) := delta (.x i)
      zprice + sign [hs, d, hr i]
    exact (abs_sub_le _ _ _).trans_lt (by linarith [aim.1 i])
  · rw [← aim.2.2]
    intro i
    exact (((ink_start h i).curve ()).lip (fun _ hx => start_price (budget hx) hh i)
      hu hs.le delta).mono (by simp)

open Filter

/-- Start a draw; eventually we have launched. -/
theorem launch [Lace] (wide : d.Wide) (hs : 0 < s) (hh : Price 0 h)
    {C Y : Tablet} (card : Price (-(s / 2)) (tabCard Y))
    {cent rad : C → d.Leg k → K} {target : C → d.Stand k → K}
    (lc : ∀ i, Lifts (fun a => cent a i)) (lr : ∀ i, Lifts (fun a => rad a i))
    (lg : ∀ i, Lifts (fun a => target a i))
    (hc : ∀ a, Price 0 (cent a)) (hr : ∀ a i, 0 < rad a i ∧ Low 0 (rad a i))
    (hg : ∀ a, Price 0 (target a)) (clean : ∀ a i, target a (Row.full i) = 0) :
    ∃ l : Filter (C × d.Chart k K), Draw C Y s l ∧
      ∀ᶠ x in l, Launch s h (cent x.1) (rad x.1) (target x.1) (unpack x.2) := by
  obtain ⟨f, hf, ok⟩ := select
    (P := fun a u => Price 0 u ∧ Aim h (cent a) (rad a) (target a) (unpack u))
    (aim_detect h lc lr lg) 0 (fun a =>
      let ⟨v, hv, g⟩ := aim wide hh (hc a) (hr a) (hg a); ⟨v, hv, hv, g⟩)
  obtain ⟨l, d, near⟩ := draw hs (by linarith) card f hf (fun a => (ok a).1)
  exact ⟨l, d, near.mono fun x => takeoff hs hh (hr _) (clean _) (ok x.1).1 (ok x.1).2⟩

end Deck
end Dim

/-! ## Use with a book -/
namespace Fairground
open Dim Filter Finset Place.Bazaar

variable [Request] [Design] [Forecast] [Zoom] {k : Kind} {b : Book}

abbrev Hand (k : Kind) := dims.Deck k K
abbrev Dues (k : Kind) := dims.Due k K

lemma thin_price (hb : 0 < b.f) : Price 0 (thin b) :=
  (Price.mon _).mono (by eprice [hb])

def early (b : Book) (s : Finset dims.Channel) (p : Hand k) :=
  p.bill (thin b) s
def late (b : Book) (g : Dues k) (p : Hand k) :=
  early b univ p * ((early b univ p) ^ dims.dB k * p.toll (thin b) g)

variable {g : Dues k} {p : Hand k}

/-- Winners: small values (priced by `r`) force small values
(with specified price loss) at admissible specializations. Also, a small
relative variation estimate for certain shifts. -/
structure Prize (b : Book) (cash loss : ℝ) (den test : Hand k → K) (p : Hand k) : Prop where
  earn (r) : Price r (test p) →
    ∀ p', Deck.Budget (-cash) p' → den p' = 1 → Price (r - loss) (test p')
  shift (r) : Price r (test p) →
    ∀ p' : Hand k, Price (2 * b.i 13) (p'.pack - p.pack) → den p' = den p →
      Price (r + b.i 13) (test p' - test p)

namespace Prize
variable {cash loss : ℝ} {den test : Hand k → K}

lemma low (h : Prize b cash loss den test p) (p') (fee : Deck.Budget (-cash) p') (eq : den p' = 1)
    {r} (low : Low r (test p')) :
    Low (r + loss) (test p) := by
  rintro ⟨_, gt, c⟩
  exact low ((h.earn _ c _ fee eq).high (by linarith))

lemma of_match (hb : 0 < b.f) {u : Knob k K}
    (h : Match cash loss (b.i 8) (test ∘ unpack) (den ∘ unpack) u) :
    Prize b cash loss den test (unpack u) := by
  refine ⟨fun _ h1 p' h2 => h.extrapolate _ h1 p'.pack h2.price, ?_⟩
  intro r h1 p' h2 eq
  rw [pack_unpack] at h2
  exact (h.vary _ h1 _ (by eprice [hb]) p'.pack h2 eq).mono (by eprice [hb])

end Prize

abbrev Floats (b : Book) (p : Hand k) := Deck.Open (thin b) p

/-- Band trial accepted. -/
structure Sound (b : Book) (g : Dues k) (p : Hand k) : Prop extends Deck.Open (thin b) p where
  cheap : Price 0 g
  tollLow : Low (b.i 8) (p.toll (thin b) g)

lemma Sound.safe (hp : Sound b g p) : Price 0 (late b g p) := by
  have e : Price 0 (early b univ p) := hp.toOpen.bill _
  unfold late
  zprice [e, hp.toOpen.tollPrice hp.cheap]

lemma Sound.secure (hp : Sound b g p) : late b g p ≠ 0 :=
  let h := hp.toOpen.bill_ne univ
  mul_ne_zero h (mul_ne_zero (pow_ne_zero _ h) hp.tollLow.ne_zero)

abbrev Board (C : Tablet) (k : Kind) := C × Knob k K

structure Play (b : Book) (C : Tablet) (k : Kind) (l : Filter (Board C k)) : Prop
    extends Ready b k where
  draw : Draw C (Pool b k) (b.i 7) l
  float : ∀ᶠ t in l, Floats b (unpack t.2)

variable {C : Tablet} {l : Filter (Board C k)}

def writesAt {A B : Type} [Reps A B] {D}
    (P : Page A (dims.Handle k) K D) (n : ℕ) (f : A → Hand k → K) :=
  Writes P n (fun w => f w.1 (unpack w.2))

lemma early_val {A B : Type} [Reps A B] (s) (a : A) (u : Knob k K) :
    (page (thin b) s).h (a, u) = early b s (unpack u) := rfl

lemma late_val {A B : Type} [Reps A B] {g : A → Dues k} (hg : Given g) (a : A) (u : Knob k K) :
    (finalPage (thin b) hg).h (a, u) = late b (g a) (unpack u) := rfl

open scoped ZoomCalc.Tablet
namespace Play

lemma first (pl : Play b C k l) (s) (f : C × Pool b k → Hand k → K)
    {n} (ready : writesAt (page (thin b) s) n f)
    (cost : n * (dims.dPage k s + 1) ∈ budget k) :
    ∀ᶠ t in l, ∀ y,
      Prize b (b.i 7) (b.i 8) (early b s) (f (t.1, y)) (unpack t.2) := by
  filter_upwards [pl.draw.match_test ready (pl.toReady.cost cost), pl.float] with t win hp y
  specialize win y
  simp only [early_val] at win
  exact Prize.of_match pl.pos (win (hp.bill _) (hp.bill_ne _))

lemma final (pl : Play b C k l) {g : C × Pool b k → Dues k} (hg : Given g)
    (f : C × Pool b k → Hand k → K)
    (ready : writesAt (finalPage (thin b) hg) (dDelta k) f) :
    ∀ᶠ t in l, ∀ y, Sound b (g (t.1, y)) (unpack t.2) →
      Prize b (b.i 30) (b.i 31) (late b (g (t.1, y))) (f (t.1, y)) (unpack t.2) := by
  have cost := pl.toReady.storm (j := dDelta k * (dFull k + 1)) (by simp [budget])
  filter_upwards [pl.draw.match_test ready cost] with t win y hp
  specialize win y
  simp only [late_val] at win
  exact Prize.of_match pl.pos (win hp.safe hp.secure)

variable [Lace]
open scoped Matrix

private theorem funded (hb : 0 < b.f) (hp : Floats b p) (hg : Price 0 g)
    (prize : Prize b (b.i 7) (b.i 8) (early b univ) (fun p => p.toll (thin b) g) p) :
    Sound b g p := by
  obtain ⟨x, z, ⟨t⟩, hx, hz⟩ := blank wide k
  choose T inv fee using t.full purse_one (thin b)
  obtain ⟨f, hf, pay, price, R, joint, cheap⟩ := t.redeem purse_one (thin b)
    (fun γ => (mat_price (thin_price hb) hx hz le_rfl γ).mono (by simp)) g hg
  let v : Hand k := { (0 : Hand k) with x, z, f, t := T, r := R }
  have cost : Deck.Budget 0 v := ⟨hx, hz, price, fee, .zero, cheap, .zero, .zero, .zero⟩
  have size : Deck.Budget (-b.i 7) v := Deck.budget (u := v.pack)
    (cost.price.mono (by eprice [hb]))
  have d : early b univ v = 1 := by apply Deck.free; exact fun _ _ => inv _
  have one : v.toll (thin b) g = 1 := by
    have w : v.wt (thin b) g = f := funext fun γ => v.fixed _ _ γ (hf γ) (pay γ)
    change (band x _ * R).det = _
    rw [w, joint, Matrix.det_one]
  refine ⟨hp, hg, ?_⟩
  have low : Low 0 (v.toll (thin b) g) := by rw [one]; zprice []
  have := prize.low v size d low
  rwa [zero_add] at this

theorem sound (pl : Play b C k l) {g : C → Dues k} (read : Given g)
    (cheap : ∀ c, Price 0 (g c)) :
    ∀ᶠ t in l, Sound b (g t.1) (unpack t.2) := by
  have rd : Given (fun w : C × Pool b k => g w.1) := fun γ i => LiftsOn.id.fst.post (read γ i)
  have pr := pl.first (n := dims.dB k) univ (fun w p => p.toll (thin b) (g w.1))
    (by unfold writesAt; exact write_toll (thin b) (g := fun w : C × Pool b k => g w.1) rd)
    (by simp [budget])
  obtain ⟨y⟩ := Pool.nonempty b k
  filter_upwards [pl.float, pr] with t hp hy
  apply funded pl.pos hp (cheap _)
  exact hy y

end Play

theorem start [Lace] (ready : Ready b k)
    {c r : C → Leg k → K} {g : C → dims.Stand k → K}
    (lc : ∀ i, Lifts (fun a => c a i)) (lr : ∀ i, Lifts (fun a => r a i))
    (lg : ∀ i, Lifts (fun a => g a i))
    (hc : ∀ a, Price 0 (c a)) (hr : ∀ a i, 0 < r a i ∧ Low 0 (r a i))
    (hg : ∀ a, Price 0 (g a)) (clean : ∀ a i, g a (Dim.Row.full i) = 0) :
    ∃ l, Play b C k l ∧ ∀ᶠ x in l,
      Deck.Launch (b.i 7) (thin b) (c x.1) (r x.1) (g x.1) (unpack x.2) := by
  obtain ⟨l, d, ok⟩ := Deck.launch wide (by eprice [ready.pos]) (thin_price ready.pos)
    (Pool.card ready) lc lr lg hc hr hg clean
  exact ⟨l, ⟨ready, d, ok.mono fun _ h => h.toOpen⟩, ok⟩

/-! ## Surface tests

One first application of the sampler is to transfer probe tests
on a panel. We prepare witnesses by extending the interior
velocities, inverse matrices and pilot weight, as in the stripe
test but now with prices. -/

open scoped Matrix

lemma thin_ne (b : Book) : thin b ≠ 0 := (mon_pos _).ne'

/-- Undo pitch normalization. -/
def gauge (b : Book) (j : Fin 4) := if j = 1 then thin b else 1

lemma gauge_ne (b : Book) (j) : gauge b j ≠ 0 :=
  by unfold gauge; split; exact thin_ne _; exact one_ne_zero

lemma gauge_price (hb : 0 < b.f) (j) :
    Price 0 (gauge b j) ∧ Low (narrow b) (gauge b j) :=
  by unfold gauge Bazaar.thin; split <;> ezprice [hb]

lemma pitch_eq (b : Book) (x z : K) (j) :
    Dim.pitch x (thin b * z) j = gauge b j * note (thin b) x z j := by
  fin_cases j <;> simp [Dim.pitch, note, gauge]

section

variable {x z : Leg k → K}

set_option backward.isDefEq.respectTransparency.types false in
lemma moment_eq (γ r i) :
    dims.moment x (fun i => thin b * z i) γ r i =
    gauge b (Dim.Row.full r).2 * mat (thin b) x z γ r i := by
  rcases r with ⟨_, _⟩|_
  · simp [moment, pitch_eq, Dim.Row.full, mat, spanMat, Stop.box, touches, ite_and]
  simp [moment, gauge, Dim.Row.full, mat, spanMat, Stop.box, touches, ite_and, note]

lemma moment_zero {γ w} (hw : dims.moment x (fun i => thin b * z i) γ *ᵥ w = 0) :
    mat (thin b) x z γ *ᵥ w = 0 := by
  ext r
  apply mul_left_cancel₀ (gauge_ne b (Dim.Row.full r).2)
  have h := congrFun hw r
  rw [Pi.zero_apply, mul_zero]
  simpa [Matrix.mulVec, dotProduct, moment_eq, mul_assoc, ← Finset.mul_sum] using h

lemma moment_rank (hb : 0 < b.f) {γ s} {L : Matrix (Leg k) (dims.Row k) K}
    (h : dims.moment x (fun i => thin b * z i) γ * L = 1) (fee : Price s L) :
    ∃ T : Matrix (Leg k) (dims.Row k) K, mat (thin b) x z γ * T = 1 ∧ Price s T := by
  let g (r : dims.Row k) := gauge b (Dim.Row.full r).2
  refine ⟨Matrix.of (fun i r => L i r * g r), ?_,
    fun _ _ => ((fee _ _).mul (gauge_price hb _).1).mono (by simp)⟩
  ext r c
  apply mul_left_cancel₀ (gauge_ne b (Dim.Row.full r).2)
  rw [Matrix.mul_apply]
  simp_rw [Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [← mul_assoc, Finset.mul_sum]
  simp_rw [← mul_assoc, ← moment_eq]
  change (dims.moment x _ γ * L) _ _ * _ = _
  rw [h, Matrix.one_apply]
  by_cases e : r = c <;> simp [e, g]

end

variable {k' : Kind}

lemma extend_box [Lace] (hb : 0 < b.f) (a : dims.Panel k k') {s} {x₀ z₀ : Leg k' → K}
    (hx : Price s x₀) (hz : Price s z₀) (hs : s ≤ 0) :
    ∃ x z, Nonempty (a.Service x z) ∧
      x ∘ a.leg = x₀ ∧ (fun i => thin b * z (a.leg i)) = z₀ ∧
      Price s x ∧ Price (s - narrow b) z := by
  obtain ⟨x, z, t, fx, fz, out⟩ := a.serve wide x₀ (fun i => z₀ i / thin b)
  refine ⟨x, z, t, fx, ?_, ?_, ?_⟩
  · funext i; have h := congrFun fz i
    simp only [Function.comp_apply] at h
    rw [h, mul_div_cancel₀ _ (thin_ne b)]
  · intro i
    by_cases hi : i ∈ Set.range a.leg
    · obtain ⟨j, rfl⟩ := hi; rw [show x (a.leg j) = _ from congrFun fx j]; exact hx j
    obtain ⟨r, e⟩ := (out _ hi).1; rw [← e]
    exact (Price.real _).mono hs
  · intro i
    by_cases hi : i ∈ Set.range a.leg
    · obtain ⟨j, rfl⟩ := hi; rw [show z (a.leg j) = _ from congrFun fz j]
      unfold Bazaar.thin; zprice [hz j]
    obtain ⟨r, e⟩ := (out _ hi).2; rw [← e]; exact (Price.real _).mono (by eprice [hb, hs])

open Voltage

def pilot (b : Book) (p : Hand k) := p.wt (thin b) 0 .head

def glance (b : Book) (a : dims.Panel k k') (p : Hand k) (v : dims.Coord k') :=
  ![p.x (a.leg v.1), thin b * p.z (a.leg v.1), pilot b p (a.leg v.1)] v.2

private lemma glance_cover [Lace] (hb : 0 < b.f) (a : dims.Panel k k')
    (q : dims.Coord k' → K) (hq : Surface.Regular q) :
    ∃ p : Hand k, Deck.Budget (-b.i 7) p ∧ early b {.head} p = 1 ∧ glance b a p = q := by
  obtain ⟨x, z, ⟨t⟩, fx, fz, hx, hz⟩ := extend_box hb a (x₀ := fun i => q (i, 0))
    (z₀ := fun i => q (i, 1)) (fun _ => hq.size _) (fun _ => hq.size _) le_rfl
  let U := fun i => q (i, 2)
  have zero : mat (thin b) (x ∘ a.leg) (z ∘ a.leg) .head *ᵥ U = 0 := by
    apply moment_zero
    simp only [Function.comp_apply]
    rw [fx, fz]; exact hq.law
  obtain ⟨L, rank, fee⟩ := hq.rank
  obtain ⟨L', rank', fee'⟩ := moment_rank hb (x := x ∘ a.leg) (z := z ∘ a.leg) (γ := .head)
    (by simp only [Function.comp_apply]; rw [fx, fz]; exact rank) (show Price 0 L from fee)
  have hm : Price (-b.i 7) (mat (thin b) x z .head) :=
    (mat_price (thin_price hb) (hx.mono (by eprice [hb])) hz (by eprice [hb]) _).mono
      (by eprice [hb])
  have le : -b.i 7 ≤ 0 := by eprice [hb]
  obtain ⟨T, hT, cost, -⟩ := t.upMat rank' le le_rfl hm fee'
  obtain ⟨v, vis, pay, cheap, loc, -⟩ := t.upWeight _ _ (y := 0) zero
    (fun _ h => False.elim (h trivial)) le (show (0 : ℝ) ≤ 0 from le_rfl)
    hm (fun _ => hq.size _) Price.zero
  rw [add_zero] at cost cheap
  let p : Hand k := { (0 : Hand k) with x, z, t _ := T, f _ := v }
  refine ⟨p, ⟨hx.mono le, hz.mono (by eprice [hb]), fun _ => cheap, fun _ => cost,
    .zero, .zero, .zero, .zero, .zero⟩, ?_, ?_⟩
  · apply Deck.free; intro γ hg; rw [mem_singleton.mp hg]; exact hT
  · have w : pilot b p = v := p.fixed _ _ .head vis pay
    funext ⟨i, j⟩; fin_cases j
    · exact congrFun fx i
    · exact congrFun fz i
    · exact (congrFun w _).trans (congrFun loc i)

variable [Lace] {n : ℕ} {s : C → Screen n}

private theorem on_panel (pl : Play b C k l) (read : Screen.Readable s)
    (ok : ∀ c, (s c).Valid) (a : dims.Panel k k') :
    ∀ᶠ t in l, (s t.1 k').Tuned b (glance b a (unpack t.2)) := by
  apply eventually_all.mpr; intro i
  let f (w : C × Pool b k) p := MvPolynomial.eval (glance b a p) (s w.1 k' i)
  have ready : writesAt (page (thin b) {.head}) (dSurface k) f := by
    refine Writes.subst (fun w : C × Pool b k => s w.1 k' i) (fun w => ok _ k' i)
      (fun v => LiftsOn.id.fst.post (read k' i v)) (fun w => glance b a (unpack w.2))
      univ (by simp) ?_
    have le : 1 ≤ dims.dW k := by unfold Dim.dW; omega
    rintro ⟨i, j⟩; fin_cases j
    · exact (Writes.coord _).mono le
    · exact Writes.scale (.const _) ((Writes.coord _).mono le)
    · exact write_wt (thin b) _ (given 0) .head (by simp) _
  obtain ⟨y⟩ := Pool.nonempty b k
  filter_upwards [pl.first _ f ready (by simp [budget])] with t win q hq r hr
  obtain ⟨p, hp, e, g⟩ := glance_cover pl.pos a q hq
  have low : Low r (f (t.1, y) p) := by unfold f; rw [g]; exact hr
  exact ((win y).low _ hp e low).mono (by eprice [pl.pos])

/-- Lines using these velocities and pilot. -/
def Uses (b : Book) (p : Hand k) (L : Leg k → Line b.page) :=
  ∀ i, (L i).vX = p.x i ∧ (L i).vZ = thin b * p.z i ∧ (L i).pilot = pilot b p i

theorem Play.screen (pl : Play b C k l) (read : Screen.Readable s)
    (ok : ∀ c, (s c).Valid) :
    ∀ᶠ t in l, ∀ L, Uses b (unpack t.2) L → (s t.1).Tuned b L := by
  have single {k'} (a : dims.Panel k k') :
      ∀ᶠ t in l, ∀ L, Uses b (unpack t.2) L →
        (s t.1 k').Tuned b (Surface.line (L ∘ a.leg)) := by
    filter_upwards [on_panel pl read ok a] with t h L use_
    have e : Surface.line (L ∘ a.leg) = glance b a (unpack t.2) := by
      ext i; unfold Uses at use_; simp [Surface.line, use_, glance]
    rw [e]; exact h
  have cloth := eventually_all.mpr (fun f : dims.Fiber k => single (Panel.cloth f))
  cases k with
  | cut | star => exact single (Panel.whole _ _)
  | loom =>
    filter_upwards [cloth] with _ h L g f
    exact h f L g
  | pair =>
    filter_upwards [single (Panel.feature _), cloth] with _ u h L g
    exact ⟨u L g, fun f => h f L g⟩
  | square => exact Eventually.of_forall fun _ _ _ => trivial

end Fairground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

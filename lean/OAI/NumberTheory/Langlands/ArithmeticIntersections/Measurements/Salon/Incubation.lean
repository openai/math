module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Study
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Pitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Spinning
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Bill.Game
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Incubation on a star

On any suitable star, the `Incubates` challenge is solved:
transfer for readings with given harmonic scores/wall, scalar
inputs close to sharps. Bandwidth m is arbitrary, with only O(m)
packets, all on the collar.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

open OC Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s}

open Template BLine
open ArithmeticIntersections.Literal (SheetDom SheetTheory PacketTheory)
variable {H T : Type}
variable {S : Study (Land p)} {A : S.Star}
variable {t : Land p → T → ℝ} {h : Land p → ℝ}

private lemma song (ht : ∀ i, HarmOn A.dom.set (fun z => t z i)) (hh : HarmOn A.dom.set h)
    {g : Reading p H T → ℝ} (hg : Tone g) :
    ∃ τ : Land p → ℝ, HarmOn A.dom.set τ ∧ ∀ z u, g ⟨u, t z, h z⟩ = τ z := by
  induction hg with
  | const c => exact ⟨_, harmOn_const c, fun _ _ => rfl⟩
  | score i => exact ⟨_, ht i, fun _ _ => rfl⟩
  | wall => exact ⟨_, hh, fun _ _ => rfl⟩
  | add _ _ ih ih' =>
      obtain ⟨_, a, e⟩ := ih
      obtain ⟨_, b, d⟩ := ih'
      exact ⟨_, a.add b, fun z u => congrArg₂ _ (e z u) (d z u)⟩
  | mul c _ ih =>
      obtain ⟨_, a, e⟩ := ih
      exact ⟨_, a.const_mul c, fun z u => congrArg _ (e z u)⟩

private lemma voltage_pulse {l : Lot A} {w : Walk l s} {r : Ribbon w}
    {τ : SheetDom A → ℝ} {n d : ℕ} {ε : ℝ}
    (hr : r.Voltage f τ n ε) (q : Setup w) (le : n ≤ d) :
    Pulse f (q.spool d) (fun j => τ l.atPt - τ (w.anchor j) - ε) := by
  refine ⟨fun j i k a => r i k (some (j, a)), ?_, ?_⟩
  · refine .of_forall fun i k => ?_
    rw [one_mul]
    convert (Grid.Band.gen (hr.band i k) (1 : QpBar p)).mono (Nat.mul_le_mul_right _ le) using 1
    funext b; rcases b with _ | ⟨j, a⟩
    · rw [render, hr.center, one_smul]
    · rw [render, smul_eq_mul, mul_one]
  intro j
  constructor
  · exact hr.fixed.mono fun _ a => .of_forall fun _ _ _ => a ..
  · intro δ hδ
    filter_upwards [hr.cost] with i a k b
    exact (a k (some (j, b))).mono (mul_le_mul_of_nonneg_right (sub_le_self _ hδ.le)
      (Nat.cast_nonneg _))

variable {a : Land p → H → Land p}

@[expose] def Clips (a : Land p → H → Land p) (δ : ℝ) (z : Land p)
    (u : H → QpBar p) : Prop :=
  ∀ x, dist (algebraMap _ _ (u x)) ((a z x).val 0) ≤ δ

@[expose] def bank (a : Land p → H → Land p) (t : Land p → T → ℝ) (h : Land p → ℝ)
    (δ : ℝ) (C : Set (BLine (Land p))) : Set (Reading p H T) :=
  {b | ∃ z, pt z ∈ C ∧ ∃ u, Clips a δ z u ∧ b = ⟨u, t z, h z⟩}

theorem incubate [Finite H] [SheetTheory] [PacketTheory] (f : Frame s) (gauged : A.Gauged)
    (ha : ∀ x, A.Approx (fun z => a z x))
    (ht : ∀ i, HarmOn A.dom.set (fun z => t z i)) (hh : HarmOn A.dom.set h)
    {δ : ℝ} (hd : 0 < δ)
    {V} (hv : IsOpen V) (bd : ↑A.dom.bd ⊆ V)
    {z} (hz : pt z ∈ A.dom.set) {u} (hu : Clips a δ z u) :
    Incubates f ⟨u, t z, h z⟩ (bank a t h δ (A.dom.set ∩ V)) := by
  intro R G _ _ r lin g hg ε he
  choose τ harmonic eq using fun i => song ht hh (hg i)
  have an := eventually_all.mpr fun x => sharp (ha x) 0 hd
  have tens := eventually_all.mpr fun i => Tension.harmonic f gauged (harmonic i)
  obtain ⟨l, ⟨an, tens⟩, cen, col⟩ := Template.Bill.exists_lot (an.and tens) ⟨z, hz⟩ hv bd
  choose b analytic close using an
  have prec x : dist (algebraMap _ _ (u x)) (b x l.atPt) ≤ δ := by
    rw [cen]
    exact cp_two (hu x) (cp_flip (close ..))
  choose B hB using fun x => l.L.arena.bdd (analytic x).reg
  obtain ⟨B', hi⟩ := (Set.finite_range B).bddAbove
  have norm (x y) (u : QpBar p) (k : dist (algebraMap _ _ u) (b x y) ≤ δ) :
      ‖u‖ ≤ δ + B' := by
    rw [← norm_algebraMap' (Cp p), ← dist_zero_right]
    exact (dist_triangle _ _ _).trans (add_le_add k
      (by rw [dist_zero_right]; exact (hB ..).trans (hi (Set.mem_range_self x))))
  obtain ⟨η, hη, d, tune⟩ := tune_all f (δ + B') r lin
  choose n sample using fun x => relay_sample s (analytic x) hd hη (prec x)
  choose e pulse using fun i => tens i ε he
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  obtain ⟨M, hM⟩ := (Set.finite_range e).bddAbove
  let D := max (N * d) (M + 1)
  have hD : 0 < D := (Nat.succ_pos _).trans_le (le_max_right ..)
  obtain ⟨rent, bound, walk⟩ := Spinning.spools f hD
    ((eventually_all.mpr sample).and (eventually_all.mpr pulse))
  refine ⟨rent, bound, fun m hm => ?_⟩
  obtain ⟨w, q, ⟨data, ribbon⟩, works, size⟩ := walk m hm
  choose v c hc using data
  have pitch : HasPitch (q.spool D) (δ + B') η u (fun j x => v x j)
      (fun i k y x => c x i k y) N := by
    constructor
    · intro i k; exact funext fun x => (hc x).center i k
    · filter_upwards [eventually_all.mpr fun x => (hc x).fixed] with E h i k y x
      exact h x ..
    · exact fun _ _ _ x => norm _ _ _ ((hc x).close ..)
    · exact fun _ x => norm _ _ _ ((hc x).remote ..)
    · exact fun _ _ _ _ x => (hc x).tiny ..
    · exact fun _ k x => (w.c.grid k).mono (hN (Set.mem_range_self x)) ((hc x).band ..)
  refine ⟨q.spool D, fun j => ⟨fun x => v x j, t (w.anchor j), h (w.anchor j)⟩, works, size, ?_,
    tune _ pitch (fun _ => Nat.mul_le_mul_right _ (le_max_left ..)), ?_⟩
  · intro j
    exact ⟨w.anchor j, ⟨(w.anchor j).2, col _ (w.anchor_mem j)⟩, _,
      fun x => cp_two ((hc x).remote j) (close ..), rfl⟩
  intro i
  obtain ⟨_, hi⟩ := ribbon i
  have le : e i ≤ D :=
    (hM (Set.mem_range_self i)).trans ((Nat.le_succ _).trans (le_max_right ..))
  simpa only [cen, eq] using voltage_pulse hi q le

variable {pay : Pay p H T}

lemma exists_clips {δ : ℝ} (hd : 0 < δ) (z : Land p) :
    ∃ u, Clips a δ z u := by
  choose u k using fun x => cp_near (x := (a z x).val 0) hd
  exact ⟨u, k⟩

def fee (pay : Pay p H T) (a : Land p → H → Land p)
    (t : Land p → T → ℝ) (z : Land p) : EReal :=
  sSup {q | ∃ δ : ℝ, 0 < δ ∧ ∀ u, Clips a δ z u → pay u (t z) = q}

@[expose] def Within (a : Land p → H → Land p) (t : Land p → T → ℝ) (B : ℝ)
    (z : Land p) : Prop :=
  (∀ x, ‖(a z x).val 0‖ ≤ B) ∧ (∀ i, |t z i| ≤ B)

lemma fee_local (hp : Stable pay) (a : Land p → H → Land p)
    (t : Land p → T → ℝ) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, Within a t B z → ∀ u, Clips a δ z u →
      pay u (t z) = fee pay a t z ∧ (∀ x, ‖u x‖ ≤ B + 1) := by
  obtain ⟨e, he, same⟩ := hp (B + 1)
  refine ⟨min e 1, lt_min he one_pos, fun z hz u hu => ?_⟩
  have norm v (hv : Clips a (min e 1) z v) x : ‖v x‖ ≤ B + 1 := by
    rw [← norm_algebraMap' (Cp p), ← dist_zero_right, add_comm]
    exact (dist_triangle _ _ _).trans (add_le_add ((hv x).trans (min_le_right ..))
      (by rw [dist_zero_right]; exact hz.1 _))
  have eq v (hv : Clips a (min e 1) z v) : pay v (t z) = pay u (t z) := by
    apply same _ _ _ (norm _ hv) (norm _ hu) (fun i => (hz.2 i).trans (by linarith))
    intro x
    rw [dist_eq_norm, ← norm_algebraMap' (Cp p), map_sub, ← dist_eq_norm]
    exact (cp_two (hv x) (cp_flip (hu x))).trans (min_le_left ..)
  refine ⟨le_antisymm (le_sSup ⟨_, lt_min he one_pos, eq⟩) (sSup_le ?_), norm u hu⟩
  rintro q ⟨δ, hd, spec⟩
  obtain ⟨v, hv⟩ := exists_clips (a := a) (lt_min hd (lt_min he one_pos)) z
  rw [← spec v (fun x => (hv x).trans (min_le_left ..)),
    eq v (fun x => (hv x).trans (min_le_right ..))]

lemma fee_star [Finite H] [SheetTheory] [PacketTheory]
    (hp : Stable pay) (k : Teachable f pay) (gauged : A.Gauged)
    (ha : ∀ x, A.Approx (fun z => a z x))
    (ht : ∀ i, HarmOn A.dom.set (fun z => t z i)) (hh : HarmOn A.dom.set h)
    {B : ℝ} (bound : ∀ z, pt z ∈ A.dom.set → Within a t B z ∧ |h z| ≤ B)
    (bd : ∀ x ∈ A.dom.bd, ∀ᶠ z in x.cn, fee pay a t z ≤ h z)
    (z) (hz : pt z ∈ A.dom.set) :
    fee pay a t z ≤ h z := by
  obtain ⟨δ, hd, tariff⟩ := fee_local hp a t B
  let V := interior {x | ∀ y, pt y = x → fee pay a t y ≤ h y}
  have collar : ↑A.dom.bd ⊆ V := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (eventually_comap.mp (bd _ hx))
  have limit y (hy : pt y ∈ A.dom.set) v (hv : Clips a δ y v) :
      Reading.Bound ⟨v, t y, h y⟩ (B + 1) := by
    obtain ⟨hl, hr⟩ := bound _ hy
    have hi : B ≤ B + 1 := by linarith
    exact ⟨(tariff y hl v hv).2, fun i => (hl.2 i).trans hi, hr.trans hi⟩
  obtain ⟨u, hu⟩ := exists_clips (a := a) hd z
  rw [← (tariff z (bound z hz).1 u hu).1]
  refine k _ _ _ (limit z hz u hu) ?_
    (incubate f gauged ha ht hh hd isOpen_interior collar hz hu) ?_
  · rintro _ ⟨y, hy, v, hv, rfl⟩
    exact limit y hy.1 v hv
  · rintro _ ⟨y, hy, v, hv, rfl⟩
    exact (tariff y (bound y hy.1).1 v hv).1.trans_le (interior_subset hy.2 _ rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

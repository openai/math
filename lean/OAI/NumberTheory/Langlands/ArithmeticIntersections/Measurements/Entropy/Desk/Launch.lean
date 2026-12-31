module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Drift

/-!
# Spectators, promotion, revelation

The two reveal operations that generate more actors while keeping
readiness. Key fact: carrying an extra fixed payload along in
a drift does not change its linear response; hence recovered
price for *relative* payload displacements. We derive this by
bounded-cost comparison and convexity; no independence required.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

lemma tends_fresh (n : ℕ) (f : Scale → ℝ → ℝ) {x} (h : Scale.Uses n f)
    (hf : ∀ᶠ t in atTop, Tendsto (fun σ => f σ t) through (𝓝 x)) :
    Tendsto (fun σ => f σ (σ n)) through (𝓝 x) :=
  Scale.tendsto_fresh n h tendsto_const_nhds
    (Scale.free_le_atTop (tendsto_natCast_atTop_atTop.eventually hf))

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

open Drift (cast slope still)

variable {C A : Stack V L} {R : Cast L} {D : Drift L} {n : ℕ}
variable {a : Actor L} {b : Post} {x : Code L} {P : Payload V L}

def Carried (C : Stack V L) (D : Drift L) (b : Post) (x : Code L) (d : ℝ) : Prop :=
  ∀ σ r, b.send x σ (r*d) ≤ walk C D σ r

lemma Pin.carried (p : Pin C b x) (D) : Carried C D b x 0 := by
  intro σ r
  rw [mul_zero]
  exact (p σ 0).trans (core_walk C D σ r)

lemma carried_actor {d} (ha : (a,d) ∈ D) (le : x ≤ a.x) :
    Carried C D a.b x d :=
  fun σ r => (a.b.mono le σ (r*d)).trans (walk_has C D ha σ r)

namespace Live
variable (h : Live C A R)
include h

lemma glide (e : D.cast = R)
    {d} (carry : Carried C D b x d)
    {y : Pad V L} (ok : y.OK) {K} (cost : Pays (axis x 0) y K)
    (r) :
    Tendsto (fun σ =>
      (walk C D σ r ⊔ y.vert (b.time σ (r*d))).rate -
      (A σ 0 ⊔ y.vert (b.clock.read σ)).rate) through (𝓝 (r*D.slope)) := by
  let f σ r := walk C D σ r ⊔ y.vert (b.time σ (r*d))
  have nn σ r : (f σ r).Nice := (h.core.walk ..).sup (ok.vert _)
  have start σ : f σ 0 = A σ 0 ⊔ y.vert (b.clock.read σ) := by simp [f,h.start e]
  simp_rw [← start]
  apply tends_signed through (fun σ t => (f σ t).rate) D.slope K
  · intro r ε he
    filter_upwards [Reaches.of_tendsto (h.tends D e r).neg _ he] with σ hs
    have hu : (f σ r).rate ≤ (walk C D σ r).rate + K := by
      have k := cost.vert (b.time σ (r*d))
      rw [vert_axis, zero_add] at k
      exact (k.have_more (carry σ r)).add (h.core.walk ..) (ok.vert _)
    have hl : (A σ 0).rate ≤ (f σ 0).rate :=
      (h.sound.base _).rate_mono (nn ..) (by rw [start]; exact le_sup_left)
    linarith

  · intro t u v ht
    refine .of_forall fun σ => ?_
    refine Pad.Arc.rate_bound ?_ ht (nn ..) (nn ..) (nn ..)
    exact (arc_walk C D σ t u v).sup ((Pad.arc_const t y).vert
      (by rw [add_mul,mul_assoc,mul_assoc,b.affine]))

/-- Attaching to the core keeps actors ready. -/
lemma attach (safe : Safe P x)
    (pin : Pin C b x) (dry : Dry C R n)
    (clk : Scale.Uses n b.clock.read) :
    Live (append C b P n) (append A b P n) R := by
  let w (D : Drift L) σ r := walk C D σ r
  let z σ t := deliver b P (σ,t)
  have g D σ r : walk (append C b P n) D σ r = w D σ r ⊔ z σ (σ n) :=
    walk_extend C (fun σ _ => z σ (σ n)) D σ r
  constructor
  · exact safe.append_sound h.core
  · rw [← h.assembled]
    exact home_extend C (fun σ _ => z σ (σ n)) R
  · intro D e r
    simp only [g]
    apply tends_fresh n (fun σ t =>
      (w D σ r ⊔ z σ t).rate - (A σ 0 ⊔ z σ t).rate)
    · intro σ δ k
      simp [w,z,deliver,dry.walk_uses e k,clk k,dry.uses h k]
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨K,cost⟩ := safe.cost _ ht
    simpa [w,z,deliver] using h.glide e (pin.carried D) (safe.shape.ok t) cost r
  · intro D e r _ _ _ ha hx
    simp only [g]
    exact (h.behind D e r ha hx).mono fun _ hh => hh.trans le_sup_left

end Live

def launched (A : Stack V L) (b : Post) (x : Code L) (n : ℕ) : Actor L :=
  ⟨b.next n,x,energy A b x⟩

lemma walk_launch (e σ r) :
    walk C ((launched A b x n,e) ::ₘ D) σ r =
      walk C D σ r ⊔ b.send x σ (σ n + r*e) := by
  rw [walk_cons]
  simp [launched]

lemma launch_behind {d} (carry : Carried C D b x d) (r e z) (hz : z ≤ r*e) :
    ∀ᶠ σ in through,
      (b.next n).send x σ z ≤ walk C ((launched A b x n,e) ::ₘ D) σ r := by
  filter_upwards [(Scale.tendsto_coord n).eventually (eventually_ge_atTop (r*d-z))]
    with σ hs
  rw [Post.send_next,walk_launch]
  exact b.interpolate x σ (by linarith) (add_le_add_right hz _) ((carry σ r).trans le_sup_left)
    le_sup_right

namespace Live
variable (h : Live C A R)
include h

lemma launch_home :
    home C (launched A b x n ::ₘ R) = reveal A b x n := by
  funext σ t
  rw [home_cons,h.assembled,reveal_eq]
  simp [launched]

variable [Nonempty L]

lemma launch_tends (dry : Dry C R n) (clk : Scale.Uses n b.clock.read)
    (pin : Pin A b x) (e : D.cast = R) {d} (carry : Carried C D b x d) (r z) :
    Tendsto (fun σ =>
      (walk C ((launched A b x n,z) ::ₘ D) σ r).rate - (reveal A b x n σ 0).rate)
      through (𝓝 (r * ((z-d)*energy A b x + D.slope))) := by
  simp only [walk_launch,reveal_eq]
  apply tends_fresh n (fun σ t =>
    (walk C D σ r ⊔ b.send x σ (t+r*z)).rate - (A σ 0 ⊔ b.send x σ t).rate)
  · intro σ δ k
    simp [Post.send,Post.time,dry.walk_uses e k,dry.uses h k,clk k]
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-(r*(z-d)))] with t ht ht'
  let u := t+r*(z-d)
  have hu : 0 ≤ u := by unfold u; linarith
  let y := copy (V := V) b x u
  have safe := (postage_copy (V := V) b x).toSafe
  obtain ⟨K,pay⟩ := safe.cost _ hu
  have k := (h.glide e carry (safe.shape.ok u) pay r).add
    ((pin.tends h.sound hu).sub (pin.tends h.sound ht))
  have eq (σ) : y.vert (b.time σ (r*d)) = b.send x σ (t+r*z) := by
    rw [show y = copy b x u from rfl, copy, vert_axis, Post.send]
    unfold Post.time u
    ring_nf
  have eq' (σ) : y.vert (b.clock.read σ) = b.send x σ u := deliver_copy ..

  rw [show r*((z-d)*energy A b x + D.slope)
      = r * D.slope + (u*energy A b x - t*energy A b x) by unfold u; ring]
  refine k.congr (fun σ => ?_)
  dsimp only [increment,query]
  rw [eq σ,eq' σ]
  ring

lemma promote (dry : Dry C R n) (clk : Scale.Uses n b.clock.read)
    (pin : Pin C b x) :
    Live C (reveal A b x n) (launched A b x n ::ₘ R) where
  core := h.core
  assembled := h.launch_home
  tends D e r := by
    obtain ⟨z,D,rfl,e'⟩ := Drift.split e
    simpa [Drift.slope,launched] using
      h.launch_tends dry clk (pin.more h.le) e' (pin.carried D) r z
  behind D e r _ _ _ ha hx := by
    obtain ⟨z,D,rfl,e'⟩ := Drift.split e
    rcases Multiset.mem_cons.mp ha with he | hm
    · cases he
      exact launch_behind (pin.carried D) _ _ _ hx
    simp only [walk_cons]
    exact (h.behind _ e' r hm hx).mono fun _ hh => hh.trans le_sup_left

end Live

def rest (A : Stack V L) (a : Actor L) (x : Code L) : Actor L :=
  ⟨a.b,a.x,a.e-energy A a.b x⟩

lemma home_rest (t : Actor L) :
    home C (t ::ₘ rest A a x ::ₘ R) = home C (t ::ₘ a ::ₘ R) := by
  funext σ d
  simp only [home_cons,rest]

lemma walk_rest (s : Step L) (d : ℝ) :
    walk C (s ::ₘ (rest A a x,d) ::ₘ D) = walk C (s ::ₘ (a,d) ::ₘ D) := by
  funext σ r
  simp only [walk_cons,rest]

lemma Live.disclose [Nonempty L] (h : Live C A (a ::ₘ R))
    (dry : Dry C (a ::ₘ R) n) (le : x ≤ a.x) :
    Live C (reveal A a.b x n) (launched A a.b x n ::ₘ rest A a x ::ₘ R) where
  core := h.core
  assembled := by rw [home_rest,h.launch_home]
  tends D e r := by
    obtain ⟨z,D,rfl,e1⟩ := Drift.split e
    obtain ⟨d,D,rfl,e2⟩ := Drift.split e1
    simp only [walk_rest]
    have e' : cast ((a,d)::ₘ D) = a ::ₘ R := by simp [e2]
    convert h.launch_tends dry (dry.clock (Multiset.mem_cons_self ..)) (h.pin.mono le)
      e' (carried_actor (Multiset.mem_cons_self ..) le) r z using 2
    simp only [Drift.slope_cons,rest,launched]
    ring
  behind D e r _ _ _ ha hx := by
    obtain ⟨z,D,rfl,e1⟩ := Drift.split e
    obtain ⟨d,D,rfl,e2⟩ := Drift.split e1
    simp only [walk_rest]
    have e' : cast ((a,d)::ₘ D) = a ::ₘ R := by simp [e2]
    rcases Multiset.mem_cons.mp ha with he | hm
    · cases he
      exact launch_behind
        (carried_actor (D := (a,d)::ₘ D) (Multiset.mem_cons_self ..) le) _ _ _ hx

    rcases Multiset.mem_cons.mp hm with he | hm
    · cases he
      have hb := h.behind _ e' r (Multiset.mem_cons_self ..) hx
      exact (hb.mono fun σ hh => by rw [walk_launch]; exact hh.trans le_sup_left)
    · have hb := h.behind _ e' r (Multiset.mem_cons_of_mem hm) hx
      exact (hb.mono fun σ hh => by rw [walk_launch]; exact hh.trans le_sup_left)

/-- Relative motion of one actor carrying a fixed added pad. -/
lemma Ready.carry (h : Ready A (a ::ₘ R))
    {y : Pad V L} (ok : y.OK) {K} (cost : Pays (axis a.x 0) y K)
    {d} (hd : 0 ≤ d) :
    Tendsto (fun σ =>
      (query A a.b a.x σ d ⊔ y.vert (a.b.time σ d)).rate -
      (A σ 0 ⊔ y.vert (a.b.clock.read σ)).rate) through (𝓝 (d*a.e)) := by
  obtain ⟨C,h⟩ := h
  have k := h.glide (show cast ((a,1) ::ₘ still R) = _ by simp)
    (carried_actor (Multiset.mem_cons_self ..) le_rfl) ok cost d
  simp only [Drift.slope_cons, Drift.slope_still, add_zero, one_mul, mul_one, ← single_eq] at k
  refine k.congr' ?_
  filter_upwards [h.single_eq_query hd] with σ e
  rw [e]

def Standby (A : Stack V L) (R : Cast L) (b : Post) (x : Code L) :=
  ∃ C, Live C A R ∧ Pin C b x

namespace Standby

lemma ready (h : Standby A R b x) : Ready A R := h.choose_spec.1.ready
lemma pin (h : Standby A R b x) : Pin A b x :=
  h.choose_spec.2.more h.choose_spec.1.le

lemma append (h : Standby A R b x) (safe : Safe P x) :
    ∀ᶠ n in atTop, Standby (append A b P n) R b x := by
  obtain ⟨C,h,pin⟩ := h
  filter_upwards [h.dry, b.clock.sparse] with n dry clk
  exact ⟨_,h.attach safe pin dry clk,pin.more le_append⟩

lemma promote [Nonempty L] (h : Standby A R b x) :
    ∀ᶠ n in atTop, Ready (reveal A b x n) (launched A b x n ::ₘ R) := by
  obtain ⟨C,h,pin⟩ := h
  filter_upwards [h.dry,b.clock.sparse] with n dry clk
  exact (h.promote dry clk pin).ready

end Standby

lemma Ready.standby (h : Ready A (a ::ₘ R)) :
    Standby A R a.b a.x :=
  ⟨_,h.choose_spec.retire,retire_pin⟩

lemma Ready.disclose [Nonempty L] (h : Ready A (a ::ₘ R)) (le : x ≤ a.x) :
    ∀ᶠ n in atTop, Ready (reveal A a.b x n) (launched A a.b x n ::ₘ rest A a x ::ₘ R) := by
  obtain ⟨C,h⟩ := h
  filter_upwards [h.dry] with n dn
  exact (h.disclose dn le).ready

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

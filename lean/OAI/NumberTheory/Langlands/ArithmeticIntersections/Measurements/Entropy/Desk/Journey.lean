module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Till

/-!
# Carrying payloads along journeys
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {A B : Stack V L} {b d : Post} {x : Code L} {T : Teller V} {c : ℝ}

/-- A till in standby, guards protected. -/
def Hide (T : Teller V) (A : Stack V L) (b : Post) (x : Code L) (c : ℝ) :=
  ∃ (m : ℕ) (l : Load T) (p : Past l m) (r : Root p L), ∃ U k, Paid r A k ∧
    Standby A U b x ∧ r.Allows b.clock x ∧ Usable r U ∧ Guard T A U (c-k)

lemma Till.hide (p : Till T A b x c) : Hide T A b x c := by
  obtain ⟨_,_,_,_,_,_,k,h,u,g⟩ := p
  rw [singleton_add] at h u
  exact ⟨_,_,_,_,_,_,k,h.standby,u.head,u.tail,g⟩

/-- Motion of a signal with the post; retaining inscriptions
and not increasing any partial energy. -/
structure Journey (A : Stack V L) (b : Post) (B : Stack V L) (d : Post) (x : Code L) : Prop where
  keeps : Keeps (focus A b.clock) (focus B d.clock) id x
  down {y} : y ≤ x → energy B d y ≤ energy A b y

lemma Journey.trans {C f} (h : Journey A b B d x) (k : Journey B d C f x) :
    Journey A b C f x :=
  ⟨h.keeps.comp k.keeps,fun le => (k.down le).trans (h.down le)⟩

lemma journey_self : Journey A b A b x :=
  ⟨⟨fun _ => id,fun _ => id⟩,fun _ => le_rfl⟩


variable {P : Payload V L} {n : ℕ}

lemma Safe.journey [SaveAPI] (h : Safe P x) (pin : Pin A b x)
    (fresh : Fresh A b n) (s : Sound A) :
    Journey A b (append A b P n) b x :=
  ⟨Keeps.more (focus_mono le_append _), fun le => h.reduce s pin (pin.mono le) fresh fresh⟩

lemma Hide.activate [SaveAPI] (h : Hide T A b x c) :
    ∃ B i, Till T B ⟨i,b.pole⟩ x c ∧ Journey A b B ⟨i,b.pole⟩ x ∧
      energy B ⟨i,b.pole⟩ x = energy A b x := by
  obtain ⟨m,_,_,_,U,_,k,r,ok,u,g⟩ := h
  obtain ⟨n,w,f,hn⟩ := (r.promote.and ((k.sound.fresh b).and (eventually_ge_atTop m))).exists
  have p : Purse T (reveal A b x n) {launched A b x n} c :=
    ⟨_,_,_,_,U,_,k.reveal r.pin f ok hn,by rwa [singleton_add],
      by rw [singleton_add]; exact u.cons ⟨ok.1.next hn,ok.2⟩,g.more le_append⟩
  exact ⟨_,_,p.till,⟨keeps_next f, r.pin.energy_next_le k.sound f⟩,p.singleton_energy⟩

/-- Can write the payload in a K tail. -/
def Stamp (b : Post) (x : Code L) (P : Payload V L) (fee : ℝ) :=
  ∀ m n, m ≤ n → TailClock m b.clock →
    Ink m x (fun σ => deliver b P (σ,σ n)) fee

lemma Till.deposit [SaveAPI] (p : Till T A b x c) {fee} (h : Postage P x fee)
    (stamp : Stamp b x P fee) :
    ∀ᶠ n in atTop, Hide T (append A b P n) b x (c+fee) := by
  obtain ⟨m,_,_,_,U,_,k,r,ok,u,g⟩ := p.hide
  filter_upwards [r.append h.toSafe, p.sound.fresh b,eventually_ge_atTop m] with n w f hn
  exact ⟨_,_,_,_,U,_,k.attach (h.afford p.pin f p.sound) ((stamp _ _ hn ok.1).reads ok.2),w,ok,u,
    by rw [add_sub_add_right_eq_sub]; exact g.more le_append⟩


/-- Cold price move when the port takes the payload along. -/
def front (A : Stack V L) (b : Post) (x : Code L) (Y : Payload V L) (D : ℝ)
    (σ : Scale) (t : ℝ) :=
  query A b x σ D ⊔ (Y t).vert (b.time σ D)

/-- Trial forward move following attachment at t. -/
def trial (A : Stack V L) (b : Post) (x : Code L) (P : Payload V L) (D : ℝ)
    (σ : Scale) (t : ℝ) :=
  fitted A (deliver b P) σ t ⊔ b.send x σ D

variable {D : ℝ} {Y : Payload V L}

/-- The forward purchase bound, including regularity for the lowered payload at each t. -/
def CanMove (A : Stack V L) (b : Post) (x : Code L) (P Y : Payload V L) (D cost : ℝ) :=
  ∀ᶠ t in atTop, (Y t).OK ∧ (∃ K, Pays (axis x 0) (Y t) K) ∧
    Reaches through (fun σ => (trial A b x P D σ t).rate - (front A b x Y D σ t).rate)
      (-cost)

lemma CanMove.effect (m : CanMove A b x P Y D c) (h : Safe P x) (hd : 0 ≤ D)
    {e} (r : Ready A {⟨b,x,e⟩}) (f : Fresh A b n) :
    Reaches through (fun σ => (append A b P n σ 0).rate - (append A b Y n σ 0).rate)
      (D * (e - energy (append A b P n) b x) - c) := by

  change Ready A (_ ::ₘ 0) at r
  have pin : Pin (append A b P n) b x := r.pin.more le_append
  have old := Reaches.of_tendsto (pin.tends (h.append_sound r.sound) hd).neg
  let g (σ : Scale) (t : ℝ) :=
    (trial A b x P D σ t).rate - (fitted A (deliver b Y) σ t).rate
  have uses : Scale.Uses n g := by
    intro σ δ k; funext t
    simp [g,trial,fitted,deliver,Post.send,Post.time,f.stack k,f.time k]
  have hit : Reaches through (fun σ => g σ (σ n)) (-c + D*e) := by
    apply Reaches.fresh _ uses
    filter_upwards [m] with t ok
    obtain ⟨ok,⟨_,hy⟩,s⟩ := ok
    have k : Reaches through (fun σ =>
        (front A b x Y D σ t).rate - (fitted A (deliver b Y) σ t).rate) (D*e) :=
      Reaches.of_tendsto (r.carry ok hy hd)
    exact (s.add k).mono (.of_forall fun _ => (sub_add_sub_cancel ..).le)
  rw [mul_sub,sub_right_comm, sub_eq_add_neg,sub_eq_add_neg,add_comm (D*e)]
  refine (hit.add old).mono (.of_forall fun _ => ?_)
  dsimp [g,increment,trial,query,fitted,append,attach]
  linarith

lemma CanMove.bound (m : CanMove A b x P P D c) (h : Safe P x) (hd : 0 ≤ D)
    {e} (r : Ready A {⟨b,x,e⟩}) (f : Fresh A b n) :
    D * (e - energy (append A b P n) b x) ≤ c := by
  have k := m.effect h hd r f
  simp only [sub_self] at k
  exact sub_nonpos.mp k.le_of_const

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

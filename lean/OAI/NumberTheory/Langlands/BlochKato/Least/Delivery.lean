module

public import OAI.NumberTheory.Langlands.BlochKato.Least.Bridge.Digit
public import OAI.NumberTheory.Langlands.BlochKato.Least.Shuttle
import OAI.NumberTheory.Langlands.BlochKato.InkAPI

/-!
# Catalyst payout by trimming

Given two tank tests and the insertion upper bound, physical itinerary receipts
sustain all payments. This layer assumes all tests in the supplied geometry already;
see ReplicaTank for how they are obtained on the replica.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN ALab Filter Topology

/-!
## Catalyst longitude from shell caps
-/

namespace Least
variable {G : Geo finiteKit} [EmCore G] {ℓ : ℕ}

private theorem digits {k : ℕ} {Y : ALab finiteKit}
    (h : ∀ y : Y, ℓ ^ (k+1) • y = 0) :
    ∃ (A Q : ALab finiteKit) (_ : Flag A Y Q), (∀ a : A, ℓ • a = 0) ∧
      (∀ q : Q, ℓ ^ k • q = 0) := by
  let m : Y →+ Y := nsmulAddMonoidHom ℓ
  refine ⟨ofFinite m.ker, ofFinite m.range, {
    i := ⟨m.ker.subtype, trivial⟩
    p := ⟨m.rangeRestrict, trivial⟩
    σ := ⟨fun q => (m.rangeRestrict_surjective q).choose, trivial⟩
    injective := Subtype.val_injective
    exact' := fun y =>
      ⟨fun he => ⟨⟨y, congrArg Subtype.val he⟩, rfl⟩,
        by rintro ⟨a, rfl⟩; exact Subtype.ext a.property⟩
    sec := fun q => (m.rangeRestrict_surjective q).choose_spec
  }, fun a => Subtype.ext a.property, ?_⟩
  intro q
  obtain ⟨y, rfl⟩ := m.rangeRestrict_surjective q
  apply Subtype.ext
  change ℓ ^ k • ℓ • y = 0
  rw [← mul_smul, ← pow_succ, h]

variable {T : ℝ} {Y : ALab finiteKit} {k : ℕ}

private theorem one_digit (x : Em G Y) (hx : Caps Y x.state 0 T) :
    rk x ≤ T * rate G Y.lab := by
  rw [← Em.rk_c (A := Y)]
  exact rk_mono (((x.caps_iff ..).mp hx).2.2)

/-- Longitude bound for a catalyst with capped digit grades. -/
theorem money (hk : ∀ y : Y, ℓ ^ k • y = 0) (x : Em G Y) (hx : ShellCaps ℓ T Y x.state) :
    rk x ≤ T * rate G Y.lab := by
  induction k generalizing Y with
  | zero =>
    simp at hk
    exact one_digit _ (hx.caps fun y => by rw [hk y, smul_zero])
  | succ k ih =>
    obtain ⟨A,Q,f,ha,hq⟩ := digits hk
    rw [← Em.rk_quot_add_ker f, rate_gate G f.coord, rate_prod, mul_add]
    exact add_le_add (ih hq _ (hx.quot f)) (one_digit _ ((hx.ker f).caps ha))

theorem killed_free (h : WordFree ℓ k Y) (y : Y) : ℓ ^ k • y = 0 := by
  obtain ⟨ι,_,⟨e⟩⟩ := h
  apply e.injective
  rw [map_nsmul, map_zero]
  funext i
  change ℓ ^ k • e y i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end Least

/-!
## Paying out a simultaneous catalyst tuple under a small budget
-/

namespace Least

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {L : Type} [Fintype L]
  {Y Z : ALab finiteKit}

theorem idle [Subsingleton Z] (h : E.PayLaw) (S : Stencil G L)
    (p : Pulse G L Y Z) {q} (hq : E.remote.Positive Y q) :
    E.face p.age Z.lab ≤ E.priceMask S p q := by
  let e : Gate Z.lab finiteKit.unit :=
    ⟨⟨fun _ => (), fun _ => (0 : Z), fun z => Subsingleton.elim (0 : Z) z, fun _ => rfl⟩, trivial⟩
  have off : S.ink B p.mask = (0 : Script B.D Y.lab).product (B := Z.lab) 0 := by
    have tt : p.mask.tone = 0 := by
      funext l a b
      rw [Pulse.tone,Tone.single, ite_eq_left (Subsingleton.elim _ _)]
      rfl
    unfold Stencil.ink Stencil.relInk Script.chart
    rw [tt, Finset.sum_eq_zero]
    · funext a b
      simp [Script.product]
    · intro l _
      funext a b
      simp [Script.single]
  rw [Engine.face,rate_gate _ e,rate_unit,mul_zero,Engine.priceMask, off,
    h.pad (m := ⟨0,q⟩) Script.Valid.zero, ← h.pay_zero Y.lab]
  exact h.rig .zero ⟨le_rfl,fun _ _ _ => rfl⟩ (by funext _ _; simp [Script.relOnly]) hq

def badMass (B : Surface G) : ℝ := ∑ᶠ p : B.Bad, logPrime p.val

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B : Surface (C.G k)}
  {ℓ : Nat.Primes} {E : Engine B} {D : ℕ → C.Encoder ℓ} {r : ℕ → ℝ} {L : ℝ}
  {Y : ALab finiteKit}

theorem positive {X : Geo finiteKit} {x : Em X Y} (h : 0 ≤ x) : EmitsPos Y x.state :=
  ⟨x.capped,x.emits,h⟩

/-- Globalizing the trimmed tuples. -/
theorem payout [Finite B.Bad] [∀ i p, EmCore (E.remote.H i p)]
    (pay : E.PayLaw) (ra : ∀ i p A, rate (E.remote.H i p) A = rate E.X A)
    {q : E.remote.Refs Y.lab} (hY : WordFree ℓ.val k Y)
    (funded : ∀ i, ∃ T, 0 < T ∧ T * (1 + badMass B) ≤ L ∧
      ∀ p, EmitsPos Y (q i p) ∧ Caps Y (q i p) 0 (k*T) ∧ ShellCaps ℓ.val T Y (q i p))
    (paid : ∀ {Z : ALab finiteKit} [Nontrivial Z] {N : ℕ} {i : Bool}
      {p : Pulse (C.G k) (C.A k) Y Z}, p.Eligible (D N) i (r N * L) →
      E.face p.age Z.lab ≤ E.priceMask (C.stencil k) p (E.remote.slice i q)) :
    E.Grants D r L Y q := by
  cases nonempty_fintype B.Bad
  choose T pos small funded using funded

  have bound i : T i ≤ L := by
    have m : 0 ≤ badMass B := by
      rw [badMass, finsum_eq_sum_of_fintype]
      exact Finset.sum_nonneg (fun _ _ => (logPrime_pos _).le)
    exact (le_mul_of_one_le_right (pos i).le (le_add_of_nonneg_right m)).trans (small i)
  have lo i p : lon (q i p) ≤ T i * rate E.X Y.lab := by
    rw [← ra i p]
    exact money (killed_free hY) (funded i p).1.em (funded i p).2.2
  exact {
    positive := fun i p => (funded i p).1
    caps := fun i p => (funded i p).2.1.mono le_rfl
      (mul_le_mul_of_nonneg_left (bound i) k.cast_nonneg)
    shell := fun i p _ _ g u => ((funded i p).2.2 g u).mono le_rfl (bound i)
    lon := fun i p => (lo i p).trans (mul_le_mul_of_nonneg_right (bound i) (rate_nonneg ..))
    bill i := by
      rw [Remote.bill, finsum_eq_sum_of_fintype]
      refine (Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (lo i p) (logPrime_pos _).le).trans ?_
      rw [← Finset.sum_mul, ← mul_assoc,mul_comm _ (T i)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (small i)) (rate_nonneg ..)
      rw [badMass,finsum_eq_sum_of_fintype]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (pos i).le
    priceMask {Z N i p} h := by
      cases subsingleton_or_nontrivial Z
      · refine idle pay _ p (fun j a => ?_)
        unfold Remote.slice
        split
        · exact (funded j a).1
        · exact positive (x := 0) le_rfl
      · exact paid h
  }

end Least

/-!
## Local itinerary and splitting receipt
-/

namespace Least

variable {ℓ k : ℕ} {T : ℝ} {G H : Geo finiteKit} {Y : ALab finiteKit}

/-- An itinerary of trimming. -/
structure Path (ℓ k : ℕ) (T : ℝ) (G : Geo finiteKit) (Y : ALab finiteKit) where
  q : State G Y.lab
  z (n : ℕ) : State G Y.lab
  rest (n : ℕ) : State G Y.lab
  funded : EmitsPos Y q ∧ Caps Y q 0 (k * T) ∧ ShellCaps ℓ T Y q
  tendsto : Tendsto z atTop (𝓝 q)

/-- Exact receipts at each step of an itinerary. -/
structure Path.Correct (a : Path ℓ k T G Y)
    (up : ∀ {A}, State G A → State H A) (down : ∀ {A}, State H A → State G A)
    (y : State H Y.lab) : Prop where
  start : a.z 0 = down y
  split (n : ℕ) (Z : ALab finiteKit) :
    push (wash Y Z) (down (roundtrip (draft Y Z) (k*T)
      (up (a.z n ⊗ₑ 0) ⊗ₑ (y ⊗ₑ 0)))) =
    (a.z (n+1) ⊗ₑ 0) ⊗ₑ (a.rest n ⊗ₑ 0)

variable [EmHeatTheorem] [Control H] [Split H] [EmCore G]

theorem Bridge.path (b : Bridge G H)
    (y : Em H Y) (cap : Caps Y y.state 0 (k * T)) (shell : ShellCaps ℓ T Y y.state) :
    ∃ a : Path ℓ k T G Y, a.Correct b.up.lift b.down.lift y.state := by
  have q0 : 0 ≤ b.trimmed y := by
    rw [b.le_trimmed,Ferry.em_zero, ← Em.c_zero]
    exact ((y.caps_iff ..).mp cap).2.1
  have c : Isometry (Em.state : Em G Y → _) := Isometry.of_dist_eq (fun _ _ => rfl)
  refine ⟨{
    q := (b.trimmed y).state
    z := fun n => (b.trim y n).state
    rest := fun n => b.down.lift (b.up.em (b.trim y n) ⊔ y).state
    funded := ⟨positive q0, b.trimmed_caps cap, b.shell q0 (b.up_trimmed_le _) shell le_rfl⟩
    tendsto := (c.continuous.tendsto _).comp (b.trim_tendsto _)
  }, ⟨rfl,fun n Z => ?_⟩⟩
  let x := b.up.em (b.trim y n)
  have e := cool_pair (draft Y Z) cap.le
    (heat_diff (x := x) (b.up.caps (b.trim_caps cap n)) cap le_rfl)
  rw [← Ferry.push, Ferry.tens, Ferry.zero]
  -- Cool the transported pair in H; then apply projection.
  have e' := congrArg b.down.lift e
  erw [Ferry.tens,Ferry.tens,Ferry.tens,Ferry.zero] at e'
  exact e'

end Least

/-!
## Delivery at each trimming step
-/

namespace Least

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit}
  {A : Lab finiteKit} {i : Bool}

abbrev marker (R : Remote B X) (Z : ALab finiteKit) (q : R.Refs A) :
    R.Refs (A.prod Z.lab) := R.tens q 0

variable {L : Type} [Fintype L]

/-- The upper insertion bound, restricted to a repeated pulse. -/
def Upper (E : Engine B) (S : Stencil G L) : Prop :=
  ∀ {Y Z : ALab finiteKit} {p : Pulse G L Y Z}, S.Slot p.age → ∀ (q) {r i},
    E.remote.OneSide i r →
    twinPrice E S p (E.remote.tens (marker _ Z q) (marker _ Z r)) ≤
      E.priceMask S p q + E.face p.age Z.lab

def Smooth (E : Engine B) (S : Stencil G L) : Prop :=
  ∀ {Y Z : ALab finiteKit} {p : Pulse G L Y Z}, S.Slot p.age →
    Continuous (E.priceMask S p)

theorem one_fill (R : Remote B X) (w : ∀ p, State (R.H i p) A) :
    R.OneSide i (R.fillSide i w) := by intro p; simp

set_option backward.isDefEq.respectTransparency.types false in
theorem draft_eq (Y Z : ALab finiteKit) :
    backwash (Y.prod Z) = draft Y Z := by
  unfold backwash draft Flag.piece
  congr 1
  apply Gate.ext
  simp

variable {ℓ k : ℕ} {T : ℝ} {Y : ALab finiteKit}

structure Logbook {R : Remote B X} (V : R.Tank i) (ℓ k : ℕ) (T : ℝ) (Y : ALab finiteKit) where
  path (p : B.Bad) : Path ℓ k T (R.H i p) Y
  right (p) : (path p).Correct (V.inlay p) (V.project p) (V.fuel p Y)

namespace Logbook

variable {R : Remote B X} {V : R.Tank i} (a : Logbook V ℓ k T Y)

def seq (n : ℕ) := R.fillSide i (fun p => (a.path p).z n)
def rest (n : ℕ) := R.fillSide i (fun p => (a.path p).rest n)
def q := R.fillSide i (fun p => (a.path p).q)

theorem split (n : ℕ) (Z : ALab finiteKit) :
    R.push (wash Y Z) (V.returnTrip Y Z (backwash (Y.prod Z)) (k*T) (marker R Z (a.seq n))) =
    R.tens (marker R Z (a.seq (n+1))) (marker R Z (a.rest n)) := by
  rw [draft_eq]
  funext j p
  have h : j = i ∨ j = !i := by cases j <;> cases i <;> simp
  rcases h with rfl | rfl
  · simpa [Remote.push,Remote.Tank.returnTrip,Remote.tens,marker,seq,rest]
      using! (a.right p).split n Z
  · simp [Remote.push,Remote.Tank.returnTrip,Remote.tens,marker,seq,rest]

theorem tendsto : Tendsto a.seq atTop (𝓝 a.q) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : i = j
  · subst j
    simpa [seq,q] using tendsto_pi_nhds.mpr (fun p => (a.path p).tendsto)
  · simp [seq,q,Remote.fillSide,h]

end Logbook
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B : Surface (C.G k)}
  {ℓ : Nat.Primes} {E : Engine B} {D : ℕ → C.Encoder ℓ} {r : ℕ → ℝ} {L : ℝ}
  {Y : ALab finiteKit}

theorem delivered {i} {V : E.remote.Tank i} {T : ℝ} (pos : 0 < T)
    (a : Logbook V ℓ.val k T Y) (hr : E.Refuels D r L V)
    (rel : Relabel E) (up : Upper E (C.stencil k)) (sm : Smooth E (C.stencil k))
    (hY : WordFree ℓ.val k Y) {Z : ALab finiteKit} [Nontrivial Z]
    {N} {p : Pulse (C.G k) (C.A k) Y Z} (hp : p.Eligible (D N) i (r N * L)) :
    E.face p.age Z.lab ≤ E.priceMask (C.stencil k) p a.q := by
  have hz : 1 < Nat.card Z := by
    cases nonempty_fintype Z
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  apply ge_of_tendsto' (((sm hp.slot).tendsto _).comp a.tendsto)
  intro n
  change _ ≤ E.priceMask _ p (a.seq n)
  induction n with
  | zero =>
    unfold Logbook.seq
    simp_rw [fun p => (a.right p).start]
    exact hr.single hY hz hp
  | succ n ih =>
    refine ih.trans (le_of_add_le_add_right (a := E.face p.age Z.lab) ?_)
    refine (hr.twin hY hz hp (z := a.seq n) (one_fill _ _) (t := k*T) (by positivity)).trans ?_
    change twinPrice _ _ p _ ≤ _
    rw [← wash_price rel hp.slot, a.split]
    exact up hp.slot _ (one_fill _ _)

theorem shipment [Finite B.Bad] [∀ i p, EmCore (E.remote.H i p)]
    (pay : E.PayLaw) (ra : ∀ i p A, rate (E.remote.H i p) A = rate E.X A)
    (up : Upper E (C.stencil k)) (sm : Smooth E (C.stencil k))
    (hY : WordFree ℓ.val k Y)
    (tanks : ∀ i, ∃ (T : ℝ) (V : E.remote.Tank i) (_ : Logbook V ℓ.val k T Y),
      0 < T ∧ T * (1 + badMass B) ≤ L ∧ E.Refuels D r L V) :
    ∃ q, E.Grants D r L Y q := by
  choose T V a pos budget refuels using tanks
  let q : E.remote.Refs Y.lab := fun i p => ((a i).path p).q
  refine ⟨q, payout pay ra hY (fun i =>
    ⟨T i, pos i, budget i, fun p => ((a i).path p).funded⟩) ?_⟩
  intro Z _ N i p hp
  have eq : E.remote.slice i q = (a i).q := by
    funext j
    by_cases h : i = j
    · subst j
      simp [Remote.slice, q, Logbook.q]
    · simp [Remote.slice,Ne.symm h,Logbook.q,Remote.fillSide,h]
  rw [eq]
  exact delivered (pos i) _ (refuels i) pay.push up sm hY hp

end Least

/-!
## Upper insertion, repeated-mask case
-/

namespace Least

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {L : Type} [Fintype L] {S : Stencil G L} {E : Engine B}

theorem principal (ins : E.Insertion S) : Upper E S := by
  classical
  intro Y Z p hp q r i hr
  let f := fun l => p.age.mask (S.clopen l)
  have val l z : f l z = if S.label z.2 = l then p.age z else 0 := by
    simp [f,Age.mask_apply,Set.indicator]
  have pitch : Pitched B f := {
    nonneg := fun _ => Age.mask_nonneg hp.nonneg _
    short := by
      obtain ⟨a,b,d,w⟩ := hp.narrow
      exact fun l => ⟨a,b,d,fun z h => by rw [val,w z h,ite_self]⟩
    sep := by
      intro a b n
      ext z
      rw [Age.inf_apply,val,val,Age.zero_apply]
      have u : 0 ≤ p.age z := hp.nonneg z
      by_cases e : S.label z.2 = a
      · simp [e,n,u]
      · simp [e]; split <;> simp [u]
  }
  have coarse l : S.Coarse (f l) :=
    fun z w h t => by rw [val,val,t,hp.coarse z w h t]
  have total : ∑ l, (1:ℝ) • f l = p.age := by ext z; simp [val]

  let g := fun l (y : Y) => Equiv.addLeft (p.read l y)
  have gd l := (p.mask.tone_chime l).good
  have h := (ins.active (Z := Z.lab) pitch coarse gd (marker _ Z q) hr g
    (c := fun _ => 1) (fun _ => zero_le_one)).2
  rw [total] at h
  have good := S.good_relInk B hp.nonneg hp.narrow gd
  rw [twinPrice,Stencil.ink,Stencil.relInk,Pulse.age_mask, Script.product_chart good good]
  exact sub_le_iff_le_add'.mp h

end Least


end OAI.NumberTheory.Langlands.BlochKato

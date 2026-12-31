module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Budget

/-!
# Job player

For a task (not yet priced) without scores, the job player
tests powered payloads by emitting and accepting on the powered
ports via panel strategies. Each panel can depend on slack;
there is no access to the ticket.

Ticket set: words in the small task labels. Their layout
on small legs will be accounted separately by ordinary players
(desks). In particular, job players don't care about that layout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type}

/-- Ticket words over a small alphabet. -/
abbrev words (t : Timer I) (L : Type) [Finite L] : Label I where
  el i := (phase t i).pos → L
  fin _ := inferInstance

lemma card_words (t : Timer I) (L : Type) [Finite L] [Nonempty L] (i) :
    (words t L).card i = exp (log (Nat.card L) * t.N i) := by
  change (Nat.card ((phase t i).pos → L) : ℝ) = _
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := (phase t i).pos), card_phase, Nat.cast_pow,
    mul_comm, Timer.N, exp_nat_mul, exp_log (Nat.cast_pos.mpr Nat.card_pos)]

lemma small_words (t : Timer I) (L : Type) [Finite L] :
    Small t (words t L) (log (Nat.card L)) := by
  cases isEmpty_or_nonempty L
  · rw [Nat.card_of_isEmpty, Nat.cast_zero, log_zero]
    refine (small_one t).of_le (.of_forall fun i => ?_)
    change Nat.card ((phase t i).pos → L) ≤ _
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  · exact ⟨(exp_linear t _).congr (.of_forall fun i => (card_words t L i).symm),
      log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)⟩

lemma modest_words (t : Timer I) (L : Type) [Finite L] :
    Modest t (words t L) :=
  (small_words t L).modest

variable {C : Ac.{0}} [Tensor C]
variable (t : Timer I) (P Q : Ports C) {L : Type} [Finite L] (f : L → Mor P.obj Q.obj)

abbrev load : Payload (words t L) (cable t P) (cable t Q) := fun i =>
  powEntries P Q (phase t i) f

lemma budget_load (k : Kit C) :
    ∃ a, ∀ i l, k.Pays (t.n i • a) (load t P Q f i l) :=
  budget_powered t k P Q f

variable {H : Type} {S : Label I}

/-- Between panels, on the ticket label. -/
abbrev deliver {A B : I → C} {K : Label I}
    (f : Payload K A B) (x : Probe H .send S A) (y : Probe H .take S B) :
    Offer C H (S ×ₗ K) :=
  Probe.attach (fun i l => f i l.2)
    (x.pull fun _ => Prod.fst) (y.pull fun _ => Prod.fst)

/-- A job bid. -/
abbrev parcel (x : Probe H .send S (cable t P)) (y : Probe H .take S (cable t Q)) :=
  deliver (load t P Q f) x y

lemma legal_parcel {k : Kit C} {x : Probe H .send S (cable t P)} {y}
    (hx : Panel t k P x) (hy : Panel t k Q y) :
    (parcel t P Q f x y).Legal t k := by
  apply Probe.legal_attach _ (hx.legal.pull _) (hy.legal.pull _)
  obtain ⟨a,h⟩ := budget_load t P Q f k
  exact ⟨a,.of_forall fun i _ => h i _⟩

variable [QLinear C] [Zero H]

/-- The task player itself, not including the players on the small legs. -/
def job (w : World I C H) (P Q : Ports C) (f : L → Mor P.obj Q.obj) :
    Player w (words w.t L) where
  permits o := ∃ x y, Panel w.t w.k P x ∧ Panel w.t w.k Q y ∧ o = parcel w.t P Q f x y
  legal := by
    rintro _ _ ⟨_,_,hx,hy,rfl⟩
    exact legal_parcel _ _ _ _ hx hy
  adapt := by
    rintro _ _ _ ⟨_,_,hx,hy,rfl⟩ r
    exact ⟨_,_,hx.pull r,hy.pull r,rfl⟩

variable {P Q} {w : World I C H}

lemma parcel_permits {x : Probe H .send S (cable w.t P)} {y}
    (hx : Panel w.t w.k P x) (hy : Panel w.t w.k Q y) :
    (job w P Q f).permits (parcel w.t P Q f x y) :=
  ⟨_,_,hx,hy,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

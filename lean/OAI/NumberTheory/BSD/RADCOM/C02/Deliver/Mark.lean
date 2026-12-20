module
public import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Compile

/-!
# Marking compiled plays

Using stamps on the ordinary legs and the two mark sites,
we evaluate an arbitrary marked mixed contraction via a trade
on an enlarged alphabet.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose Filter Topology
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Dusk
open Fan Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A}
         {τ : Type} {D : Decor τ}

open Layout Session
variable {L : Layout τ}

/-- Tag and layout letter. -/
abbrev Label (D : Decor τ) (L : Layout τ) := D.Let L × Hom L L

def route (D : Decor τ) (L : Layout τ) (w : Label D L) : D.Let L :=
  (w.2.relabel D.alpha).symm w.1

section Records

variable (R : Trial M) (c : Camp F M A) (D : Decor τ) (L : Layout τ) (a : ℝ)

/-- Record ordinary-letter legs and permutation tag. -/
def records : Play c (Label D L) :=
  (∑ i : L.idx, Play.tell c R.scale (R.post (D.site (L.tag i)))
    (fun w => w.1 i)) +
  (Play.tell c R.scale (R.post 0) Prod.snd +
   Play.tell c R.scale (R.post (D.spot a)) Prod.snd)

variable {c}

lemma records_trade [Fintype (Tape.Local F A)] (G : Gala c) :
    Trade G R.scale R.u (records R c D L a) Eq 0 := by
  refine ((Trade.sum_univ (fun i => Trade.tell _ _)).add
    ((Trade.tell _ _).add (Trade.tell _ _))).mono ?_ (by simp)
  exact fun _ _ h => Prod.ext (funext h.1) h.2.1

variable (c) (l : Bool)

/-- Layout of records after physical placement. -/
abbrev recLoc :=
  (D.airLoc ((R.site c l) ∘ D.site) L).prod
    ((OAI.NumberTheory.Transcendence.Tensor.Layout.atom (R.site c l 0) (Hom L L)).prod
      (.atom (R.site c l (D.spot a)) (Hom L L)))

variable (v : Tape.Local F A)

abbrev recDev : Device c.deck.S.Site (Label D L → K v) :=
  Aero.baseDev (recLoc R c D L a l) (fun h z => @ite _ ((z.1,z.2,z.2) = h) (Classical.propDecidable _) 1 0)

lemma tell_get {α β : Type} (x : Plane) (f : α → β) :
    Play.get l v (Play.tell c R.scale (R.post x) f) = stamp _ _ (R.site c l x) f := rfl

lemma records_get :
    Play.get l v (records R c D L a) =
      mint c.deck.S (fun _ => recDev R c D L a l v) := by
  simp only [records, map_add, map_sum, tell_get, stamp, ← pack_sum, ← pack_add, mint_eq]
  refine pack_congr (.of_forall fun i => ?_)
  simp only [Aero.stamp_eq, Aero.labels_sum, Aero.labels_add]
  rfl

end Records

/-- Use an expansion into fresh P when old alphabet is trivial. -/
lemma mint_expose {S : Scene} {p : Nat.Primes} (d : Day S p)
    {P : Type} [Fintype P] (x : ℕ+ → Device S.Site (Unit → Cp p))
    (y : ℕ+ → Device S.Site (P → Cp p)) (b : ℕ+ → ℝ)
    (h : ∀ t, ∃ e : (y t).X ≃ (x t).X, (y t).loc.Local (x t).loc e ∧
      (∀ w, (y t).w w = (x t).w (e w)) ∧
      ∀ w, (x t).val (e w) () = ∑ j, (y t).val w j) :
    cost d (mint S x + coin b) = cost d (mint S y + coin b) := by
  conv => rhs; rw [← cost_equiv d (.punitProd P), map_add, pre_coin, ← mint_pre]
  refine Expands.charge ((expands_mint S _ _ ?_).plus _) _
  intro t
  obtain ⟨e,h₁,h₂,h₃⟩ := h t
  exact ⟨e,h₁,h₂,fun w _ => h₃ w⟩

variable (R : Trial M) (l : Bool) (v : Tape.Local F A) (a : ℝ)

abbrev marked (x : ℕ+ → D.Air Plane (K v) L) (t : ℕ+) : Flight Plane (K v) :=
  D.airOpen D.site (D.airMark a (x t))

/-- Reindex past the record of letters. -/
def shift (X Y Z : Type) : X × (Y × Z) ≃ Y × (X × Z) :=
  ⟨fun m => (m.2.1,m.1,m.2.2), fun m => (m.2.1,m.1,m.2.2), fun _ => rfl, fun _ => rfl⟩

lemma cost_marked (x : ℕ+ → D.Air Plane (K v) L) (b : ℕ+ → ℝ)
    (d : Day c.deck.S v.val.1) :
    cost d (R.solo c l v (marked v a x) + coin b) =
      cost d (pre (route D L) (R.drop c l v x + coin b) +
        Play.get l v (records R c D L a)) := by
  rw [Trial.solo, Trial.drop_mint, map_add (pre _), pre_coin, add_right_comm,
    Trial.drop_mint, records_get, ← mint_pre, ← mint_prod]
  simp only [marked, Decor.airMark, Flight.push_map, Decor.push_airOpen, Decor.push_airMarkAt]
  apply mint_expose
  intro t
  let y := (x t).push (R.site c l) (R.meterUnit l)
  refine ⟨shift _ _ _, fun _ _ _ m => ⟨m.2.1,m.1,m.2.2⟩, ?_, ?_⟩
  · intro w
    change y.w w.1 + 0 = 0 + (y.w w.1 + (0+0))
    simp
  · rintro ⟨w,s,g,h⟩
    change (if g = h then y.val w (route D L (s,g)) else 0) =
      ∑ j, y.val w (route D L j) * (recDev R c D L a l v).val (s,g,h) j
    rw [Finset.sum_eq_single (s,g)]
    · simp
    · rintro ⟨s',g'⟩ _ hne
      have hm : (s',g',g') ≠ (s,g,h) := fun e =>
        hne (congrArg (fun z => (z.1,z.2.1)) e)
      simp only [ite_eq_right hm, mul_zero]
    · simp

variable {l v} {P : Type}

/-- Mark, open, subtract rent. -/
def close (x : Play c (D.Let L × P)) : Play c (Label D L × P) :=
  Play.pull (Prod.map (route D L) id) x +
    Play.pull Prod.fst (records R c D L a) +
    Play.bonus c R.scale (R.nominal * -rent a L)

lemma close_get (x : Play c (D.Let L × P)) :
    Play.get l v (close R a x) =
      pre (Prod.map (route D L) id) (Play.get l v x) +
      pre Prod.fst (Play.get l v (records R c D L a)) +
      cash (R.meterUnit l * -rent a L) := by
  simp only [close, map_add, Play.get_pull]
  rw [Trial.meterUnit_eq, mul_assoc]
  rfl

lemma close_trade [Finite P] [Nonempty P] [Fintype (Tape.Local F A)]
    {G : Gala c} {x : Play c (D.Let L × P)} {b}
    (h : Trade G R.scale R.u x (fun i j => i.2 = j.2) b) :
    Trade G R.scale R.u (close R a x) Eq b :=
  (((h.pull _).add ((records_trade R D L a G).pull _)).add (.bonus _)).mono
    (fun _ _ h => Prod.ext h.1.2 h.1.1) (by simp)

def livePrice (xs : List (Ticket D (K v) Coord)) (i n : ℕ) (p : Session c v) : WithBot ℝ :=
  D.quote (p.price i n) (Ticket.marked a xs (p.coord n))

def response (xs : List (Ticket D (K v) Coord)) (i n : ℕ) (p : Session c v) : ℝ :=
  Ticket.mixed a xs (p.coord n) (p.price i n)

lemma response_eq (xs : List (Ticket D (K v) Coord)) (p : Session c v) :
    R.meterUnit l * (response a xs (R.room l) R.n p + rent a (Ticket.layout xs)) +
      (Sheet.many xs).earned R l p =
    (livePrice a xs (R.room l) R.n p).unbotD 0 * R.meterUnit l := by
  have eq : response a xs (R.room l) R.n p =
      (livePrice a xs (R.room l) R.n p).unbotD 0 - rent a (Ticket.layout xs) -
      (Sheet.many xs).base (p.coord R.n) (p.price (R.room l) R.n) := rfl
  rw [eq, Sheet.earned]
  ring

/-- Valid price limit on one inner sample, assigned value z. -/
structure Settles (xs : List (Ticket D (K v) Coord)) (i n : ℕ) (d : c.Sample v)
    (z : ℝ) : Prop where
  live : ∀ᶠ p in (both d).toFilter, livePrice a xs i n p ≠ ⊥
  tendsto : Tendsto (response a xs i n) (both d).toFilter (𝓝 z)

variable {R a} [Finite P]
  {xs : List (Ticket D (K v) Coord)} {x : Ledger c.deck.S v.val.1 (D.Let L × P)}

namespace Tapeout

lemma trim (a : ℝ) (T : Tapeout R l v (.many xs) x) (p : Session c v) :
    R.trim l p (marked v a T.air p.t) = livePrice a xs (R.room l) R.n p := by
  rw [marked, Trial.trim, Decor.quote_airOpen, Decor.gene_airMark]
  exact congrArg (fun z => D.quote _ (D.mark a z.2)) (T.model p)

/-- Price of the open mixed contraction, before rent. -/
lemma cost_mark (T : Tapeout R l v (.many xs) x) (G : Gala c)
    {d : c.Sample v} {z : ℝ} (hs : Settles a xs (R.room l) R.n d z) :
    cost (G.day v d) (R.solo c l v (marked v a T.air) + coin T.offset) =
      ↑(R.meterUnit l * (z + rent a L)) := by
  refine tendsto_nhds_unique (R.lands_coin G l (marked v a T.air) T.offset d) ?_
  have h := ((hs.tendsto.add_const (rent a L)).const_mul (R.meterUnit l)).add (T.norm d)
  rw [add_zero] at h
  refine (EReal.tendsto_coe.mpr h).congr' ?_
  filter_upwards [hs.live] with p hp
  have e : L = Ticket.layout xs := congrArg Sigma.fst (T.model p)
  have he := congrArg (rent a) e
  simp only [T.trim, R.real_price_eq l _ hp, ← response_eq, he, add_assoc]

lemma cost_close {x : Play c (D.Let L × P)}
    (T : Tapeout R l v (.many xs) (Play.get l v x)) (G : Gala c)
    {d : c.Sample v} {z : ℝ} (hs : Settles a xs (R.room l) R.n d z) :
    cost (G.day v d) (Play.get l v (close R a x)) = ↑(R.meterUnit l * z) := by
  have h := T.cost_mark G hs
  rw [cost_marked, T.expands.eq] at h
  rw [close_get, cost_cash, h, ← EReal.coe_add, ← mul_add, add_neg_cancel_right]

end Tapeout

end OAI.NumberTheory.BSD.RADCOM.CT.Deliver

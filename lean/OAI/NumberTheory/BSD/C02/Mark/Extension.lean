module

public import OAI.NumberTheory.BSD.C02.Mark.Saturate

/-!
# Extending the marked price

The construction uses a saturated offer book on the commutative monoid of
tiles up to `Like`. The needed **funding condition** is a finite (real)
offer on each single-leg wire. We also allow indirect funding via an offer
on a related tile from which propagation gives a finite wire offer.

Funding pays for every tile, by two propagations:

* Testing inequalities can pass offers, by the contextual comparison.
  This permits funding via the related tiles, and gives simultaneous
  finite offers on the single-leg wires. Hence also on any wire.
* By the exposure inequality, an offer on a wire pays for a target
  at its **original** price plus a bounded movement premium plus the
  wire fee. As all price constraints dominate original, this is enough
  to apply saturation theory with every tile affordable at finite excess.
-/

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.HeckeWeil.T (Price)
open scoped Classical

namespace OAI.NumberTheory.BSD.C02.Saturation

variable {I : Type*} {K : Type} [Field K] {D : Catalog Arena2}
  {R S : Rack D} {C : Canvas I K}

def tokenRel (C : Canvas I K) (D : Catalog Arena2) :
    Setoid (Σ R : Rack D, Tile I K R) where
  r x y := Tile.Like C.U x.2 y.2
  iseqv := ⟨fun _ => .refl .., Tile.Like.symm, Tile.Like.trans⟩

def Market (C : Canvas I K) (D : Catalog Arena2) :=
  Quotient (tokenRel C D)

def token (C : Canvas I K) (T : Tile I K R) : Market C D :=
  Quotient.mk _ ⟨_, T⟩

theorem token_eq (C : Canvas I K) {T : Tile I K R} {V : Tile I K S}
    (h : Tile.Like C.U T V) :
    token C T = token C V :=
  Quotient.sound h

theorem token_surj (x : Market C D) :
    ∃ R : Rack D, ∃ T : Tile I K R, x = token C T := by
  obtain ⟨⟨R,T⟩,h⟩ := Quotient.exists_rep x
  exact ⟨R,T,h.symm⟩

instance : Zero (Market C D) := ⟨token C (Tile.one I K D)⟩

instance : Add (Market C D) := ⟨Quotient.lift₂ (fun x y => token C (x.2.prod y.2))
  (fun _ _ _ _ h k => token_eq C (Tile.Like.prod h k))⟩

theorem token_prod (C : Canvas I K) (T : Tile I K R) (V : Tile I K S) :
    token C (T.prod V) = token C T + token C V :=
  rfl

theorem exchange (x y : Market C D) : x + y = y + x := by
  obtain ⟨_,_,rfl⟩ := token_surj x
  obtain ⟨_,_,rfl⟩ := token_surj y
  exact token_eq C (Tile.like_prod_comm ..)

theorem unit (x : Market C D) : 0 + x = x := by
  obtain ⟨_,_,rfl⟩ := token_surj x
  exact token_eq C (Tile.like_one_prod ..)

instance : AddCommMonoid (Market C D) where
  nsmul := nsmulRec
  add_comm := exchange
  zero_add := unit
  add_zero x := (exchange x 0).trans (unit x)
  add_assoc x y z := by
    obtain ⟨_,_,rfl⟩ := token_surj x
    obtain ⟨_,_,rfl⟩ := token_surj y
    obtain ⟨_,_,rfl⟩ := token_surj z
    exact token_eq C (Tile.like_prod_assoc ..)

theorem token_unit (C : Canvas I K) (D : Catalog Arena2) :
    token C (Tile.one I K D) = 0 := rfl

theorem token_pi (C : Canvas I K) {J : Type} [Fintype J] [DecidableEq J]
    {r : J → Rack D} (T : ∀ j, Tile I K (r j)) :
    token C (Tile.pi T) = ∑ j, token C (T j) := by
  rcases isEmpty_or_nonempty J with h|⟨⟨j⟩⟩
  · rw [token_eq C (Tile.like_pi_empty C.U T), token_unit]; simp
  rw [token_eq C (Tile.like_pi_split C.U T j), token_prod,
    token_pi C (fun i : {i // i ≠ j} => T i),
    Fintype.sum_eq_add_sum_subtype_ne _ j]
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x := j) (· rfl)

theorem token_pow (C : Canvas I K) (T : Tile I K R) (n : ℕ) :
    token C (T.pow n) = n • token C T := by
  simp [Tile.pow, token_pi]

def unfoldRack (R : Rack D) : R.Iso (Rack.pi fun j => Rack.single (R.kind j)) where
  pos := ⟨fun j => ⟨j,()⟩, fun p => p.1, fun _ => rfl, fun _ => rfl⟩
  perm := R.decode
  kind_eq _ := rfl
  comm _ _ := rfl

theorem token_wire_pi (C : Canvas I K) {J : Type} [Fintype J] [DecidableEq J]
    (r : J → Rack D) :
    token C (Tile.wire I K (Rack.pi r)) = ∑ j, token C (Tile.wire I K (r j)) := by
  rcases isEmpty_or_nonempty J with h|⟨⟨j⟩⟩
  · rw [token_eq C (Tile.like_wire _ (.piEmpty r)),
      token_eq C (Tile.like_wire_one _), token_unit]; simp
  rw [token_eq C (Tile.like_wire _ (.piSplitAt r j)),
    token_eq C (Tile.like_wire_mul ..), token_prod,
    token_wire_pi C (fun i : {i // i ≠ j} => r i),
    Fintype.sum_eq_add_sum_subtype_ne _ j]
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x := j) (· rfl)

theorem token_wire (C : Canvas I K) (R : Rack D) :
    token C (Tile.wire I K R) = ∑ j, token C (Tile.wire I K (Rack.single (R.kind j))) := by
  rw [token_eq C (Tile.like_wire _ (unfoldRack R)), token_wire_pi]

def district (C : Canvas I K) (D : Catalog Arena2) : AddSubmonoid (Market C D) where
  carrier := {x | ∃ R, ∃ T : Tile I K R, T.Near C.U ∧ x = token C T}
  zero_mem' := ⟨1,_,Tile.Near.unit _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    exact ⟨_,_,h.prod k,rfl⟩

theorem district_mem {T : Tile I K R} (h : T.Near C.U) :
    token C T ∈ district C D :=
  ⟨_,_,h,rfl⟩

variable {p : Ink C D} {a : ℝ} {P : Book C.U (Market C D)}

structure Front (p : Ink C D) (a : ℝ) : Prop where
  pos : 0 < a
  start : p.Start a

namespace Front

variable (f : Front p a) [Price.ScoreRules]

def lower : Market C D → WithBot (Cost C.U) :=
  Quotient.lift (fun x => p.d a x.2) (fun _ _ h => f.start.sound.d_like a h)

theorem lower_token (T : Tile I K R) : f.lower (token C T) = p.d a T := rfl

theorem bot (T : Tile I K R) :
    f.lower (token C T) = ⊥ ↔ p.val T = ⊥ :=
  f.start.sound.d_bot a T

theorem raw [HeckeWeil.T.WidthRules] : Raw f.lower where
  unit := f.start.sound.d_one f.pos.le
  super x y := by
    obtain ⟨_,T,rfl⟩ := token_surj x
    obtain ⟨_,V,rfl⟩ := token_surj y
    exact f.start.sound.d_super f.pos.le f.start.lower T V
  dead {x} hx y := by
    obtain ⟨_,T,rfl⟩ := token_surj x
    obtain ⟨_,V,rfl⟩ := token_surj y
    rw [← token_prod, f.bot, f.start.sound.prod, (f.bot T).mp hx, WithBot.bot_add]

theorem test {T V W : Tile I K R} {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = 1) (r : I → ℝ)
    (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T ≤
      Cost.mixB b c (C.probe i G L V) (C.probe i G L W) + ↑(r i))
    (x : Market C D) :
    f.lower (token C T + x) ≤
      Cost.mixB b c (f.lower (token C V + x)) (f.lower (token C W + x)) + ↑(Cost.mk C.U r) := by
  obtain ⟨_,X,rfl⟩ := token_surj x
  exact f.start.sound.d_test_prod a X hb hc hbc r h

theorem convey (s : Saturated f.lower ⊤ P)
    {T V : Tile I K R} {c} (hv : (token C V,c) ∈ P) (r : I → ℝ)
    (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T ≤ C.probe i G L V + ↑(r i)) :
    (token C T, c + ↑(Cost.mk C.U r)) ∈ P := by
  apply s.propagate hv
  have h' := f.test (T := T) (V := V) (W := V) zero_le_one le_rfl (add_zero _) r
  simp only [Cost.mixB_self (add_zero _)] at h'
  exact h' h

end Front

/-- Sponsor requirement. For each one-leg wire, some tile (possibly
that very wire) pays for it in probe comparisons, and that tile has a
**real** offer. -/
def Funded (P : Book C.U (Market C D)) : Prop :=
  ∀ k : D.kind, ∃ (T : Tile I K (Rack.single k)) (b r : ℝ),
    (token C T,↑(Cost.real C.U b)) ∈ P ∧
    ∀ᶠ i in C.U, ∀ G L,
      C.probe i G L (Tile.wire I K (Rack.single k)) ≤ C.probe i G L T + ↑r

theorem Funded.mono {Q : Book C.U (Market C D)} (h : Funded P) (le : P ≤ Q) : Funded Q := by
  intro k
  obtain ⟨T,b,r,hb,hr⟩ := h k
  exact ⟨T,b,r,le hb,hr⟩

variable [Price.ScoreRules]

namespace Funded

variable {f : Front p a}

theorem pay (h : Funded P) (s : Saturated f.lower ⊤ P) (R : Rack D) :
    ∃ r : ℝ, (token C (Tile.wire I K R),↑(Cost.real C.U r)) ∈ P := by
  have one (k : D.kind) :
      ∃ r : ℝ, (token C (Tile.wire I K (Rack.single k)),↑(Cost.real C.U r)) ∈ P := by
    obtain ⟨T,b,r,hb,hr⟩ := h k
    refine ⟨b+r, ?_⟩
    rw [map_add, WithBot.coe_add]
    exact f.convey s hb (fun _ => r) hr
  choose r hr using one
  refine ⟨∑ j, r (R.kind j), ?_⟩
  rw [map_sum, WithBot.coe_sum, token_wire, prod_mk_sum]
  exact P.sum_mem fun j _ => hr _

theorem affordable [HeckeWeil.T.WidthRules] (h : Funded P) (s : Saturated f.lower ⊤ P) :
    Affordable f.lower P := by
  intro x
  by_cases he : f.lower x = ⊥
  · refine ⟨0, ?_⟩
    rw [he, WithBot.bot_add, ← zero_add (⊥ : WithBot (Cost C.U))]
    exact s.propagate (show (0,0) ∈ P from P.zero_mem) ⊥ (fun _ => by
      rw [f.raw.dead he]
      exact bot_le)
  obtain ⟨R,T,rfl⟩ := token_surj x
  have live : (C.orig D).val T ≠ ⊥ := by
    rwa [Ne, (C.orig_sound D).eq_bot, ← f.start.sound.eq_bot, ← f.bot]
  obtain ⟨r,hr⟩ := h.pay s R
  obtain ⟨c,e,hc⟩ := C.probe_wire_residual T live
  refine ⟨r + R.drag, s.raise (f.convey s hr c hc) ?_⟩
  rw [← e, map_add, WithBot.coe_add, add_left_comm _ ((C.orig D).val T)]
  exact add_le_add ((f.start.sound.dom T).trans (f.start.lower T)) le_rfl

end Funded

def mint (q : Market C D → WithBot (Cost C.U)) : Ink C D where
  val T := q (token C T)

namespace Cleared

variable {f : Front p a} {q : Market C D → WithBot (Cost C.U)}
  (h : Cleared f.lower P q)
include h

theorem mint_cover : (mint q).Cover p a :=
  fun T => h.cover (token C T)

theorem mint_witness (s : Saturated f.lower (district C D) P) :
    (mint q).Witness p a := by
  intro R T hT c hc
  obtain ⟨k,hk,_,⟨S,V,hV,rfl⟩,hn,w⟩ := h.witness s (district_mem hT) hc
  refine ⟨k,hk,S,V,hV,hn,fun m => ?_⟩
  rw [← f.lower_token, token_prod, token_pow, token_pow]
  exact w m

variable [HeckeWeil.T.WidthRules]

theorem le_mint : p ≤ mint q :=
  fun T => (f.start.lower T).trans (h.mint_cover T)

theorem mint_ready : (mint q).Ready a where
  eq_bot T := (h.bot_iff _).trans ((f.bot T).trans (f.start.sound.eq_bot T))
  ordinary F x := by
    refine (h.factor _ ?_).trans
      ((f.start.sound.d_norack f.pos.le _).trans (f.start.sound.ordinary F x))
    intro y
    obtain ⟨_,V,rfl⟩ := token_surj y
    rw [← token_prod, f.lower_token, f.lower_token, f.lower_token,
      f.start.sound.d_ordinary_prod, f.start.sound.d_norack f.pos.le]
  dom := fun T => (f.start.sound.dom T).trans (h.le_mint T)
  prod T V := h.add (token C T) (token C V)
  via T e := congrArg q (token_eq C (Tile.like_via C.U T e)).symm
  test hb hc hbc r tst := h.mix hb hc hbc _ (f.test hb hc hbc r tst)
  pos := f.pos
  control T e he := by
    refine h.congr fun x => ?_
    obtain ⟨_,X,rfl⟩ := token_surj x
    exact f.start.sound.d_control_prod he X

theorem mint_finite (fund : Funded P) :
    (mint q).FiniteFee := by
  intro R
  obtain ⟨r,hr⟩ := fund.pay h.sat R
  have hb : (mint q).val (Tile.wire I K R) ≤ ↑(Cost.real C.U r) := h.min hr
  rw [h.mint_ready.toSound.val_wire, WithBot.coe_le_coe] at hb
  exact ⟨_,Cost.eq_real_of_bdd (h.mint_ready.toSound.fee_lower R) hb⟩

end Cleared

end OAI.NumberTheory.BSD.C02.Saturation

namespace OAI.NumberTheory.BSD.C02.Saturation

variable {I : Type 1} {K : Type} [Field K] {D : Catalog Arena2}
  {C : Canvas I K} {p : Ink C D} {a : ℝ}
  [Price.ScoreRules] [HeckeWeil.T.WidthAPI] [Ink.WitnessAPI]

theorem Front.extend (f : Front p a) {P : Book C.U (Market C D)}
    (leg : Legal f.lower P) (near : Within (district C D) P)
    (fund : Funded P) :
    ∃ q : Ink C D, q.Sharp a ∧ q.FiniteFee ∧ p ≤ q ∧ q.Cover p a ∧
      ∀ {R : Rack D} {T : Tile I K R} {c}, (token C T,c) ∈ P → q.val T ≤ c := by
  obtain ⟨_,le,s,t⟩ := saturate leg near
  have fund' := fund.mono le
  obtain ⟨q,h⟩ := t.clear f.raw (fund'.affordable t)
  have sharp := Ink.WitnessAPI.direct f.start h.mint_ready h.mint_cover (h.mint_witness s)
  exact ⟨mint q,sharp,h.mint_finite fund',h.le_mint,h.mint_cover,fun hx => h.min (le hx)⟩

structure Quote (t : Ink.Tender p a) where
  R : Rack D
  tile : Tile I K R
  cap : WithBot (Cost C.U)
  offer : t.offer tile cap

theorem extendAPI : Ink.ExtendAPI where
  extend {I K _ D C p a} ha start t := by
    let f : Front p a := ⟨ha,start⟩
    let P := spanBook (fun x : Quote t => token C x.tile) Quote.cap
    have mem {R : Rack D} {T : Tile I K R} {c} (h : t.offer T c) : (token C T,c) ∈ P :=
      span_mem _ _ (⟨R,T,c,h⟩ : Quote t)
    have leg : Legal f.lower P := by
      refine legal_span fun J _ _ g => ?_
      rw [← token_pi, f.lower_token]
      exact t.admiss _ _ (fun j => (g j).offer)
    have near : Within (district C D) P :=
      within_span fun x => district_mem (t.near x.offer)
    have fund : Funded P := by
      intro k
      obtain ⟨r,hr⟩ := t.wire k
      exact ⟨_,r,0,mem hr,Eventually.of_forall fun _ _ _ => by simp⟩
    obtain ⟨q,hq,hf,hp,hc,h⟩ := f.extend leg near fund
    exact ⟨q,hq,hf,hp,hc,fun hx => h (mem hx)⟩

end OAI.NumberTheory.BSD.C02.Saturation

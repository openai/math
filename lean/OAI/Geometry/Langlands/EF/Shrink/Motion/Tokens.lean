module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.Geometry
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Toolbox
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Bins
public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Script

/-!
# EF Shrink: token layer of shape semantics

Encode tile-record and digit choices across cells, with legality checked
pointwise. Resolve placement, exponent shifts and cut decisions via small
statistics to sum. This will lead to a kit once we show the fields factor
through memo values; here we isolate the bounds needed on such tokens as
the `Provision` principle.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

set_option autoImplicit false

open Page
open scoped Classical

variable {s : Scale} {u k p d d' z : ℕ}
variable {H : Shape d k d' z} {S : Schema s d (u+k)}

abbrev Token (s : Scale) (H : Shape d k d' z) :=
  (H.pat.events.Key → Fin (2^s.b+1)) × Fin (s.b^45+1)

/-- Specification of the rules, ensuring record tokens fit. -/
structure Recipe (H : Shape d k d' z) (S : Schema s d (u+k)) where
  R : H.Rules
  records {G : Base d k} (y : G.OldArc → ℕ) (hy : ∀ e, y e ≤ s.b^42)
      (t : H.pat.events.Obj G) :
    let n := (R _).records (H.demand y t)
    0 < n ∧ n ≤ 2^s.b+1
  old (x i) : S.width x i ≤ s.b^42

/-- One instance of a recipe on a scene with fine metadata. -/
structure Play (J : Recipe H S) (p : ℕ) where
  M : Scene S.fib p d S.P
  x : Cell s → S.X

-- enlarge complexity bound
theorem fits_larger {u v v' : ℕ} {S : Schema s d u} (fit : S.Fits v)
    (le : v ≤ v') : S.Fits v' where
  pins := fit.pins.trans le
  states := fit.states.trans (Nat.pow_le_pow_right (by decide) le)
  width x i := (fit.width x i).trans (Nat.mul_le_mul_left _ le)

theorem cap42 {v : ℕ} (le : v ≤ s.b^2) : s.f * v ≤ s.b^42 := by
  rw [s.f_eq, show 42 = 40 + 2 from rfl, pow_add]
  exact Nat.mul_le_mul_left _ le

namespace Play

variable {J : Recipe H S} (w : Play J p)

abbrev G := w.M.base

def y (a : w.G.OldArc) : ℕ := S.width (w.x (w.M.loc a.1)) a.2

theorem old (a) : w.y a ≤ s.b^42 := J.old ..

abbrev Event := H.pat.events.Obj w.G

def cell : w.Event → Cell s := spot H.pat.events (fun _ => 0) w.M

abbrev Q := H.Recs J.R w.y

abbrev Digits := H.New w.G → Fin (s.b^45+1)

abbrev Outcome := w.Q × w.Digits

/-- Codec for records. Slot key within a cell distinguishes events with
the same root. -/
def tiles : Bins w.Event (Cell s × H.pat.events.Key) (2^s.b) where
  slot t := (w.cell t, H.pat.events.key t)
  inj := by
    intro t t' h
    obtain ⟨hv, hk⟩ := Prod.mk.inj h
    exact spot_ext _ _ hv hk
  count t := (J.R _).records (H.demand w.y t)
  pos t := (J.records w.y w.old t).1
  le t := (J.records w.y w.old t).2

/-- Codec for digits. -/
def sites : Bins (H.New w.G) (Cell s) (s.b^45) where
  slot := Drawing.site H w.M
  inj := Drawing.site_inj H
  count _ := s.b^45+1
  pos _ := Nat.succ_pos _
  le _ := le_rfl

variable (c : Cell s → Token s H)

def decode : w.Outcome :=
  (w.tiles.decode (fun slot => (c slot.1).1 slot.2), w.sites.decode (fun v => (c v).2))

def encode (q : w.Outcome) (v : Cell s) : Token s H :=
  (fun i => w.tiles.encode q.1 (v, i), w.sites.encode q.2 v)

def legal (v : Cell s) : Prop :=
  (∀ i, ((c v).1 i).val < w.tiles.bound (v, i)) ∧ (c v).2.val < w.sites.bound v

theorem decode_encode (q : w.Outcome) : w.decode (w.encode q) = q :=
  Prod.ext (w.tiles.decode_encode q.1) (w.sites.decode_encode q.2)

theorem encode_inj : Function.Injective w.encode :=
  Function.LeftInverse.injective w.decode_encode

theorem legal_encode (q : w.Outcome) (v) : w.legal (w.encode q) v :=
  ⟨fun i => w.tiles.valid_encode q.1 (v, i), w.sites.valid_encode q.2 v⟩

theorem encode_decode (h : ∀ v, w.legal c v) : w.encode (w.decode c) = c := by
  have ht : w.tiles.Valid (fun slot => (c slot.1).1 slot.2) :=
    fun slot => (h slot.1).1 slot.2
  have hs : w.sites.Valid (fun v => (c v).2) := fun v => (h v).2
  funext v
  exact Prod.ext (funext fun i => congrFun (w.tiles.encode_decode ht) (v, i))
    (congrFun (w.sites.encode_decode hs) v)

/-! ## Statistics -/

/-- Vote of one stamp. -/
def vote {t : Tile} {x : t.Dem → ℕ} (a : t.Stamp x) : Tally
  | .plus => a.p
  | .minus => a.n
  | .digit => 0 -- not used
  | .energy b => ∑ e : t.Kept b, a.y e.val ^ 2

/-- Cell statistics, from tile votes and site digits. -/
def stat (v : Cell s) : Tally := fun i =>
  if i = .digit then w.sites.pad 0 (fun o => ((w.decode c).2 o).val) v
  else ∑ k, w.tiles.pad 0 (fun t => vote (H.stamp (w.decode c).1 t) i) (v, k)

/-- Required totals. -/
def totals (q : w.Outcome) : Tally
  | .plus => H.p q.1
  | .minus => H.n q.1
  | .digit => ∑ o, (q.2 o).val
  | .energy b => H.saved q.1 b

theorem sum_stat (i) : ∑ v, w.stat c v i = w.totals (w.decode c) i := by
  unfold stat
  by_cases hi : i = .digit
  · simp only [ite_eq_left hi]
    subst i
    exact w.sites.sum_pad _
  · simp only [ite_eq_right hi]
    rw [← Fintype.sum_prod_type, w.tiles.sum_pad]
    cases i <;> first | rfl | contradiction

/-- Placement, independent of digits. -/
def place (q : w.Q) : Bool := decide (H.saved q true ≤ H.saved q false)

theorem optimal (q : w.Q) (b) : H.saved q (w.place q) ≤ H.saved q b := by
  unfold place
  by_cases h : H.saved q true ≤ H.saved q false
  · rw [decide_eq_true h]
    cases b
    · exact h
    · exact le_rfl
  · rw [decide_eq_false h]
    cases b
    · exact le_rfl
    · exact le_of_not_ge h

theorem totals_place (q : w.Outcome) : (w.totals q).place = w.place q.1 := rfl

end Play

/-! ## Provision interface

These bounds are designed to let us use fusion noise estimates, construct
a transition kit fitting the next schema budget, maintain box invariants
and invoke the toolbox principle.
-/

namespace Recipe

/-- Capacity bounds, independent of scene quality. -/
structure Stock (J : Recipe H S) (r v cap : ℕ) : Prop where
  small : S.Fits (s.b^2)
  size : v ≤ s.b^2
  width {p : ℕ} (w : Play J p) (q : w.Q) (e) : H.y q e ≤ s.f * v
  token : Nat.card (Token s H) ≤ 2^(s.b^2)
  states : Nat.card (Bool × Memo d k r S.X (Token s H)) ≤ 2^v
  pins : Nat.card (H.PinSlot × S.P) ≤ v
  stat {p : ℕ} (w : Play J p) (c a i) : w.stat c a i ≤ s.b^100
  digits : cap * s.b^42 ≤ s.b^45

/-- Safety estimates. The same budget `B` is used for fusion,
precision target and acceptance test. -/
structure Safe (J : Recipe H S) (src tgt : Estimate.Box) (A U h : ℝ) (c B : ℕ) :
    Prop where
  ok : ∃ C D, H.RulesOK J.R C D
  precision : (c+2) * s.e ≤ B
  budget : B ≤ s.e^3
  pos : 0 < s.h^2
  exp : 10*B < 2^(s.h^2-1)
  bounds (G : Base d k) (y : G.OldArc → ℕ) : src.Good A U y →
    Nat.card (H.Recs J.R y) ≤ 2^B ∧
      ∀ q : H.Recs J.R y, (z+1)*(∑ a, y a) + H.width q ≤ B
  transfer (G : Base d k) (y : G.OldArc → ℕ) : src.Good A U y →
    Estimate.Warm h G.mark (fun v i a => y ((v,a),i)) →
    ∀ q : H.Recs J.R y, H.p q ≤ 3*B → H.n q ≤ 8*B →
    ∀ b, (∀ b', H.saved q b ≤ H.saved q b') → tgt.Good A U (H.outWidth q b)

end Recipe

open Filter

variable {src tgt : Estimate.Box}

def Provisioned (s : Scale) (st : Estimate.Stage d d' src tgt) (r cap K c m : ℕ) : Prop :=
  ∀ (A U : ℝ), 0 < A → s.t ≤ U →
    (s.e : ℝ) / 2^(m+4) ≤ A*U → A*U ≤ (s.e : ℝ)^2 →
    ∀ u v : ℕ, s.b ≤ v → K * v ≤ s.b^2 →
      ∀ S : Schema s d (u + st.k), S.Fits v →
        ∃ (J : Recipe st.shape S) (h : ℝ) (B : ℕ),
          J.Stock r (K*v) cap ∧ J.Safe src tgt A U h c B

/-- For each stage and locality radius and digit constant, one can fix
the capacity multiplier to ensure eventual safe provisioning. -/
def Provision : Prop :=
  ∀ {d d' : ℕ} {src tgt : Estimate.Box} (st : Estimate.Stage d d' src tgt) (r cap : ℕ),
    ∃ K : ℕ, 1 ≤ K ∧ ∀ L, 100 ≤ L → ∀ c m, ∀ᶠ n in atTop,
      Provisioned ⟨L, n⟩ st r cap K c m

end Motion

end OAI.Geometry.Langlands.EF.Shrink

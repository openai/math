module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Routes
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Air

/-!
# Players by tag

We choose prices and ink levels, tag players, and score.
This gives exactly the needed fees (pre-release).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter Grant

/-- Four blocks, twenty positions each. -/
abbrev Block := Fin 4
abbrev Level := Fin 20

def swatch (b : Block) (l : Level) := 20*b.val + l.val + 1

lemma ink_pos (b l) : 0 < swatch b l := Nat.succ_pos _

lemma ink_high (b l) : swatch b l ≤ 80 := by unfold swatch; omega

lemma ink_step (b) {l l'} (h : l < l') : swatch b l < swatch b l' := by
  change l.val < l'.val at h
  unfold swatch; omega

lemma ink_jump {a b} (h : a < b) (l l') : swatch a l < swatch b l' := by
  change a.val < b.val at h
  unfold swatch; omega

def bell (b : Block) (l : Level) : Beat where
  t := 0.401 + swatch b l / 100000
  price := by
    have r : 0 < (swatch b l : ℝ) := by exact_mod_cast ink_pos b l
    have t : (swatch b l : ℝ) ≤ 80 := by exact_mod_cast ink_high b l
    unfold Price
    constructor <;> linarith
  h := ⟨swatch b l, swatch b l⟩

lemma bell_step {a b l m} (h : swatch a l < swatch b m) :
    (bell a l).Step (bell b m) where
  time := by
    change (0.401 : ℝ) + swatch a l / 100000 < 0.401 + swatch b m / 100000
    gcongr
  level := h
  rank := Int.ofNat_lt.mpr h

lemma jump₀ (l m) : (bell 0 l).Step (bell 1 m) :=
  bell_step (ink_jump (by decide) l m)
lemma jump₁ (l m) : (bell 1 l).Step (bell 2 m) :=
  bell_step (ink_jump (by decide) l m)
lemma jump₂ (l m) : (bell 2 l).Step (bell 3 m) :=
  bell_step (ink_jump (by decide) l m)

lemma rising (b) {l m} (h : l < m) : (bell b l).Step (bell b m) :=
  bell_step (ink_step b h)

lemma bell_loud (b l) : 0 < (bell b l).h.rank := Int.ofNat_lt.mpr (ink_pos b l)

def hushMic : Horn := ⟨81,-1⟩

lemma bell_heard (b l) : (bell b l).h.level < hushMic.level := Nat.lt_succ_of_le (ink_high b l)

abbrev couple (l : Level) : Double where
  toMark := (bell 1 l).toMark
  b := bell 2 l
  before := (jump₁ l l).time

lemma couple_step {l m} (h : l < m) : (couple l).Step (couple m) :=
  ⟨(rising 1 h).time, rising 2 h⟩

variable (μ : Mission)

abbrev Tags := Tag μ.P.R μ.P.J
abbrev Kinds := Kind μ.P.R μ.P.J
abbrev dim (a : Tags μ) := a.dim μ.P.n

abbrev shift (j : μ.P.J) : ℕ := (μ.P.e j).toNat
abbrev initial := shift μ μ.P.j₀

lemma cast_shift (j) : (shift μ j : ℤ) = μ.P.e j := Int.toNat_of_nonneg (by
  have := μ.valid.shift j; omega)

lemma large (j) : μ.d ≤ shift μ j := by
  have := μ.valid.shift j; unfold shift; omega

lemma ample (r j) : μ.d * μ.P.n r ≤ shift μ j := by
  zify
  rw [cast_shift]
  nlinarith [μ.valid.large r j]

abbrev slot (a : Kinds μ) (l : Level) : Tags μ := .showM ⟨a,l⟩

def inkBlock : Kinds μ → Block
| .source => 0
| .c _ _ => 1
| .d _ _ => 2
| .t _ | .target => 3

def inner : Tags μ → ℕ
| .showM ⟨a,l⟩ => swatch (inkBlock μ a) l
| .aid _ _ l => swatch 1 l

lemma inner_bounds (a : Tags μ) : 0 < inner μ a ∧ inner μ a ≤ 80 := by
  rcases a with ⟨⟨_,_⟩⟩|⟨_,_,_⟩ <;> exact ⟨ink_pos ..,ink_high ..⟩

def outer : Bool → ℕ
| false => 0
| true => 82

abbrev Request := Accent μ.P
abbrev inlet (a : Request μ) := slot μ a.src 1
abbrev exitTag (a : Request μ) := slot μ a.tgt 1

lemma ahead (a : Request μ) :
    inner μ (inlet μ a) < inner μ (exitTag μ a) := by
  rcases a with ⟨f,r,j⟩
  cases f <;> change swatch _ _ < swatch _ _
  all_goals apply ink_jump; simp only [inkBlock,Accent.src,Accent.tgt]; decide

def sign : (a : Request μ) → Glyph μ (dim μ (exitTag μ a)) (dim μ (inlet μ a))
| ⟨.scalar,r,j⟩ => pulse μ (μ.P.n r) (shift μ j)
| ⟨.op,r,j⟩ => brush (some r) (shift μ j)
| ⟨.row,r,j⟩ => chirp (some r) (shift μ j)

variable {μ} {K : Keyboard μ}

namespace Bank

variable (B : Bank K)

/-- Choice of bag per tag. -/
def actor : (a : Tags μ) → Box K (dim μ a)
| .showM ⟨.source,l⟩ => (B.lead (initial μ)).player (bell 0 l)
| .showM ⟨.d r j,l⟩ => (B.second (some r) (shift μ j)).player (couple l)
| .showM ⟨.c r j,l⟩ => (B.first (some r) (shift μ j)).player (bell 2 l)
| .showM ⟨.t r,l⟩ => (B.target (some r)).player (bell 3 l)
| .showM ⟨.target,l⟩ => (B.target none).player (bell 3 l)
| .aid r _ l => (B.aid (some r)).player (bell 2 l)

lemma employed (a) : ∃ t, 0.404 < t ∧ Lease t (B.actor a) := by
  rcases a with ⟨⟨a,l⟩⟩|⟨r,j,l⟩
  · cases a
    case d =>
      exact ⟨_,(couple l).price.lease.1,(B.second ..).lease (couple l)⟩
    all_goals
      rw [actor]
      exact leases _ _
  · rw [actor]
    exact leases _ _
where
  leases {I : Type} [Fintype I] {p n} (r : Recipe B.pit I p n) (c : Beat) :
      ∃ t, 0.404 < t ∧ Lease t (r.player c) :=
    ⟨_,c.price.lease.1,r.lease c⟩

def manuscript : μ.deck.Scores μ.P where
  inner := inner μ
  outer := outer
  note a := K.toKit.air (B.actor a)

lemma sung (a) :
    Air K.toKit (B.actor a) (B.manuscript.note a) :=
  let ⟨_,t,l⟩ := B.employed a
  l.air _ t

lemma tuned : B.manuscript.Tuned μ.r where
  tune := μ.tune
  envelope a := (B.sung a).envelope
  even a := (B.sung a).even

lemma request {H} (s : Prelude B H) (q : Request μ) :
    H.Plays longPay (B.actor (inlet μ q)) (B.actor (exitTag μ q)) (sign μ q) := by
  rcases q with ⟨f,r,j⟩
  have l := jump₂ 1 0
  have t : (bell 3 0).Step (bell 3 1) := rising _ (by decide)
  cases f with
  | scalar => exact s.pulse (some r) (shift μ j) l t
  | row => exact s.chirp (some r) (large μ j) l t
  | op => exact s.brush (some r) (ample μ r j) (c := couple 1) l t

lemma column (a : Tags μ) (h : a.isC) :
    ∃ (w : Horn) (c : ℕ), 0 < w.rank ∧ B.manuscript.outer false < w.level ∧
      B.common.Inlet w (B.actor a) (primary a.rep c) := by
  rcases a with ⟨⟨a,l⟩⟩|⟨r,j,l⟩
  · cases a with
    | source => exact issue false 2 none _ 0 l
    | c r j => exact issue false 1 (some r) _ 2 l
    | d => exact False.elim h
    | t r => exact issue true 1 (some r) _ 3 l
    | target => exact issue true 1 none _ 3 l
  · exact issue false 1 (some r) _ 2 l
where
  issue (t p r c b l) :
      ∃ (w : Horn) (n : ℕ), 0 < w.rank ∧ B.manuscript.outer false < w.level ∧
        B.common.Inlet w ((B.solo t p r c).player (bell b l)) (primary r n) :=
    ⟨_,c,bell_loud b l,ink_pos b l,B.in_primary t p r c _⟩

lemma receiveSecond (r j l) :
    B.common.Plays (tiny home) (B.actor (.aid r j l)) (B.actor (slot μ (.d r j) l))
      (burin (some r) (shift μ j)) :=
  B.in_second (some r) (shift μ j) (couple l)

lemma sendSecond {J} (s : Booking B J) (r j l) :
    J.Plays (tiny home) (B.actor (slot μ (.d r j) l)) (B.actor (slot μ (.t r) 1))
      (brush (some r) (shift μ j)) :=
  s.brush (d := couple l) (jump₂ l 1) (some r) (ample μ r j)

lemma row {J} (s : AllShifts B J) (a : Tags μ) (h : a.isC) :
    ∃ c : ℕ, J.Outlet (B.actor a) hushMic (chirp a.rep c) := by
  rcases a with ⟨⟨a,l⟩⟩|⟨r,j,l⟩
  · cases a with
    | source =>
      exact ⟨_, B.out_primary s false (by decide : 1 ≤ 2) none
        (Nat.le_add_right ..) (bell_heard 0 l)⟩
    | c r j =>
      exact ⟨_, B.out_primary s false le_rfl (some r)
        (Nat.le_add_right ..) (bell_heard 2 l)⟩
    | d => exact False.elim h
    | t r => exact ⟨_, B.out_primary s true le_rfl (some r) le_rfl (bell_heard 3 l)⟩
    | target => exact ⟨_, B.out_primary s true le_rfl none le_rfl (bell_heard 3 l)⟩
  · exact ⟨_, B.out_primary s false le_rfl (some r) le_rfl (bell_heard 2 l)⟩

lemma lead_column (r) :
    Sings (tiny home) (B.actor (slot μ .source 1)) (B.actor (slot μ (.d r μ.P.j₀) 1))
      (fun _ => play (colPin 1)) :=
  B.from_lead (b := couple 1) (some r) (initial μ)
    ((jump₀ 1 1).trans (jump₁ 1 1)) (jump₀ 1 1).time

lemma scalar (a : Kinds μ) {l m} (h : l < m)
    {x} (g : Good μ.D x) :
    Sings (tiny home) (B.actor (slot μ a l)) (B.actor (slot μ a m))
      (fun k => play (twin μ.D _ k (x k))) := by
  cases a with
  | source => exact pay (B.lead (initial μ)) 0
  | c r j => exact pay (B.first (some r) (shift μ j)) 2
  | t r => exact pay (B.target (some r)) 3
  | target => exact pay (B.target none) 3
  | d r j =>
    exact ((B.second (some r) (shift μ j)).scalar (couple_step h) g).weaken
      (couple l).toMark.tiny
where
  pay {I : Type} [Fintype I] {p n} (r : Recipe B.pit I p n) (b) :
      Sings (tiny home) (r.player (bell b l)) (r.player (bell b m))
        (fun k => play (twin μ.D _ k (x k))) :=
    (r.scalar (rising b h) g).weaken (bell b l).toMark.tiny

end Bank

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit

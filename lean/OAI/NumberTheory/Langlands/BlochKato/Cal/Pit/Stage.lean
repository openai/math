module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Spanning

/-!
# Stage

Geometric seams for far (Transmits) and medium (Audience) releases.
We formulate the precise Stage goal for arc theory.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter Grant Topology Probability.Langlands.Cov

variable {μ : Mission} {K : Keyboard μ} {A T : Line}
    {I : Type} {p : Run I}

/-- Enough for all releases. -/
structure Prepared (x : Carton K.toKit.drum A) : Prop where
  care : Care 0.404 x
  sign (k) : (x k).Even

lemma Bank.ready (B : Bank K) (a) : Prepared (K := K) (B.actor a) :=
  ⟨(B.sung a).care,(B.sung a).sign⟩

lemma Keyboard.ready (K : Keyboard μ) (h) : Prepared (K := K) (K.probe h) :=
  ⟨(K.probe_air h).care,(K.probe_air h).sign⟩

abbrev Keys (p : Run I) (H : Hoop K) := ∀ i, (H.band (p.k i)).Cell

variable (H : Hoop K) (x : Carton K.toKit.drum A) (y : Carton K.toKit.drum T)

def Broadcast (f : Cells H.band A T) (t : ℕ → Tone μ) :=
  ∃ (I : Type) (p : Run I) (c : Keys p H) (d w : Fogs μ.g p),
    Scene d w ∧
    Awake K.toKit (tiny p) x y d (fun i => f _ (c i)) ∧
    ∀ᶠ i in p.f, (H.snap.point _ (c i)).2 = t (p.k i)

def Transmits :=
  ∀ {A T : Line} {x : Carton K.toKit.drum A} {y : Carton K.toKit.drum T}
    {f : Cells H.band A T}, Prepared (K := K) x → Prepared (K := K) y →
    Sounds (tiny home) x y H.band f →
    ∀ l : Label μ, ∃ t x₀, Heard home t x₀ l.val ∧ Broadcast H x y f t

variable (p) (w : ∀ i, Step μ (p.k i)) (d : Fogs μ.g p)

/-- Release to a particular fog at a particular leg sequence. -/
def Seat :=
  ∃ c : Keys p H,
    (∀ᶠ i in p.f, Masked μ (w i) ∧ Rubbing (H.snap.point _ (c i)) (read μ 0 (w i))) ∧
    ∀ {A T : Line} {x : Carton K.toKit.drum A} {y : Carton K.toKit.drum T}
      {f : Cells H.band A T}, Prepared (K := K) x → Prepared (K := K) y →
      Sounds longPay x y H.band f →
      Awake K.toKit (toLong p) x y d (fun i => f _ (c i))

variable (B : Bank K)

/-- Seat provided by a medium arc. -/
def Seated (n : ℕ) :=
  ∀ z : TimeGroup μ.C.base.G, z.1.toAdd ∈ Deck.window n → μ.C.paint z.2 = 1 →
    Tendsto (fun i => μ.C.blur (p.k i) (w i)) p.f (𝓝 z) →
    ∃ H, Nonempty (Prelude B H) ∧ Seat p H w d

structure Audience (n : ℕ) : Prop where
  rel {I : Type} (p : Run I) (w) : Deck.RelSpot μ.C p w →
    Seated p w (noon p μ.deck.rel w) B n
  ray {I : Type} (p : Run I) {q} (hq : q ∈ μ.C.good) {t} (ht : 0 < t) (w) :
    Deck.LegSpot μ.C p q w → ∀ l,
      Seated p (fun i => μ.C.leg (p.k i) l (w i)) (noon p (μ.deck.ray q t) w) B n

structure Stage (n : ℕ) : Prop extends Audience B n where
  sends : Transmits B.common
  returns : ∃ J, Transmits J ∧ Nonempty (Booking B J) ∧ AllShifts B J

variable {B H p w d} {n : ℕ}

lemma Seated.displays (s : Seated p w d B n)
    {d'} (l : Scene d d') : B.manuscript.Displays μ.P d (Deck.window n) w := by
  intro z a m t q
  obtain ⟨H,⟨h⟩,c,r,e⟩ := s z a m t
  exact B.display H c t (r.mono fun _ => And.left) (r.mono fun _ => And.right) q l
    (e (f := fun k i => play (H.ink (sign μ q) k i)) (B.ready _) (B.ready _) (B.request h q))

lemma Audience.releases (s : Audience B n)
    (l : μ.deck.Lighted) : μ.deck.Releases μ.P B.manuscript (Deck.window n) where
  relative p w m := (s.rel p w m).displays (l.spot_rel p w m).reads.toScene
  leg p _ h _ t w m i := (s.ray p h t w m i).displays (l.spot_ray p h t w m).reads.toScene

lemma Transmits.column (s : Transmits B.common) (a) (k : Tag.isC a) :
    ∃ F : ℕ → Frame (Sq (dim μ a)), Safe Cal.reach F ∧ ∀ j,
      B.manuscript.ColSolo a (fun k => Matrix.of fun i _ => (F k).val i j) := by
  obtain ⟨h,b,r,l,e⟩ := B.column a k
  choose t x heard air using s (K.ready h) (B.ready _) e
  obtain ⟨F,g,z⟩ := safe_column a.rep b heard
  refine ⟨F,g,fun j => ?_⟩
  obtain ⟨u,v⟩ := z j
  obtain ⟨I,p,c,d,w,a₁,a₂,a₃⟩ := air u
  refine B.colSolo a₁ r l (B.common.present _ p c) a₂ ?_
  filter_upwards [a₃,p.tendsto.eventually v] with i m b
  rw [Hoop.ink,Glyph.cast_archive,m,b]

lemma Transmits.row (s : Transmits H) (b : AllShifts B H) (a) (k : Tag.isC a) :
    ∃ F : ℕ → Frame (Sq (dim μ a)), Safe Cal.reach F ∧ ∀ i,
      B.manuscript.RowSolo a (fun k => Matrix.of fun _ j => (F k).val i j) := by
  obtain ⟨b,e⟩ := B.row b a k
  choose t x heard air using s (B.ready _) (K.ready hushMic) e
  obtain ⟨F,g,z⟩ := safe_row a.rep b heard
  refine ⟨F,g,fun j => ?_⟩
  obtain ⟨u,v⟩ := z j
  obtain ⟨I,p,c,d,w,a₁,a₂,a₃⟩ := air u
  refine B.rowSolo a₁ (H.present _ p c) a₂ ?_
  filter_upwards [a₃,p.tendsto.eventually v] with i m h
  rw [Hoop.ink,Glyph.cast_archive,m,h]

lemma Stage.ensemble (s : Stage B n) : B.manuscript.Ensemble where
  column a k := Transmits.column s.sends a k
  row a k :=
    let ⟨_,t,_,b⟩ := s.returns
    t.row b _ k
  input r j l := by
    obtain ⟨t,x,h,I,p,c,d,w,a,e,u⟩ := s.sends (B.ready _) (B.ready _) (B.receiveSecond r j l) 1
    obtain ⟨F,g,v⟩ := safe_operator (some r) .back (shift μ j) h
    refine ⟨F,g,B.pairSolo a (by exact ink_jump (by dsimp only [inkBlock]; decide) _ _)
      (B.common.present _ p c) e ?_⟩
    filter_upwards [u,p.tendsto.eventually v] with i m z
    rw [Hoop.ink,Glyph.cast_archive,m]
    exact z
  output r j l := by
    obtain ⟨H,s,⟨b⟩,_⟩ := s.returns
    obtain ⟨t,x,h,I,p,c,d,w,a,e,u⟩ := s (B.ready _) (B.ready _) (B.sendSecond b r j l) 1
    obtain ⟨F,g,v⟩ := safe_operator (some r) .face (-(shift μ j : ℤ)) h
    refine ⟨F,g,B.pairSolo a (by exact ink_jump (by dsimp only [inkBlock]; decide) _ _)
      (H.present _ p c) e ?_⟩
    filter_upwards [u,p.tendsto.eventually v] with i m z
    rw [Hoop.ink,Glyph.cast_archive,m]
    exact z

lemma Stage.plays (s : Stage B n) (l : μ.deck.Lighted) : μ.Plays n :=
  ⟨_,_,⟨B.tuned,s.ensemble⟩, B.dyed,s.releases l⟩


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit

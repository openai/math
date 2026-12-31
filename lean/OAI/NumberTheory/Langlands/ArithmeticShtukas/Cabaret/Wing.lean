module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.SlideMask
public import OAI.NumberTheory.Langlands.LatticeModifications.Camp.Chair

/-!
One price-level of the two-axis comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply

section

variable {I : Type} {U : UFrame I} {J : I → Type} {V : ∀ i, UFrame (J i)}

private lemma yard {X : Type} {x : I → X} {L : Filter X}
    (h : Tendsto (fun j : Sigma J => x j.1) (U.bind V).f L) :
    Tendsto x U.f L := by
  intro s hs
  exact (show ∀ᶠ i in U.f, ∀ᶠ _ in (V i).f, x i ∈ s from h hs).mono
    fun _ k => k.exists.choose_spec

private lemma fast {m n : I → Micro} {x y}
    (h : FasterChip (U.bind V) x (m ∘ Sigma.fst) y (n ∘ Sigma.fst)) :
    FasterChip U x m y n := by
  rcases h with ⟨e,t⟩|d
  · refine Or.inl ⟨funext fun i => ?_,t⟩
    obtain ⟨j,_⟩ := (eventually_mem_set.mpr (Filter.univ_mem (f := (V i).f))).exists
    exact congrFun e ⟨i,j⟩
  · exact Or.inr (yard d)

lemma sees {A z f}
    (h : Terrain.On (U.bind V) f A (z ∘ Sigma.fst)) :
    Terrain.On U f A z where
  face := h.face
  flight := {
    big := fun b hb => yard (h.flight.big b hb)
    royal := .canonical (fun b hb => yard (h.flight.big b hb)) (fun _ _ => rfl)
    compare := fun a ha b hb s t => (h.flight.compare a ha b hb s t).imp fast fast
  }

end

open Anchor Almanac Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {D : Daylight S} {good : Customs S B} {b : Pins} {p q : Program S W J b}
    {E : U.Epoch} {f g : Face}
    {τ : Tuner} {φ : ∀ i, Broadcast S B (W i) g τ}

abbrev pan (r : Route I) (wing : Bool) := if wing then r.Y else r.X

abbrev draft (p : Program S W J b) (t : p.Land) (wing : Bool) :=
  S.clock.speed (t.colors (b.col wing))

structure Role (p : Program S W J b) where
  seat : Reservation p
  d : S.Dot

structure Debut (p : Program S W J b) where
  land : p.Land
  speed : Bool → S.clock.Panel → ℝ
  shift : Offset S.n F

namespace Role

variable (a : Role p) (e : Debut p)

abbrev near (U : UFrame I) := p.banner.Nears (p.during U) a.seat.c

/-- A mid-run wing call at recentered label. -/
def cue (w : Bool) (m : Anchor.Plaque S) : Fleck p.town (b.col w).1 where
  blot := leanIn (S := S) ⟨p.speed, ⊥, a.d⟩ (e.speed w) m e.shift
  center := (a.seat.source w ⟨a.d, ⊥, ⊥⟩).center

abbrev call (w : Bool) (m : Anchor.Plaque S) (u : ℝ) :=
  (p.camp e.land).claim (a.cue e w m) u

omit [Serre.Available] [VelocityKit] in
lemma cue_center (w : Bool) (m) (v) :
    (a.cue e w m).center = (a.seat.source w v).center := by
  cases w <;> rfl

omit [Serre.Available] [VelocityKit] in
lemma cue_blot (w : Bool) (m) {v} (he : v.d = a.d) :
    (a.cue e w m).blot = leanIn (a.seat.source w v).blot (e.speed w) m e.shift := by
  rw [Reservation.source_blot, he]
  rfl

end Role

abbrev Program.coherent (p : Program S W J b) (U : UFrame I) :=
  ∀ᶠ j in (p.during U).f, p.banner.Same (p.town j)

structure ReadyBackstage (good : Customs S B) (U : UFrame I) (g : Face)
    (a : Role p) (e : Debut p) : Prop where
  near : a.near U
  welcome : good p.o p.l
  fair : (p.camp e.land).Fair U g

structure Costarring (D : Daylight S) (good : Customs S B) (U : UFrame I) (g : Face)
    (a : Role p) (a' : Role q) (e : Debut p) (e' : Debut q) : Prop where
  left : ReadyBackstage good U g a e
  right : ReadyBackstage good U g a' e'
  ok (w m u X z) : b.col w ∈ g → Terrain.On U g X z →
    p.coherent U → q.coherent U →
    (a.call e w m u).Glow D U z X → (a'.call e' w m u).Glow D U z X →
    (a.call e w m u).Peer U z X (a'.call e' w m u)

/-- Two reservations compatible for the era: calls can succeed at
arbitrarily small perturbations of both speeds and second label. -/
structure Costar (D : Daylight S) (good : Customs S B) (E : U.Epoch) (g : Face)
    (a : Role p) (a' : Role q) : Prop where
  left : a.near U
  right : a'.near U
  innings {P P' : (S.clock.Panel → ℝ) → Prop} {R : Offset S.n F → Prop} :
    (∀ᶠ v in 𝓝 p.speed, P v) →
    (∀ᶠ v in 𝓝 q.speed, P' v) →
    (∀ᶠ z in 𝓝 1, R z) →
    ∀ᶠ i in U.f, ∃ e e', Costarring D good (E.inn i) g a a' e e' ∧
      (∀ w, P (e.speed w)) ∧ (∀ w, P' (e'.speed w)) ∧
      e.shift = 1 ∧ R e'.shift

structure Lights (D : Daylight S)
    (s : I → Shipment) (U : UFrame I) (g : Face)
    (t : Debut p) (r : Route I) : Prop where
  registered : (p.journal s).P.Registered (p.during U) ((p.journal s).here r) t.land
  on (wing) : Terrain.On U g (pan r wing) r.zoom
  mem (wing) : b.col wing ∈ g
  welcomes (wing) (x : Fleck p.town (b.col wing).1) :
    x.FirstLight (p.during U) p.root →
    x.blot.w = t.speed wing →
    D.Morn (p.during U) p.T t.land (p.run.zoom r.zoom) (pan r wing) x b.j

variable {r : Route I} {s : I → Shipment}

lemma accepts {t : p.Land}
    {w : Bool} {x : Fleck p.town (b.col w).1} {u : ℝ} {z}
    (k : Club D good) (hp : good p.o p.l)
    (glow : ((p.camp t).claim x u).Glow D U r.zoom (pan r w))
    (valid : ((p.camp t).claim x u).Valid U r.zoom (pan r w))
    (redeem : ((p.camp t).claim x u).Redeems U r.zoom (pan r w) z) :
    (p.journal s).Accepts U r t (pan r w) x u z := by
  obtain ⟨j,morn,hu⟩ := glow.dawn
  obtain ⟨h,l⟩ := k.treaty.settles hp glow.fits morn
  refine ⟨j,h,hu,l,?_⟩
  exact ((valid.redeems (glow.works.takes z)).mp redeem).1

variable {a : Role p} {a' : Role q} {e : Debut p} {e' : Debut q}

omit [Serre.Available] in
lemma Costarring.swap (c : Costarring D good U g a a' e e') :
    Costarring D good U g a' a e' e :=
  ⟨c.right,c.left,fun _ _ _ _ _ mem on q p g h => (c.ok _ _ _ _ _ mem on p q h g).symm⟩

lemma Lights.glow {w : Bool} {m : Anchor.Plaque S}
    (l : Lights D s U g e r)
    (h : ReadyBackstage good U g a e)
    {v : Portico S} (rd : p.banner.Reads v) (he : v.d = a.d) (fit : Fits m (mask w v) e.shift)
    {u} (hu : u ∈ Set.Ioo 0 b.j) :
    (a.call e w m u).Glow D U r.zoom (pan r w) := by
  have src := a.seat.firstLight w v h.near l.registered.same rd
  apply Camp.glow h.fair (l.on w) _ hu
  apply l.welcomes w _ _ rfl
  constructor
  · rw [Role.cue_blot _ _ _ _ he]
    exact reads_lean src.reads (by rw [Reservation.source_blot]; exact fit)
  · cases w <;> exact src.near

lemma Costarring.twin (k : Club D good)
    (c : Costarring D good U g a a' e e')
    (l : Lights D s U g e r) (l' : Lights D s U g e' r)
    {w : Bool} {m : Anchor.Plaque S}
    {v v' o : Portico S} (d : v.d = a.d) (d' : v'.d = a'.d)
    (origin : p.banner.Reads o) (do' : o.d = a.d) (reads : q.banner.Reads v')
    (extends_into : Fits m (mask w o) e.shift)
    (covers : Fits (mask w v) m e.shift⁻¹)
    (inside : Fits m (mask w v') e'.shift)
    {u x u' : ℝ}
    (hm : x ∈ Set.Ioo 0 b.j) (lo : u ≤ x) (hi : x ≤ u')
    (h : ∀ i, u * e.speed w i ≤ x * p.speed i)
    (h' : ∀ i, x * q.speed i ≤ u' * e'.speed w i) :
    Twin (p.journal s) (q.journal s) U r e.land e'.land (pan r w)
      (a.seat.source w v) u (a'.seat.source w v') u' := by
  have g₁ := l.glow c.left origin do' extends_into hm
  have g₂ := l'.glow c.right reads d' inside hm
  have peer := c.ok _ _ _ _ _ (l.mem w) (l.on w) l.registered.same l'.registered.same g₁ g₂
  obtain ⟨z₁,z₂⟩ := peer.twin_redeems g₁.nonempty
  refine ⟨_,_,_,_,_,?_,?_,accepts k c.left.welcome g₁ peer.fst z₁,
    accepts k c.right.welcome g₂ peer.snd z₂⟩
  · refine ⟨lo, ?_, ?_, Eventually.of_forall (congrFun (a.cue_center ..).symm)⟩
    · rw [Reservation.source_blot]
      exact h
    · rw [Role.cue_blot _ _ _ _ d, Reservation.source_blot]
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨_,covers ht,by rw [addr_lean,mul_inv_cancel_left]⟩
  · refine ⟨hi, ?_, ?_, Eventually.of_forall (congrFun (a'.cue_center ..))⟩
    · rw [Reservation.source_blot]
      exact h'
    · rw [Role.cue_blot _ _ _ _ d', Reservation.source_blot]
      exact trace_lean inside

abbrev Debut.atHub (p : Program S W J b) (t : p.Land) (z : Offset S.n F) : Debut p :=
  ⟨t,draft p t,z⟩

variable {δ δ' : I → Offset S.n F} {t : p.Land} {t' : q.Land} {z z' : Offset S.n F}

omit [Serre.Available] in
lemma Role.vibrates {w m u} {X : Badges}
    (seat : a.seat.Holds U φ a.d δ)
    (lim : Tendsto δ U.f (𝓝 z))
    (shaft : insert (b.col w) X.face ⊆ g)
    (fair : (p.camp t).Fair U g) (same : p.coherent U) :
    (a.call (.atHub p t z) w m u).Vibrates U X (b.col w) g φ := by
  have sit : (p.camp t).Seated U a.seat.ink a.seat.sits φ := seat.screen
  refine sit.vibrates shaft rfl rfl (fair.climate.mono shaft)
    (fun i => z⁻¹ * δ i) (by simpa using lim.const_mul z⁻¹)
    (same.mono fun _ h => a.seat.source_center _ _ h) ?_
  filter_upwards [seat.label] with i eq
  rw [eq]
  dsimp only [cue,Debut.atHub]
  rw [addr_lean,mul_inv_cancel_left]
  rfl

variable [∀ i, (W i).Attained] [∀ i, (W i).Independent]

lemma Duet.audition (k : Club D good)
    {ban : Finset Nat.Primes} {M : S.Maple J} {τ' : Tuner} {L : ∀ i, Lobby S B (W i) g τ'}
    (song : Duet good p q U g t t' ban M L)
    (seat : a.seat.Holds U φ a.d δ)
    (seat' : a'.seat.Holds U φ a'.d δ')
    (lim : Tendsto δ U.f (𝓝 z))
    (lim' : Tendsto δ' U.f (𝓝 z')) :
    Costarring D good U g a a' (.atHub p t z) (.atHub q t' z') := by
  refine ⟨⟨seat.near,song.left.welcome,song.left.toFair⟩,
    ⟨seat'.near,song.right.welcome,song.right.toFair⟩,?_⟩
  intro w m u X zoom mem on same same' g₁ g₂
  have shaft := Finset.insert_subset mem on.face
  exact k.treaty.peer song.left.welcome song.right.welcome
    ⟨g₁,g₂,a.vibrates seat lim shaft song.left.toFair same,
      a'.vibrates seat' lim' shaft song.right.toFair same',rfl,rfl,
      Camp.shares song.left.toFair song.right.toFair shaft
        (k.guide.fills song.left)
        (k.guide.transfers song.left song.right song.lr song.rl)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

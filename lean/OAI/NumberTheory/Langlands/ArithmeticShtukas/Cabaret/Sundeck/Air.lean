module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Open

/-!
# Double appointment without sharp innings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

namespace Sundeck

open _root_.Filter _root_.Topology LatticeModifications Supply Tender
open scoped Ac
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {D : Daylight S} {good : Customs S B} {b : Pins} {p q : Program S W J b}
    {E : U.Epoch} {g : Face}

/-- Two programs at a common face. Climate need not be sharp:
belonging to a common Lobby and sharing calendar passes will suffice.
We only request the direction of Maple sharing needed to cast left-to-right. -/
structure Air (good : Customs S B) (p q : Program S W J b) (U : UFrame I) (g : Face)
    (t : p.Land) (t' : q.Land) : Prop where
  left : (p.camp t).Fair U g
  right : (q.camp t').Fair U g
  l : good p.o p.l
  r : good q.o q.l
  hears : ∃ τ ban M, ∃ (L : ∀ i, Lobby S B (W i) g τ),
    (p.camp t).Hears U ban M L ∧
    (q.camp t').Hears U ban M L ∧
    M.Shares ban U.f q.rig p.rig
  pass {A z} : Rate U g A z →
    ∃ x, Pass (hike p.run) U A z x ∧ Pass (hike q.run) U A z x

variable {a : Role p} {a' : Role q}
    {τ : Tuner} {φ : ∀ i, Broadcast S B (W i) g τ}
    {δ : I → Offset S.n F} {t : p.Land} {t' : q.Land} {z : Offset S.n F}

-- As for the concert on the career stage.
lemma Air.audition [∀ i, (W i).Attained] [∀ i, (W i).Independent]
    (k : Club D good) (h : Air good p q U g t t')
    (seat : a.seat.Holds U φ a.d (fun _ => 1))
    (seat' : a'.seat.Holds U φ a'.d δ)
    (lim : Tendsto δ U.f (𝓝 z)) :
    Costarring D good U g a a' (.atHub p t 1) (.atHub q t' z) := by
  refine ⟨⟨seat.near,h.l,h.left⟩,⟨seat'.near,h.r,h.right⟩,?_⟩
  intro w m u X zoom mem on same same' g₁ g₂
  have shaft := Finset.insert_subset mem on.face
  apply k.treaty.peer h.l h.r
  refine ⟨g₁,g₂,a.vibrates seat tendsto_const_nhds shaft h.left same,
    a'.vibrates seat' lim shaft h.right same',rfl,rfl,?_⟩
  intro C v slots _ test
  have both : Terrain.On U g C v := ⟨test.face.trans shaft,test.flight⟩
  obtain ⟨x,l,r⟩ := h.pass ⟨both,by simp [slots]⟩
  exact ⟨x,(h.left.pass_iff both _).mp l,(h.right.pass_iff both _).mp r⟩

structure Ready (good : Customs S B) (p q : Program S W J b) (E : U.Epoch)
    (g : Face) : Prop where
  left : p.Aims U
  right : q.Aims U
  here : ∃ t t', Air good p q U g t t'
  repeats : ∀ᶠ i in U.f, ∃ t t', Air good p q (E.inn i) g t t'

namespace Ready

variable (h : Ready good p q E g)
include h

omit [Serre.Available] in
lemma lineup : Lineup good p E g := by
  obtain ⟨_,_,a⟩ := h.here
  exact ⟨h.left.bright,h.left.ordinary,a.left.works,
    h.repeats.mono fun _ ⟨_,_,r⟩ => ⟨_,r.left⟩,a.l⟩

-- Seat as in Reservations; use innings as in Open.
lemma casts [∀ i, (W i).Attained] [∀ i, (W i).Independent]
    (k : Club D good) (mem : ∀ w, b.col w ∈ g) :
    Casts D good p q E g := by
  intro _ support A near H pos d
  obtain ⟨z₁,-,v⟩ := h.left.bright
  obtain ⟨z₂,-,v'⟩ := h.right.bright
  obtain ⟨_,_,w⟩ := h.here
  obtain ⟨_,_,_,_,heard,heard',share⟩ := w.hears
  obtain ⟨d',δ,s,s',φ,lim,h₁,h₂,h₃⟩ :=
    k.house.twins w.l w.r heard heard' share d z₁ z₂ 1 H A 1 one_pos
  let r : Reservation p := ⟨A,s⟩
  let r' : Reservation q := ⟨1,s'⟩
  have reach := r.reaches (H := H) (h₃.mono fun _ j => j.2.2.1) (v 1)
  have reach' := r'.reaches (H := H) (h₃.mono fun _ j => j.2.2.2) (v' 1)
  have seat : r.Holds U φ d (fun _ => 1) :=
    ⟨reach.nears pos near,by simp; exact h₃.mono fun _ j => j.1,h₁⟩
  have seat' : r'.Holds U φ d' δ :=
    ⟨reach'.nears pos (h.right.central support),h₃.mono (fun _ j => j.2.1),h₂⟩

  refine ⟨⟨r,d⟩,⟨r',d'⟩,rfl,reach,seat.near,seat'.near,?_⟩
  intro _ _ _ x y stay
  filter_upwards [seat.repeats E, seat'.repeats E, enters E lim stay,
    h.left.enters E x mem,h.right.enters E y mem,h.repeats] with i s₁ s₂ δi lx ly pair
  obtain ⟨_,_,air⟩ := pair
  obtain ⟨_,inside,tends⟩ := δi
  exact ⟨_,_,air.audition k s₁ s₂ tends,fun _ => lx _ _ air.left.climate,
    fun _ => ly _ _ air.right.climate,rfl,inside⟩

end Ready
end Sundeck

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

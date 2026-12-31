module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Ride
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Corps

/-!
# Appointment carriage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Stereo Sweep Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {A : Theme I} {B : Theme J}
  {c : Crew K A} {m : A.Records} {d : Crew K B} {n : B.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
  {π : (W.bind R).Reindex V}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t}
open _root_.CategoryTheory

namespace Voyage

variable {f : Face} {x : Beam f}

lemma Lodges.congr {v w : Voyage c U m d π n} (h : v.Lodges x)
    (e : v.Agree w f) : w.Lodges x := by
  intro k fk
  rw [← e k fk]
  apply h k fk

variable {I' : Type} {A' : Theme I'} {U' : UFrame I'} {c' : Crew K A'} {m' : A'.Records}

lemma lodges_via {a : Road c U m c' U' m'} {v : Voyage c' U' m' d π n}
    (ha : a.Lodges x) (hv : v.Lodges x) : (via a v).Lodges x := by
  intro k fk s X hX
  obtain ⟨_, hy,e⟩ := ha k fk s X hX
  obtain ⟨Y,⟨p⟩,t⟩ := hv k fk _ _ hy
  refine ⟨Y, ?_, t⟩
  let i := (v.arr f k).h.mapIso e.some ≪≫ p
  exact ⟨DG.DMap.hComp _ _ |>.app X |>.trans i⟩

end Voyage

namespace Thermo

variable [MintLaw] {g : Bids (Worth.Mask S) c U m} {q : RowBids (Worth.Mask S) d π n}

lemma Ride.congr {v w : Voyage c U m d π n}
    (h : o.Ride S v g q) (x : v.Agree w t.fx) (y : v.Agree w t.fy) : o.Ride S w g q where
  x := h.x.congr x
  y := h.y.congr y
  lodgeX := h.lodgeX.congr x
  lodgeY := h.lodgeY.congr y
  arrives _ sub := (h.arrives _ sub).congr x y

lemma ride {v : Voyage c U m d π n}
    (x : v.Runs o.X) (y : v.Runs o.Y) (lx : v.Lodges o.X) (ly : v.Lodges o.Y)
    (e : ∀ τ : Task (Worth.Mask S), τ.Priced S → o.Hop v (g τ) (fun i => q i τ) τ) :
    o.Ride S v g q :=
  ⟨x,y,lx,ly,fun _ sub => arrives x.thick fun τ h => e τ (sub h)⟩

variable {I' : Type} {A' : Theme I'} {U' : UFrame I'} {c' : Crew K A'} {m' : A'.Records}
    {g' : Bids (Worth.Mask S) c' U' m'}

lemma ride_via {a : Road c U m c' U' m'} {v : Voyage c' U' m' d π n}
    (h : o.Trot S a g g') (r : o.Ride S v g' q) : o.Ride S (.via a v) g q where
  x := Voyage.runs_via h.x r.x
  y := Voyage.runs_via h.y r.y
  lodgeX := Voyage.lodges_via h.lodgeX r.lodgeX
  lodgeY := Voyage.lodges_via h.lodgeY r.lodgeY
  arrives _ sub :=
    arrives_via r.x.thick (fun τ t => h.walk τ (sub t)) (r.arrives _ sub)

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

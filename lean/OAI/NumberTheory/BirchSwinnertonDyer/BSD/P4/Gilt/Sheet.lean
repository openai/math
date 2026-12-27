module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pigment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Seeing the horizontal insertion

For any MSG, tiny layout (singleton budget), pin place q,
depth band [0,β), coefficient sensor ℓⁿ. Play the local
sensor column **from** the q-pin slot on this very band.

* ℓ ≠ q: placewise operation `Msg.op` giving the invariant.
* ℓ = q: `puff` of the fixed lift.

(These descriptions apply for a loaded denominator.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
open _root_.CategoryTheory CategoryTheory SharedCat P3.Raw Pin

variable {C : Context} (m : Fax.Msg) {X : Ribbon} {W : WX C}
variable {p : W.Pose} {c : ℝ}
variable (x : p.Lays (fun _ => X.tag 1)) (y : p.Lays (fun _ => X.prim m.A c))
variable (β : ℝ) (d : ℕ) (s : W.Probe)

abbrev rawBand (C : Context) (X : Ribbon) (q : Nat.Primes) (β : ℝ) :=
  (((X.wide C).band (.finite q)).B 0 β)

abbrev pinCuts := s.cuts W.dial [m.q W p.root (Fax.dur 0 β)]

lemma restrict :
    W.station.Restr [m.q W p.root (Fax.dur 0 β)] (m.ps 0 β x) :=
  W.station.restr (m.pin_sub 0 β x)

lemma dials :
    m.Dials s.sense (pinCuts m (p := p) β s) p.root (Fax.dur 0 β) := by
  rw [pinCuts, m.scuts_pin]
  exact s.sense.restr_self _

abbrev peel (c : ℝ) :=
  Sat.ofNat (m.send s.sense (s.cuts W.dial (m.ps 0 β x)) p.root c d)

/-- I.e., descend the root pin column through the extra cuts. -/
lemma peel_desc (h : m.Loaded (Fax.dur 0 β) c d) :
    peel m x β d s c =
    (Sat.ofNat (m.send s.sense (pinCuts m (p := p) β s) p.root c d)).descend
      (restrict m x β s _) (restrict m x β s _) := by
  apply Function.LeftInverse.injective Sat.ofNat_nat
  rw [← cancel_epi (QSlot.res _ _ _ (restrict m x β s 1)), Sat.res_descend_nat,
    peel, Sat.nat_ofNat, Sat.nat_ofNat]
  exact Fax.Msg.res_send h (dials m (p := p) β s) (restrict m x β s)

local notation "v" => W.snow m.p
local notation "k" => W.layer 0
local notation "l" => W.layer β

abbrev peelHere :
    x.sBand s v k l ⟶ y.sBand s v k l :=
  (peel m x β d s c).Γ.app _ _ (add_zero _).le

def viewed :
    (listensAt s).obj (rawBand C (X.tag 1) m.p β) ⟶
    (listensAt s).obj (rawBand C (X.prim m.A c) m.p β) :=
  (reader s).map <| (x.bandChart s v k l).peer (y.bandChart s v k l)
    (peelHere m x y β d s)


def flare (D : Sheet C) :
    D.lamp ⟶ rawBand C (X.tag 1) m.p β :=
  ((D.spark (X.tag 1)).view (.finite m.p)).app (D.spark_depth ..) β

/-- Sensor column in the finite band, applied to the reduced spark. -/
def leaf (D : Sheet C) :
    (listensAt s).obj D.lamp ⟶
    (listensAt s).obj (rawBand C (X.prim m.A c) m.p β) :=
  (listensAt s).map (flare m β D) ≫ viewed m x y β d s

structure Press (m : Fax.Msg) (C : Context) (X : Ribbon) (c : ℝ) where
  W : WX C
  tiny : Subsingleton W.α
  idx : W.α
  pose : W.Pose
  x : pose.Lays (fun _ => X.tag 1)
  y : pose.Lays (fun _ => X.prim m.A c)

variable (c) in
lemma can_press (hx : (X.tag 1).Valid C) : Nonempty (Press m C X c) := by
  let V := WX.basis hx.block
  have : Subsingleton V.α := (WX.covers_basis hx.block).one
  obtain ⟨r,x⟩ := (WX.covers_basis hx.block).lays hx
  exact ⟨⟨V, inferInstance, (), r, x, x.prim V.b.light_finite m.A (.const _ c)⟩⟩

variable {m} in
def Press.leaf (D : Sheet C) (p : Press m C X c) (ℓ : Nat.Primes) (n : ℕ) :
    (channel C ℓ n).obj D.lamp ⟶ (channel C ℓ n).obj (rawBand C (X.prim m.A c) m.p β) :=
  Gilt.leaf m p.x p.y β d (probe p.W p.idx ℓ n) D

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt

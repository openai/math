module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Emit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery

/-!
# Performance predicate

Projection from the main Gait API: vector and scalar transport from
amplified digits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  {W : D.Swivel dye} {R : Rates K} {I : Batch} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (rot : Rotor K p J)

local notation:max "rackIce " x:arg k:arg => Zoom.ice U (rack d B T I J x k)
local notation "play" => emit (J := J) d B T U W R I

local notation "down" => rackDown d B T U I J
local notation "over" => rackTo d B T U I J
local notation:max "toIce " e:arg x:arg k:arg => Zoom.ice U (rack e B T I J x k)

local notation "solo" => Braid.digit B T U W R I
local notation "doseBatch" => Zoom.dose U

/-- Vertex transport and dose compatibility.
* Emit maps the room ice onto Mark with kernel the inverse-pitch ice
  (kernel test on room). Linear laws there.
* Compatibility with lowering depth and with spectator increases
  (in `Shared`).
* `dot`: first-row injection (input via `summon`) yields components
  in the battery spin dot.
* `digit_dose` through `match_dose`: scalar dose (on analytic inputs)
  vs scalar operations in the fabric, and Match preservation.
  See exact scope in each formula; for example
  `emit_dose` is at constant real scalars only. -/
structure Performs : Prop where
  surj (x) {k} : swift k → ∀ w, ∃ u ∈ rackIce x k room, play x k u = w
  ker {x k} : swift k → ∀ {u}, u ∈ rackIce x k room →
    (play x k u = 0 ↔ u ∈ rackIce x k pitch⁻¹)
  zero (x) {k} : swift k → play x k 0 = 0
  add {x k} : swift k → ∀ {u v}, u ∈ rackIce x k room → v ∈ rackIce x k room →
    play x k (u + v) = play x k u + play x k v
  sub {x k} : swift k → ∀ {u v}, u ∈ rackIce x k room → v ∈ rackIce x k room →
    play x k (u - v) = play x k u - play x k v
  smul {x k} : swift k → ∀ (a : U.target.R) {u}, u ∈ rackIce x k room →
    play x k (a • u) = a • play x k u
  rackDown_ice {x m k} : swift k → swift m → m ≤ᶠ[uf.f] k →
    ∀ {r u}, 0 < r → u ∈ rackIce x k r → down x m k u ∈ rackIce x m r
  lower {x m k} : swift k → swift m → m ≤ᶠ[uf.f] k →
    ∀ {u}, u ∈ rackIce x k room → play x m (down x m k u) = d.lower x k m (play x k u)
  rackTo_ice {x e} : d.Shared x e → ∀ {k}, swift k →
    ∀ {r u}, 0 < r → u ∈ rackIce x k r → over e x k u ∈ toIce e x k r
  to_emit {x e} (s : d.Shared x e) {k} : swift k → ∀ {u}, u ∈ rackIce x k room →
    e.emit B T U W R I x k (over e x k u) = voiceUp (s.bill I k) (play x k u)
  dot {x k} : swift k → ∀ {v}, U.summon I v ∈ rackIce x k room →
    ∀ j, play x k (U.summon I v) j ∈ bat.spin.dot ∅ _ 1
  digit_dose {t w} : Braid.Backdrop T U W I t w → ∀ {v}, v ∈ U.ice (B.troupe T I t) room →
    ∀ {a}, QP a → ∀ {c : Aqp I}, (∀ f : Selector I, f.eval c.val = a) →
    ((bat.a.coef I c).diag w).f (Wing.res _ ∅ _ (solo t w v)) =
      Wing.res _ ∅ _ (solo t w (doseBatch (B.troupe T I t) a v))
  codec_dose {x u t} : d.Neat u → Braid.Backdrop T U W I t (d.Pad x u) →
    ∀ {v}, v ∈ U.ice (B.troupe T I t) room → ∀ c : ℝ,
    d.codec _ x u (solo t _ (doseBatch (B.troupe T I t) (uf.std c) v)) =
      ((bat.a.coef I (Aqp.const I c)).diag _).H 1 (d.codec _ x u (solo t _ v))
  emit_dose {x k} : swift k → ∀ {v}, v ∈ rackIce x k room → ∀ (c : ℝ) j,
    play x k (doseBatch (d.rack B T I J x k) (uf.std c) v) j =
      ((bat.a.coef I (Aqp.const I c)).diag _).H 1 (play x k v j)
  match_dose {x y} : x ≠ y → ∀ {l k}, Drive l k →
    ∀ {u v}, u ∈ rackIce x k room → v ∈ rackIce y (following l k) room →
    d.Match (bat.fleet.roll rot) x y l k (play x k u) (play y _ v) →
    ∀ {a}, QP a →
    d.Match (bat.fleet.roll rot) x y l k
      (play x k (doseBatch (d.rack B T I J x k) a u))
      (play y _ (doseBatch (d.rack B T I J y (following l k)) a v))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

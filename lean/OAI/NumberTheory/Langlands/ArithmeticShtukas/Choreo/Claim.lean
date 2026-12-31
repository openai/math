module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Era appointment claims

Claims assigned to concrete Meetings and concrete aperture thresholds;
one actual low recipe valid for high-threshold invoice claims as well.
The higher threshold can always be raised; a secondary appointment
coupled on this high range inherits the claim.
The low threshold is unchanged in these operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications PIT Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
  [Serre.Available.{0}]

section
variable {A : Ac.{0}} [Tensor A] {Z : Type}

def etch (x : Lot A I) (r : Recipe x.U x.v.lamp Z) : Inlay x Z :=
  ⟨fun t => r.k t.fare (t.batch x)⟩

lemma etch_backs (x : Lot A I) (r : Recipe x.U x.v.lamp Z) (wide) :
    Backs wide (etch x r) r := fun _ _ _ _ => rfl

end

variable (K : Career s U W)

abbrev Score :=
  Recipe U (K.years.lamp K.m) (Plaque S)

abbrev ink (r : Score K) : K.Draft := etch K.lot r

variable {t : Twin} (p : K.years.Buttons) (d : ℕ → ℕ) (σ τ : Strait t)

/-- Width capacity. Faces at movement lemmas will be definitionally the
twin face itself. -/
structure Reserve : Prop where
  face : K.f = t.face
  ready : Ready U p d t K.m
  lo : σ.Sound
  hi : τ.Sound
  covers : σ.Covers τ

/-- Committed to high backing; earns exactly the indicated fee (times mask area)
down to low. -/
structure Draw (μ : Qty → ℝ) (r : Score K) : Prop extends Reserve K p d σ τ where
  active : Tide.Active σ K.m r
  high : Async (K.m.station U t.face) t r τ.Wide
  good : Recipe.Good (K.m.station U t.face) r σ.Wide (fun q => Almanac.budget (μ q))

variable [GenericKit.{0}] [VelocityKit.{0}]

/-- Earning at low, committed to the appointment's invoices at high.
Here `μ` is the root price, while `ν` is the appointment's fee; these
need not coincide (the appointment can have different calibration). -/
structure Claim (μ ν : Qty → ℝ) (M : Meeting S W) (r : Score K) : Prop
    extends Draw K p d σ τ μ r where
  resonates : K.Resonates M τ.Wide ν (ink K r)

variable {K p d σ τ} {τ' : Strait t} {μ ν ν' : Qty → ℝ} {M N : Meeting S W} {r : Score K}

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Reserve.mono (h : Reserve K p d σ τ) (s : τ'.Sound) (e : τ.Covers τ') :
    Reserve K p d σ τ' :=
  { h with hi := s, covers := fun _ x => h.covers _ (e _ x) }

omit [GenericKit] [VelocityKit] in
lemma Draw.mono (h : Draw K p d σ τ μ r) (s : τ'.Sound) (e : τ.Covers τ') :
    Draw K p d σ τ' μ r where
  toReserve := h.toReserve.mono s e
  active := h.active
  high := fun w => h.high (e _ w)
  good := h.good

lemma Claim.mono (h : Claim K p d σ τ μ ν M r) (s : τ'.Sound) (e : τ.Covers τ') :
    Claim K p d σ τ' μ ν M r :=
  ⟨h.toDraw.mono s e, h.resonates.mono e⟩

lemma Claim.transfer (h : Claim K p d σ τ μ ν M r)
    (c : K.Coupled M N τ.Wide) (a : K.Audited N τ.Wide ν') :
    Claim K p d σ τ μ ν' N r :=
  ⟨h.toDraw, h.resonates.transfer c a⟩

lemma Claim.broker (h : Claim K p d σ τ μ ν M r) :
    K.Broker M τ.Wide ν := h.resonates.toBroker

lemma Claim.backs (h : Claim K p d σ τ μ ν M r) :
    Backs τ.Wide (K.invoice M) r :=
  fun t v w => congrFun (h.resonates.invoice_eq t w v)

theorem Draw.claim (h : Draw K p d σ τ μ r)
    {k : K.Draft} (m : K.Resonates M τ.Wide ν k) (b : Backs τ.Wide k r) :
    Claim K p d σ τ μ ν M r :=
  ⟨h, m.congr fun _ w v => funext fun z => (b _ v w z).symm⟩

omit [GenericKit] [VelocityKit] in
lemma Draw.signed (h : Draw K p d σ τ μ r) :
    Signed σ τ K.m (etch (K.years.harbor U t.face K.m) r) r :=
  ⟨h.covers, h.active, h.high, etch_backs _ _ _⟩

section
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {w : I → ℝ}

/-- Actual analogue; engagement in place of resonance. -/
structure Plays (L : Career s U (fun _ => o.sys)) (q : L.years.Buttons)
    (d : ℕ → ℕ) (σ τ : Strait t) (μ : Qty → ℝ)
    (T : I → Terrain l (fun _ => a)) (b : Banner l a)
    (f : L.Film w) (r : Score L) : Prop extends Draw L q d σ τ μ r where
  engages : L.Engages T b f τ.Wide μ (ink L r)

variable {L : Career s U (fun _ => o.sys)} {q : L.years.Buttons}
  {T : I → Terrain l (fun _ => a)} {b : Banner l a}
  {f : L.Film w} {rL : Score L}

lemma Plays.mono (h : Plays L q d σ τ μ T b f rL) (s : τ'.Sound) (e : τ.Covers τ') :
    Plays L q d σ τ' μ T b f rL :=
  ⟨h.toDraw.mono s e, h.engages.mono e⟩

theorem Draw.plays (h : Draw L q d σ τ μ rL)
    {k : L.Draft} (m : L.Engages T b f τ.Wide μ k) (bb : Backs τ.Wide k rL) :
    Plays L q d σ τ μ T b f rL := by
  refine ⟨h, m.runs, ?_, m.high, m.redeemed⟩
  intro t w v
  have e : k.k t = (ink L rL).k t := funext fun z => bb _ v w z
  rw [← e]
  exact m.shows t w v

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

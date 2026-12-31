module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Reader

/-!
# Recipe loans at matched fees

Assemble Tide activation contracts for use with Era placements.
Crossings (and backward acquisition) need only high invoice alignment.

Typical usage:
* Given a draw on the target and resonance of the old invoice, use
  `Draw.back` at the old inlay of that resonance, then
  `Draw.claim` at the resulting backing.
* Given a draw on the source and a target playing high (at high/high),
  use `Draw.forward` to extend to a draw at low, then
  `Draw.plays` using this new backing of the high play.

Faces on the inlay arguments are definitionally the twin face. Thus
the recipes here apply with careers built with these faces, as in Hut.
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

variable {t u : Twin} {σ τ : Strait t}
  {K : Career s U W} {p : K.years.Buttons} {d : ℕ → ℕ}
  {μ : Qty → ℝ} {r : Score K}

abbrev lot (K : Career s U W) (t : Twin) :=
  K.years.harbor U t.face K.m

/-- At the twin face (definitionally `ink` of the face-specific career). -/
abbrev tone (K : Career s U W) (t : Twin) (r : Score K) :=
  etch (lot K t) r

omit [Serre.Available] in
theorem Reserve.zone (h : Reserve K p d σ τ) : σ.Zone τ where
  lo := h.lo
  hi := h.hi
  covers := h.covers

theorem Draw.hot (h : Draw K p d σ τ μ r) : Hot τ K.m r := h.signed.hot

variable {Y : J → WireSys B.N} {V : UFrame J} {R : ℝ}
  {L : Career s V Y} {q : L.years.Buttons} {ν : Qty → ℝ} {r' : Score L}

omit [Serre.Available] in
private lemma masked (fee : ∀ w, σ.Wide w → ν w = R * μ w) :
    ∀ w, σ.Wide w → ∀ z : Plaque S, Almanac.budget (ν w) z = R * Almanac.budget (μ w) z := by
  intro w hw z
  rw [fee w hw]
  exact mul_assoc ..

section
variable {f : Feed (lot K t) (lot L t) (Plaque S)}

lemma Draw.cross (a : Draw K p d σ τ μ r) (b : Draw L q d σ τ ν r')
    (deep : Tide.Deep t f)
    (sails : f.sail τ.Wide (tone K t r) (tone L t r')) :
    f.cross σ.Wide r r' :=
  deep.signed_cross a.zone a.signed b.signed sails

/-- Loan from target to source, backing the selected inlay. -/
theorem Draw.back (b : Draw L q d σ τ ν r')
    (a : Reserve K p d σ τ) (deal : Deal t f R)
    (fee : ∀ w, σ.Wide w → ν w = R * μ w)
    {k : Inlay (lot K t) (Plaque S)}
    (sails : f.sail τ.Wide k (tone L t r')) :
    ∃ r, Draw K p d σ τ μ r ∧ Backs τ.Wide k r := by
  obtain ⟨r, sign, cross⟩ := deal.signed_back a.zone b.signed sails
  refine ⟨r, ⟨a, sign.active, sign.wavy, ?_⟩, sign.backs⟩
  exact (deal.good cross sign.active.live b.active.live (masked (S := S) fee)).mpr b.good

/-- Extend a hot high play on the target by a low loan. -/
theorem Draw.forward (a : Draw K p d σ τ μ r)
    (b : Reserve L q d σ τ) (deal : Deal t f R)
    (fee : ∀ w, σ.Wide w → ν w = R * μ w)
    (hot : Hot τ L.m r')
    (sails : f.sail τ.Wide (tone K t r) (tone L t r')) :
    ∃ r'', Draw L q d σ τ ν r'' ∧ Backs τ.Wide (tone L t r') r'' := by
  obtain ⟨r'', sign, -, cross⟩ := deal.signed_fwd a.zone a.signed hot (etch_backs _ _ _) sails
  refine ⟨r'', ⟨b, sign.active, sign.wavy, ?_⟩, sign.backs⟩
  exact (deal.good cross a.active.live sign.active.live (masked (S := S) fee)).mp a.good

end

/-- Calendar crossing at Low through matching at High. -/
lemma Draw.lens [Solver]
    {b : U.Branch V} {k : Shift K.years b L.years}
    {h : (k.calendar.harbor t.face K.m L.m).Plugged}
    (a : Draw K p d σ τ μ r) (a' : Draw L q d σ τ ν r')
    (air : k.Air p q d t.face K.m L.m R)
    (sails : Sails h τ.Wide (tone K t r) (tone L t r')) :
    Cross h σ.Wide r r' :=
  a.cross a' (Deal.air a.ready a'.ready air h (Plaque S)).toDeep sails

abbrev peer (K : Career s U W) (u : Twin) (n : (B.theme S W).Records) : Career s U W :=
  ⟨K.studio, n, u.face⟩

lemma Draw.enlarge [Solver]
    {σ' τ' : Strait u} {n} {r' : Score (peer K u n)}
    (a : Draw K p d σ τ μ r)
    (b : Draw (peer K u n) p d σ' τ' ν r')
    (rise : Rise U t.face K.m u.face n)
    (small : ∀ w, σ.Wide w → σ'.Wide w)
    (large : ∀ w, τ.Wide w → τ'.Wide w)
    (sails : RiseSails τ.Wide (tone K t r) (ink (peer K u n) r')) :
    RiseCross K.years t.face K.m n σ.Wide r r' :=
  (Solver.enlarge a.ready b.ready rise (Plaque S)).signed a.zone b.zone small large
    a.signed b.signed sails

lemma Draw.rise [Solver] {n} {r' : Score (peer K t n)}
    (a : Draw K p d σ τ μ r) (b : Draw (peer K t n) p d σ τ ν r')
    (rise : Rise U t.face K.m t.face n)
    (sails : RiseSails τ.Wide (tone K t r) (ink (peer K t n) r')) :
    RiseCross K.years t.face K.m n σ.Wide r r' :=
  a.enlarge b rise (fun _ => id) (fun _ => id) sails

section

variable {W' : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
    {π : (W'.bind V).Reindex U}
    {r' : ∀ j, Recipe (V j) (rowLamp π K.years K.m j) (Plaque S)}

/-- Reuse when actual enrollment through the sample is available only high. -/
lemma sampleHigh [Coast]
    (a : Ready U p d t K.m)
    (row : ∀ᶠ j in W'.f, Ready (V j) (rowButtons π p j) d t (rowRecords π K.m j))
    (h : Live (K.m.station U t.face) r τ.Wide)
    (live : ∀ᶠ j in W'.f, Live (rowStation π t.face K.m j) (r' j) τ.Wide)
    (sails : SampleSails π (Both W' τ.Wide)
      (tone K t r) (fun j => etch _ (r' j))) :
    SampleCross π K.years t.face K.m (Both W' τ.Wide) r r' :=
  Coast.sample_high a.xy (row.mono fun _ b => b.xy)
    (fun _ _ s => ⟨s.1, s.2.mono fun _ q => ⟨q, q.1⟩⟩)
    h live (etch_backs _ _ _) (Eventually.of_forall fun _ => etch_backs _ _ _) sails

lemma Draw.sample [Coast] [Solver]
    (a : Draw K p d σ τ μ r)
    (row : ∀ᶠ j in W'.f, Ready (V j) (rowButtons π p j) d t (rowRecords π K.m j))
    (active : ∀ᶠ j in W'.f, Tide.Active σ (rowRecords π K.m j) (r' j))
    (sails : SampleSails π (Both W' τ.Wide)
      (tone K t r) (fun j => etch _ (r' j))) :
    SampleCross π K.years t.face K.m (Both W' σ.Wide) r r' :=
  Solver.sample_low a.ready row a.zone a.active.level (active.mono fun _ h => h.level)
    (sampleHigh (K := K) a.ready row a.hot.live (active.mono fun _ h => h.live.mono a.covers) sails)

end

abbrev post (U : UFrame I) (a : Stereo.Studio s W) (m : (B.theme S W).Records) (t : Twin) : Career s U W :=
  ⟨a, m, t.face⟩

variable [GenericKit.{0}] [VelocityKit.{0}]

section
variable [Solver] {b : U.Branch V}

/-- Acquire a low recipe backed by an old appointment, via any
matching new low draw (e.g. the draw of a play on the actual stage). -/
lemma Draw.pull
    {a : Stereo.Studio s W} {p : a.years.Buttons} {m}
    {k : Shift a.years b L.years} {h : (k.calendar.harbor t.face m L.m).Plugged}
    {M : Meeting S W} {ρ} {i : (post U a m t).Draft}
    (target : Draw L q d σ τ ν r')
    (src : Reserve (post U a m t) p d σ τ)
    (air : k.Air p q d t.face m L.m R)
    (fee : ∀ w, σ.Wide w → ν w = R * μ w)
    (res : (post U a m t).Resonates M τ.Wide ρ i)
    (sails : Sails h τ.Wide i (tone L t r')) :
    ∃ r, Claim (post U a m t) p d σ τ μ ρ M r := by
  obtain ⟨r, draw, backs⟩ := target.back src (Deal.air src.ready target.ready air h _) fee sails
  exact ⟨r, draw.claim res backs⟩

variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

/-- Extend a high play after a low draw arrives. -/
lemma Draw.extend
    {a' : Stereo.Studio s (fun _ : J => o.sys)} {q : a'.years.Buttons} {n}
    {k : Shift K.years b a'.years} {h : (k.calendar.harbor t.face K.m n).Plugged}
    {T} {z : Banner l a} {w} {f : (post V a' n t).Film w} {r'}
    (src : Draw K p d σ τ μ r)
    (target : Plays (post V a' n t) q d τ τ ν T z f r')
    (air : k.Air p q d t.face K.m n R)
    (fee : ∀ w, σ.Wide w → ν w = R * μ w)
    (sails : Sails h τ.Wide (tone K t r) (ink (post V a' n t) r')) :
    ∃ r'', Plays (post V a' n t) q d σ τ ν T z f r'' := by
  have res : Reserve (post V a' n t) q d σ τ :=
    ⟨rfl, target.ready, src.lo, target.hi, src.covers⟩
  obtain ⟨r'', draw, backs⟩ :=
    src.forward res (Deal.air src.ready target.ready air h _) fee target.hot sails
  exact ⟨r'', draw.plays target.engages backs⟩

/-- As `Draw.extend`, even when invoice compatibility is only available
higher than the era threshold. This uses *renewal* in the target high play. -/
lemma Draw.reach {ρ : Strait t}
    {a' : Stereo.Studio s (fun _ : J => o.sys)} {q : a'.years.Buttons} {n}
    {k : Shift K.years b a'.years} {h : (k.calendar.harbor t.face K.m n).Plugged}
    {T} {z : Banner l a} {w} {f : (post V a' n t).Film w} {r'}
    (src : Draw K p d σ τ μ r)
    (target : Plays (post V a' n t) q d ρ ρ ν T z f r')
    (lo : σ.Covers ρ) (hi : ρ.Covers τ)
    (air : k.Air p q d t.face K.m n R)
    (fee : ∀ w, σ.Wide w → ν w = R * μ w)
    (sails : Sails h τ.Wide (tone K t r) (ink (post V a' n t) r')) :
    ∃ r'', Plays (post V a' n t) q d σ ρ ν T z f r'' := by
  have deal := Deal.air src.ready target.ready air h (Plaque S)
  have cross : (Feed.lens h (Plaque S)).cross ρ.Wide r r' :=
    deal.signed_cross ⟨target.lo, src.hi, hi⟩
      ⟨hi, src.active.mono lo, src.high, src.signed.backs⟩
      (target.signed.raise hi) sails
  obtain ⟨r'', active, eq, low⟩ :=
    deal.gain_on_target ⟨src.lo, target.lo, lo⟩ src.active target.hot cross
  have sign := active.sign target.hot target.signed.backs lo deal.floats.2 eq
  refine ⟨r'', Draw.plays ?_ target.engages sign.backs⟩
  exact {
    toReserve := ⟨rfl, target.ready, src.lo, target.lo, lo⟩
    active := active
    high := sign.wavy
    good := (deal.good low src.active.live active.live (masked (S := S) fee)).mp src.good }

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

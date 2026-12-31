module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Curtain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse

/-! # Naturality of window digits -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Studio Scale Amp
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private lemma rubric
    {A : Aura K} {R : Rates K} (h : A.Shines R)
    {I : ℕ → Type} (q : QBatch I) {w w' : HD I K} {f f'}
    (t : A.Tableau w f) (t' : A.Tableau w' f') (l : w ≤ w')
    {v : A.T.Obj (A.etch f)} {v' : A.T.Obj (A.etch f')}
    (eqv : ∀ᶠ ω in A.T.env, ∀ i,
      (A.T.rep v' ω i).val = (A.T.rep v ω i).val)
    {x} (hx : (h.rubbing q t).Rep 1 v x) :
    (h.rubbing q t').Rep 1 v' ((A.dust I).X.Wup l x) := by
  obtain ⟨v,rfl⟩ := (h.readEtch q t).surjective v
  obtain ⟨v',rfl⟩ := (h.readEtch q t').surjective v'
  have eq : v' = (A.ink.F I).Wup l v := Subtype.ext
    (((h.readEtch_eq q t' v' t v).mpr eqv).trans (Fabric.Wup_val _ l v).symm)
  subst v'
  rw [h.rubbing_rep] at hx ⊢
  exact (h.lit q t.high).up Den.one hx _ l

variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
variable (U : Zoom T.target) (W : D.Swivel dye) (R : Rates K)
variable (I : Batch)
variable (d : ℕ → (ℕ →₀ Pole K)) (w : HD I K)

namespace Braid

local notation "Z" => TanShift.zoom T U
local notation "A" => Cadre.Swivel.aura W (TanShift.zoom T U)
local notation "temp" => Zoom.ice U (troupe B T I d)
local notation "playdigit" => digit B T U W R I d w

variable {T U W R I d w}
variable (via : Digit.Viaduct)
variable (h : (W.aura (T.zoom U)).Shines R) (t : Backdrop T U W I d w)

local notation "qI" => Batch.troupeBatch I

variable {e : ℕ → (ℕ →₀ Pole K)} {w' : HD I K} (t' : Backdrop T U W I e w')
include h t t'

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] h in
lemma backdrop_le (l : w ≤ w') : ∀ᶠ n in uf.f, d n ≤ e n :=
  ((t.draw.le t'.draw).mp l).mono fun n g => (g (I.first n)).1

lemma ascent_ice (l : w ≤ w') {r x} (hx : x ∈ temp r) :
    B.ascent T U I d e x ∈ U.ice (B.troupe T I e) r := by
  have p := B.endorsed T h.fixture.equipped h.ok
  refine U.lin_tray_ice I _ _ (fun _ => 0) _ (qp_std (B.loudness:ℝ)) ?_ hx
  filter_upwards [backdrop_high h t,backdrop_le t t' l] with n g k
  exact ⟨by simp,fun _ => p.rise_bound g k⟩

omit h t t' in
private abbrev lineup (T : TanShift D.E) (U : Zoom T.target) (I : Batch) (d e : ℕ → (ℕ →₀ Pole K)) :=
  (T.zoom U).lin fun n => LinearMap.piMap fun _ : I n => D.boost .elliptic (d n) (e n)

private lemma lineup_map (l : w ≤ w') (y) :
    B.seatMap T U I e (lineup T U I d e y) = B.ascent T U I d e (B.seatMap T U I d y) := by
  have p := B.endorsed T h.fixture.equipped h.ok
  refine T.spread_map U I _ _ _ _ ?_ y
  filter_upwards [backdrop_high h t,backdrop_le t t' l] with n g k
  exact fun _ => p.rise_lat g k

private lemma lineup_ticket (l : w ≤ w') (y) :
    ∀ᶠ ω in (Z).env, ∀ i,
      ((Z).rep (ticket T U I e (lineup T U I d e y)) ω i).val =
      ((Z).rep (ticket T U I d y) ω i).val := by
  filter_upwards [ticket_rep y,ticket_rep (lineup T U I d e y),
    (Z).rep_lin (fun n => LinearMap.piMap fun _ : I n => D.boost .elliptic (d n) (e n)) y,
    (Z).eventually (backdrop_le t t' l)] with ω a b f g i
  rw [a,b,lineup,f]
  exact h.fixture.equipped.boost_val .elliptic g _ _

include via

lemma digit_ascent (l : w ≤ w') {x} (hx : x ∈ temp room) :
    B.digit T U W R I e w' (B.ascent T U I d e x) =
      ((A).dust I).X.Wup l (playdigit x) := by
  obtain ⟨y,hy⟩ := (B.playing via h t).round (U.hz _ drone x)
  have rep := B.ticket_one via h t hx hy
  have j := B.ascent_ice h t t' l hy
  rw [map_sub,← B.lineup_map h t t' l] at j
  have hz : B.ascent T U I d e (U.hz _ drone x) =
      U.hz _ drone (B.ascent T U I d e x) :=
    U.lin_hz _ _ _
  rw [hz] at j
  have k := B.ticket_one via h t' (B.ascent_ice h t t' l hx) j
  exact k.unique (rubric h qI t t' l (lineup_ticket h t t' l y) rep) Den.one

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP

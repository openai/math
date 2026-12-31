module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APIFly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Battle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Digit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.CoreRotor
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Rinse
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.BlipOps

/-!
# From deflection to finite congruences

Given lifts of the two sun prefixes (through reach), apply Echo
and reduce to obtain the relationships for Peel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open scoped Echo.Low
open Studio Scale Echo _root_.Filter

namespace Desk

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {R : Rates K}
  {B : Braid D dye} {T : TanShift D.E} {U : Zoom T.target} {I : Batch}
  {J : Type} {d : Desk K}

local notation "∞ₚ" => Place.infinite (K := ℚ) default

/-! ### Form of Fort -/

private lemma fort_stamp (d0 : d.Valid) (di : ∞ₚ ∈ d.S)
    (r : Radar K J) (x y n : ℕ) (e : Seam K) :
    ∃ a b, Peel.Stamp a ((n : ℝ)^5) ∧ Peel.Stamp b 0 ∧
      d.fort r x y e n = d.v + Finsupp.single x a + Finsupp.single y b := by
  classical
  unfold fort
  rw [add_assoc d.v, ← Finsupp.single_add]
  refine ⟨_, _, ?_, ?_, rfl⟩
  · intro p hp
    change p.rational = ∞ₚ at hp
    simp [gleam, banner_eval, hp, d0.gleam_ne.symm, di]
  · intro p hp
    change p.rational = ∞ₚ at hp
    simp [gleam, hp, d0.gleam_ne.symm]

private lemma fort_wide (d0 : d.Valid)
    (r : Radar K J) (x y n : ℕ) (e : Seam K) :
    ∀ j, 0 ≤ d.b j + Pole.width (d.fort r x y e n j) := by
  have : 0 ≤ d.gleam (flagCash r e n) := d.gleam_nonneg (by
    have := r.span_nonneg n e
    unfold flagCash
    positivity)
  have le : d.v ≤ d.fort r x y e n := by
    unfold fort
    apply le_add_of_le_of_nonneg _ (Finsupp.single_nonneg.mpr this)
    apply le_add_of_le_of_nonneg _ (Finsupp.single_nonneg.mpr this)
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (banner_nonneg _ (by positivity)))
  intro j
  exact (d0.warm j).le.trans (add_le_add le_rfl (Pole.width_mono (le j)))

/-! ### Lifts to slips -/

open scoped TargetRingTC

variable (d) in
abbrev horizon (x n : ℕ) := d.sun x (reachN n)

local notation "A" => W.aura (T.zoom U)
local notation "play" => B.play T U I
local notation "basket" => d.Basket D T U I

variable (d) in
/-- Sun pulse in room and pro-lattice lifts within quasipolynomial error
(after multiplying the pulse by pitch). -/
def Covered (x : ℕ) (s : play (d.horizon x)) (g : basket x) : Prop :=
  s ∈ U.ice (B.troupe T I (d.horizon x)) Amp.room ∧
    ∃ f, QP' f ∧ ∀ᶠ ω in U.env, let n := U.idx ω
      ∀ i, (B.bass _).lat T (U.rep g ω i) -
        (2 ^ Amp.beat n : ℕ) • U.rep s ω i ∈ (B.cloud T _).ball (f n).toNNReal

private abbrev seat (x : ℕ) (g : basket x) : Braid.seats T U I (d.horizon x) :=
  (T.assocPi U I _).symm g

variable (W) in
private abbrev loan (x : ℕ) (g : basket x) :
    Slip A (fun n (_ : I n) => rect (d.horizon x n)) :=
  Braid.ticket T U I (d.horizon x) (seat x g)

/-- Reducing the lift modulo mg represents the digit. -/
private lemma cover_rep {x : ℕ} {s : play (d.horizon x)} {g : basket x}
    (hs : d.Covered x s g)
    {shine : (A).Shines R} (pe : B.Performing T U W R shine)
    {v : HD I K} (t : Braid.Backdrop T U W I (d.horizon x) v) :
    (shine.rubbing I.troupeBatch t).Rep 1 (loan W x g)
      (B.digit T U W R I (d.horizon x) v s) := by
  obtain ⟨low, f, qf, hg⟩ := hs
  refine (pe t).rep Den.one low ?_
  rw [one_mul, show (1 : HZ).intReal = 1 by ultra; simp]
  let a := (B.seatMap T U I (d.horizon x)) (seat x g)
  let a' := U.hz _ Amp.drone s
  change a - a' ∈ _
  have hf : a - a' ∈ U.floe (B.troupe T I (d.horizon x)) (uf.cls f) := by
    have z : uf.cls (fun n => ((2 ^ Amp.beat n : ℕ) : ℤ)) = Amp.drone := by
      simp [Amp.drone]
    rw [U.floe_cls, U.mem_set]
    have r := T.rep_spread U I (fun n => B.bass (d.horizon x n)) (seat x g)
    simp only [seat, LinearEquiv.apply_symm_apply] at r
    filter_upwards [r, hg, U.rep_hz z s, U.rep_sub a a'] with ω hr hg ha' ha
    rw [ha, ha', natCast_zsmul]
    intro i
    rw [Pi.sub_apply, Pi.smul_apply, hr i]
    exact hg i
  rcases le_or_gt (uf.cls f) 1 with h | h
  · exact U.ice_of_floe _ (U.floe_mono _ h hf)
  · exact ⟨_, zero_lt_one.trans h, qf, by rw [mul_one]; exact hf⟩

/- Going back to the input lifts commutes with reduction. -/
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
variable (W) in
private lemma loan_rinse [Fintype J] (x : ℕ) (g : J → basket x) :
    ∀ᶠ (z : (T.zoom U).Ω) in (T.zoom U).env, ∀ j i,
      rinse D (U.idx z.1) (showing (loan W x (g j)) z i) =
        d.pour D T U I x g z.1 i z.2 j := by
  rw [eventually_all]
  intro j
  let m n := LinearMap.piMap fun _ : I n => (D.tower (d.horizon x n)).proj (mg n)
  have r := T.rep_assocPi U (seat x (g j))
  simp only [seat, LinearEquiv.apply_symm_apply] at r
  apply (T.eventually_zoom U).mpr
  filter_upwards [r, (T.eventually_zoom U).mp ((T.zoom U).rep_lin m (seat x (g j)))] with ω r h
  filter_upwards [r, h] with σ r h i
  have hz : showing (loan W x (g j)) (ω, σ) i =
      ((D.tower _).proj (mg (U.idx ω)) (T.rep (U.rep (g j) ω i) σ)).val := by
    rw [← r]
    exact congrArg Subtype.val (congrFun h i)
  rw [hz]
  exact rinse_proj ..

/-! ### Descent -/

variable [Fintype J]
variable {x y h : ℕ} {e : Seam K}
variable {gx : J → d.Basket D T U I x} {gy : J → d.Basket D T U I y}

include B in
private lemma rain_of_reception
    (d0 : d.Valid) (di : ∞ₚ ∈ d.S) (db : D.b = d.b) {r : Radar K J}
    (recv : let τ := d.sortie I r x y e h
      ∀ j, ∃ ε, (A).T.Smudge ((A).etching τ.vr) (Factor τ.p * 1).intReal ε ∧
        Reception r τ j (loan W x (gx j)) (fun k => loan W y (gy k)) ε) :
    ∀ᶠ ω in U.env, ∀ i, ∀ᶠ σ in T.env, let n := U.idx ω
      Peel.Wet r D dye d.v x y n h e (dg n)
        (d.pour D T U I x gx ω i σ) (d.pour D T U I y gy ω i σ) := by
  suffices m : ∀ᶠ z in (T.zoom U).env, ∀ i, let n := U.idx z.1
      Peel.Wet r D dye d.v x y n h e (dg n)
        (d.pour D T U I x gx z.1 i z.2) (d.pour D T U I y gy z.1 i z.2) by
    exact ((T.eventually_zoom U).mp m).mono fun _ hm i => hm.mono fun _ hw => hw i
  unfold Peel.Wet
  dsimp only
  simp_rw [forall_comm (α := I _) (β := J)]
  rw [eventually_all]
  intro j
  obtain ⟨ε, sm, recp⟩ := recv j
  let τ := d.sortie I r x y e h
  have fac : (Factor τ.p).intReal = uf.cls (fun n => (factor n : ℝ)) := by
    change (Factor id).intReal = _
    unfold Factor
    ultra
    simp
  rw [mul_one, fac] at sm
  have low := rinse_low («A» := A) B ε _ (fun n => by
    exact_mod_cast show 1 ≤ factor n from Nat.succ_le_of_lt (by unfold factor; positivity)) sm
  unfold Reception at recp
  filter_upwards [loan_rinse W x gx, loan_rinse W y gy, low, recp] with z hx hy lo ping i
  refine ⟨_, fort_stamp d0 di r x y _ e, by rw [db]; exact fort_wide d0 r x y _ e, _, lo i, ?_⟩
  rw [← hx j i, ← funext (fun k => hy k i)]
  exact (ping i).map (V := Coef.pair (dg _)) (bellPair (dg_divides (U.idx z.1)))

/-! ### Applying Echo -/

private lemma deflected_shift {r δ : Type} [Ring r] [AddCommGroup δ] [PartialOrder δ]
    [IsOrderedAddMonoid δ] {φ : Fabric r δ} {L : Dust φ}
    {c : Set δ} {g w v : δ} {hg : g ≤ v} {hw : w ≤ v} {z : L.X.slot c v}
    {m : HZ} {hm : Den m} {l : L.OK}
    (hz : Deflected hg hw z) :
    Resonant l hm hg hw z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  unfold Resonant
  have map := l.shift_goes hm
  rw [map_add, map.map_up, map.map_up]
  exact ⟨_, ((map.map c g).cycles 0 ⟨a, ha⟩).property,
    _, ((map.map c w).cycles 0 ⟨b, hb⟩).property, rfl⟩

variable [ContactMarginal K] [PrimeDistribution K]
  {p : ℕ} [Fact p.Prime] {rot : Rotor K p J}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}

local notation "rad" => rot.radar R S
local notation "track" => d.sortie I rad x y e h
local notation "digit" => B.digit T U W R I

theorem send (echo : EchoAPI) (rated : Rated rad ℓ)
    (d0 : d.Valid) (di : ∞ₚ ∈ d.S) (db : D.b = d.b)
    (bat : Battery A R ℓ S I) (pe : B.Performing T U W R bat.a.toShines)
    (ok : (track).OK rad A)
    {s : J → play (d.horizon x)} {t : J → play (d.horizon y)}
    (hs : ∀ j, d.Covered x (s j) (gx j))
    (ht : ∀ j, d.Covered y (t j) (gy j))
    (defl : ∀ i, Deflected ok.gPay ok.wPay
      (discrepancy ((bat.fleet.roll rot).move x y (track).E ((track).fee S) i) ok.aPay ok.bPay
        (digit _ (track).a (s i)) (fun j => digit _ (track).b (t j)))) :
    ∀ᶠ ω in U.env, ∀ i, ∀ᶠ σ in T.env, let n := U.idx ω
      Peel.Wet rad D dye d.v x y n h e (dg n)
        (d.pour D T U I x gx ω i σ) (d.pour D T U I y gy ω i σ) := by
  apply rain_of_reception (B := B) (W := W) d0 di db
  intro _ i
  exact (echo.hear bat.a.toShines rated bat.lease ok Den.one
    (cover_rep (hs i) pe ok.aTab) (fun j => cover_rep (ht j) pe ok.bTab) i).mp
    (deflected_shift (defl i))

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait

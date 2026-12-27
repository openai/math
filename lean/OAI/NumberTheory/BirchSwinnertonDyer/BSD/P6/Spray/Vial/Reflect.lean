module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Collect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Diff

/-!
# The augmented differential on an elliptic curve
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial

open Common Plate Hodge Trickle
open _root_.CategoryTheory CategoryTheory
open scoped Analytic
open Modular.Geo

variable {p : Nat.Primes} {E : EC ℚ}

@[expose] public def stream (b : ℚ →+* ℂ) (a : Stem E p) : Stack p b E.qp :=
  fun n => E.port b _ (Bur.r p n ∘ a)

public lemma flows_stream (b : ℚ →+* ℂ) (a : Stem E p) :
    Flows (stream b a) := by
  intro n
  exact (E.bCoeff_port b _ _).trans (congrArg _ (funext fun i =>
    DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n _ (Nat.le_succ n)) (a i)))

namespace Bur

section Nibble

variable {k : Type} [Field k] [CharZero k] {B : Vista k} {a : Stem E p} {n : ℕ}

/-- If the nibble on the multiplication canopy hears the port of a,
its value on a step by the peg u is the bracket [u,a]. -/
private lemma value {T}
    (h : (E.leafCanopy B (p.val ^ n)).Hears T
      (E.port (B.emb.comp (algebraMap ℚ k)) _ (r p n ∘ a)))
    (y z) (u : Stem E p) (step : z - y = peg E (B.emb.comp (algebraMap ℚ k)) n u) {e} :
    T.val y z e = r p n (bracket E u a) := by
  rw [bracket_skew, map_neg]
  rw [← neg_eq_iff_eq_neg]
  exact E.mast_read h y z u step

private lemma ear_step_bc
    (i : ℚ →+* k) (t : B.Turn) (x : E.pt (B.emb.comp i))
    (h : Under (X := E.qp.bc i) t x)
    (u : Stem E p) (y) (hy : p.val ^ n • y = x)
    (step : slide E (B.emb.comp i) t.ring y - y = peg E (B.emb.comp i) n u) :
    ear (X := E.qp.bc i) B t x (E.port _ _ (r p n ∘ a)) =
      r p n (bracket E u a) := by
  obtain rfl := Subsingleton.elim i (algebraMap ℚ k)
  obtain ⟨T, hT⟩ := E.exists_mast_hears B _ (r p n ∘ a)
  exact (ear_hears h hT (y := y) hy).trans (value hT _ _ u step)

end Nibble

variable (w : Bur E p)

section Tray

variable (σ : Disk p →+* ℂ)

private def vid : Vista ℚ_[p] where
  emb := σ.comp (root p)
  inc := (σ.comp (const p)).comp (algebraMap (Ω p) (Cp p))
  comp := by
    have e : (algebraMap (Ω p) (Cp p)).comp (algebraMap ℚ_[p] _) = q p :=
      (IsScalarTower.algebraMap_eq ..).symm
    rw [RingHom.comp_assoc, e]
    rfl

variable {w} {n : ℕ} {S : Type} [CommRing S] {j : ℚ_[p] →+* S}

local notation "P" => E.leafCanopy (vid σ) (p.val ^ n)

private lemma at_tray (t : Tray w n j) : At (P).p w.spiral t.r t.y :=
  ⟨t.compat, t.on⟩

private def of_at {ρ : Disk p →+* S} {y : (P).Y.space.pt j}
    (h : At (P).p w.spiral ρ y) : Tray w n j :=
  ⟨ρ,h.over,y,h.eqn⟩

private abbrev by_color (F : w.Color n) : Func (P).p w.spiral :=
  fun {_} _ _ {_} _ h => F.get (of_at σ h)

private lemma by_natural (F : w.Color n) : Natural (by_color σ F) := by
  intro _ _ _ _ g _ _ _ _ _ _ h h' e hρ hy
  have eq : (of_at σ h).map g e = of_at σ h' := Tray.ext hρ hy
  have e := F.nat (of_at σ h) g e
  rw [eq] at e
  exact congrArg Units.val e.symm

private lemma faucet (inj : Function.Injective σ) (h : Colorless σ) : w.Faucet σ where
  injective := inj
  plenty _ _ t s := h.plenty t s
  tray n := tray w n σ
  falls n F hc := by
    obtain ⟨v,hv⟩ := scalar (E.leafCanopy (vid σ) (p.val ^ n)) (x := w.spiral) inj rfl
      (by_color σ F) (by_natural σ F)
      (fun _ _ ht hs => hc _ (of_at σ ht) (of_at σ hs) rfl rfl)
    exact ⟨v, fun t => Units.ext (hv t.r t.y (at_tray σ t))⟩

private def color_of (F : Func (P).p w.spiral) (h : Natural F) : w.Color n where
  get t := F t.r t.y (at_tray σ t)
  nat _ g e := Units.ext (h g e rfl rfl).symm

private lemma has_color (inj : Function.Injective σ) (h : Colorless σ) (a : Stem E p) :
    ∃ F : w.Color n, ∀ i (t : Tray w n i), t.r = σ → ∀ u,
      ((F.ratio u).get t).val = ZMod.stdAddChar (r p n (bracket E u a)) := by
  obtain ⟨T, hT⟩ := E.exists_mast_hears (vid σ) _ (r p n ∘ a)
  obtain ⟨F, _, nat, _, hF⟩ := exists_pitch P T w.spiral (q p) (σ.comp (const p)) rfl
    (const p) rfl ⟨σ, inj, rfl⟩
  refine ⟨color_of σ F nat, fun i t ht u => ?_⟩
  obtain rfl : i = (vid σ).emb := by rw [← t.compat, ht]; rfl
  have r := hF t.r (by rw [ht]) _ _ (at_tray σ t) (at_tray σ (t.slide u))
  rw [value hT _ _ u (h.peg t ht u)] at r
  refine (Units.val_div_eq_div_val ..).trans ((div_eq_iff (Units.ne_zero _)).mpr r)

private lemma has_palette (inj : Function.Injective σ) (h : Colorless σ) :
    Nonempty w.Palette :=
  (faucet σ inj h).palette h (fun _ _ => has_color σ inj h _)

end Tray

variable {B : Vista ℚ} {i : ℚ →+* Cp p}

private lemma key (s : Intake B i) (h : Colorless s.ρ) (l : w.Palette) (a : Stem E p)
    (x : E.pt i) (n : ℕ) :
    s.socket.Key (Y := E.qp) (w.arc (nozzle i) x) (stream B.emb a n) (l.v a n) := by
  intro t ht z hz
  obtain ⟨b⟩ := beam w n h t.ring ht
  obtain ⟨y,hy,d⟩ := b.lands (nozzle i) B.emb x
  have e : ear (X := E.qp) B t (s.socket.spot (w.arc (nozzle i) x)) (stream B.emb a n) =
      r p n (bracket E b.u a) :=
    ear_step_bc (.id ℚ) t _ (s.socket.under (Y := E.qp) ht _) _ y hy d
  rw [e]
  exact b.all ht l a z hz

end Bur

/-- Augmentation of a class on the elliptic curve agrees with its period shadow. -/
public theorem tap_stream {B : Vista ℚ} {i : ℚ →+* Cp p}
    (s : Intake B i) (h : Bur.Colorless s.ρ) (a : Stem E p)
    (x : E.pt i) (u) :
    s.tap (stream B.emb a) x u =
      shadow E (base p) (j E _ a) * line E x u := by
  obtain ⟨w⟩ := exists_bur E p
  obtain ⟨l⟩ := Bur.has_palette (w := w) s.ρ s.inj h
  let γ : E.space.pt (nozzle i) := w.arc (nozzle i) x
  have hz : Trickle.bead γ 0 = x := by
    change slide E i (pearl 0).toRingHom γ = x
    rw [pearl, _root_.dite_eq_left (by simp)]
    exact w.arc_zero _ x
  refine w.intercept x l a _ (speed γ hz) (w.arc_speed x dualJet ?_ (nozzle i) _ rfl) ?_ u
  · exact fun _ => TrivSqZeroExt.ext (pearl_zero _) rfl
  · refine (s.tap_tendsto E.qp_dim (flows_stream _ _) γ hz (l.v a)
      (w.key s h l a x)).congr (fun n => ?_)
    rw [Function.comp_apply, sipD, pearl_zero, l.vat_zero, div_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial

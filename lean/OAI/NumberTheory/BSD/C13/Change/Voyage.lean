module

public import OAI.NumberTheory.BSD.C13.Change.Dance
public import OAI.NumberTheory.BSD.C14.Dual.Basic
import OAI.NumberTheory.BSD.Cat.Form.Pole
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.C03.Strict

/-!
# Voyage with cheap return

The sequence of matching moves to changed centers, followed by **one**
inexpensive move back. Uniformity used for vertical placements. Also
bookkeeping for changing back to the raw slot model on the way home.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual

namespace OAI.NumberTheory.BSD.C13.Dance

variable {J : Scope} {S : Split J} {A : AC} [A.Tensor] (D : Dance S A)

/-- Voyage outward to the changed center, returning by a route with
controlled cost given an estimate on the dancer's energy. -/
structure Voyage (U V L : Width) (K ε : ℝ) where
  out (n : ℕ) : D.Shift U V
  follow (F : D.Index) {x} (h : D.Compatible F x) :
    Follows (fun n => ((out n).wave F).gen) (x U) (x V)
  back : D.Shift V U
  mass (F : D.Index) : (D.obj F V).mass = (D.obj F U).mass
  paid (F : D.Index) {ν : ℝ} (hn : 0 ≤ ν) (h : D.charge F L ≤ K * ν) :
    (D.obj F V).Paid (D.obj F U) (back.wave F).gen.hom ((D.obj F V).rank * (ε * ν))

variable {D} {U V L : Width} {K ε : ℝ}

theorem Ready.voyage (h : D.Ready) {a p} (ha : S.Positive a) (hp : S.Centers p)
    (K : ℝ) (hε : 0 < ε) :
    Nonempty (D.Voyage (S.diag a) (S.center a p) (Track.budget S a p) K ε) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (K / (4 * ε)))
  have nz : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left ..) hn
  have hi : K ≤ (4 * n) * ε := by
    rw [mul_comm 4, mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt (le_max_right ..) hn)).le
  obtain ⟨out, ho⟩ := h.forward ha hp
  obtain ⟨back, hb⟩ := h.back ha hp n (by exact_mod_cast nz)
  exact ⟨{
    out, back
    follow := fun F _ hx => ho F hx
    mass := fun F => by
      simpa only [add_zero] using
        (h.mass_center F ha hp .zero).trans (h.mass F ha .zero).symm
    paid := fun F ν hv hc => by
      refine (hb F).mono (mul_le_mul_of_nonneg_left ?_ (AC.Bundle.rank_nonneg _))
      rw [map_rat_smul, Rat.smul_def, Rat.cast_inv, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      rw [inv_mul_le_iff₀ (by positivity), ← mul_assoc]
      exact hc.trans (mul_le_mul_of_nonneg_right hi hv)
  }⟩

namespace Voyage

variable (t : D.Voyage U V L K ε) (F : D.Index)
    {B C : A.Bundle} (e : D.obj F U ≅ᵦ B)

def home (t : D.Voyage U V L K ε) (F : D.Index) (e : D.obj F U ≅ᵦ B) :
    PWave (D.obj F V) B :=
  (t.back.wave F).trans (.ofIso e)

/-- Raw → center → raw. -/
def round (t : D.Voyage U V L K ε) (F : D.Index) (e : D.obj F U ≅ᵦ B) (n : ℕ) :
    PWave B B :=
  ((PWave.ofIso e).symm.trans ((t.out n).wave F)).trans (t.home F e)

/-- Placement on a compatible packet at the changed center. -/
def payload (X : (D.obj F V).DCut) : B.DCut :=
  (t.home F e).gen.hom.dcomap X

theorem payload_follow {x} (h : D.Compatible F x)
    {Y : B.DCut} (hY : e.fiber.hom.dcomap (toDual (x U)) = Y) :
    Follows (fun n => (t.round F e n).gen) (ofDual Y)
      (ofDual (t.payload F e (toDual (x V)))) :=
  ((follows_const e.fiber hY).symm.trans (t.follow F h)).trans (follows_const _ rfl)

variable (G : D.Index) (e' : D.obj G U ≅ᵦ C)
    {P : A.Point} {f} {a : P.obj B ⟶ₒ P.obj C}
    (h : D.Flow F G P f)
    (he : Sq (P.mapIso e).hom (P.mapIso e').hom (f U) a)

include h he in
theorem home_sq :
    Sq ((t.home F e).map P).hom ((t.home G e').map P).hom (f V) a :=
  (t.back.sq h).vert he

include h he in
theorem round_sq (n : ℕ) :
    Sq ((t.round F e n).map P).hom ((t.round G e' n).map P).hom a a :=
  (he.vinv.vert ((t.out n).sq h)).vert (t.home_sq F e G e' h he)

include t e in
theorem mass_eq : (D.obj F V).mass = B.mass :=
  (t.mass F).trans e.mass_eq

variable {ν : ℝ} (hn : 0 ≤ ν) (hf : D.charge F L ≤ K * ν)
include hn hf

theorem forward_paid :
    (D.obj F V).Paid B (t.home F e).gen.hom (B.rank * (ε * ν)) := by
  have eq : (D.obj F V).rank = B.rank := (t.home F e).gen.vol_eq
  simpa only [eq, zero_add] using! e.hom.integral.paid.comp (t.paid F hn hf)

theorem return_paid :
    B.Paid (D.obj F V) (t.home F e).gen.symm.hom (B.rank * (ε * ν)) := by
  simpa only [t.mass_eq F e, sub_self, add_zero] using (t.forward_paid F e hn hf).symm

theorem payload_good {X} (hX : (D.obj F V).DGood X) :
    B.DGood (t.payload F e X) :=
  (t.forward_paid F e hn hf).good_map hX

theorem payload_fee (X) :
    B.fee (t.payload F e X) ≤ (D.obj F V).fee X + B.rank * (ε * ν) := by
  have b := (t.forward_paid F e hn hf).price_le_map_of_injective
    (t.home F e).gen.injective (ofDual X)
  change _ ≤ B.price (ofDual (t.payload F e X)) + _ at b
  rw [AC.Bundle.fee, AC.Bundle.fee, t.mass_eq F e]
  exact sub_le_iff_le_add.mpr (by linarith only [b])

end Voyage
end OAI.NumberTheory.BSD.C13.Dance

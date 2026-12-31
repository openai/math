module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Serial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Poster
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Poster preparation on a single side

Having a luminous binder, lens, etc., we can dress a sonar and an
assignment of homes as a poster for wages given by any sound payment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG Stitch Glyph
open Laureate Galley Supply

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma fair_of_sound {d : Dial} {fee : W →ₗ[ℝ] (d.C.Obj → ℝ)}
    (h : Bill.Sound (d.price I) fee) (w) : Stitch.Fair d (fee w) := by
  obtain ⟨c, b⟩ := h.bound
  refine ⟨h.charge w, max 0 (c * ‖w‖), le_max_left .., fun v =>
    (b w v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) ?_)⟩
  exact (d.price I).mass_nonneg v

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L} {c : Cup r}
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

variable {H : Glyph.Form c} {d : ℕ}

def showcard (b : Glyph.Binder H) (a : Fonts c) (l : Lyre p c)
    (s : Stroke S) (plain : H.cat.Obj → Prop)
    (home : ℚ → Set r.o.D.Obj)
    (sonar : Sonar d (pin r.o a.N).toDial)
    (fee : W →ₗ[ℝ] (r.o.D.Obj → ℝ))
    (chalk : Bill.Index → W →ₗ[ℝ] (c.C.Obj → ℝ)) :
    Poster W d (b.cast a l s plain) :=
  ⟨sonar, ⟨fee, home⟩, fee, chalk⟩

variable
  {b : Glyph.Binder H} {a : Fonts c} {l : Lyre p c}
  {s : Stroke S} {plain : H.cat.Obj → Prop}

theorem card_finale
    (hb : b.Luminous a l s)
    (turn : Turnkey p s)
    (quarry : Arch.Quarry x)
    (i : Poster W d (b.cast a l s plain)) :
    i.Finale (fun f _ => a.mate l s hb.tuned f) := by
  intro f _
  refine ⟨hb.rect _, hb.armed _ quarry, hb.pair _ turn,
    1, one_pos, fun q h _ k hk hq => ?_⟩
  rw [one_mul]
  exact hb.audit _ hk.le h hq

theorem billboard [Probe.PricingAPI]
    (grid : Grid)
    (plain : H.cat.Obj → Prop)
    (home : ℚ → Set r.o.D.Obj)
    (hb : b.Luminous a l s)
    (lens : LensLaw grid a.C)
    (integral : a.N.price.IsIntegral)
    {sonar : Sonar grid.d (pin r.o a.N).toDial}
    (report : (pin r.o a.N).berth.Reporting sonar)
    {fee : W →ₗ[ℝ] (r.o.D.Obj → ℝ)}
    (paid : Bill.Sound (r.o.price (fun _ => I)) fee) :
    ∃ chalk, let i := showcard b a l s plain home sonar fee chalk
      i.OK grid ∧ Copies c fee chalk := by
  obtain ⟨chalk, copies, f⟩ := hb.extend paid
  exact ⟨chalk, ⟨hb.bright plain, hb.light lens plain, f plain, fun _ => rfl,
    fair_of_sound paid, integral, report⟩, copies⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

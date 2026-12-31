module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Earning
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Refit

/-!
# Relief at a single badge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

lemma leg_levelMotion (M : Machine I) (i : I) (base : Grade) (mask) (v w : Vtx n) (g : Edge v w) :
    leg (levelMotion M n i) base mask v w g = Ent.id _ _ _ := by
  unfold leg Hop.walk
  simp only [levelMotion]
  rw [Ent.id, Ent.ofEq, Car.regrade_regrade]
  rfl

variable [Serre.Available.{0}] [AddCommGroup D] {o : Office M D}
    {s : Station I} {h : Heading D ι} {B : Kite.Provider M}

theorem fare_of_separates (ward : Ward s o.duo h B) {d : Fin n → D}
    (sep : o.Separates s s.Open h d) {x b}
    (live : ∀ v, h.live x (b + wane d v)) (k) :
    Fare o s (fun _ => x) (fun v => b + wane d v) (levelMotion M n) k := by
  intro base m A badge
  let yaw v := b + wane d v
  let g := Payroll.Meter.long (fun v => o.duo.hi (yaw v)) (fun v => o.duo.lo (yaw v)) k
  have wh := ward.rates.white (ward.rates.zone (live ⊥))
  let r i := Office.file M i (A ⊥ i)
  obtain ⟨L,hL,hO,iso⟩ := g.franchise ward.toAnchor wh (badge.worn ⊥)
    (badge.auth ward.toAnchor.wealth ⊥ wh)
  have tiny : Small s o.lamp m (fun i => g.signed i (A ⊥ i) (r i)) := by
    exact ((Payroll.sift s o.lamp m).isZero_of_seam ⟨iso.some.symm⟩).mp
      (((Payroll.sift s o.lamp m).isZero_obj _).mpr (sep.sep live _ _ hL hO k))
  apply Tendsto.congr' _ tiny
  filter_upwards [badge.anchored] with i hi
  let y := pod o (levelMotion M n i) (base i) yaw
  let t := seat (levelMotion M n i) (base i) ⊥
  let l := o.lamp i
  let z : Arena l.C n := {
    obj _ := l.eval (M.V i (A ⊥ i))
    edge _ _ _ := aid _
    hi v := (o.duo.hi (yaw v)).signed i (A ⊥ i) (r i)
    lo v := (o.duo.lo (yaw v)).signed i (A ⊥ i) (r i) }
  let u : Posture t (deg (A ⊥ i)) (tUnit _) := ⟨hi ⊥,.refl _⟩
  let iso := u.iso (M.R i)
  let via := l.eval.iso (iso.symm.trans (tRUnit (M.V i (A ⊥ i))))
  have cut (P : Plate o.lamp) :
      via.hom.push (P.atom i t (Office.file M i (word t))) = P.signed i (A ⊥ i) (r i) := by
    have h : word t = A ⊥ i := by
      change undeg (_ + _) = _
      rw [← hi]
      simp
    rw [h,P.atom_posture (ward.full i).bright u]
    change (l.eval.map (iso.inv ≫ₐ (tRUnit _).hom)).push ((l.eval.map iso.hom).push _) = _
    erw [← Mor.seq_push, ← AF.map_seq, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]
    exact (ward.full i).bright.wr_unit _
  let c : y.Refit z := {
    via _ := via
    high _ := cut _
    low _ := cut _
    edge v w g := by
      change l.eye.map (leg (levelMotion M n i) (base i) (o.mask i) v w g).eval ≫ₐ _ = via.hom ≫ₐ aid _
      rw [leg_levelMotion, Ent.eval_id, Bench.Eye.map_aid, Mor.seq_aid, Mor.aid_seq] }
  exact congrArg (· / s.unit m i) (l.film.iso (c.transport k).1.some).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

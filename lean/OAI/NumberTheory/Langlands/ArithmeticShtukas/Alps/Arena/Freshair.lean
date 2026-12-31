module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Slipstream
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw.Penalty
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice

/-!
# Finding blockage allowances
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter _root_.Topology LatticeModifications Place Supply PIT Seesaw
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop}
variable {I : Type} {U : UFrame I} {f : Face} {D ι : Type} {x : Rise l y I}
variable {a : Arena x t s U f D ι}

theorem room {z A B M} (ma : Mark a.old.st z A M) (mb : Mark a.old.st z B M) {Y : I → Tokens}
    (d : ∀ᶠ i in U.f, deg (A i) + deg (Y i) = deg (B i)) :
    (∀ᶠ i in U.f, A i ∪ Y i = B i) ∧ Fits a.old.st A M Y := by
  have e := d.mono fun _ => deg_cat
  refine ⟨e.mono fun _ h => h.eq, e.mono fun _ h => h.disj, ?_⟩
  filter_upwards [e,ma.marked,mb.marked] with i hi ⟨x,_⟩ ⟨y,_⟩
  exact y.before.mono (fun _ h => Finset.mem_sdiff.mpr ⟨hi.right h,fun k =>
    Finset.disjoint_left.mp hi.disj (x.1 k) h⟩) (fun _ => id)

theorem hush_move (k : a.Trail) {Y} {g : Pulse a.engine Y}
    (h : ∀ e, ∃ n, ∃ s : a.seen e n, Hushed s g) : Hushed k.seen g := by
  obtain ⟨_,_,q⟩ := h k.e
  exact q

theorem gust [U.CI] (k : a.Trail) {Y} {g : Pulse a.engine Y}
    (h : Hushed k.seen g)
    {z A M} (ma : Mark a.old.st z A M) (fit : Fits a.old.st A M Y)
    (n : ℕ) :
    ∃ ε : I → ℝ,
      Fleck a.old.st a.office.lamp M
        (fun i => n * (ε i / (a.j.factor i / a.old.st.unit M i))) ∧
      ∀ᶠ i in U.f, a.EpicCool k.seen k.spin i (ε i) (A i) (M i) (g i) := by
  obtain ⟨s,gs,e⟩ := (Sluggish.yearly (.of_forall fun j =>
    h k.spin _ _ _ ma fit _ (Front.micro_pos j))).exists_growing
  refine ⟨fun i => Front.micro (s i), ?_, e⟩
  have u : Tendsto Front.micro atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have v := (u.comp gs).const_mul (n:ℝ)
  rw [mul_zero] at v
  refine v.congr (fun i => ?_)
  change _ = a.j.factor i * _ / a.old.st.unit M i
  rw [← div_mul_eq_mul_div, mul_left_comm (a.j.factor i / _), mul_div_cancel₀]
  · rfl
  exact (div_pos (a.j.pos i) ((a.old.st.s i).unit_pos _)).ne'

theorem gust_guard [VelocityKit.{0}] (ground : a.Ground) {Y} {g : Pulse a.engine Y}
    (ok : a.paper.guard.OK U (Pulse.shot g)) :
    ∀ᶠ i in U.f, ∀ j, (a.sleeve.ink i).Legal (Pulse.car g i j) := by
  filter_upwards [ok] with i hi
  intro j
  have ink : (a.paper.ink i).Legal (Pulse.car g i j) := by
    have ik : (a.paper.ink i).Legal ((Pulse.car g i j).regrade (sub_zero _).symm) := hi j () ()
    have z := ik.regrade (sub_zero _)
    erw [Car.regrade_regrade] at z
    exact z
  obtain ⟨u,v,b⟩ := ink
  exact ⟨u,v,Yard.Dye.ok.res (D := t.dye a.v (x.dBand i) x.cabin)
    (w := Cloud.normalize (a.H i)) b (ground.paper i)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

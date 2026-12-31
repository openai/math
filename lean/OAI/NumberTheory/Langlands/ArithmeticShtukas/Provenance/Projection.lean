module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Shoot
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Path
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Roofs
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
Projection via Finale.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Rush Filter Topology

variable {E : Type} [Field E] [NumberField E] {L : Ac.{0}} [Tensor L]
variable {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I}
variable {S : Script}

variable {R : Theme I} {x : Years L R} {V : UFrame J} {b : U.Branch (Rush.stage V)}

variable {q : Film l L S}
variable {d : q.Dials} {s : ℕ → ℕ} {F : Face}
variable {T : J → Terrain l y} {W : J → ℝ}
variable [Serre.Available.{0}] {D : Depot L}

variable {γ : TempoBand (Rush.stage V)}

theorem shooting_active (h : q.Active γ d s F T W) {t}
    (ht : γ.time t) (le : t ≤ finalTempo V) :
    Shooting q V t d s F T W where
  desks := validTrio h.sunrise ht h.time le
  last := (board_fits ⟨h.sunrise,h.sunrise.nonempty,le_rfl⟩ (h.pad le_rfl)).trio
    (.inr (.inr rfl))
  still := h.rows.mono fun _ v =>
    let ⟨_,a⟩ := v
    let w := board_fits ⟨a.sunrise,a.sunrise.nonempty,le_rfl⟩ (a.pad le_rfl)
    ⟨w.2, w.age (validDocket a.sunrise) a.sunrise.nonempty le_rfl⟩
  samples := h.choir h.sunrise.nonempty le_rfl

variable {k : Shift x b (q.finalYears W)} {e : x.Buttons}
variable {i : R.Pad U} {A : R.Patch} {β : TempoBand U} {r : Face → ℝ}
variable [Theme.GrowLaw] [CableKit]

theorem projects_direct (dl : D.BasicLaw)
    (h : q.Finale β γ e d s A F T W k r) (hi : A.Fits β F F i) :
    Projects q D e d s F T W k i (q.direct D F F T W k i) (r F) := by
  have c := h.crossing h.sunrise.nonempty le_rfl
  have hr := h.ramp hi
  have le := h.le hi.in_time
  have hb := c.board hi
  have landed := hb.fits hr
  exact ⟨shooting_active h.active hr.time le, _,
    (board_fits c.right landed).trio (.inl rfl), c.air hr hb,
    _, (via_walk dl c.right landed (h.active.pad le_rfl) landed.pal.2 le).trio,
    rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

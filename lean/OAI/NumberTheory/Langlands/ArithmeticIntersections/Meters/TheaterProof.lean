module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Annual.Engagement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Season
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.BoundTheater
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rounding.StackDefault

/-!
# Trim the joint show for selection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology


open BX First _root_.Filter Real

set_option backward.isDefEq.respectTransparency.types false in
lemma boxableScope (E : Finset Nat.Primes) (i : Initial E) :
    Scope.wide E = fun _ => Boxable E := by
  funext o c
  apply propext
  refine ⟨boxable,fun h p hp => ⟨?_,h p hp⟩⟩
  obtain ⟨q,hq,pq⟩ : ∃ q ∈ E, p ≠ q := by
    by_cases eq : p = ⟨2,Nat.prime_two⟩
    · exact ⟨_,i.three,by rw [eq]; decide⟩
    · exact ⟨_,i.two,eq⟩
  have cop : Nat.Coprime p q :=
    (Nat.coprime_primes p.prop q.prop).mpr (ne_of_apply_ne id (fun e => pq (Subtype.ext e)))
  have lp : 0 < log (p : ℕ) := log_pos (by exact_mod_cast p.prop.one_lt)
  have lq : 0 < log (q : ℕ) := log_pos (by exact_mod_cast q.prop.one_lt)
  calc
    _ < c.b.h * (log (p : ℕ) + log (q : ℕ)) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ lq) c.b.h_pos
    _ ≤ _ := by
      apply ge_of_tendsto c.W.tends
      apply Eventually.of_forall
      intro n
      rw [le_div_iff₀ (by positivity)]
      have a := Nat.le_of_dvd (c.W.L n).pos ((cop.pow ..).mul_dvd_of_dvd_of_dvd (h p hp n) (h q hq n))
      have pos : 0 < ((p:ℕ):ℝ) := by exact_mod_cast p.prop.pos
      have qo : 0 < ((q:ℕ):ℝ) := by exact_mod_cast q.prop.pos

      calc
        _ = (n.factorial * c.b.h)*(log (p : ℕ) + log (q : ℕ)) := by ring
        _ ≤ c.b.q n * (log (p : ℕ) + log (q : ℕ)) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (add_nonneg lp.le lq.le)
        _ ≤ _ := by
          rw [mul_add, ← log_pow, ← log_pow, ← log_mul (by positivity) (by positivity)]
          exact log_le_log (by positivity) (by exact_mod_cast a)

section
variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

open BX Selection

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {u : Basis}

namespace Gala

variable (s : Story.Schedule) (T : PlaceTower)

def roll (h : g.d.U = u.U) (d : DialWeight u.single) :
    Roll g.A T s.C u (fun _ => Boxable E) :=
  ⟨ord s T h, phys T h d⟩

lemma Show.rolls {h : g.d.U = u.U} {a a'} (w : Show s T h a a') (d) :
    (roll s T h d).Valid a'.marking E := by
  refine ⟨w.ordinary, w.physical d, fun p hp => ?_⟩
  have : a'.marking ⊔ (phys T h d).marking ⊔ (roll s T h d).ordMarking ≤
      marquee s T h a' :=
    le_trans (b := banner s T h a')
      (sup_le_sup (sup_le_sup_left (le_iSup (fun d => (phys T h d).marking) d) _) le_rfl)
      (banner_le s T h a')
  exact (w.joint p hp).mono (this p)

end Gala
end

open scoped Troupe

/-- Closing step, given realization and joint motion. -/
theorem boundTheaterProof [VerticalSystem] [Troupe] : HaveBoundTheater := by
  constructor
  intro sun
  obtain ⟨s,setup⟩ := Festival.thermal
  refine ⟨s.C, fun F => zero_le_one.trans (s.nonneg F), ?_⟩
  intro B v κ ec sl cent T u _ D I wi
  obtain ⟨r,eq⟩ := bindSeason (Staff.of_valid B) I wi
  dsimp only
  rw [← eq]
  refine ⟨r.valid, ?_⟩
  intro E0 init
  obtain ⟨E,rfl⟩ : ∃ E : Finset Nat.Primes, E0 = ↑E :=
    ⟨_, init.fin.coe_toFinset.symm⟩
  have := defaultRaw
  obtain ⟨d,e,L,law,X,_,_,_,_,perf⟩ := setup.hosted r.hosts r.calibrated
    basicRecover UFrame.omega .standard u (E := E) init.two
  obtain ⟨y,size,a',w⟩ := perf.2 κ ec.large ec.size
  let g := y.gala
  have hg := w.valid

  have := Rounding.stack
  rw [boxableScope E init]
  exact ⟨g.A, hg.regular, inferInstance, g.v.m, B.preserves_push _, a', _, hg.venue.strong,
    hg.venue.trimmed, size, w.archive, w.across, w.rolls s T 1⟩

theorem theaterProof [VerticalSystem] [Troupe] : HaveTheater := by
  have := boundTheaterProof
  constructor
  intro sun
  obtain ⟨C,h,bd⟩ := HaveBoundTheater.bound
  refine ⟨C,h,?_⟩
  intro B v κ ec T u
  obtain ⟨st,cent,⟨r⟩⟩ := season B (Staff.of_valid B) T
  exact ⟨r.archive,bd B κ ec T u r.I r.prime⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.Postal

/-!
# Merging and splitting cards
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

open Combinatorics.Langlands

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} {d : DialWeight u.single}
variable {l : Look T u.U p} {t : PosReal}

open Card
variable [VerticalSystem] (v : Preview (album d T).tailor l t)

lemma join {a b w : PosReal} (h : a+b=w) {x y z} {α : Card p A}
    (hx : Postal v a x α) (hy : Postal v b y α) (hz : Postal v w z α) :
    v.dist _ (v.P.push (u.atlas.join h A) (v.P.tens x y)) z ^ 2 = t.val * 0 := by
  refine ((hx.printed.prod hy.printed).gate ?_ hz.printed.soft).score hz.printed .refl
  refine ⟨_,(counts u).reps_join h A,?_⟩
  filter_upwards [((sky_n _ p).mono_left l.sky).eventually ((counts u).adds h)] with j hj
  refine ⟨⟨RateSlots.join hj A,trivial⟩,fun _ => congrFun ((counts u).j_eq hj A) _,fun _ => ?_⟩
  exact echo_sum_pull (α j) (fun _ => RateSlots.join hj A) (RateSlots.wire hj)
    (fun _ _ _ => by rw [RateSlots.join_apply,Equiv.symm_apply_apply]; rfl)
    (fun _ _ _ => by rw [RateSlots.join_apply,Equiv.symm_apply_apply]; rfl)

variable {D D' : ALab finiteKit} {U V : DShell p D}
variable [PeriodAPI] [PacketAPI] [Digit.RowAPI]


def Match (u : Basis) (α : Card p D.lab) (U : DShell p D) :=
  ∀ᶠ j in sky u.U p, Button.Raw 1 1 j.m U (α j)

variable {α β : Card p D.lab} [PPower p D]

omit [Digit.RowAPI] in
lemma Match.curved (h : Match u α U) (k : Match u β V) (l : Look T u.U p) :
    Curved l.f α β ((physical p D).dSq U V) := by
  unfold Curved
  apply l.sky
  filter_upwards [h,k] with j hj kj
  exact ⟨by simpa using hj.trace.curve zero_lt_one zero_lt_one kj.trace,
    by rw [(physical p D).dSq_comm]; simpa using kj.trace.curve zero_lt_one zero_lt_one hj.trace⟩

lemma match_sample (hu : IsShell U) :
    Match u (sample ⟨D,U⟩) U :=
  (pose_raw u hu).mono fun j h => by simpa [sample] using h none

lemma Match.eq (h : Match u β U) (hu : IsShell U) (l : Look T u.U p) :
    Curved l.f (sample ⟨D,U⟩) β 0 :=
  (physical p D).dSq_self hu ▸ (match_sample hu).curved h l

lemma match_direct [PPower p D'] {W : DShell p D'} (hu : IsShell U) (hw : IsShell W) :
    Match u ((sample ⟨D,U⟩).pair (sample ⟨D',W⟩))
      (D := D.prod D') (Digit.direct U W) :=
  ((match_sample hu).and (match_sample hw)).mono fun _ h => h.1.direct h.2

lemma match_project [PPower p D'] (hu : IsShell U) (f : D ≃+ D') :
    Match u ((sample ⟨D,U⟩).push (isoGate f)) (Digit.project (f : D →+ D') U) :=
  (match_sample hu).mono fun _ h => h.project _

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

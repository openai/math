module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Aria
public import OAI.NumberTheory.Langlands.BlochKato.TP.PackingRank

/-!
# Count the audience (upper length bound)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function Tower
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {T : Finset ℕ} {x y z : ℕ}
variable {c d : Paint K} {C : Set (Paint K)} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "X" => S.spools.warp p
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
local notation:max "Σ₀" M:arg => LiftChain.cycles M 0
variable (g : Gleam p (S.spools.warp p) (tack K)) {r s : Light p}
variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)
variable {m : ℕ} {a b : ℝ} {I J : Gap p}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0

/-- Two-axis seat, the finite pane slot. -/
def seat (x y d m) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
  duo (g.clock m) (C := {τ x a, τ y b}) (d := d) x y
    ((F m).seen_of_mem _ ha (by simp))
    ((F m).seen_of_mem _ hb (by simp))

def headcount (x y d) (ha : 0 ≤ a) (hb : 0 ≤ b) (I J) :=
  S.E.rk ((seat g x y d 1 ha hb).mask I J)

def attendance (x y d) :=
  headcount g x y d zero_le_one zero_le_one

def mic (d r s m I J) :=
  (rest g plan d r s).f m ∘ₗ (score (g.clock m) plan d).mask I J

namespace Forum
variable (w : Forum S)
include w

lemma seating (ne : x ≠ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (d m) :
    S.E.length (((F m).slot {τ x a, τ y b} d).cycles 0) ≠ ⊤ :=
  w.fin ((Stem.leaf_one (.second ne hb)).full_timer ha) _ _

lemma bi (ne : x ≠ y) : Cell.Bi (attendance g x y d) :=
  Cell.masks_bi _ _ (seat g _ _ _ _ zero_le_one zero_le_one).comm
    (w.seating ne zero_le_one zero_le_one _ _)


lemma scale (ne : x ≠ y) (f : Float S {x,y} d)
    (rf : Light.Fast r a) (sf : Light.Fast s b) :
    S.E.rk (mic g plan d r s m I J) = m * S.E.rk (mic g plan d r s 1 I J) := by
  let i := pitch g plan d I.zone.ind
  let j := pitch g plan.flip d J.zone.ind
  refine Hom.rk_double _ _ (i*j) (w.couple g plan ne f rf sf.ne).flat
    (w.couple_fin g plan ne f rf sf 1) ?_ ?_ ?_ m
  · exact IsIdempotentElem.mul_of_commute (beat ..)
      (IsIdempotentElem.map I.zone.ind_mul_self (pitch ..))
      (IsIdempotentElem.map J.zone.ind_mul_self (pitch ..))
  · exact Commute.mul_left ((Commute.all ..).map _) (beat ..).symm
  · exact Commute.mul_left (beat ..) ((Commute.all ..).map _)


private lemma upper_one (ne : x ≠ y) (f : Float S {x,y} d)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cx : Clears 1 a r I) (cy : Clears 1 b s J) :
    S.E.rk (mic g plan d r s 1 I J) ≤ headcount g x y d ha hb I J := by
  have W := w.weave (p := p) 1
  have tn := W.twin (p := p) ne
  let edge := ((tn.pay hb).edge (d := d) plan)
  let piece := Γ ((F 1).capEval [τ x] {τ y b} d _ ha)
  let e := piece ∘ₗ Γ edge.map
  let mark := (seat g x y d 1 ha hb).mask I J
  have ym : (F 1).CapSeen (τ y) [τ x] {τ y b} d :=
    fun _ _ => (F 1).seen_of_mem _ hb (mem_panes.mpr (.inl rfl))
  have xm : (F 1).CapSeen (τ x) [τ x] {τ y b} d := (F 1).capSeen_of_mem (by simp)
  have fin := w.seating (p := p) ne ha hb d 1
  refine le_trans (S.E.rk_le_ker_target ?_ fin) (S.E.rk_comp_le_left mark e fin)
  intro v hv
  let M := (score (g.clock 1) plan d).mask I J
  have quiet : e (M v) = 0 := by
    have u := duet_link (g.clock 1) plan.seen plan.flip.seen xm ym edge
    have z := duet_eval (g.clock 1) xm ym ha
    exact (congrArg piece (u.mask I J v)).trans ((z.mask I J _).trans hv)

  rw [mic, LinearMap.comp_apply, rest_zero]
  have twice := tn.upper (g.clock 1) plan (w.dust 1) ha hb
    (W.van ne plan (f.sub (Leaf.second ne hb).inside)) cx cy _ quiet
  simpa only [M, ← Module.End.mul_apply, Duo.mask_idem] using twice

lemma upper (ne : x ≠ y) (f : Float S {x,y} d)
    {u v} (rf : Light.Fast r u) (sf : Light.Fast s v)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cx : Clears 1 a r I) (cy : Clears 1 b s J) :
    S.E.rk (mic g plan d r s m I J) ≤ m * headcount g x y d ha hb I J := by
  rw [w.scale g plan ne f rf sf]
  exact mul_le_mul_of_nonneg_left (w.upper_one g plan ne f ha hb cx cy) (Nat.cast_nonneg m)


lemma shield (seen : (F 1).CapSeen (τ x) L C d)
    (rn : ∀ v, Light.red r v ≠ 0) (ha : 0 ≤ a)
    (q : ∀ v ∈ I.zone, a ≤ v.h * tv (Light.red r v)) (z) :
    ((F 1).capRes L (Set.subset_insert (τ x a) C) d).f
      (lamp (g.clock 1) x seen (I.zone.ind * r) z) = 0 :=
  ((g.clock 1).speed x).red_send seen rn
    (by simpa using w.dust (p:=p) 1 L C d) I.zone ha q z

end Forum

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafAlbum

/-!
# Ordinary sample tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Ordinary

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {D : o.replica} {U V : OShell p (fun n => D.seq n)}

open First

variable [VerticalSystem] [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow]
variable {l : Look T o.U p} {t : PosReal} {w : Preview (album o T sch E).tailor l t}

section
variable [∀ n, PPower p (D.seq n)]

lemma compare (hp : p ∈ E) (hu : (o.digit p D).valid U) (hv : (o.digit p D).valid V)
    {x α} (h : w.Printed x α) (k : Leaf V α) :
    w.dist D.obj.lab (w.P.sample ⟨D,U⟩) x ^ 2 = t.val * (o.digit p D).dSq U V :=
  (funded.reader hp w ⟨D,U⟩).score h
    (((leaf hu).meter hu hv k |>.spacing le_rfl (soft _) h.soft).mono l.sky)

lemma matchLeaf (hp : p ∈ E) (hu : (o.digit p D).valid U)
    {x α} (h : w.Printed x α) (k : Leaf U α) :
    w.dist D.obj.lab (w.P.sample ⟨D,U⟩) x ^ 2 = t.val * 0 := by
  rw [compare hp hu hu h k,(o.digit p D).dSq_self hu]

lemma print (hp : p ∈ E) (hu : (o.digit p D).valid U) (hv : (o.digit p D).valid V)
    {α} (k : Leaf V α) (ha : Soft o.U α) (e : (o.digit p D).dSq U V = 0) :
    w.Printed (w.P.sample ⟨D,U⟩) α := by
  apply (funded.reader hp w ⟨D,U⟩).like ha
  rw [← e]
  exact (((leaf hu).meter hu hv k).spacing le_rfl (soft _) ha).mono l.sky


lemma printGate (hp : p ∈ E) (hu : (o.digit p D).valid U) (K : o.replica)
    [∀ n, PPower p (K.seq n)]
    (f : ∀ n, D.seq n →+ K.seq n) (e : Gate D.obj.lab K.obj.lab)
    (hr : D.obj.lab.Reps K.obj.lab e (fun i => f i))
    (hb : ∀ᶠ i in o.U.f, Function.Bijective (f i)) :
    ∃ α, w.Printed (w.P.push e (w.P.sample ⟨D,U⟩)) α ∧
      Leaf (D := K) (fun n => Digit.project (f n) (U n)) α := by
  classical
  let g n h := AddEquiv.ofBijective (f n) h
  let α : Photo p K.obj.lab := fun j s =>
    if h : Function.Bijective (f j.n) then
      pull (fun _ => (g j.n h).toEquiv.symm) (fold ⟨D,U⟩ j s)
    else j.ear.r.heat 0
  have hg := (sky_n o.U p).eventually hb
  refine ⟨α, (funded.reader hp w ⟨D,U⟩).gate ⟨_, hr, ?_⟩ ?_, ?_⟩
  · apply l.sky
    filter_upwards [hg] with j hj
    refine ⟨⟨(g j.n hj).toEquiv,trivial⟩,fun _ => rfl,fun s => ?_⟩
    simp only [α,dite_eq_left hj]
    funext k
    change ((fold ⟨D,U⟩ j s k).pull (g j.n hj).toEquiv.symm).pull (g j.n hj).toEquiv = _
    rw [← State.pull_comp, Equiv.symm_comp_self, State.pull_id]; rfl
  · filter_upwards [hg,soft (p := p) ⟨D,U⟩] with j hj kj s
    simp only [α,dite_eq_left hj]
    exact (kj s).pull _

  · filter_upwards [hg,raw hu] with j hj kj s
    simp only [α,dite_eq_left hj]
    exact ((kj s).project (g j.n hj)).trace
end

variable (w)
lemma checked (hp : p ∈ E) {x y : (agenda o T sch E).T p A} {r}
    (h : Ordinary.Test _ _ x y r) :
    w.dist A (w.P.eval x) (w.P.eval y) ^ 2 = t.val * r := by
  cases h with
  | dist D hu hv => exact compare hp hu hv (funded.reader hp w _) (leaf hv)
  | direct D K hu hv =>
    have : ∀ n, PPower p ((D.prod K).seq n) := fun n => inferInstanceAs (PPower p (D.seq n × K.seq n))
    apply matchLeaf hp (D := D.prod K) (Scale.Valid.direct hu hv)
      ((funded.reader hp w ⟨D,_⟩).prod (funded.reader hp w ⟨K,_⟩))
    filter_upwards [raw hu,raw hv] with j hj kj s
    exact ((hj s).direct (kj s)).trace
  | project D K f e hr hb hu =>
    obtain ⟨_,h,k⟩ := printGate (w:=w) hp hu K f e hr hb
    exact matchLeaf hp (Scale.Valid.project hu (hb.mono fun _ hi => hi.2)) h k

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

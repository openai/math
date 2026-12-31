module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Playback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Take
import OAI.NumberTheory.Langlands.StringDiagramTactic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

variable [Abel M] [Measured M]
  {k : Kit c q.g} {ψ : AF k.p.J R.N}
  {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
  {w : TFun N D} {a : Arm i w} {b : Arm m w}
  {S : Scanner R} {n : ℕ}

open Loom

namespace Take

open CategoryTheory.Langlands

variable (T : Take ψ a b S n)

theorem frame_bare {X Y : R.C} (g : Mor X Y) :
    Edge (T.t X k.p.h) (T.t Y k.p.h)
      ((S.q n).map (g ▷ₐ tapeLeft ψ k.p.h))
      (T.frame.map g) := by
  have h := T.bare g (aid k.p.h)
  rw [AF.map_aid,AF.map_aid] at h
  exact h

theorem frame_full {X Y : R.C} (g : Mor X Y) (v : N) :
    Edge (T.u X k.p.h v) (T.u Y k.p.h v)
      ((S.q n).map ((g ▷ₐ tapeLeft ψ k.p.h) ▷ₐ c.coh v))
      (T.frame.map g ▷ₐ w v) := by
  have h := T.pure g (aid k.p.h) v
  rw [AF.map_aid,AF.map_aid] at h
  exact h

abbrev surface (T : Take ψ a b S n) (X : R.C) :=
  T.frame (X ⊗ₒ c.coh k.atom.n)

namespace Roll
variable {T} {f : Flame k ψ} (r : T.Roll f)

-- Relation and quotient in the simulating category
abbrev rel (X : R.C) :=
  bip.desc (T.frame.map (X ◁ₐ f.comb.a)) (r.e X)

def out (X : R.C) := co (r.rel X)

def press (X : R.C) : Mor (T.surface X) (r.out X) := proj (r.rel X)

theorem pres (X : R.C) : Present (r.rel X) (r.press X) :=
  present _


theorem capacity (X : R.C) :
    f.capacity S n X = len D (r.out X) :=
  ((T.frame_bare (X ◁ₐ f.comb.a)).room_eq (r.bare X)).trans (r.pres X).room_eq

variable {X Y : R.C}

theorem e_nat (g : Mor X Y) :
    r.e X ≫ₐ T.frame.map (g ▷ₐ f.comb.n) =
      T.frame.map (g ▷ₐ f.comb.z) ≫ₐ r.e Y := by
  have h := ((r.bare X).seq (T.frame_bare (g ▷ₐ f.comb.n))).eq_iff
    ((T.frame_bare (g ▷ₐ f.comb.z)).seq (r.bare Y))
  apply h.mp
  have t := congrArg (S.q n).map (f.comb.flap_nat g)
  rw [AF.map_seq,AF.map_seq] at t
  exact t

private theorem write_ex (g : Mor X Y) :
    ∃ p, r.press X ≫ₐ p = T.frame.map (g ▷ₐ f.comb.n) ≫ₐ r.press Y := by
  apply (r.pres X).desc
  · have h : X ◁ₐ f.comb.a ≫ₐ g ▷ₐ f.comb.n = g ▷ₐ f.comb.aux ≫ₐ Y ◁ₐ f.comb.a := by
      strings
    rw [← Mor.seq_assoc,← AF.map_seq,h,AF.map_seq,Mor.seq_assoc,
      (r.pres Y).left,Mor.seq_zero]
  · rw [← Mor.seq_assoc,e_nat,Mor.seq_assoc,(r.pres Y).right,Mor.seq_zero]


variable {ι : Type} (p : Fmt R.C ι)

def record : Fmt D ι :=
  ⟨r.out p.src,r.out p.tgt,fun j => (r.write_ex (p.arr j)).choose⟩

private theorem wrote (j : ι) (W : D) :
    T.frame.map (p.arr j ▷ₐ f.comb.n) ▷ₐ W ≫ₐ r.press p.tgt ▷ₐ W =
      r.press p.src ▷ₐ W ≫ₐ (r.record p).arr j ▷ₐ W := by
  have h := congrArg (tRight W).map (r.write_ex (p.arr j)).choose_spec
  rw [AF.map_seq,AF.map_seq] at h
  exact h.symm

variable [Fintype ι] (d : Dial i U V ι) (T)

/-- Runs the test on the surface before quotient. -/
private def replay :=
  d.row ((q.targets a b).post (tLeft (T.surface p.tgt)))
    (fun j => T.frame.map (p.arr j ▷ₐ c.coh k.atom.n) ▷ₐ w d.Y)

private theorem replay_edge [TensorMeasured D] [ModelAPI] :
    Edge (T.u (p.src ⊗ₒ f.comb.n) k.p.h d.Y) (T.u (p.tgt ⊗ₒ f.comb.n) k.p.h d.Y)
      ((S.q n).map (f.row d p)) (replay T p d) :=
  Dial.edge (S.q n) (T.u _ _)
    (fun h => T.act _ _ h) (T.gate f _)
    (fun j => T.frame_full (p.arr j ▷ₐ f.comb.n) _)

variable {T}


private theorem press_tensor (X : R.C) {Y Z : D} (g : Mor Y Z) :
    T.surface X ◁ₐ g ≫ₐ r.press X ▷ₐ Z = r.press X ▷ₐ Y ≫ₐ r.out X ◁ₐ g := by strings

private theorem play :
    replay T p d ≫ₐ r.press p.tgt ▷ₐ w d.Y =
      r.press p.src ▷ₐ w d.Y ≫ₐ (r.record p).pair (tensorBi D) (d.fmt (q.targets a b)) := by
  rw [d.pair]
  exact Dial.comm (fun v => r.press p.tgt ▷ₐ w v)
    (fun h => r.press_tensor p.tgt (a.cast h)) (r.press_tensor p.tgt (b.cast q.g))
    (fun j => r.wrote p j (w d.Y))

variable [TensorMeasured D] [ModelAPI]

theorem reading :
    f.reading S n d p =
      (len D).rk ((r.record p).pair (tensorBi D) (d.fmt (q.targets a b))) := by
  have tr := (T.frame_full (p.tgt ◁ₐ f.comb.a) d.Y).bonus_eq
    (r.full p.tgt d.Y) (replay_edge (f := f) T p d)
  have press (X) := (r.pres X).map₂ (tRight_rightExact (w d.Y))
  exact tr.trans ((press p.tgt).bonus_eq (press p.src).epic (r.play p d))

end Roll

include T in
theorem response [TensorMeasured D] [ModelAPI] {ι : Type} [Fintype ι]
    (f : Flame k ψ) (p : Fmt R.C ι) :
    ∃ u : Fmt D ι,
      len D u.src = f.capacity S n p.src ∧
      len D u.tgt = f.capacity S n p.tgt ∧
      ∀ d : Dial i U V ι, (len D).rk (u.pair (tensorBi D) (d.fmt (q.targets a b))) =
        f.reading S n d p := by
  obtain ⟨r⟩ := T.roll f
  exact ⟨r.record p,(r.capacity _).symm,(r.capacity _).symm,fun d => (r.reading p d).symm⟩

end Take
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

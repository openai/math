module
public import OAI.NumberTheory.HeckeWeil.G.DupBlocks
public import OAI.NumberTheory.HeckeWeil.G.Beam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# The spectator extension of a stage

Height has the obvious definition on representatives: preserved
by padding, so use the value on sufficiently large tapes.
Any finite family of points can be represented together, so
arithmetic inequalities for any finite set of places transfer.
Lower semicontinuity by even representing a countable family.
-/

namespace Dup
open Web OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ} (S : Stage ν) {A B T : S.F}

def R (v : P) (a : web S.X A) : web (S.Y v) A :=
  read fun T => S.R v (view a T)

def height (a : web S.X A) : WithTop ℝ :=
  finalVal fun T => S.h (view a T)

lemma z_height : S.h (0 : S.X A) = 0 := by simpa using S.arith (A := A) |>.anchor 0

section
variable {a : web S.X A} {x : S.X (A ▣ T)}

lemma Rep.solar (hx : Rep x a) (v) : Rep (S.R v x) (R S v a) :=
  rep_read fun U p => by
    rw [← hx.run p]
    simp [Pad.run, Pad.flow, S.R_act, S.R_ten]

lemma Rep.height (hx : Rep x a) : height S a = S.h x :=
  final_eq T fun U p => by
    rw [← hx.run p]
    simp [Pad.run, Pad.flow, S.isHeight.h_act, S.isHeight.h_ten, z_height]

end

section
variable {a : web S.X (B ▣ A)} {x : S.X (B ▣ A ▣ T)}

lemma SplitRep.solar (hx : SplitRep x a) (v) :
    SplitRep (S.R v x) (R S v a) :=
  ⟨by rw [← S.R_act]; exact hx.rep.solar S v⟩

lemma SplitRep.height (hx : SplitRep x a) : height S a = S.h x :=
  (hx.rep.height S).trans (S.isHeight.h_act ..)
end

variable [Rich S.F]

lemma solar (v) : AxialSolar (R S (A := A) v) where
  size a := by
    obtain ⟨T, x, h⟩ := one a
    rw [(h.solar S v).size, S.size_R, h.size]
  dist_le a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.solar S v).dist (i.solar S v), h.dist i]
    exact (S.solar v).dist_le ..
  shift a s := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.shift s).solar S v).eq ((h.solar S v).shift s) (S.R_shift ..)

@[implicit_reducible] def bare : Bare ν where
  F := S.F
  pos := S.pos
  X := web S.X
  Y v := web (S.Y v)
  R := R S
  solar := solar S
  R_act v g a := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.act g).solar S v).eq ((h.solar S v).act g) (S.R_act ..)
  R_ten v a z := by
    obtain ⟨T, x, h⟩ := one a
    obtain ⟨_, _, k⟩ := one z
    exact ((h.ten k).solar S v).eq ((h.solar S v).ten (k.solar S v))
      (by simp [weave, S.R_act, S.R_ten])
  R_stack v I a := by
    obtain ⟨_, _, h⟩ := many a
    exact ((st I h).solar S v).eq (st I fun i => (h i).solar S v) (S.R_stack ..)
  R_mix v I g a := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.split.mix I g).solar S v).eq ((h.split.solar S v).mix I g) (S.R_mix ..)

section
variable {a : web S.X A} {x : S.X (A ▣ T)}

lemma Rep.charge (hx : Rep x a) (v) {b : web (S.Y v) A} {z : S.Y v (A ▣ T)}
    (hz : Rep z b) : charge (R S v) a b = charge (S.R v) x z := by
  unfold AR.charge rayPair
  congr 1
  funext t
  erw [((hx.dil t).solar S v).dist hz, ((hx.dil t).solar S v).size]

lemma Rep.aug (hx : Rep x a) {s : Finset P} {z : ∀ v, S.Y v (A ▣ T)}
    {b : ∀ v, web (S.Y v) A} (hz : ∀ v ∈ s, Rep (z v) (b v)) :
    aug ν (R S) (Dup.height S) s b 0 a = aug ν S.R S.h s z 0 x := by
  simp only [AR.aug, reward, pair_zero_right, zero_add, hx.height S]
  rw [Finset.sum_congr rfl (fun v hv => congrArg (ν v * ·) (hx.charge S v (hz v hv)))]

end

omit [Rich S.F] in
lemma refs (a b : web S.X A) (s : Finset P) (c : ∀ v, web (S.Y v) A) :
    ∃ (T : S.F) (x y : S.X (A ▣ T)) (z : ∀ v, S.Y v (A ▣ T)),
      Rep x a ∧ Rep y b ∧ ∀ v ∈ s, Rep (z v) (c v) := by
  obtain ⟨T, h, k, g⟩ := ((ev a).and ((ev b).and
    (eventually_all.mpr fun v : s => ev (c v)))).exists
  exact ⟨_, _, _, fun v => view (c v) T, h, k, fun v hv => g ⟨v, hv⟩⟩

lemma arith : Arithmetic ν (R S (A := A)) (height S) where
  weights v := (S.pos v).le
  solar := solar S
  nonneg a := by
    obtain ⟨_, x, h⟩ := one a
    rw [h.height S]
    exact S.arith.nonneg x
  anchor t := ((rep_anchor (T := A) t).height S).trans (S.arith.anchor t)
  homog := by
    intro t ht a
    obtain ⟨_, x, h⟩ := one a
    erw [(h.dil t).height S, h.height S, S.arith.homog ht]
  lsc := lowerSemicontinuous_iff_isClosed_preimage.mpr (by
    intro r
    apply IsSeqClosed.isClosed
    intro a b ha hb
    obtain ⟨T, k, h⟩ := ((ev b).and (ev_seq a)).exists
    change height S b ≤ r
    rw [k.height S]
    exact (S.arith.lsc.isClosed_preimage r).mem_of_tendsto
      ((k.tendsto_iff h).mp hb)
      (.of_forall fun n => ((h n).height S).ge.trans (ha n)))
  aug_convex := by
    intro s c a b t
    obtain ⟨_, x, y, z, h, k, l⟩ := refs S a b s c
    rw [(h.chord k t).aug S l, h.aug S l, k.aug S l]
    exact S.arith.aug_convex s z x y t
  aug_submod := by
    intro s c a b
    obtain ⟨_, x, y, z, h, k, l⟩ := refs S a b s c
    erw [(h.inf k).aug S l, (h.sup k).aug S l, h.aug S l, k.aug S l]
    exact S.arith.aug_submod s z x y
  mono v := (bare S).mono v

lemma isHeight : IsHeight (bare S) (height S) where
  arith := arith S
  h_act g a := by
    obtain ⟨_, _, h⟩ := one (W := S.X) a
    erw [(h.act g).height S, h.height S, S.isHeight.h_act]
  h_ten a b := by
    obtain ⟨_, _, h⟩ := one (W := S.X) a
    obtain ⟨_, _, k⟩ := one (W := S.X) b
    erw [(h.ten k).height S, h.height S, k.height S, weave, S.isHeight.h_act, S.isHeight.h_ten]
  h_stack I a := by
    obtain ⟨_, x, h⟩ := many (W := S.X) a
    refine ((st I h).height S).trans ((S.isHeight.h_stack I x).trans ?_)
    rw [show (fun i => S.h (x i)) = (fun i => height S (a i)) from
      funext fun i => ((h i).height S).symm]
  h_mix I g a := by
    obtain ⟨_, _, h⟩ := one (W := S.X) a
    erw [(h.split.mix I g).height S, h.split.height S, S.isHeight.h_mix]

@[implicit_reducible] def stage : Stage ν where
  toBare := bare S
  h := height S
  isHeight := isHeight S

lemma R_inject (v) (x : S.X A) :
    (stage S).R v ((inject S.X) x) = (inject (S.Y v)) (S.R v x) :=
  ((rep_inject x A).solar S v).eq (rep_inject _ _) (by simp [S.R_ten, o])

lemma height_inject (x : S.X A) : (stage S).h ((inject S.X) x) = S.h x :=
  ((rep_inject x A).height S).trans (by simp [S.isHeight.h_ten, z_height, o])

end OAI.NumberTheory.HeckeWeil.G.Dup

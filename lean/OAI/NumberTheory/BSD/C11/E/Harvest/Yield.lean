module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Scene
public import OAI.NumberTheory.BSD.C11.E.Harvest.PreAmp
public import OAI.NumberTheory.BSD.C11.Mural.Grading

/-!
# Reading off arithmetic and section estimates
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Filter Topology
open scoped Matrix

namespace OAI.NumberTheory.BSD.C11.E

open Walk D

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type}

structure Scene.Grid (s : Scene C) (σ : C.KLin Kalg) : Prop where
  coherent : s.grid.Coherent
  integral : s.grid.Integral s.slate.toScript
  scal : s.grid.one.scal = σ.toScalars
  lines : s.lines.Good

structure Yield (s : Scene C) where
  m : HPlane s.ι
  Y : DPlane s.T
  f : Furrow s.X.Cut

abbrev plinth (P : Pick C ℓ) : HChart P.ι P.X.Cut :=
  chart P.S (.one ..)

def traceLaw (P : Pick C ℓ) (x : QCol P.ι) (i : P.L) : Law :=
  (plinth P).bLaw x (P.net.lo i) (P.net.hi i)

structure Level (P : Pick C ℓ) : Prop where
  lo (i) : P.D.reg (P.net.lo i)
  hi (i) : P.D.reg (P.net.hi i)
  sq (x i) : (traceLaw P x i).Sq

namespace Yield

variable {s : Scene C}

structure Sound (y : Yield s) (B : ℕ) : Prop where
  pos : 0 < B
  null : Null s.lines y.Y
  h : SoundH y.f s.h y.m
  d : SoundD y.f B (s.d y.Y)

abbrev pick (y : Yield s) : Pick C Walk.Label where
  X := s.X
  ι := s.ι
  S := s.slate
  m := y.m
  L := y.f.I
  Y := y.f.toNet.obj
  mural := y.f.toNet.mural
  color i := label (y.f.z i).2

abbrev extra (y : Yield s) (B : ℕ) : Extension y.pick where
  T := s.T
  S := s.S
  grid := s.grid
  lines := s.lines
  Y := y.Y
  B := B

lemma lo (y : Yield s) (i) : y.pick.net.lo i = y.f.lo i := y.f.lo_toNet i
lemma hi (y : Yield s) (i) : y.pick.net.hi i = y.f.hi i := y.f.hi_toNet i

lemma p (y : Yield s) (i) : y.pick.p i = y.f.p i := by
  rw [Pick.p, Net.wt, lo, hi]
  rfl

lemma law (y : Yield s) (x i) :
    traceLaw y.pick x i = s.h.cellLaw y.f.toGrading x i := by
  rw [traceLaw, lo, hi]
  rfl

namespace Sound
variable {y : Yield s} {B} (h : y.Sound B)
include h

lemma level : Level y.pick where
  lo i := by rw [lo]; exact h.h.lo i
  hi i := by rw [hi]; exact h.h.hi i
  sq x i := by rw [law]; exact h.h.sq x i

lemma sample {σ : C.KLin Kalg} (g : s.Grid σ) : (y.extra B).Good σ :=
  ⟨g.coherent, g.integral, g.scal, g.lines, h.pos, h.null.zero g.lines,
   fun w i => by rw [lo]; exact h.d.lo w i,
   fun w i => by rw [hi]; exact h.d.hi w i⟩

lemma g (k : s.h.Basic) (i) (hi' : y.f.p i ≠ 0) :
    y.pick.g i = (y.f.z i).1 := by
  change s.h.read y.m (y.pick.net.lo i) (y.pick.net.hi i) = _
  rw [lo, hi]
  exact h.h.read k i hi'

lemma calib (k : s.h.Basic) (β i j) :
    y.pick.calib β i j = y.f.pack.test β (.fee (unit i) (unit j)) := by
  rw [Pick.calib, Pack.test]
  refine congrArg₂ (· - ·) (h.h.e ..).symm (Finset.sum_congr rfl fun l _ => ?_)
  change _ = y.f.p l * bill β (unit i) (unit j) (y.f.z l).1
  rw [p]
  by_cases e : y.f.p l = 0
  · simp [e]
  rw [h.g k l e]
  simp [bill, unit, Herm.quad_eq]

lemma charge_le [AtlasGap] (k : s.lines.Good) (w : VecZ) :
    ((y.extra B).charge w (fun l => w ⬝ᵥ (stamp l).mat *ᵥ w))^2 ≤
      y.f.pack.d w + y.f.pack.av
        (fun z => (z.2.quad (rvec w) - (nearest z.2).quad (rvec w))^2) := by
  refine LE.le.trans (le_of_eq ?_) (h.d.call h.pos w (s.grid.one.degree_closed k _))
  have eq i : (↑(w ⬝ᵥ (stamp (y.pick.color i)).mat *ᵥ w) : ℝ) =
      (nearest (y.f.z i).2).quad (rvec w) := by
    change _ = ((stamp (y.pick.color i)).cast ℝ).quad _
    simp [Herm.quad_eq, Matrix.mulVec, dotProduct, rvec_apply]
  simp_rw [Extension.charge]
  refine congrArg (fun x : ℝ => (x / (B:ℝ)^2)^2) (Finset.sum_congr rfl fun i _ => ?_)
  rw [lo, hi, eq]
  rfl

end Sound
end Yield

def pen (P : Pick C ℓ) (i : Fin 2) : ENNReal :=
  ∑ l, (traceLaw P (P.coord i) l).eVar

lemma Yield.Sound.pen_le {s : Scene C} {y : Yield s} {B} (h : y.Sound B) (i) :
    pen y.pick i ≤ ENNReal.ofReal (y.f.pack.h i) := by
  simp_rw [pen, Yield.law]
  exact h.h.eVar_le i

section Pad

variable [C.TensorFlat] [C.TensorVol]

structure Spacer (P : Pick C ℓ) : Prop where
  basic : (plinth P).Basic
  pair : (plinth P).Pair (P.X.rect P.X) (plinth P) (plinth P.pad)

namespace Spacer

variable {P : Pick C ℓ} (s : Spacer P)
include s

lemma level (h : Level P) : Level P.pad where
  lo i := s.pair.reg_left (h.lo i)
  hi i := s.pair.reg_left (h.hi i)
  sq x i := s.pair.sq_left s.basic (P.net.lo_le_hi i) (h.lo i) (h.hi i) (fun z => h.sq z i) x

lemma p (i : P.L) : P.pad.p i = P.p i := by
  let R := P.X.rect P.X
  change len (R.left (P.net.hi i)) - len (R.left (P.net.lo i)) = _
  rw [R.len_left, R.len_left, show len (⊤ : P.X.Cut) = 1 from s.basic.total,
    mul_one, mul_one]
  rfl

lemma g (h : Level P) (i : P.L) : P.pad.g i = P.g i :=
  s.pair.read_left s.basic (m := P.m) (h.lo i) (h.hi i) 0

lemma pen_eq (h : Level P) (i) : pen P.pad i = pen P i := by
  refine Finset.sum_congr rfl fun l _ => ?_
  exact congrArg Law.eVar (s.pair.ray_left s.basic (m := P.m)
    (P.net.lo_le_hi l) (h.lo l) (h.hi l) (unit i))

lemma calib (h : Level P) (β i j) : P.pad.calib β i j = P.calib β i j := by
  unfold Pick.calib
  refine congrArg₂ (· - ·) (s.pair.toll_left (m := P.m) (unit i) (unit j))
    (Finset.sum_congr rfl fun l _ => ?_)
  rw [s.g h, s.p]

end Spacer
end Pad

section Stats

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]

structure Stats (R : RawW C) (β a : ℝ) : Prop where
  level (n) : Level (R.P n)
  tag : RawTagLaw atTop a (fun n => (R.P n).p) R.tag
  calib (i j) : Tendsto (fun n => (R.P n).calib β i j) atTop (𝓝 0)
  pen (i) : Tendsto (fun n => pen (R.P n) i) atTop (𝓝 0)

variable {β a : ℝ}

theorem Stats.pad [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {R : RawW C} (h : Stats R β a) (s : ∀ n, Spacer (R.P n)) :
    Stats R.pad β a where
  level n := (s n).level (h.level n)
  tag := retag h.tag le_rfl (fun n => (s n).p)
    (fun n j _ => Prod.ext ((s n).g (h.level n) j) rfl)
  calib i j := (h.calib i j).congr (fun n => ((s n).calib (h.level n) β i j).symm)
  pen i := (h.pen i).congr (fun n => ((s n).pen_eq (h.level n) i).symm)

variable {s : ∀ n, Scene (C n)} (y : ∀ n, Yield (s n)) (B : ℕ → ℕ)

abbrev granary : RawW C where
  ℓ := Walk.Label
  T l := (stamp l).mat
  symm l := Matrix.isHermitian_iff_isSymm.mp (stamp l).2
  injective := fun _ _ h => stamp_injective (Herm.ext (Matrix.ext_iff.mpr h))
  P n := (y n).pick

abbrev load : PreAmp (granary y) where
  data n := (y n).extra (B n)

variable {y B}
  (t : ∀ n, (y n).Sound (B n))
  (run : Success β a (fun n => (y n).f.pack))
include t run

theorem granary_stats (k : ∀ n, (s n).h.Basic) : Stats (granary y) β a where
  level n := (t n).level
  tag := retag run.tag le_rfl (fun n => (y n).p)
    (fun n j hj => Prod.ext ((t n).g (k n) j hj) rfl)
  calib i j := (run.limit (.fee (unit i) (unit j))).congr
    (fun n => ((t n).calib (k n) β i j).symm)
  pen i := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun _ => zero_le) (fun n => (t n).pen_le i)
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (run.limit (.h i))

theorem load_good [AtlasGap] {σ : ∀ n, (C n).KLin Kalg}
    (g : ∀ n, (s n).Grid (σ n)) : (load y B).Good σ where
  stage n := (t n).sample (g n)
  small w := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply (show ∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) →
      Tendsto (fun n => Real.sqrt (f n)) atTop (𝓝 0) from fun f h => by simpa using h.sqrt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => sq_nonneg _) (fun n => (t n).charge_le (g n).lines w)
    rw [← add_zero (0:ℝ)]
    exact (run.limit (.d w)).add (run.rounded (rvec w))

end Stats
end OAI.NumberTheory.BSD.C11.E

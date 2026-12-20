module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Pencil
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Appending
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldTail
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap

/-!
# Curve laboratory

A Lab is a way of appending axes to a grove.
An Experiment adds a curve there, and a direction of raise.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

def mass (i : G.Tree W) (P : Patch W) : ℝ :=
  i.border.mass i.axes P.hi - i.border.mass i.axes P.lo

/-- Data for appending. -/
structure Lab (W : World T C) (G : Grove C v) where
  ok : G.OK W
  r : Finset ℕ
  Z : QMat ℕ ℕ
  fresh : ↑r ⊆ W.pool \ G.work
  cross : W.k.Cross G.coords.axes r Z

namespace Lab
variable (L : Lab W G)

abbrev shape : Shape W.k := W.k.coord L.r
abbrev axes (i : G.Tree W) : Finset ℕ := i.axes ∪ L.r

def center (i : G.Tree W) : HMat ℕ := i.border.appendWidth L.Z 0

/-- Location on appended axes. -/
def loc (i : G.Tree W) (F : Face) (A : HMat ℕ) : Loc :=
  ⟨L.axes i, F, L.center i + A⟩

def factor (F : Face) : ℝ := L.shape.cap F L.shape.I

def scale (i : G.Tree W) (F : Face) : ℝ := i.border.μ / L.factor F

variable {F : Face}

include L

lemma stage (i : G.Tree W) : i.toStage.Valid W.k G.work G.coords.axes :=
  i.reach.valid L.ok.root

lemma positive (i : G.Tree W) : 0 < i.border.μ := (L.stage i).pos

lemma has (i : G.Tree W) : W.Has i.axes := (L.stage i).sub.trans L.ok.sub

lemma above (h : i ≤ j) : W.Above i.axes j.axes :=
  ⟨L.has j, (Grove.le_iff.mp h).axes⟩

lemma pool : W.Has L.r := fun _ x => (L.fresh x).1

lemma disj (i : G.Tree W) : Disjoint i.axes L.r := Finset.disjoint_left.mpr fun _ hi hr =>
  (L.fresh hr).2 ((L.stage i).sub hi)

lemma above_axes (i : G.Tree W) : W.Above i.axes (L.axes i) :=
  (L.has i).refl.union L.pool

lemma axes_sdiff (i : G.Tree W) : L.axes i \ i.axes = L.r := by
  ext x
  simp only [axes, Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun k => (L.disj i).notMem_of_mem_left_finset k h⟩⟩

lemma jump (B) : (L.loc i F A).jump B = L.loc i F (B + A) := by
  simp [Loc.jump, loc, add_left_comm B]

lemma center_add (i : G.Tree W) (A) : L.center i + A = i.border.appendWidth L.Z A := by
  rw [center, ← Border.appendWidth_add, zero_add]

lemma center_valid (i : G.Tree W) : W.Valid (L.axes i) (L.center i) :=
  (L.stage i).border.appendWidth L.cross .zero

lemma face (f : L.shape.IsFace F) : W.IsFace L.r F :=
  (W.all_coord_le true).node f

lemma at_face (f : L.shape.IsFace F) (a : W.Valid L.r A) : W.At L.r F A :=
  ⟨L.pool,L.face f,a⟩

lemma test (i : G.Tree W) (f : L.shape.IsFace F) (a : W.Valid (L.axes i) A) :
    W.Test i.axes (L.axes i) F A :=
  ⟨L.above_axes i, show W.IsFace (L.axes i \ i.axes) F by rw [axes_sdiff]; exact L.face f, a⟩

lemma valid (i : G.Tree W) (f : L.shape.IsFace F) (a : W.Valid L.r A) :
    (L.loc i F A).Valid W i.axes :=
  L.test i f ((L.center_valid i).add (a.mono Finset.subset_union_right))

lemma fac_pos [HMat.RegionTheory] (f : L.shape.IsFace F) : 0 < L.factor F :=
  f.cap_self_pos

lemma pos [HMat.RegionTheory] (i : G.Tree W) (f : L.shape.IsFace F) :
    0 < L.scale i F := div_pos (L.positive i) (L.fac_pos f)

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending]
include hW

lemma point (f : L.shape.Point F) (a : W.Valid L.r A) (p : P.Valid i.axes) :
    i.border.μ * P.wt (.single (L.loc i F A)) = L.factor F * mass i P := by
  have card : F.card = L.r.card := f.card.trans (Kinds.dim_coord ..)
  have top := p.upper.append_point (L.stage i).border (L.disj i) L.cross (L.at_face f.face a) card
  have bot := p.lower.append_point (L.stage i).border (L.disj i) L.cross (L.at_face f.face a) card
  dsimp [Patch.wt, Patch.seg, Seg.w, Shot.cut, Loc.read, loc, mass, Border.mass]
  rw [center_add, top, bot]
  change _ * (L.factor F * _ - L.factor F * _) = _
  ring

lemma stab_clear (hop : i ≤ j) (p : P.Valid (L.axes i))
    (a : W.Valid L.r A) (F : Face) :
    L.scale j F * P.wt (.single (L.loc j ∅ A)) =
      L.scale i F * P.wt (.single (L.loc i ∅ A)) := by
  have top := p.upper.appended_stable L.ok.sub (L.stage i)
    (Grove.le_iff.mp hop) (L.disj j) L.cross a
  have bot := p.lower.appended_stable L.ok.sub (L.stage i)
    (Grove.le_iff.mp hop) (L.disj j) L.cross a
  dsimp [Patch.wt, Patch.seg, Seg.w, Shot.cut, Loc.read, loc, scale]
  rw [center_add, center_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_sub, mul_sub, top, bot]

lemma stab (hop : i ≤ j) (p : P.Valid i.axes)
    (f : L.shape.IsFace F) (a : W.Valid L.r A) :
    L.scale j F * P.wt (.single (L.loc j F A)) =
      L.scale i F * P.wt (.single (L.loc i F A)) := by
  classical
  simpa only [Patch.wt_glass, loc, Loc.withFace, Finset.union_empty]
    using L.stab_clear hop (p.glass (L.test i f .zero)) a F

lemma spin_stab (hop : i ≤ j) (p : P.Valid i.axes)
    (f : L.shape.IsFace F) (a : W.Valid L.r A) {d : Drum} (v : d.Valid W.k L.r) :
    L.scale j F * P.h (d.pencil W (L.loc j F A)).snd =
      L.scale i F * P.h (d.pencil W (L.loc i F A)).snd := by
  classical
  simpa only [Drum.center_wt, Patch.spin_glass, loc, Loc.withFace, Finset.union_empty]
    using L.stab_clear hop ((v.mono Finset.subset_union_right).center
      (p.glass (L.test i f .zero))) a F

end Lab

structure Experiment (W : World T C) (G : Grove C v) extends Lab W G where
  F : Face
  color : Bool
  x : QCol ℕ
  curve : toLab.shape.Curve F
  pin : W.k.Pin r color x
  ker : F.cost.mat * x = 0
  unit : toLab.shape.I.quad x = 1
  dir : QRow ℕ
  ray : W.k.RayOn r dir
  gain : 0 < dir.sq.quad x

namespace Experiment

variable (E : Experiment W G)

/-- Base location. -/
def start (i : G.Tree W) (A : HMat ℕ) : Loc := E.loc i E.F A

lemma jump (B) : (E.start i A).jump B = E.start i (B+A) := E.toLab.jump B

def lift (t : ℝ) : Drum := ⟨E.dir,t⟩

def drum (n : ℕ) : Drum := E.lift n

def spin (i : G.Tree W) (A : HMat ℕ) (n : ℕ) : Vertical W :=
  ((E.drum n).pencil W (E.start i A)).snd

def bump (A : HMat ℕ) (n : ℕ) : HMat ℕ := (E.drum n).w + A

def grow (n : ℕ) : ℝ := n * E.dir.sq.quad E.x
def norm (i : G.Tree W) : ℝ := E.scale i E.F

section
variable (i : G.Tree W) (P : Patch W)

def raw (A : HMat ℕ) : ℝ := E.norm i * P.wt (.single (E.start i A))

def h (A : HMat ℕ) (n : ℕ) : ℝ := E.norm i * P.h (E.spin i A n)
def co (A : HMat ℕ) (n : ℕ) : ℝ := E.norm i * P.co (E.spin i A n)
def eu (A : HMat ℕ) (n : ℕ) : ℝ := E.norm i * P.euler (E.spin i A n)
def miss (u : Ev C.Cut) (A : HMat ℕ) (n : ℕ) : ℝ :=
  E.norm i * P.miss (E.spin i A n) u

/-- Error term in comparison. -/
def err (A : HMat ℕ) (n : ℕ) : ℝ :=
  E.norm i * (P.wt (E.spin i A n).src + P.wt (E.spin i A n).tgt)
end

lemma miss_eq {u n} :
    E.miss i P u A n = E.h i P A n - E.eu i (P.upto u) A n := mul_sub ..

lemma grow_inf : Tendsto E.grow atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const E.gain

lemma grow_double (n) : E.grow (2*n) = 2 * E.grow n := by simp [grow,mul_assoc]

lemma drum_w (n) : (E.drum n).w = (n : ℝ) • E.dir.sq := (E.drum n).w_eq

lemma bump_quad (A) (n) : (E.bump A n).quad E.x = E.grow n + A.quad E.x := by
  rw [bump, drum_w, HMat.add_quad, HMat.smul_quad]; rfl

lemma bump_double (A) (n) : E.bump A (2*n) = E.bump (E.bump A n) n := by
  rw [two_mul, bump, bump, bump, drum_w, drum_w, Nat.cast_add, add_smul, add_assoc]

lemma source (i : G.Tree W) (A) (n) :
    (E.spin i A n).src = .pair (E.start i (E.bump A n)) (E.start i (E.bump A n)) := by
  dsimp only [spin, Drum.pencil, Triple.fork, Triple.snd]
  rw [jump]
  rfl

lemma target (i : G.Tree W) (A) (n) :
    (E.spin i A n).tgt = .single (E.start i (E.bump A (2*n))) := by
  dsimp only [spin, Drum.pencil, Triple.fork, Triple.snd]
  rw [jump, jump, bump_double]
  rfl

lemma valid_start (i : G.Tree W) (a : W.Valid E.r A) :
    (E.start i A).Valid W i.axes :=
  E.valid i E.curve.face a

lemma valid_drum (n) : (E.drum n).Valid W.k E.r :=
  ⟨E.ray, show 0 ≤ (n:ℝ) by positivity⟩

lemma valid_bump (a : W.Valid E.r A) (n) : W.Valid E.r (E.bump A n) :=
  (E.valid_drum n).w.add a

lemma pos_norm [HMat.RegionTheory] (i : G.Tree W) : 0 < E.norm i :=
  E.pos i E.curve.face

lemma eu_eq (p : P.Valid i.axes) (a : W.Valid E.r A) (n : ℕ) :
    E.eu i P A n = 2 * E.raw i P (E.bump A n) - E.raw i P (E.bump A (2*n)) := by
  have k := E.valid_start i (E.valid_bump a n)
  rw [eu, Patch.euler, source, target, p.wt_pair k k]
  unfold raw
  ring

lemma err_eq (p : P.Valid i.axes) (a : W.Valid E.r A) (n : ℕ) :
    E.err i P A n = 2 * E.raw i P (E.bump A n) + E.raw i P (E.bump A (2*n)) := by
  have k := E.valid_start i (E.valid_bump a n)
  rw [err, source, target, p.wt_pair k k]
  unfold raw
  ring

variable [C.Linear KB] [C.Compatible KB] [C.Biexact] [hW : W.Good]
include hW

section
variable [T.BasicLaws]

lemma pencil (i : G.Tree W) (a : W.Valid E.r A) (n : ℕ) :
    ((E.drum n).pencil W (E.start i A)).Valid i.axes :=
  ((E.valid_drum n).mono Finset.subset_union_right).pencil (E.valid_start i a)

lemma valid_spin (i : G.Tree W) (a : W.Valid E.r A) (n : ℕ) :
    (E.spin i A n).Valid i.axes := (E.pencil i a n).snd

lemma h_eq (p : P.Valid i.axes) (a : W.Valid E.r A) (n : ℕ) :
    E.h i P A n = E.eu i P A n + E.co i P A n := by
  rw [h, p.euler (E.valid_spin i a n), mul_add]; rfl

lemma kernel {c u} (k : Kernel W i.axes c u) (a : W.Valid E.r A) (n : ℕ) :
    E.h i (Patch.term W c u) A n = E.raw i (Patch.term W c u) A :=
  congrArg _ ((E.pencil i a n).kernel k)

lemma miss_nonneg [HMat.RegionTheory] (p : P.Valid i.axes) (a : W.Valid E.r A)
    {u} (s : P.Sub i.axes u) (n) : 0 ≤ E.miss i P u A n :=
  mul_nonneg (E.pos_norm i).le (p.miss_nonneg (E.valid_spin i a n) s)

end

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [Appending]

lemma stable_raw (hop : i ≤ j) (p : P.Valid i.axes) (a : W.Valid E.r A) :
    E.raw j P A = E.raw i P A :=
  E.stab hop p E.curve.face a

lemma stable_h (hop : i ≤ j) (p : P.Valid i.axes) (a : W.Valid E.r A) (n) :
    E.h j P A n = E.h i P A n :=
  E.spin_stab hop p E.curve.face a (E.valid_drum n)

lemma stable_eu (hop : i ≤ j) (p : P.Valid i.axes) (a : W.Valid E.r A) (n) :
    E.eu j P A n = E.eu i P A n := by
  rw [E.eu_eq (p.mono (E.above hop)) a, E.eu_eq p a,
    E.stable_raw hop p (E.valid_bump a n), E.stable_raw hop p (E.valid_bump a (2*n))]

lemma stable_err (hop : i ≤ j) (p : P.Valid i.axes) (a : W.Valid E.r A) (n) :
    E.err j P A n = E.err i P A n := by
  rw [E.err_eq (p.mono (E.above hop)) a, E.err_eq p a,
    E.stable_raw hop p (E.valid_bump a n), E.stable_raw hop p (E.valid_bump a (2*n))]

lemma stable_co (hop : i ≤ j) (p : P.Valid i.axes) (a : W.Valid E.r A) (n) :
    E.co j P A n = E.co i P A n := by
  have z := E.stable_h hop p a n
  rw [E.h_eq (p.mono (E.above hop)) a, E.h_eq p a, E.stable_eu hop p a] at z
  exact add_left_cancel z

end Experiment
end OAI.NumberTheory.BSD.RADCOM.C05.Realize

module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Yield
public import OAI.NumberTheory.BSD.C11.E.Conv.Power
public import OAI.NumberTheory.BSD.C11.E.Grid.Coherent
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Reachable walk packs: words

Realize a stochastic process with active/passive steps on words.
A Witness says the current word (a concatenation so far) has the
required planes and budgets for its Furrow. It is internal to the
stage; in particular integral section denominators are common, and
the same two plane maps are used for the active and passive steps.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Filter Topology
open scoped Matrix

namespace OAI.NumberTheory.BSD.C11.E

open Walk D

namespace Scene

variable {C : Stage} [C.Tensor] [C.Full]

abbrev W (s : Scene C) := Word s.X s.ι

abbrev atom (s : Scene C) : s.W := .one ..

abbrev group (s : Scene C) (w : s.W) : Scene C where
  X := w.obj
  ι := w.axis
  slate := s.slate.group w
  T := w.idx × s.T
  S := w.idx → s.S
  grid := s.grid.group w
  lines := s.lines.power w.idx

lemma Grid.group [C.TensorFlat] [C.TensorVol] [Word.Coherence] [Lines.PowerAPI]
    {s : Scene C} {σ} (g : s.Grid σ) (cov : s.slate.Covariant) (w) :
    (s.group w).Grid σ where
  coherent := g.coherent.group w
  integral := g.integral.group cov w
  scal := (g.coherent.scal w).trans g.scal
  lines := g.lines.power w.idx

variable (s : Scene C)

abbrev Plane (w : s.W) := DPlane (w.idx × s.T)

def ticker (Y : DPlane s.T) : s.Plane s.atom :=
  Matrix.of (fun i => Y i.2)

def splice (u v : s.W) (Y : s.Plane u) (Z : s.Plane v) : s.Plane (u.add v) :=
  Matrix.of (fun i => Sum.elim (fun j => Y (j,i.2)) (fun j => Z (j,i.2)) i.1)

abbrev tagH (w : s.W) : HChart w.axis w.obj.Cut := chart s.slate w
abbrev tagD (w : s.W) (Y : s.Plane w) : VecZ → Degree w.obj.Cut := (s.group w).d Y

structure Witness (w : s.W) (B : ℕ) (m : HPlane w.axis) (Y : s.Plane w)
    (f : Furrow w.obj.Cut) : Prop where
  null (i : w.idx) : Null s.lines (Y.submatrix (Prod.mk i) id)
  h : SoundH f (s.tagH w) m
  d : SoundD f B (s.tagD w Y)

/-- Realizability of statistics, at the common denominator. -/
def Reach (B : ℕ) (P : Pack) : Prop :=
  ∃ w m Y f, s.Witness w B m Y f ∧ f.pack = P

variable [C.TensorFlat] [C.TensorVol]

abbrev rect (u v : s.W) : Rect u.obj.Cut v.obj.Cut (u.add v).obj.Cut :=
  u.obj.rect v.obj

/-- Internal-facing assumptions on words in a scene. -/
structure Fieldwork (β : ℝ) : Prop where
  lines : s.lines.Good
  accountability : s.h.Accountable β
  pair (u v) : (s.tagH u).Pair (s.rect u v) (s.tagH v) (s.tagH (u.add v))
  byword (w) : (s.tagH w).Match (s.group w).h
  atom (Y) : s.tagD s.atom (s.ticker Y) = s.d Y
  tensor (u v Y Z x) :
    let D := s.tagD u Y x
    let E := s.tagD v Z x
    let F := s.tagD (u.add v) (s.splice u v Y Z) x
    (s.rect u v).Grid D E F ∧ (s.rect u v).CellConv D E F

variable {s} {β : ℝ}
  (fld : s.Fieldwork β)

include fld

lemma Witness.append {u v : s.W} {B m Y f} (h : s.Witness u B m Y f)
    {n Z} {t : f.I → Furrow v.obj.Cut}
    (k : ∀ i, s.Witness v B n Z (t i)) :
    s.Witness (u.add v) B (m.fromRows n) (s.splice u v Y Z) (f.append (s.rect u v) t) where
  h := h.h.append (fun i => (k i).h) (fld.pair u v)
  d := h.d.append (fun i => (k i).d)
    (fun x => (fld.tensor u v Y Z x).1)
    (fun x => (fld.tensor u v Y Z x).2)
  null := by
    obtain ⟨i⟩ := f.exists_cell
    rintro (j|j)
    · exact h.null j
    · exact (k i).null j

lemma Reach.app {B P} (r : s.Reach B P)
    {v n Z g g'} (a : s.Witness v B n Z g) (b : s.Witness v B n Z g')
    (ok : Mark → Bool) :
    ∃ R, s.Reach B R ∧ P.App ok g.pack g'.pack R := by
  obtain ⟨u,m,Y,f,h,rfl⟩ := r
  let t i := if ok (f.z i) then g else g'
  exact ⟨(f.append (s.rect u v) t).pack,
    ⟨_, _, _, _, h.append fld (fun i => by dsimp [t]; split <;> assumption), rfl⟩,
    f.app _ t (fun i => by dsimp [t]; split <;> rfl)⟩

lemma Reach.extract {B P} (r : s.Reach B P) (hp : 0 < B) :
    ∃ w, ∃ y : Yield (s.group w), y.Sound B ∧ y.f.pack = P := by
  obtain ⟨w,m,Y,f,h,rfl⟩ := r
  refine ⟨w, ⟨m,Y,f⟩, ⟨hp, ?_, h.h.transfer (fld.byword w), h.d⟩, rfl⟩
  intro t x
  change (s.lines.power _).q t (Y *ᵥ x) = 0
  rw [Lines.power_q]
  exact Finset.sum_eq_zero fun i _ => h.null i (t i) x

variable {f : Sowing s}

lemma token (g : f.Ready) {t} (a : f.At t)
    {N : ℕ} (hN : 0 < N) (c : ℝ) (r : Dir) :
    s.Witness s.atom (f.B * N) (c • f.m) (s.ticker (f.Y * turn r)) (t.step (N:ℝ)⁻¹ c r) where
  null _ := g.null.mul (turn r)
  h := a.h.step _ c r
  d := by
    rw [fld.atom]
    have e : s.d (f.Y * turn r) = (fun w => s.d f.Y (turn r *ᵥ w)) :=
      funext fun w => by simp only [d, Matrix.mulVec_mulVec]
    rw [e]
    exact a.d.step hN c r

theorem valid [AtlasGap] (g : f.Ready) (hb : 0 < β) :
    (f.seed β (fun N => s.Reach (f.B * N))).Valid := by
  have a := g.rise fld.accountability hb
  have b := g.fall fld.accountability hb fld.lines
  exact {
    night_zero := f.fall_zero β
    night_free := f.fall_free β
    init := fun hN c r => ⟨_, _, _, _, token fld g b hN c r, rfl⟩
    app := fun hN c r _ hp ok => Reach.app fld hp (token fld g a hN c r) (token fld g b hN c r) ok
  }

end Scene

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]

theorem Warm.reap [AtlasGap] [Germination] {β a α : ℝ}
    {s : ∀ n, Scene (C n)} {f : ∀ n, Sowing (s n)} (h : Warm β α f)
    (hb : 0 < β) (ha : 0 < a) (fld : ∀ n, (s n).Fieldwork β) :
    ∃ (w : ∀ n, (s n).W) (y : ∀ n, Yield ((s n).group (w n))) (B : ℕ → ℕ),
      (∀ n, (y n).Sound (B n)) ∧ Success β a (fun n => (y n).f.pack) := by
  have spark := h.spark hb (fun n => (fld n).accountability) (fun n => (fld n).lines)
    (fun n => Scene.valid (fld n) (h.ready n) hb)
  obtain ⟨N,P,hN,hP,win⟩ := Germination.grow ha spark
  choose w y sound eq using fun n =>
    Scene.Reach.extract (fld n) (hP n) (Nat.mul_pos (h.ready n).pos (hN n))
  exact ⟨w, y, _, sound, funext eq ▸ win⟩

end OAI.NumberTheory.BSD.C11.E

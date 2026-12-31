module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Clip
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Dot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Label
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Trial

/-!
# Turning an aligned pair with test action into a spot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF Pan

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]

structure Mic (m : Mesh (Torch p) V) (a : ℝ) (c : Clip p) where
  q : Trial p (a / c.x.gap.slow)
  act : q.A →ₙ+* AddMonoid.End V
  pass : q.Pass c.x.gap c.y.gap c.i (shineX m) (shineY m) act

namespace Mic

variable {m : Mesh (Torch p) V} {a : ℝ} {c : Clip p}
variable (M : Mic m a c)

abbrev spot : Spot p V :=
  ⟨M.q.A,M.q.T,-c.i,c.x.sample,c.y.sample,M.act⟩

lemma proj : M.spot.proj = beam m c.x.gap c.y.gap :=
  M.pass.one

lemma lock (s : Snip p) {f} (h : s.sample.Fixes f) :
    f * s.gap.zone.ind = Light.const (f s.point) * s.gap.zone.ind := by
  classical
  refine Steps.ext fun i => ?_
  change f i * s.gap.zone.ind i = f s.point * s.gap.zone.ind i
  rw [Sector.ind_apply]
  split
  · exact congrArg (· * 1) (h _ (by assumption))
  · simp

lemma root {f : Light p} (h : c.x.sample.Fixes f) :
    M.act 1 * shineX m f = M.act (M.spot.xval f) := by
  refine Eq.trans (M.pass.left 1 f).eq (Eq.trans ?_ (M.pass.x _).symm)
  rw [M.pass.one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, lock _ h]

lemma leaf {f : Light p} (h : c.y.sample.Fixes f) :
    M.act 1 * shineY m f = M.act (M.spot.yval f) := by
  refine Eq.trans (M.pass.right 1 f).eq (Eq.trans ?_ (M.pass.y (phi p (-c.i) _)).symm)
  rw [← phi_add,add_neg_cancel,phi_zero,M.pass.one,(M.pass.uv _ _).eq,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, lock _ h]

lemma ok : M.spot.Ok m where
  sound := M.q.sound
  root h v := DFunLike.congr_fun (M.root h) v
  leaf h v := DFunLike.congr_fun (M.leaf h) v

open ENV
variable {J : Finset ℕ} (g : Edge J) {b : Board} {d : Panel p}
variable (h : d.Placed b) (r : b.Ready) {l u : ℝ}

abbrev fullCuts (b : Board) : Finset ℝ := {b.a,b.C,b.B}
abbrev dotCuts (b : Board) (i : ℕ) : Finset ℝ := {b.a,spotFreq b i,spotFreq b (i+1)}

include h in
lemma locked (s : Snip p) (fx : ∀ t ∈ fullCuts b, s.sample.Fixes (ix p t)) :
    s.sample.Locked d :=
  ⟨s.fixes h.low (fx _ (by simp [fullCuts])),
   s.fixes h.mid (fx _ (by simp [fullCuts])),
   s.fixes h.high (fx _ (by simp [fullCuts]))⟩

include h r

lemma lit (hj : J.card = 4) (ext : Loaded b)
    (hc : Clip.Good l u (b.center g) (fullCuts b) c)
    (vv : 0 ≤ a) (bound : p * a ≤ b.C) :
    M.spot.Lit d := by
  obtain ⟨ru,uq,qb⟩ := full_align h r hj g ext c.pitched hc.near
  exact ⟨locked h c.x hc.x,locked h c.y hc.y,d.lu _,ru,uq,qb,M.q.sound,
    M.q.clean (c.x.height_lt vv bound (h.mid _))⟩

lemma previous {i : ℕ} (hi : 2*b.m ≤ i)
    (hc : Clip.Good l u b.L (dotCuts b i) c)
    (vv : 0 ≤ a) (bound : p * a ≤ b.a) :
    M.spot.Previous (boardWalk h r) i :=
  ⟨c.x.fixes (ix_eq (spot_pos r i)) (hc.x _ (by simp [dotCuts])),
   c.x.fixes (ix_eq (spot_pos r (i+1))) (hc.x _ (by simp [dotCuts])),
   c.y.fixes h.low (hc.y _ (by simp [dotCuts])),
   c.y.fixes (ix_eq (spot_pos r i)) (hc.y _ (by simp [dotCuts])),
   M.q.clean (c.x.height_lt vv bound (h.low _)),
   walk_prev h r c.pitched hc.near hi⟩

end Mic

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

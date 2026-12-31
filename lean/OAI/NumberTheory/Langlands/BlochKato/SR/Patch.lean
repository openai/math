module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Torch

/-!
# Scalar activation of stacks

SR §29. Single torches, paired torches, extending by passive markers.
Here we work at scalar covariance. Next we pass to arbitrary covariance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c u v r : Rack E}

lemma block_ballQ (j : Join a b c) (t) :
    j.block (ballQ t) (ballQ t) = ballQ t := by
  ext i k
  obtain ⟨i,rfl⟩ := j.equiv.surjective i
  obtain ⟨k,rfl⟩ := j.equiv.surjective k
  cases i <;> cases k <;>
    simp [Join.block, ballQ, Matrix.diagonal_apply]

/-- Lines from ground states to a target rack. -/
structure Briar (G : Grove E) (a : Rack E) where
  L : G.X (.nil E) → ℝ → G.X a

def Torch.patch (T : Torch G a) : Briar G a := ⟨T.act (.start _)⟩

def duet (T : Torch G a) (U : Torch G b) (j : Join a b c) (x s t) :=
  U.act j (T.act (.start _) x s) t

def duo (T : Torch G a) (U : Torch G b) (j : Join a b c) : Briar G c :=
  ⟨fun x t => duet T U j x t t⟩

namespace Briar

def tip (p : Briar G a) := titsBack (p.L (G.o _))

def tack (p : Briar G a) (j : Join a b c) : Briar G c :=
  ⟨fun x t => G.split j (p.L x t) t⟩

structure Lines (p : Briar G a) : Prop where
  base : G.Ready
  metric (x y s t) : dist (p.L x s) (p.L y t)^2 =
    dist x y ^ 2 + (s-t)^2 * G.mass a
  lag : ∀ x ∈ (G.d (.nil E)).dom, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    dist (p.L x t) (G.split (.start _) x t) ≤ C * Real.exp (-(3/4)*t)
  cold (x) : Chills (p.L x) (G.split (.start _) x)

namespace Lines
variable {p : Briar G a}

lemma ruler (h : p.Lines) (x) : Ruler (p.L x) (G.mass a) := by
  intro s t; rw [h.metric]; simp

lemma speed (h : p.Lines) : dist p.tip 0 ^ 2 = G.mass a :=
  (h.ruler _).speed

lemma faces (h : p.Lines) (x) : Faces (p.L x) p.tip := by
  refine (h.ruler _).hot.cross (R := dist x (G.o _) ^ 2) ?_ ?_
  · intro s t; rw [h.ruler, (h.ruler _).speed]
  · intro s t; rw [h.metric, (h.ruler _).speed]; exact le_of_eq (by ring)

lemma tack (h : p.Lines) (j : Join a b c) : (p.tack j).Lines := by
  have e (x t) : dist ((p.tack j).L x t) (G.split (.start _) x t) =
      dist (p.L x t) (G.split (.start _) x t) := by
    rw [Grove.split, ←block_ballQ j t, h.base.start_ins]
    exact h.base.ins_dist ..
  refine ⟨h.base, ?_, ?_, ?_⟩
  · intro x y s t
    unfold Briar.tack
    rw [h.base.split_dist, h.metric, G.mass_join j]
    ring
  · simpa only [e] using h.lag
  · simpa only [Chills,e] using h.cold

end Lines

@[ext]
lemma ext {p q : Briar G a} (e : ∀ x t, p.L x t = q.L x t) : p = q := by
  cases p; cases q; congr; exact funext fun _ => funext (e _)

lemma tack_assoc (p : Briar G a) (H : G.Law)
    {j : Join a b u} {k : Join u c r} {g : Join b c v} {h : Join a v r}
    (e : j.Assoc k g h) :
    (p.tack j).tack k = p.tack h := by
  ext x t
  simp only [tack,Grove.split,H.assoc e,block_ballQ]

end Briar

variable {T : Torch G a} {U : Torch G b}

lemma Torch.Lit.lines (h : T.Lit) : T.patch.Lines := by
  refine ⟨h.base, ?_, fun _ hx => (h.start _ hx).2, h.chills _⟩
  intro x y s t
  rw [h.unit,mul_one]
  exact h.metric ..

namespace Torch.Pair

lemma swap (h : T.Pair U) (j : Join a b c) (x s t) :
    duet T U j x s t = duet U T j.swap x t s :=
  h.comm j.square_start ..

lemma duo_swap (h : T.Pair U) (j : Join a b c) :
    duo T U j = duo U T j.swap := by
  ext x t
  exact h.swap ..

lemma duet_metric (h : T.Pair U) (j : Join a b c) (x y s t m n) :
    dist (duet T U j x s t) (duet T U j y m n)^2 =
      dist x y ^ 2 + (s-m)^2 + (t-n)^2 := by
  unfold duet
  rw [h.right.metric,h.left.metric]

private lemma lag (h : T.Pair U) (j : Join a b c) (x s t) :
    dist (duet T U j x s t) (G.ins (.start _) x (j.block (ballQ s) (ballQ t))) ≤
      dist (T.act (.start _) x s) (G.split (.start _) x s) +
      dist (U.act (.start _) x t) (G.split (.start _) x t) := by
  unfold duet Grove.split
  apply (dist_triangle _ (U.act j (G.ins (.start _) x (ballQ s)) t) _).trans
  rw [h.right.distance, ← h.right.ins j.square_start.symm, ← j.swapped_block,
    h.right.base.start_ins, h.right.base.ins_dist]

lemma duet_cold (h : T.Pair U) (j : Join a b c) (x s t) :
    Chills (fun r => duet T U j x (r+s) (r+t))
      (fun r => G.ins (.start _) x (j.block (ballQ (r+s)) (ballQ (r+t)))) := by
  have := Tendsto.add ((h.left.chills (.start _) x).shift s)
    ((h.right.chills (.start _) x).shift t)
  rw [zero_add] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => h.lag ..) this

lemma lines (h : T.Pair U) (j : Join a b c) : (duo T U j).Lines := by
  refine ⟨h.left.base,?_,?_,?_⟩
  · intro x y s t
    unfold duo
    rw [h.duet_metric,G.mass_join j,h.left.unit,h.right.unit]; ring
  · intro x hx
    obtain ⟨A,hA,eA⟩ := (h.left.start (.start _) hx).2
    obtain ⟨B,hB,eB⟩ := (h.right.start (.start _) hx).2
    refine ⟨A+B,add_nonneg hA hB,fun t ht => ?_⟩
    rw [Grove.split,←block_ballQ j,add_mul]
    exact (h.lag j ..).trans (add_le_add (eA t ht) (eB t ht))
  · intro x
    simpa only [Chills,Grove.split,duo,add_zero,block_ballQ] using h.duet_cold j x 0 0

lemma duet_faces (h : T.Pair U) (j : Join a b c) (x s t) :
    Faces (fun r => duet T U j x (r+s) (r+t)) (duo T U j).tip := by
  refine ((h.lines j).faces x).parallel ?_
    (R := Real.sqrt (s^2+t^2)) ?_
  · intro r z
    rw [h.duet_metric,(h.lines j).speed,G.mass_join j,h.left.unit,h.right.unit,dist_self]
    ring
  · intro r
    apply Real.le_sqrt_of_sq_le
    unfold duo; rw [h.duet_metric,dist_self]; exact le_of_eq (by ring)

end Torch.Pair
end OAI.NumberTheory.Langlands.BlochKato.SR

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Support

/-!
# One-way reflection

Change pages around one tripod. Each page change shares a half-direction.
Project in the other direction to a slightly wider bound. In the final balanced
algebra, each incoming element needs its projected image: the incoming element
and its discard have a strict gap on the **old** page.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

variable {ι : Type}

namespace Sky

open scoped Classical in
/-- Page resetting one tripod, otherwise as home. -/
def leaf (i : ι) (r : Bool → Fin 3) (h : Function.Injective r) : Page ι where
  ray := fun j => if j = i then r else home.ray j
  distinct j := by
    split
    · exact h
    · exact home.distinct j

theorem leaf_ray (i : ι) (r : Bool → Fin 3) (h : Function.Injective r) :
    (leaf i r h).ray i = r := by simp [leaf]

def east (i : ι) : Page ι := leaf i (fun s => if s then 2 else 0) (by decide)
def north (i : ι) : Page ι := leaf i (fun s => if s then 2 else 1) (by decide)
def back (i : ι) : Page ι := leaf i (fun s => if s then 0 else 1) (by decide)

/-- Triangular reflection. -/
def reflect (X : Sky ι) (e : Aspect) (d : ℝ) (i : ι) (x : X.R) : X.R :=
  X.slice (back i) (side e (i,false)) (4*d)
    (X.slice (north i) (side e (i,true)) (3*d)
      (X.slice (east i) (side e (i,false)) (2*d) x))

variable {X Y : Sky ι} {e : Aspect} {d : ℝ} {i : ι} {x : X.R}

theorem Moves.reflect {f : X.R →+* Y.R} (hf : Moves f)
    (e : Aspect) (d : ℝ) (i : ι) (x : X.R) :
    f (X.reflect e d i x) = Y.reflect e d i (f x) := by
  simp only [Sky.reflect, hf.slice]

theorem tick_reflect {c : ℝ≥0} {a : ℝ} (h : X.Tick c a x) (e : Aspect) (d : ℝ) (i : ι) :
    X.Tick c a (X.reflect e d i x) :=
  ((h.slice ..).slice ..).slice ..

variable {b : ℝ}

theorem Edge.reflect_rad (h : X.Edge home radial b x)
    (e : Aspect) (d : ℝ) (i : ι) :
    X.Edge home radial b (X.reflect e d i x) :=
  Edge.slice (p := back i)
    (Edge.slice (p := north i) (Edge.slice (p := east i) h ..) ..) ..

theorem Edge.reflect_neg (h : X.Edge home (-radial) b x)
    (e : Aspect) (d : ℝ) (i : ι) :
    X.Edge home (-radial) b (X.reflect e d i x) :=
  Edge.slice (p := back i)
    (Edge.slice (p := north i) (Edge.slice (p := east i) h ..) ..) ..

private theorem other {j : Side ι} (hj : j.1 ≠ i)
    (h : X.Edge home (side e j) b x)
    (r : Bool → Fin 3) (hr : Function.Injective r)
    (u : Ray ι) (d : ℝ) :
    X.Edge home (side e j) b (X.slice (leaf i r hr) u d x) := by
  have eq : X.Edge home (side e j) b = X.Edge (leaf i r hr) (side e j) b := by
    ext
    simp [Edge, wall, face, side, Dir.key, leaf, hj]
  rw [eq] at h ⊢
  exact h.slice ..

theorem Edge.reflect_other {j : Side ι} (h : X.Edge home (side e j) b x)
    (hj : j.1 ≠ i) (d : ℝ) :
    X.Edge home (side e j) b (X.reflect e d i x) :=
  other hj (other hj (other hj h ..) ..) ..

private theorem step {p : Page ι} (hx : ∀ s, X.Edge p (side e (i,s)) d x)
    (q : Page ι) (s : Bool) (he : p.ray i s = q.ray i s)
    (t : ℝ) (ht : d < t) :
    (∀ a, X.Edge q (side e (i,a)) t (X.slice q (side e (i,s)) t x)) ∧
    ∀ c, X.Tick c 0 x → X.Needs c e x (X.slice q (side e (i,s)) t x) := by
  have agree (m) :
      X.Edge p (side e (i,!s)) m = X.Edge q (side e (i,!s)) m := by
    ext
    simp [Edge, wall, face, side, Dir.key, he]
  constructor
  · intro a
    rcases show a = s ∨ a = !s from by cases a <;> cases s <;> decide with rfl|rfl
    · exact X.slice_lo ..
    · apply Edge.slice
      rw [← agree]
      exact (hx _).mono ht.le
  · intro c h
    rw [← sub_sub_cancel x (X.slice _ _ _ _)]
    apply Needs.gap_sub (j := (some i,s)) (b := -t)
      (hx s).bound _ h (h.sub (h.slice ..)) (by linarith)
    apply Edge.bound
    change X.Edge p (side e (i,!s)) _ _
    rw [agree]
    exact X.slice_hi _ (side e (i,s)) t x

theorem reflection (hd : 0 < d) (hx : ∀ s, X.Edge home (side e (i,s)) d x) :
    (∀ s, X.Edge (back i) (side e (i,s)) (4*d) (X.reflect e d i x)) ∧
    ∀ c, X.Tick c 0 x → X.Needs c e x (X.reflect e d i x) := by
  obtain ⟨h₁,k₁⟩ := step hx (east i) false
    (by rw [east, leaf_ray]; rfl) (2*d) (by linarith)
  obtain ⟨h₂,k₂⟩ := step h₁ (north i) true
    (by rw [east, north, leaf_ray, leaf_ray]; rfl) (3*d) (by linarith)
  obtain ⟨h₃,k₃⟩ := step h₂ (back i) false
    (by rw [north, back, leaf_ray, leaf_ray]; rfl) (4*d) (by linarith)
  exact ⟨h₃, fun c h =>
    ((k₁ c h).trans (k₂ c (h.slice ..))).trans (k₃ c ((h.slice ..).slice ..))⟩

private theorem entails₂ {p : Page ι} {u v w : Ray ι} {a b t : ℝ}
    (hx : X.Edge p u a x) (hy : X.Edge p v b x)
    (h : ∀ ξ, u.val ξ < a → v.val ξ < b → w.val ξ ≤ t) :
    X.Edge p w t x := by
  apply entails p [(u,a), (v,b)]
  · intro j m hm
    simp at hm
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hx
    · exact hy
  · exact fun _ _ H => h _ (H _ _ (by simp)) (H _ _ (by simp))

private def cross (e : Aspect) (i : ι) (s : Bool) : Ray ι :=
  ⟨⟨.side i false, s⟩, e⟩

private theorem swap_back {s : Bool} (h : X.Edge (back i) (side e (i,s)) b x) :
    X.Edge home (cross e i s) b x := by
  have eq : (side e (i,s)).dir.key (back i) = (cross e i s).dir.key home := by
    cases s <;> simp [Dir.key, side, cross, back, leaf_ray] <;> rfl
  rw [Edge, wall, face, eq] at h
  exact h

/-- After the triangular reflection, yᵢ is within 4d of 2r/e. -/
theorem reflect_bounds (hd : 0 < d) (hx : ∀ s, X.Edge home (side e (i,s)) d x)
    {l h : ℝ} (hl : X.Edge home (-radial) (-l) x) (hh : X.Edge home radial h x) :
    X.Edge home (side e (i,true)) (2*h/e + 4*d) (X.reflect e d i x) ∧
    X.Edge home (side e (i,false)) (-(2*l/e) + 4*d) (X.reflect e d i x) := by
  have k := (reflection hd hx).1
  constructor
  · refine entails₂ (swap_back (k false)) (hh.reflect_rad ..) ?_
    intro ξ h₁ h₂
    rw [radial_val] at h₂
    change -(_ + _) / e.val < _ at h₁
    change (_ - _) / e.val ≤ _
    have := e.pos
    field_simp at h₁ ⊢
    linarith
  · refine entails₂ (swap_back (k true)) (hl.reflect_neg ..) ?_
    intro ξ h₁ h₂
    rw [Ray.val_op, radial_val] at h₂
    change (_ + _) / e.val < _ at h₁
    change -(_ - _) / e.val ≤ _
    have := e.pos
    field_simp at h₁ ⊢
    linarith

end Sky
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Welt
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Telegraph
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.RawTest

/-!
# Charging

Tools for testing data on vertices and edges at a Zoom.

* To witness the eventual pass on an edge we unpack Across.
* For reading the shaved result we can follow a single vertex.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter
open TP Scale FIN

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {P : Point} (T : Zoom P)
    {V E : Type} {x y : E → V} (D : RawTest P.R x y) (h : ℕ → ℕ)


abbrev Prints (m : ℕ) (i : E) (u v) := ∃ a b α β, D.Match m i u v a b α β

variable [Fintype V]

theorem Welt.Across.matching {R : Type} [Ring R] {A B C : Welt R}
    {f : Map A C} {g : Map B C} {u : A.H} {v : B.H}
    (h : Across f g u v) :
    ∃ a b α β, A.body.d a = 0 ∧ B.body.d b = 0 ∧
      A.body.cls 1 a = u ∧ B.body.cls 1 b = v ∧
      A.cap.d α = A.cut.f a ∧ B.cap.d β = B.cut.f b ∧
      f.body.f a = g.body.f b ∧ f.cap.f α = g.cap.f β := by
  obtain ⟨z,w,hz,hw,e⟩ := h
  exact ⟨_,_,_,_,z.val.1.2.2,w.val.1.2.2,(DC.cls_val ..).trans hz,(DC.cls_val ..).trans hw,
    z.2.symm,w.2.symm,
    congrArg (fun t => t.val.1.val) e,
    congrArg (fun t => t.val.2.val) e⟩

variable {X Y : V → ℕ → Type}
  [∀ i n, AddCommGroup (X i n)] [∀ i n, Module P.R (X i n)]
  [∀ i n, AddCommGroup (Y i n)] [∀ i n, Module P.R (Y i n)]

theorem trimmed {x : ∀ i, T.Obj (X i)}
    (f : ∀ n i, X i n →ₗ[P.R] Y i n)
    {i : V} {z : T.Obj (Y i)}
    (h' : ∀ᶠ ω in T.env, f (T.idx ω) i (T.rep (x i) ω) = T.rep z ω) :
    T.lin (fun _ => LinearMap.proj i)
      (T.lin (fun n => LinearMap.piMap (f n)) (merge T x)) = z := by
  let g n := LinearMap.piMap (f n)
  let y := T.lin g (merge T x)
  apply T.ext
  filter_upwards [T.rep_lin g (merge T x), rep_merge T x, T.rep_lin
    (fun _ => LinearMap.proj i) y, h'] with ω hy m u hit
  change T.rep y ω = _ at hy
  rw [hy,m] at u
  exact u.trans hit

/-- More generally compare two merged readings if all vertices match. -/
theorem compare_merge (x : ∀ i, T.Obj (X i)) (y : ∀ i, T.Obj (Y i))
    (f : ∀ n i, X i n →ₗ[P.R] Y i n)
    (h : ∀ i, ∀ᶠ ω in T.env, f (T.idx ω) i (T.rep (x i) ω) = T.rep (y i) ω) :
    T.lin (fun n => LinearMap.piMap (f n)) (merge T x) = merge T y := by
  apply T.ext
  filter_upwards [T.rep_lin (fun n => LinearMap.piMap (f n)) (merge T x),
    rep_merge T x, rep_merge T y, eventually_all.mpr h] with ω lift hx hy he
  rw [lift,hx,hy]
  exact funext he

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

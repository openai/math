module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpLicense
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Pattern

/-!
# Unary modification of a warp

The existence theorem. For lattice functoriality at varying fees:
first increase to a common fee and then descend by the cap equation.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

open DC Fabric Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {X : Warp R D} {e : ℝ →+o D} {b : ℕ → ℝ}
  {m n : ℕ} {d t : D}

section

private theorem iris_down (h : m ≤ n) {a : ℝ} (ha : 0 ≤ a) (x : (X.F n).cap [e] ∅ d) :
    ((X.goes h).map _ _).f (((X.F n).iris e d ha).f x) =
      ((X.F m).iris e d ha).f (((X.cap [e] ∅ d).down h).f x) := by
  simp [iris, capEval_down, (X.goes h).map_res]

private theorem rawCap_down (h : m ≤ n) (x : ((X.F n).w d).space) :
    ((X.cap [e] ∅ d).down h).f (((X.F n).rawCap e d).f x) =
      ((X.F m).rawCap e d).f ⟨(X.down h).f x, (X.goes h _ x.2)⟩ :=
  (X.slotCap [e] ∅ d).down_f h ((X.F n).rf ∅ d |>.f x)

private theorem up_down (h : m ≤ n) (i : d ≤ t) (x : (X.F n).cap [e] ∅ d) :
    ((X.cap [e] ∅ t).down h).f (((X.F n).capUp _ _ i).f x) =
      ((X.F m).capUp _ _ i).f (((X.cap [e] ∅ d).down h).f x) :=
  (X.capUp [e] ∅ i).down_f h x

variable {P Q : X.Roll X e} (p : P.Lever b) (q : Q.Lever b)

private abbrev recipe (n : ℕ) : (X.F n).PatchPattern e (b n) :=
  ⟨P n, Q n, p.level n, q.level n⟩

private theorem fits_down (h : m ≤ n) {x : (X.F n).A} {y : (X.F n).cap [e] ∅ d}
    (hf : (recipe p q n).Fits x y) :
    (recipe p q m).Fits ((X.down h).f x) (((X.cap [e] ∅ d).down h).f y) := by
  let t := d + e (b m) + e (b n)
  have km : d + e (b m) ≤ t := (recipe p q n).up _
  have kn : d + e (b n) ≤ t :=
    ((recipe p q m).up _).trans (add_right_comm ..).le
  let x' : ((X.F n).w t).space := ⟨x, (X.F n).mono kn hf.mem⟩
  have mx := X.goes h _ x'.2
  refine (recipe p q m).descend km
    (((X.F m).radReg_empty e).nearPin_of km (p.level n).nonneg le_rfl)
    ⟨_, mx⟩ _ ?_
  have i := ((recipe p q n).up d).trans kn
  have E :
      ((P n).cap ∅ t).f (((X.F n).rawCap e t).f x') =
        ((X.F n).capUp _ _ i).f (((Q n).cap ∅ d).f y) :=
    ((recipe p q n).lhs_up kn ⟨_, hf.mem⟩).symm.trans (by
      rw [hf.eqn]
      exact Fabric.capUp_up ..)
  have E' := congrArg (fun z => ((X.cap _ _ _).down h).f z) E
  dsimp only at E'
  rw [p.ok.cap_down, rawCap_down, up_down, q.ok.cap_down] at E'
  exact E'

private abbrev patch : Warp R D where
  F n := (recipe p q n).new
  down h := X.down h
  goes h := by
    rintro _ _ ⟨_, hf⟩
    exact ⟨_, fits_down p q h hf⟩
  down_self := X.down_self
  down_down := X.down_down

private theorem grabbed_down (h : m ≤ n)
    (x : (((patch p q).F n).w d).space) :
    ((X.cap [e] ∅ d).down h).f ((recipe p q n).grab d x) =
      (recipe p q m).grab d ⟨_, (patch p q).goes h _ x.2⟩ :=
  (fits_down p q h ((recipe p q n).grabbed d x)).unique
    ((recipe p q m).grabbed d ⟨_, (patch p q).goes h _ x.2⟩)

private abbrev exhibit : X.Probe (patch p q) e b := fun n => (recipe p q n).probe

private theorem dec_eq {a : ℝ} (ha : 0 ≤ a) (x : (((patch p q).F n).w d).space) :
    ((((exhibit p q).dec n).op a ha).diag d).f ((((patch p q).F n).rf _ d).f x) =
      ((X.F n).iris e d ha).f ((recipe p q n).grab d x) :=
  (recipe p q n).line.taut_rf ha d x

private theorem establish : (exhibit p q).Licensed P Q where
  good n := (recipe p q n).ok
  pos _ h := h
  peek := by
    intro m n h d t i j x
    obtain ⟨x, rfl⟩ := ((patch p q).F n).rf_surj _ _ x
    rfl
  veil := by
    intro m n h d t i j x
    obtain ⟨x, rfl⟩ := (X.F n).rf_surj _ _ x
    rfl
  dec := by
    intro m n h a ha d x
    obtain ⟨x, rfl⟩ := ((patch p q).F n).rf_surj _ _ x
    rw [dec_eq, ((patch p q).goes h).map_rf, dec_eq, iris_down, grabbed_down]
    rfl
  level n := (recipe p q n).licensed

end

/-- A pair of admissible local factors can be patched into a warp,
yielding a probe with the corresponding license. -/
public theorem exists_licensed {P Q : X.Roll X e} (p : P.Lever b) (q : Q.Lever b) :
    ∃ Y, ∃ w : X.Probe Y e b, w.Licensed P Q :=
  ⟨_, _, establish p q⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

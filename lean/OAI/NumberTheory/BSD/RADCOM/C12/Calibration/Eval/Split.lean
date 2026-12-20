module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Axis
public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Grid
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.BridgeAPI

/-! Splitting computation: level lines and sections give
the product comparison at rows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase

open Coh Sheet CategoryTheory Filter
open scoped Quaternion

variable {W D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*}
  {c : CalBase W a I Z} {κ : Type*} {p : c.Germ κ}
  {r : κ → Z' → Z} {H : Ultrafilter κ} {s : Z' → ℍ}
  (T : Tower)

namespace Germ

abbrev swap : Equiv.Perm ℕ := Equiv.swap 1 3

lemma swap_color : ∀ k ∈ ({3} : Finset ℕ), color (swap k) = color k := by
  simp only [Finset.mem_singleton, forall_eq]; rfl

variable {u u' v v' : HMat ℕ}

lemma swap_width (h : v.Width {3}) : (v.ren swap).Width {1} := by
  simpa [swap] using h.ren swap_color

variable [T.Bridge]

def unaryPen (p : c.Germ κ) (r : κ → Z' → Z) (i : I) (ρ : Setting Z') :=
  p.pen r (p.unaryE T) i ρ

def pairPen (p : c.Germ κ) (r : κ → Z' → Z)
    (i j : I) (ρ τ : Setting Z') (k : κ) :=
  (p.pairE T i j k).eval {1,3} (p.pairRow r ρ τ k)

variable (i j : I)
open Stencil

variable (c) in
omit [T.Bridge] in
private lemma axis3 :
    ∀ k ∈ ({3} : Finset ℕ), ∀ b,
    c.axisPair T i j ≫ T.E.axisAt KB b color k =
      (c.right ≫ c.axis T j) ≫ T.E.axisAt KB b color (swap k) := by
  intro k hk b
  rw [Finset.mem_singleton.mp hk]
  rfl

namespace Good

variable [W.C.Linear KB]

lemma pair_line (h : p.Good r H s) (hu : u.Width {1}) (hv : v.Width {3}) :
    ∀ᶠ k in H, (p.pairE T i j k).line (u+v) =
      ((p.unaryE T i k).line u).pull c.left +
      ((p.unaryE T j k).line (v.ren swap)).pull c.right := by
  filter_upwards [h.tendsto.eventually (line_add (c.axisPair T i j) hu.allowed hv.allowed),
    h.tendsto.eventually (standard hu.allowed), h.tendsto.eventually (standard hv.allowed)]
    with k hadd a b
  rw [pairE, hadd]
  dsimp only [std, unaryE]
  rw [← AG.Line.pull_comp, ← AG.Line.pull_comp]
  rw [T.levelLine_ren hv.on b swap_color swap.injective.injOn (axis3 c T i j)]
  have e := T.levelLine_ren (σ := id) (f := c.axisPair T i j) (g := c.left ≫ c.axis T i)
    hu.on a (fun _ _ => rfl) (Function.injective_id.injOn) (by
      intro j hj b; rw [Finset.mem_singleton.mp hj]; rfl)
  rw [HMat.ren_id] at e
  rw [e]

variable [T.Levels]

lemma pair_sec (h : p.Good r H s)
    (hu : (u'-u).Width {1}) (hv : (v'-v).Width {3})
    {t t'} (ht : t ∈ T.H (u'-u)) (ht' : t' ∈ T.H (v'-v)) :
    ∀ᶠ k in H, (p.pairE T i j k).sec (u+v) (u'+v') (t*t') =
      c.left.comap ((p.unaryE T i k).sec u u' t) *
      c.right.comap ((p.unaryE T j k).sec (v.ren swap) (v'.ren swap) (T.ren swap t')) := by
  filter_upwards [h.tendsto.eventually (T.eventually_level ht),
    h.tendsto.eventually (T.eventually_level ht')] with k a b
  dsimp only [pairE, unaryE, std]
  rw [show u'+v'-(u+v) = u'-u+(v'-v) from add_sub_add_comm .., T.levelSection_mul a b,
    map_mul, ← HMat.ren_sub]
  rw [← T.levelSection_ren hv.on swap_color swap.injective.injOn (axis3 c T i j) b,
    T.levelSection_congr (g := c.left ≫ c.axis T i) hu.on _ a]
  · rfl
  · intro j hj; rw [Finset.mem_singleton.mp hj]; rfl

lemma joint (h : p.Good r H s) (ρ τ) :
    ∃ a, Pen.EvJoint H (p.pairPen T r i j ρ τ) (p.unaryPen T r i ρ)
      (fun k => (p.unaryPen T r j τ k).ren {3} swap) a (Pen.all {1}) (Pen.all {3}) := by
  have hh (k) : ∃ γ,
      (p.pairRow r ρ τ k).Product c.left c.right (p.unaryRow r ρ k) (p.unaryRow r τ k) γ :=
    h.product k _ _
  choose γ hγ using hh
  refine ⟨fun k u v => γ k ((p.unaryE T i k).line u) ((p.unaryE T j k).line (v.ren swap)), ?_⟩
  constructor
  · intro u v hu hv
    filter_upwards [h.pair_line T i j hu hv] with k e
    dsimp only [pairPen, eval]
    rw [e]
    exact (hγ k).on _ _
  · exact fun _ _ => Eventually.of_forall fun k => (hγ k).iso _ _
  · intro u u' v v' t t' hu hu' hv hv' ht ht'
    filter_upwards [h.pair_line T i j hu hv, h.pair_line T i j hu' hv',
      h.pair_sec T i j (HMat.Width.sub hu' hu) (HMat.Width.sub hv' hv) ht ht',
      h.tendsto.eventually (sec_mem (c.axis T i) hu.1 hu'.1 t),
      h.tendsto.eventually (sec_mem (c.axis T j) (swap_width hv).allowed
          (swap_width hv').allowed (T.ren swap t'))] with k e e' es a b
    dsimp only [pairPen, eval]
    rw [e, e', es]
    exact (hγ k).natural _ _ _ _ a b

end Good
end Germ
end OAI.NumberTheory.BSD.RADCOM.C12.CalBase

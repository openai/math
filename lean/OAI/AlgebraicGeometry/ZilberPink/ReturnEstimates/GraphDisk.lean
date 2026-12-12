module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.HorizontalLift
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.VectorFields
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sheet
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.OpenChart

/-!
# The disk following a root chart sheet and horizontal graph
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period OAI.NumberTheory.Transcendence.Groups Matrix _root_.Topology Filter Set Metric MvPolynomial

variable {ι : Type} {i : FI}
variable (X : AffineSystem i) (π : i → ι)

/-- Polynomial lift at output coordinate. -/
def hoist (v : ι → MvPolynomial ι ℂ) :
    ι ⊕ X.n → MvPolynomial (ι ⊕ X.n) ℂ
  | .inl b => rename Sum.inl (v b)
  | .inr b => -(∑ c, (∑ a, rename Sum.inl (v (π a)) *
      rename (Sum.inl ∘ π) (X.ω a b c)) * MvPolynomial.X (Sum.inr c))

lemma eval_hoist (v : ι → MvPolynomial ι ℂ) (z : ι ⊕ X.n → ℂ) (b) :
    eval z (hoist X π v b) =
      glide X π z (fun a => eval (z ∘ Sum.inl) (v a)) b := by
  cases b with
  | inl b => rw [hoist,eval_rename]; rfl
  | inr b =>
    simp [hoist,glide,mulVec,dotProduct,Form.atVec,Matrix.sum_apply,eval_rename]

lemma glide_smul (z : ι ⊕ X.n → ℂ) (k : ℂ) (d : ι → ℂ) :
    glide X π z (k • d) = k • glide X π z d := by
  ext (a|b)
  · rfl
  · simp [glide, Form.atVec, mul_smul, ← Finset.smul_sum,smul_mulVec]

variable [Fintype ι] (j : X.patch) (v : X.n → ℂ)

namespace Root

def graphLift (r : Root ι) (x : ι → ℂ) (d : ℝ) (g : (r.σ → ℂ) → ι → ℂ) :
    Disk (ι ⊕ X.n) r.σ where
  radius := Real.exp (-d)
  g t := horizontal X π j v (g (t + r.param x))
  factor := rename Sum.inl r.pivot
  vector a := hoist X π (r.wind a)

variable {X π j} {r : Root ι} {x : ι → ℂ}

theorem Stem.horizontal (area : InArea X π j r x) (good : X.Good)
    {g} (h : r.Stem x g) :
    AnalyticAt ℂ (horizontal X π j v ∘ g) (r.param x) :=
  (horizontal_jet good v h.analytic
    ((h.tendsto.eventually (area.germ good)).mono (fun _ => area_sector))).1

omit [Fintype ι] in
lemma shift_mem {d} {t} (ht : t ∈ ball 0 (Real.exp (-d))) :
    t + r.param x ∈ r.globe x d := by simpa [globe,dist_eq_norm] using ht

theorem Sheet.graphLift_good {d g}
    (zone : InArea X π j r x) (good : X.Good) (h : r.Sheet x d g)
    (maps : MapsTo g (r.globe x d) (area X π j r x)) :
    (r.graphLift X π j v x d g).Good
      (horizontal X π j v '' area X π j r x) (horizontal X π j v x) := by
  let o := r.graphLift X π j v x d g
  let y := fun t => g (t + r.param x)
  have jet (t) (ht : t ∈ o.patch) :=
    horizontal_jet (y := y) (π := π) (j := j) good v
      ((h.analytic _ (shift_mem ht)).comp (f := (· + r.param x))
        (analyticAt_id.add analyticAt_const) : AnalyticAt ℂ y t)
      (by
        filter_upwards [isOpen_ball.mem_nhds ht] with s hs
        exact area_sector (maps (shift_mem hs)))
  refine ⟨Real.exp_pos _, by simp [graphLift,h.center],
    fun t ht => ⟨y t,maps (shift_mem ht),rfl⟩, ?_,
    fun t ht => (jet t ht).1,?_,?_⟩
  · refine (r.propagate_maps (fun _ => area_mem) zone.connected.isPreconnected
      (fun _ hz _ hg => hg.horizontal v (zone.repoint hz) good)
      AG.zc_zcl zone.self ?_).image_subset
    rw [h.stem.eventually_iff]
    filter_upwards [ball_mem_nhds (r.param x) (Real.exp_pos (-d))] with t ht
    refine AG.subset_zcl ⟨t - r.param x,?_, by simp [graphLift]⟩
    simpa [Disk.patch,graphLift,dist_eq_norm] using ht
  · intro t ht
    simp only [graphLift,eval_rename]
    exact r.pivot_ne (h.base (shift_mem ht))
  · intro t ht a b
    change eval (o.g t) (rename Sum.inl r.pivot) *
      fderiv ℂ (horizontal X π j v ∘ y) t (unitAt a) b =
      eval (o.g t) (hoist X π (r.wind a) b)
    have ode := funext (r.wind_ode (h.stems (shift_mem ht)) a)
    rw [h.right (shift_mem ht)] at ode
    rw [(jet t ht).2, eval_rename, eval_hoist]
    change (eval (y t) r.pivot •
      glide X π (o.g t) (fderiv ℂ y t (unitAt a))) b = _
    rw [← glide_smul, show fderiv ℂ y t = _ from fderiv_comp_add_right _]
    exact congrArg (fun w => glide X π (o.g t) w b) ode

end Root

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

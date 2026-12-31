module
public import OAI.MathematicalPhysics.NewtonianGravity.LegNC
public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear

/-!
# Period modes: NC API

Also density of NC symplectic frames.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open NC
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}
  {p : ℕ}

/-! ### Row endomorphisms and frames -/

namespace RowEnd

variable {α : Type*} {m : Mode} {C : Ctx α}

@[nc] lemma runs_horiz (i : Fin p) : RunsR m C (fun _ => horiz i) := by
  unfold horiz
  nc

@[nc] lemma runs_vert (i : Fin p) : RunsR m C (fun _ => vert i) := by
  unfold vert
  nc

lemma nc_horiz (i : Fin p) : NCConst (horiz i) := by nc

lemma nc_vert (i : Fin p) : NCConst (vert i) := by nc

@[nc] lemma runs_col {B : α → RowEnd p} (hB : RunsR m C B) (i : Fin p) :
    RunsR m C (fun a => (B a).col i) :=
  hB.clm_apply (runs_horiz i)

@[nc] lemma nc_col {B : E → RowEnd p} (hB : NCAt B x) (i : Fin p) :
    NCAt (fun a => (B a).col i) x :=
  hB.clm_apply (.const (nc_horiz i))

@[nc] lemma runs_diagBlock {f : α → Fin p → ℝ} (hf : RunsR m C f) :
    RunsR m C (fun a => diagBlock (f a)) :=
  .clm fun _ hv => .toLp_pi (.pi fun i => (hf.apply i).mul (hv.ofLp_pi.apply i))

@[nc] lemma nc_diagBlock {f : E → Fin p → ℝ} (hf : NCAt f x) :
    NCAt (fun a => diagBlock (f a)) x :=
  .clm fun _ hv => .toLp_pi (.pi fun i => (hf.apply i).mul ((NCAt.const hv).ofLp_pi.apply i))

@[nc] lemma runs_diag {f g : α → Fin p → ℝ} (hf : RunsR m C f) (hg : RunsR m C g) :
    RunsR m C (fun a => diag (f a) (g a)) :=
  .clm fun _ hv =>
    ((runs_diagBlock hf).clm_apply hv.fst).pair ((runs_diagBlock hg).clm_apply hv.snd)

@[nc] lemma nc_diag {f g : E → Fin p → ℝ} (hf : NCAt f x) (hg : NCAt g x) :
    NCAt (fun a => diag (f a) (g a)) x :=
  (nc_diagBlock hf).clm_prodMap (nc_diagBlock hg)

@[nc] lemma runs_topLeft {B : α → RowEnd p} (hB : RunsR m C B) :
    RunsR m C (fun a => (B a).topLeft) :=
  .clm fun _ hv => (hB.clm_apply (hv.pair .zero)).fst

@[nc] lemma nc_topLeft {B : E → RowEnd p} (hB : NCAt B x) :
    NCAt (fun a => (B a).topLeft) x :=
  .clm fun _ hv => (hB.clm_apply ((NCAt.const hv).pair (.const (c := 0) (by nc)))).fst

@[nc] lemma runs_rev : RunsR m C (fun _ => (SiteRow.rev : RowEnd p)) := by
  refine .clm fun _ hv => ?_
  simp only [SiteRow.rev_apply]
  exact hv.fst.pair hv.snd.neg

lemma nc_rev (p : ℕ) : NCConst (SiteRow.rev : RowEnd p) := by nc

@[nc] lemma runs_Ω : RunsR m C (fun _ => Ω p) := by
  refine .clm fun _ hv => .clm fun _ hw => ?_
  simp only [Ω, SiteRow.omega_apply]
  nc

lemma nc_Ω (p : ℕ) : NCConst (Ω p) := by nc

end RowEnd

/-! ### Density on the symplectic group -/

namespace Transvection

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
open Symp

@[nc] lemma runs_shearLin {α : Type*} {m : Mode} {C : Ctx α}
    {σ : α → Bil X} {v : α → X} (hσ : RunsR m C σ) (hv : RunsR m C v) :
    RunsR m C (fun a => shearLin (σ a) (v a)) :=
  .clm fun _ hx => ((hσ.clm_apply hv).clm_apply hx).smul hv

/-- Every symplectic transformation is approximable by NC-constant symplectic
transformations (given an NC-constant form). -/
lemma mem_closure_nc [FiniteDimensional ℝ X] {Ω : Bil X}
    (hs : IsSymp Ω) (hn : NCConst Ω) {A : Lin X X} (hA : Preserves Ω Ω A) :
    A ∈ closure {B | Preserves Ω Ω B ∧ NCConst B} := by
  let S := {B | Preserves Ω Ω B ∧ NCConst B}
  change A ∈ closure S
  have hp := hA.transvProd hs
  clear hA
  induction hp with
  | one =>
    exact subset_closure (s := S) ⟨preserves_one _, by nc⟩
  | transvection v _ t =>
    let f (p : X × ℝ) := transv Ω p.1 p.2
    have hf : Continuous f := continuous_clm_apply.mpr fun x => by
      simp only [f, transv_apply]
      exact continuous_const.add
        ((continuous_snd.mul ((Ω.continuous.comp continuous_fst).clm_apply
          continuous_const)).smul continuous_fst)
    have h : Set.MapsTo f {p | NCConst p} S := fun p hp => by
      change NCConst p at hp
      exact ⟨hs.skew.preserves_transv _ _, show NCConst (transv Ω p.1 p.2) by unfold transv; nc⟩
    exact h.closure hf (x := (v,t)) (dense_ncConst (X × ℝ) (v,t))
  | @mul A B _ _ ha hb =>
    have h : Set.MapsTo (fun p => p.1 * p.2) (S ×ˢ S) S := by
      rintro p ⟨⟨h₁,n₁⟩,⟨h₂,n₂⟩⟩
      exact ⟨h₁.mul h₂, show NCConst (p.1 * p.2) by nc⟩
    apply h.closure continuous_mul (x := (A,B))
    rw [closure_prod_eq]
    exact ⟨ha,hb⟩

end Transvection

lemma RowEnd.Symplectic.mem_closure_nc {B : RowEnd p} (h : B.Symplectic) :
    B ∈ closure {A : RowEnd p | A.Symplectic ∧ NCConst A} :=
  Transvection.mem_closure_nc SiteRow.isSymp_omega (RowEnd.nc_Ω p) h

/-! ### Period prefixes -/

variable {m : E → Mass (SplitIx p)} {g : E → Gain}

@[nc] lemma Leg.nc_S_clm (l : Leg p) {t : E → ℝ}
    (hm : NCAt m x) (ht : NCAt t x) (hp : (m x).Pos) (ht' : 0 < t x) :
    NCAt (fun a => l.S (m a) (t a)) x :=
  .clm fun _ hv => l.nc_S hm ht (.const hv) hp ht'

@[nc] lemma Leg.nc_stepS_clm (l : Leg p) {t : E → ℝ}
    (hm : NCAt m x) (hg : NCAt g x) (ht : NCAt t x)
    (hp : (m x).Pos) (hg' : (g x).Pos) (ht' : 0 < t x) :
    NCAt (fun a => l.stepS (m a) (g a) (t a)) x :=
  .clm fun _ hv => l.nc_stepS hm ht (.const hv) hp ht' hg hg'

variable {P : ℕ}

lemma Route.nc_prefixes {A : E → Fin P → RowEnd p}
    (hA : ∀ i, NCAt (fun a => A a i) x) (i : Fin (P+1)) :
    NCAt (fun a => prefixes (A a) i) x := by
  induction i using Fin.induction with
  | zero => simpa only [prefixes, Fin.induction_zero] using
      (show NCAt (fun _ => (1 : RowEnd p)) x by nc)
  | succ i ih =>
    simp only [prefixes, Fin.induction_succ]
    exact (hA i).clm_mul ih

@[nc] lemma Route.nc_pre (r : Route p P) {t : E → Fin P → ℝ}
    (hm : NCAt m x) (hg : NCAt g x) (ht : NCAt t x)
    (hp : (m x).Pos) (hg' : (g x).Pos) (ht' : ∀ i, 0 < t x i) (i : Fin (P+1)) :
    NCAt (fun a => r.pre (m a) (g a) (t a) i) x := by
  unfold pre
  apply nc_prefixes
  intro j
  exact (r j).nc_stepS_clm hm hg (ht.apply j) hp hg' (ht' j)

lemma HalfModes.Regular.nc_pre {A : Type} {M : HalfModes p P A} [NeZero p]
    {μ : Mass (SplitIx p)} (h : M.Regular μ) (hm : μ.Pos)
    (a : A) (i : Fin (P+1)) :
    NCAt (fun m => M.pre m a i) μ :=
  M.route.nc_pre NCAt.id (.const (h.nc_gain a)) (h.nc_dur a)
    hm (h.valid.self_of_nhds.gain_pos a) (h.valid.self_of_nhds.duration_pos a) i

end OAI.MathematicalPhysics.NewtonianGravity.One

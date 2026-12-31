module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Bills
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stdlim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Tame estimates under smooth composition

In finite dimension, bills at unit price and with growth factor at
least unit are preserved by composition with any fixed smooth function.
This extends to difference estimates via smooth secants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching
open Filter Set
open scoped Topology

variable {z : Zone} {ι : Type*} {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {c : Counter z ι} {T r ε : Hy ℝ} {b : Bool}
variable {f f' : Jet z E} {g : E → F}

omit [FiniteDimensional ℝ E] in
private lemma ap_eq_bilin (u : Jet z (E →L[ℝ] F)) (v : Jet z E) :
    ap u v = bilin (.id ℝ _) u v := rfl

lemma Bill.smooth (hf : Bill c T false f 1) (hT : 1 ≲ T) (hg : ContDiff ℝ ∞ g) :
    Bill c T false (f.post g (fun _ => hg.contDiffAt)) 1 := by
  apply Bill.of_tag
  intro l hl
  induction l using (measure (List.length (α := ι))).wf.induction generalizing F with
  | h l ih =>
    cases l using List.reverseRecOn with
    | nil =>
      have hv : ‖g (f c.x)‖ ≲ 1 := by
        obtain ⟨C, -, hC⟩ :=
          ((near_stdlim _ hf.lo.val).map_nhds hg.continuous.continuousAt).bounded
        refine bound_one_iff.mpr ⟨C, hC.mono (fun h => ?_)⟩
        simpa only [abs_norm] using h.le
      exact ⟨fun _ => hv, by simp only [one_mul]; exact hv.trans hT⟩
    | append_singleton l i =>
      simp only [List.length_append, List.length_singleton] at hl ⊢
      simp only [Ds_snoc, D_post]
      rw [ap_eq_bilin]
      refine tag_bilin _ ?_
      intro p q he
      have hp : p.length < (l ++ [i]).length := by
        rw [List.length_append, List.length_singleton]
        omega
      have h₁ := ih p hp (hg.fderiv_right (m := ∞) (by simp)) (by omega)
      have hn : p.length + (q ++ [i]).length = l.length + 1 := by
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc, he]
      have h₂ := hf.tag (q ++ [i]) (by omega)
      simpa only [hn, Bool.false_or, one_mul, Ds_snoc] using
        h₁.mul h₂ (hn.le.trans (hl.trans c.half)) self_boost

lemma Bill.smooth_sub [CompleteSpace F] (hf : Bill c T false f 1)
    (hf' : Bill c T false f' 1) (hd : Bill c T b (f-f') r)
    (hT : 1 ≲ T) (hg : ContDiff ℝ ∞ g) :
    Bill c T b (f.post g (fun _ => hg.contDiffAt) - f'.post g (fun _ => hg.contDiffAt)) r := by
  obtain ⟨S, hS, he, -⟩ :=
    PDE.exists_secant_on (n := ⊤) (f := g) isClosed_univ isOpen_univ Subset.rfl hg.contDiffOn
  have heq : f.post g (fun _ => hg.contDiffAt) - f'.post g (fun _ => hg.contDiffAt) =
      ((f.pair f').post S (fun _ => hS.contDiffAt)).ap (f-f') :=
    Jet.ext fun _ => he _ trivial _ trivial
  rw [heq]
  simpa only [Bool.false_or, one_mul] using ((hf.pair hf').smooth hT hS).ap hd self_boost

lemma Quote.smooth [CompleteSpace F] (h : Quote c ε T false f f' 1)
    (hT : 1 ≲ T) (hg : ContDiff ℝ ∞ g) :
    Quote c ε T false (f.post g (fun _ => hg.contDiffAt))
      (f'.post g (fun _ => hg.contDiffAt)) 1 :=
  ⟨h.left.smooth hT hg, h.right.smooth hT hg,
    h.left.smooth_sub h.right h.diff hT hg⟩

variable {Z : ι → Jet z (V 4)} {x : ∀ [UIdx], z.Loc} {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma Cap.flat (h : Cap Z x k b f r) : Bill (.flat Z x k) 1 b f r := Cap.bill h

lemma Cap.smooth (hf : Cap Z x k false f 1) (hg : ContDiff ℝ ∞ g) :
    Cap Z x k false (f.post g (fun _ => hg.contDiffAt)) 1 :=
  (hf.flat.smooth .rfl hg).lo

lemma Cap.smooth_sub [CompleteSpace F] (hf : Cap Z x k false f 1)
    (hf' : Cap Z x k false f' 1) (hd : Cap Z x k b (f-f') r)
    (hg : ContDiff ℝ ∞ g) :
    Cap Z x k b (f.post g (fun _ => hg.contDiffAt) - f'.post g (fun _ => hg.contDiffAt)) r :=
  (hf.flat.smooth_sub hf'.flat hd.flat .rfl hg).lo

/-! ## Local composition

The global results suffice: extend smoothly near one or both standard-part
values of the arguments. Then use locality of differentiation.
-/

variable {p p' : E} {u u' : Jet z F}

lemma exists_smooth_pair (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y)
    (hg' : ∀ᶠ y in 𝓝 p', ContDiffAt ℝ ∞ g y) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 p] g ∧ G =ᶠ[𝓝 p'] g := by
  let U := {y | ContDiffAt ℝ ∞ g y}
  have hs : {p, p'} ⊆ interior U := by
    rintro _ (rfl|rfl)
    · exact mem_interior_iff_mem_nhds.mpr hg
    · exact mem_interior_iff_mem_nhds.mpr hg'
  have hf : ContDiffOn ℝ ∞ g (interior U) :=
    fun _ hy => (show ContDiffAt ℝ ∞ g _ from interior_subset hy).contDiffWithinAt
  obtain ⟨G, hG, he⟩ := PDE.exists_global_contDiff le_rfl
    (Set.toFinite {p, p'}).isClosed isOpen_interior hs hf
  exact ⟨G, hG, he _ (by simp), he _ (by simp)⟩

omit [FiniteDimensional ℝ E] in
private lemma local_eq {G : E → F} (hp : Near (𝓝 p) (f x)) (hG : ContDiff ℝ ∞ G)
    (he : G =ᶠ[𝓝 p] g) (hu : Ev (∀ᶠ y in 𝓝 x, u y = g (f y))) :
    Around x (f.post G (fun _ => hG.contDiffAt)) u := by
  filter_upwards [hp.ev (eventually_eventually_nhds.mpr he), hu] with i hi e
  have h : Continuous f.run :=
    f.continuousOn.domRestrict.congr (fun y => f.out_val y)
  filter_upwards [h.continuousAt.eventually hi, e] with y hy ey
  exact hy.trans ey.symm

lemma Bill.local_post (hf : Bill c T false f 1) (hT : 1 ≲ T)
    (hp : Near (𝓝 p) (f c.x)) (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y)
    (he : Ev (∀ᶠ y in 𝓝 c.x, u y = g (f y))) :
    Bill c T false u 1 := by
  obtain ⟨G, hG, heG, -⟩ := exists_smooth_pair hg hg
  exact (hf.smooth hT hG).congr (local_eq hp hG heG he)

lemma Bill.local_post_sub [CompleteSpace F] (hf : Bill c T false f 1)
    (hf' : Bill c T false f' 1) (hd : Bill c T b (f-f') r) (hT : 1 ≲ T)
    (hp : Near (𝓝 p) (f c.x)) (hp' : Near (𝓝 p') (f' c.x))
    (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y)
    (hg' : ∀ᶠ y in 𝓝 p', ContDiffAt ℝ ∞ g y)
    (he : Ev (∀ᶠ y in 𝓝 c.x, u y = g (f y)))
    (he' : Ev (∀ᶠ y in 𝓝 c.x, u' y = g (f' y))) :
    Bill c T b (u-u') r := by
  obtain ⟨G, hG, heG, heG'⟩ := exists_smooth_pair hg hg'
  exact (hf.smooth_sub hf' hd hT hG).congr <|
    (local_eq hp hG heG he).sub (local_eq hp' hG heG' he')

lemma Cap.local_post (hf : Cap Z x k false f 1)
    (hp : Near (𝓝 p) (f x)) (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y)
    (he : Ev (∀ᶠ y in 𝓝 x, u y = g (f y))) :
    Cap Z x k false u 1 :=
  (hf.flat.local_post .rfl hp hg he).lo

lemma Cap.local_post_sub [CompleteSpace F] (hf : Cap Z x k false f 1)
    (hf' : Cap Z x k false f' 1) (hd : Cap Z x k b (f-f') r)
    (hp : Near (𝓝 p) (f x)) (hp' : Near (𝓝 p') (f' x))
    (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y)
    (hg' : ∀ᶠ y in 𝓝 p', ContDiffAt ℝ ∞ g y)
    (he : Ev (∀ᶠ y in 𝓝 x, u y = g (f y)))
    (he' : Ev (∀ᶠ y in 𝓝 x, u' y = g (f' y))) :
    Cap Z x k b (u-u') r :=
  (hf.flat.local_post_sub hf'.flat hd.flat .rfl hp hp' hg hg' he he').lo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

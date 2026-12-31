module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.FourierAPI

/-!
# Joint plots for families and operators

`Joint` and `Cell` are abbreviations to estimate a family indexed by
parameters, jointly in those and spatial variables. The latter uses a
given scale in the spatial variables.

`Both` asks parametric continuity (`Arrives`) treating parameters as
additional spatial variables; this is continuity with respect to another
index set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PJ Ultra.Grow

open Ultra Matrix Filter Set EAlg Render Cyl
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

variable {P E F G Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Joint (b : Budget) (A : Hy ℝ) (f : Hy (P → E → F)) (p : Hy P) (z : Hy E) :=
  AllJetAt b A (fun y => f y.1 y.2) (p,z)

abbrev Cell (b : Budget) (l A : Hy ℝ) (f : Hy (P → E → F)) (p : Hy P) (z : Hy E) :=
  AllJetAt b A (fun y => f y.1 (z + l • y.2)) (p,0)

variable {b : Budget} {l c A B : Hy ℝ} {p : Hy P} {z : Hy E} {f g : Hy (P → E → F)}

lemma Cell.add (hf : Cell b l A f p z) (hg : Cell b l A g p z) :
    Cell b l A (fun q y => f q y + g q y) p z := by pjet [hf,hg]

section
variable {x : Hy Y}

lemma jet_center (b : Budget) (x : Hy Y) : AllJetAt b 1 (fun y => y-x) x := by
  have h : AllJetAt b 1 (fun y => y) (-x+x) := by
    simpa only [neg_add_cancel] using
      (AllJetAt.id (E := Y) (x := 0) (b := b) (by ugrow []))
  simpa only [sub_eq_neg_add] using h.comp_add_left (-x)

lemma jet_center_comp {u : Hy (Y → E)} {g : Hy (E → F)}
    (hg : AllJetAt b A g z) (he : Ev (u x = z))
    (hu : AllJetAt b 1 (fun y => u y - z) x) :
    AllJetAt b A (fun y => g (u y)) x :=
  (hg.congr_point (he.mono fun e => e.symm)).comp_centered <|
    hu.congr (he.mono fun e => by rw [e])

lemma jet_center_fst (b : Budget) (p : Hy P) (z : Hy E) :
    AllJetAt b 1 (fun y => y.1 - p) (p,z) := (jet_center b (p,z)).fst

lemma jet_center_snd (b : Budget) (p : Hy P) (z : Hy E) :
    AllJetAt b 1 (fun y => y.2 - z) (p,z) := (jet_center b (p,z)).snd

lemma jet_snd_zero (b : Budget) (p : Hy P) :
    AllJetAt b 1 (fun y => y.2) (p,(0:E)) := by
  simpa only [sub_zero] using jet_center_snd (E := E) b p 0

end

namespace Joint

lemma mono (hf : Joint b A f p z) (h : A ≲[b] B) : Joint b B f p z :=
  AllJetAt.mono hf h

lemma congr (hf : Joint b A f p z)
    (he : Ev (∀ᶠ y in 𝓝 (p,z), g y.1 y.2 = f y.1 y.2)) :
    Joint b A g p z :=
  AllJetAt.congr hf he

lemma probe {x : Hy Y} {u : Hy (Y → P)} {v : Hy (Y → E)} (hf : Joint b A f p z)
    (heu : Ev (u x = p)) (hev : Ev (v x = z))
    (hu : AllJetAt b 1 (fun y => u y - p) x)
    (hv : AllJetAt b 1 (fun y => v y - z) x) :
    AllJetAt b A (fun y => f (u y) (v y)) x :=
  jet_center_comp (u := fun y => (u y,v y)) hf
    ((heu.and hev).mono fun h => Prod.ext h.1 h.2) (hu.prodMk hv)

lemma first {g : Hy (P → F)} (hg : AllJetAt b A g p) (z : Hy E) :
    Joint b A (fun q _ => g q) p z :=
  hg.comp_centered (f := Prod.fst) (jet_center_fst b p z)

lemma second {g : Hy (E → F)} (hg : AllJetAt b A g z) (p : Hy P) :
    Joint b A (fun _ => g) p z :=
  hg.comp_centered (f := Prod.snd) (jet_center_snd b p z)

lemma fix (hf : Joint b A f p z) : AllJetAt b A (f p) z :=
  hf.probe (u := fun _ => p) (v := fun y => y) (.of_forall rfl) (.of_forall rfl)
    (by simp only [sub_self]; exact .zero) (jet_center b z)

lemma cell (hf : Joint b A f p z) (hl : l ≲[b] 1) : Cell b l A f p z :=
  hf.probe (x := (p,(0:E))) (u := Prod.fst) (v := fun y => z + l • y.2)
    (.of_forall rfl) (.of_forall (by simp)) (jet_center_fst b p 0)
    (by simp only [add_sub_cancel_left]; pjet [hl,jet_snd_zero (E := E) b p])

end Joint

namespace Cell

lemma jet (hf : Cell b l A f p z) :
    Joint b A (fun q y => f q (z+l • y)) p 0 := hf

lemma val (hf : Cell b l A f p z) : ‖f p z‖ ≲[b] A := by
  simpa only [smul_zero,add_zero] using AllJetAt.val hf

lemma mono (hf : Cell b l A f p z) (h : A ≲[b] B) : Cell b l B f p z :=
  AllJetAt.mono hf h

lemma mono_budget {b' : Budget} (hf : Cell b l A f p z) (h : b ≤ b') :
    Cell b' l A f p z :=
  AllJetAt.mono_budget hf h

lemma congr (hf : Cell b l A f p z)
    (he : Ev (∀ᶠ y in 𝓝 (p,z), g y.1 y.2 = f y.1 y.2)) :
    Cell b l A g p z := by
  refine AllJetAt.congr hf (he.mono fun {i} h => ?_)
  have hc : Tendsto (fun y => (y.1,z+l • y.2)) (𝓝 (p,0)) (𝓝 (p,z)) := by
    have g : ContinuousAt (fun y => (y.1,z+l • y.2)) (p,0) := by fun_prop
    simpa only [ContinuousAt,smul_zero,add_zero] using g
  exact hc.eventually h

lemma probe {x : Hy Y} {u : Hy (Y → P)} {v : Hy (Y → E)}
    (hf : Cell b l A f p z) (hl : Ev (0 < l))
    (heu : Ev (u x = p)) (hev : Ev (v x = z))
    (hu : AllJetAt b 1 (fun y => u y - p) x)
    (hv : AllJetAt b l (fun y => v y - z) x) :
    AllJetAt b A (fun y => f (u y) (v y)) x := by
  have h := hf.jet.probe (x := x) (u := u) (v := fun y => l⁻¹ • (v y-z))
    heu (hev.mono fun e => by rw [e,sub_self,smul_zero]) hu
    (by simp only [sub_zero]; pjet [hv,hl])
  refine h.congr (hl.mono fun e => .of_forall fun _ => ?_)
  dsimp only
  rw [smul_inv_smul₀ e.ne',add_sub_cancel]

lemma shrink (hf : Cell b l A f p z) (hl : Ev (0 < l)) (hc : c ≲[b] l) :
    Cell b c A f p z :=
  hf.probe (x := (p,(0:E))) (u := Prod.fst) (v := fun y => z + c • y.2)
    hl (.of_forall rfl) (.of_forall (by simp)) (jet_center_fst b p 0)
    (by simp only [add_sub_cancel_left]; pjet [hc,jet_snd_zero (E := E) b p])

lemma joint (hf : Cell b l A f p z) (hl : Ev (0 < l)) (hc : 1 ≲[b] l) :
    Joint b A f p z :=
  hf.probe (x := (p,z)) (u := Prod.fst) (v := Prod.snd)
    hl (.of_forall rfl) (.of_forall rfl) (jet_center_fst b p z) ((jet_center_snd b p z).mono hc)

lemma unit : Cell b 1 A f p z ↔ Joint b A f p z :=
  ⟨fun h => h.joint (.of_forall one_pos) (by ugrow []),
   fun h => h.cell (by ugrow [])⟩

lemma cd (hf : Cell b l A f p z) (hl : Ev (0 < l)) (n : ℕ) :
    Ev (ContDiffAt ℝ n (fun y => f y.1 y.2) (p,z)) :=
  (((hf n).cd).and hl).mono fun {i} h => by
    have u : ContDiffAt ℝ n (fun y => (y.1,l⁻¹ • (y.2-z))) (p,z) := by fun_prop
    have hz : l⁻¹ • (z-z) = 0 := by simp
    have c := h.1
    rw [← hz] at c
    refine (c.comp (p,z) u).congr_of_eventuallyEq (.of_forall fun y => ?_)
    dsimp only [Function.comp_apply]
    rw [smul_inv_smul₀ h.2.ne',add_sub_cancel]

lemma first {g : Hy (P → F)} (hg : AllJetAt b A g p) (z : Hy E) :
    Cell b l A (fun q _ => g q) p z :=
  Joint.first hg _

lemma second {g : Hy (X → F)} {z : Hy X}
    (hg : RoundAt b l A g z) (p : Hy P) :
    Cell b l A (fun _ => g) p z :=
  Joint.second hg.jet p

lemma fix {f : Hy (P → X → F)} {z : Hy X} (hf : Cell b l A f p z) :
    RoundAt b l A (f p) z :=
  hf.jet.fix

end Cell

open ContinuousLinearMap

def sliceD (P E F : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ((P × E) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
  (compL ℝ E (P × E) F).flip (inr ℝ P E)

lemma slice_deriv {f : P → E → F} {q : P} {y : E}
    (h : DifferentiableAt ℝ (fun t => f t.1 t.2) (q,y)) :
    fderiv ℝ (f q) y = sliceD P E F (fderiv ℝ (fun t => f t.1 t.2) (q,y)) := by
  have d : HasFDerivAt (fun w => (q,w)) (inr ℝ P E) y :=
    (hasFDerivAt_const q y).prodMk (hasFDerivAt_id y)
  exact (h.hasFDerivAt.comp y d).fderiv

lemma Joint.fd (hf : Joint b A f p z) :
    Joint b A (fun q => fderiv ℝ (f q)) p z := by
  refine (hf.fderiv.map (sliceD P E F)).congr ((hf 1).cd.mono fun h => ?_)
  filter_upwards [h.eventually (by simp)] with y hy
  exact slice_deriv (hy.differentiableAt (by simp))

lemma Cell.fd (hf : Cell b l A f p z) (hl : Ev (0 < l)) :
    Cell b l (A/l) (fun q => fderiv ℝ (f q)) p z := by
  have hd := hf.jet.fd.const_smul (c := l⁻¹) (B := l⁻¹) (by ugrow [])
  refine (hd.mono (by ugrow [])).congr ?_
  refine hl.mono fun h => .of_forall fun y => ?_
  dsimp only
  rw [fderiv_comp_smul (f := fun w => f y.1 (z+w)),fderiv_comp_add_left,inv_smul_smul₀ h.ne']

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : Hy (P → (ι → ℝ) → F)} {z : Hy (ι → ℝ)}

lemma Joint.pd (hf : Joint b A f p z) (i : ι) :
    Joint b A (fun q => pd i (f q)) p z :=
  hf.fd.map (apply ℝ F (Pi.single i 1))

lemma Cell.pd (hf : Cell b l A f p z) (hl : Ev (0 < l)) (i : ι) :
    Cell b l (A/l) (fun q => pd i (f q)) p z :=
  (hf.fd hl).map (apply ℝ F (Pi.single i 1))

end

/-! ## Parametric continuity -/

variable {I : Type*} [TopologicalSpace I] {K : Hy (Set I)}
  {t : Hy I} {x : Hy E} {f : Hy (I → E → F)}

namespace Arrives

lemma smooth (g : Hy (F → G)) (hf : Arrives K f t x)
    (hg : Ev (ContDiffAt ℝ ∞ g (f t x))) :
    Arrives K (fun u y => g (f u y)) t x :=
  hf.post fun _ => hg.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)

lemma map (L : F →L[ℝ] G) (hf : Arrives K f t x) :
    Arrives K (fun u y => L (f u y)) t x :=
  hf.smooth _ (.of_forall L.contDiff.contDiffAt)

lemma fst {f : Hy (I → E → F × G)} (hf : Arrives K f t x) :
    Arrives K (fun u y => (f u y).1) t x :=
  hf.map (ContinuousLinearMap.fst ..)

lemma snd {f : Hy (I → E → F × G)} (hf : Arrives K f t x) :
    Arrives K (fun u y => (f u y).2) t x :=
  hf.map (ContinuousLinearMap.snd ..)

lemma zero : Arrives K (fun _ _ => (0:F)) t x := constant _

lemma neg (hf : Arrives K f t x) :
    Arrives K (fun u y => -f u y) t x :=
  hf.smooth _ (.of_forall contDiffAt_id.neg)

lemma bilinear {g : Hy (I → E → G)} (L : F →L[ℝ] G →L[ℝ] Y)
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => L (f u y) (g u y)) t x :=
  (hf.map L).clm_apply hg

lemma sum {ι : Type*} {s : Finset ι} {f : Hy (ι → I → E → F)}
    (hf : ∀ i ∈ s, Arrives K (f i) t x) :
    Arrives K (fun u y => ∑ i ∈ s, f i u y) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (F := F) (K := K) (t := t) (x := x)
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

lemma pi {ι : Type*} [Fintype ι] {f : Hy (I → E → ι → F)}
    (hf : ∀ i, Arrives K (fun u y => f u y i) t x) :
    Arrives K f t x := by
  intro n
  exact (Filter.eventually_all.mpr fun i => hf i n).mono fun _ h => TendsCAt.pi h

lemma apply {ι : Type*} [Fintype ι] {f : Hy (I → E → ι → F)}
    (hf : Arrives K f t x) (i : ι) :
    Arrives K (fun u y => f u y i) t x :=
  hf.map (ContinuousLinearMap.proj i)

lemma pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : Hy (ι → ℝ)} {f : Hy (I → (ι → ℝ) → F)}
    (hf : Arrives K f t x) (i : ι) :
    Arrives K (fun u => pd i (f u)) t x :=
  hf.fderiv.clm_apply (constant (Pi.single i 1))

section
open SmoothBranching.Extensions
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

lemma dot {f g : Hy (I → E → ι → ℝ)}
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y ⬝ᵥ g u y) t x :=
  hf.bilinear dotProductB hg

lemma mm {f : Hy (I → E → Matrix ι κ ℝ)} {g : Hy (I → E → Matrix κ μ ℝ)}
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y * g u y) t x :=
  hf.bilinear matrixMulB hg

lemma mv {f : Hy (I → E → Matrix ι κ ℝ)} {g : Hy (I → E → κ → ℝ)}
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y *ᵥ g u y) t x :=
  hf.bilinear mulVecB hg

lemma transpose {f : Hy (I → E → Matrix ι κ ℝ)} (hf : Arrives K f t x) :
    Arrives K (fun u y => (f u y)ᵀ) t x :=
  hf.smooth _ (.of_forall contDiffAt_id.matrix_transpose)

variable [DecidableEq ι] {f : Hy (I → E → Matrix ι ι ℝ)}

lemma minv (hf : Arrives K f t x) (h : Ev ((f t x).det ≠ 0)) :
    Arrives K (fun u y => (f u y)⁻¹) t x :=
  hf.smooth _ (h.mono fun h => contDiffAt_id.matrix_inv h)

lemma det (hf : Arrives K f t x) :
    Arrives K (fun u y => (f u y).det) t x :=
  hf.smooth _ (.of_forall contDiffAt_id.matrix_det)

end

variable {g : Hy (I → E → ℝ)}

lemma pow (hg : Arrives K g t x) (n : ℕ) :
    Arrives K (fun u y => g u y ^ n) t x :=
  hg.smooth _ (.of_forall (contDiffAt_id.pow n))

lemma inv (hg : Arrives K g t x) (h : Ev (g t x ≠ 0)) :
    Arrives K (fun u y => (g u y)⁻¹) t x :=
  hg.smooth _ (h.mono fun h => contDiffAt_id.inv h)

lemma abs (hg : Arrives K g t x) (h : Ev (g t x ≠ 0)) :
    Arrives K (fun u y => |g u y|) t x :=
  hg.smooth _ (h.mono fun h => smooth_abs contDiffWithinAt_id h)

lemma sqrt (hg : Arrives K g t x) (h : Ev (g t x ≠ 0)) :
    Arrives K (fun u y => √(g u y)) t x :=
  hg.smooth _ (h.mono fun h => contDiffAt_id.sqrt h)

lemma sin (hg : Arrives K g t x) : Arrives K (fun u y => Real.sin (g u y)) t x :=
  hg.smooth _ (.of_forall Real.contDiff_sin.contDiffAt)

lemma cos (hg : Arrives K g t x) : Arrives K (fun u y => Real.cos (g u y)) t x :=
  hg.smooth _ (.of_forall Real.contDiff_cos.contDiffAt)

lemma exp (hg : Arrives K g t x) : Arrives K (fun u y => Real.exp (g u y)) t x :=
  hg.smooth _ (.of_forall Real.contDiff_exp.contDiffAt)

lemma thenAt {v : Hy (I → F → G)} {z : Hy F}
    (hf : Arrives K f t x) (he : Ev (f t x = z)) (hv : Arrives K v t z) :
    Arrives K (fun u y => v u (f u y)) t x :=
  hf.andThen (hv.congr_point (.of_forall rfl) (he.mono fun e => e.symm))

lemma eval_const (hf : Arrives K f t x) (y : Hy Y) :
    Arrives K (fun u _ => f u x) t y :=
  (constant x).andThen hf

lemma integral {h : Hy (I → E → ℝ)} {r : Hy (I → E × ℝ → F)}
    (hg : Arrives K g t x) (hh : Arrives K h t x)
    (hr : ∀ v : Hy ℝ, Ev (v ∈ uIcc (g t x) (h t x)) → Arrives K r t (x,v)) :
    Arrives K (fun u y => ∫ s in g u y..h u y, r u (y,s)) t x := by
  intro n
  have e : Ev (∀ v ∈ uIcc (g t x) (h t x), TendsCAt n (𝓝[K] t) r (r t) (x,v)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hv => hr _ hv n
  filter_upwards [hg n,hh n,e] with i hg hh he using hg.integral hh he (by simp)

end Arrives

abbrev Both (K : Hy (Set I)) (f : Hy (I → P → E → F)) (t : Hy I) (p : Hy P) (z : Hy E) :=
  Arrives K (fun u y => f u y.1 y.2) t (p,z)

namespace Both
variable {f : Hy (I → P → E → F)}

lemma fd (hf : Both K f t p z) :
    Both K (fun u q => fderiv ℝ (f u q)) t p z :=
  fun n => (hf (n+1)).mono fun h => h.fderiv2 (by norm_cast)

lemma pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : Hy (ι → ℝ)} {f : Hy (I → P → (ι → ℝ) → F)}
    (hf : Both K f t p z) (i : ι) :
    Both K (fun u q => pd i (f u q)) t p z :=
  hf.fd.clm_apply (.constant (Pi.single i 1))

lemma first {g : Hy (I → P → F)} (hg : Arrives K g t p) (z : Hy E) :
    Both K (fun u q _ => g u q) t p z :=
  (Arrives.id (x := (p,z))).fst.andThen hg

lemma second {g : Hy (I → E → F)} (hg : Arrives K g t z) (p : Hy P) :
    Both K (fun u _ => g u) t p z :=
  (Arrives.id (x := (p,z))).snd.andThen hg

lemma probe {u : Hy (I → Y → P)} {v : Hy (I → Y → E)} {y : Hy Y}
    (hf : Both K f t (u t y) (v t y)) (hu : Arrives K u t y) (hv : Arrives K v t y) :
    Arrives K (fun a w => f a (u a w) (v a w)) t y :=
  (hu.prodMk hv).andThen hf

lemma fix (hf : Both K f t p z) :
    Arrives K (fun u => f u p) t z :=
  hf.probe (.constant p) .id

lemma congr {g : Hy (I → P → E → F)} (hf : Both K f t p z) (ht : Ev (t ∈ K))
    (he : Ev (∀ᶠ y in 𝓝[K] t ×ˢ 𝓝 (p,z), f y.1 y.2.1 y.2.2 = g y.1 y.2.1 y.2.2)) :
    Both K g t p z :=
  Arrives.congr hf ht he

end Both

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

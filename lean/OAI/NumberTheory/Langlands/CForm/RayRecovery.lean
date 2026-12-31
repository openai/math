module

public import OAI.NumberTheory.Langlands.CForm.RayFormula
import OAI.NumberTheory.Langlands.CForm.ChipRay
import OAI.NumberTheory.Langlands.CForm.Plateau

/-!
# Recovery of the inclusive threshold by infimum
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.CForm
open scoped Ac
open EBT

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}
variable {x y : CForm P} {F : Score2 (Sb P)} {a b t : ℝ}


open Filter
open scoped Topology

variable {s d : ℝ}

def glimpse (x : CForm P) (F : Score2 (Sb P)) (t s d : ℝ) :=
  (eshift (advance x (F.scale t)) (-(t*s)) ⊓ x) ⊔ eshift x (-d)

theorem le_glimpse (ht : 0 ≤ t) :
    chip (eshift x (-d)) (F.ge s) d ≤ glimpse x F t s d := by
  rw [chip_le,eshift_add,neg_add_cancel,eshift_zero,glimpse]
  refine ⟨le_sup_right,le_trans ?_ (mono_restrict _ le_sup_left)⟩
  rw [restrict_inf,le_inf_iff,restrict_eshift]
  refine ⟨?_,le_rfl⟩
  rw [← eshift_le_eshift _ _ (t*s),eshift_add,neg_add_cancel,eshift_zero,← restrict_eshift]
  exact ray_restrict ht s

theorem glimpse_le (hd : 0 ≤ d) : glimpse x F t s d ≤ x :=
  sup_le inf_le_right (by simpa using eshift_mono (le_refl x) (neg_nonpos.mpr hd))

theorem glimpse_project (ht : 0 < t) (ha : t*a + -(t*s) ≤ -d) :
    project (F.ge a).proj_epic (glimpse x F t s d) ≤
      project (F.ge a).proj_epic (eshift x (-d)) := by
  rw [glimpse,project_sup]
  refine sup_le (le_trans (mono_project _ inf_le_left) ?_) le_rfl
  have h : High (F.scale t) x (advance x (F.scale t)) :=
    le_advance.mp le_rfl
  have c := h.ge (t*a)
  rw [ge_mul _ ht,mul_div_cancel_left₀ _ ht.ne'] at c
  rw [project_eshift]
  refine (eshift_mono c le_rfl).trans ?_
  rw [← project_eshift,eshift_add]
  exact mono_project _ (eshift_mono le_rfl ha)

theorem glimpse_estimate (hd : 0 ≤ d) (ht : 0 < t)
    (lt : a < s) (ha : t*a + -(t*s) ≤ -d) :
    egap (glimpse x F t s d) (chip (eshift x (-d)) (F.ge s) d) ≤
      ENNReal.ofReal (rk (F.ge a) - rk (F.ge s)) * ENNReal.ofReal d := by
  let U := F.ge s
  let V := F.ge a
  let y := chip (eshift x (-d)) U d
  let z := glimpse x F t s d
  have h : y ≤ z := le_glimpse ht.le
  have floor : eshift x (-d) ≤ y := le_chip ..
  have ceil : z ≤ eshift (eshift x (-d)) d := by simpa using (glimpse_le (x := x)
    (F := F) (t := t) (s := s) hd)
  have null : gapOn z y U = 0 := by
    apply egap_zero.mpr
    unfold y
    rw [restrict_chip _ _ hd,← restrict_eshift]
    exact mono_restrict _ ceil
  rw [egap_restrict_project V.short h, egap_zero.mpr (show project V.proj_epic z ≤ _
    from (glimpse_project ht ha).trans (mono_project _ floor)),add_zero]
  have e := gapOn_le (show U ≤ V from F.ge_antitone lt.le) h d
    (mono_restrict _ floor) (mono_project _ ceil)
  rwa [null,zero_add] at e

/-- P1 calculus:recover. The infimum is the inclusive saturated prefix
over that floor, i.e. `chip`. -/
theorem recover (x : CForm P) (F : Score2 (Sb P)) (s : ℝ) (hd : 0 ≤ d) :
    IsGLB ((fun t => glimpse x F t s d) '' Set.Ici 0)
      (chip (eshift x (-d)) (F.ge s) d) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact le_glimpse ht
  intro y hy
  have lim : Tendsto (fun a => rk (F.ge a)) (𝓝[<] s) (𝓝 (rk (F.ge s))) :=
    (continuous_rk.tendsto _).comp (F.tendsto_ge_left s)
  have lim' : Tendsto (fun a => ENNReal.ofReal (rk (F.ge a) - rk (F.ge s)) * ENNReal.ofReal d)
      (𝓝[<] s) (𝓝 0) := by
    simpa only [ENNReal.ofReal_mul' hd,sub_self,zero_mul,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((lim.sub_const (rk (F.ge s))).mul_const d)
  apply egap_zero.mp
  refine le_zero_iff.mp (ge_of_tendsto lim' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha : a < s := ha
  let t := (d+1)/(s-a)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have e : t*(s-a) = d+1 := div_mul_cancel₀ _ (by linarith)
  refine le_trans ?_ (glimpse_estimate (x := x) hd ht ha (by linarith))
  exact egap_mono (hy ⟨t,ht.le,rfl⟩) le_rfl

end OAI.NumberTheory.Langlands.CForm

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Spherical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Spherical stations and stirring

PRS I.K. Start with the spherical station's arenas and cone tests and
use robustness for a nearby stirred station. Identify the sheets from
joint horizon persistence with those arenas to conclude north-south on both.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix
open Bichar Cyl Geometry Flight Geometry.Sheet Ultra Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {S : Box}

lemma css_echo {h : Fabric}
    (css : ∀ a : ℝ, 0 < a → ∀ x, h (a • x) = h x) : Echo 1 h :=
  css _ (zpow_pos (by norm_num) _)

lemma echo (H : S.High 20) : Echo 1 S.g := css_echo (fun _ => H.css)

lemma cd (H : S.High 20) : IsCd 20 S.g := ⟨H.g_zero, fun hx => H.g_cd hx⟩

section Round

variable [RayAPI] [CSSAPI] [BasinAPI] [Course.API]

lemma make (H : S.High 20) (hκ : ∀ i, S.p.κ i < 1 / ((n:ℝ) + 5)) :
    RoundBox S n := by
  have he (i) : sheet S.g i = round := Course.sheet_eq (arena H i)
  refine ⟨H, ⟨by decide, echo H, (cd H).of_le (by decide), H.base, ?_, ?_⟩, he⟩
  · intro i
    rw [he]
    exact ⟨_, (hκ i).trans_le (one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (by norm_num))), arena H i⟩
  · intro i s x
    rw [he]
    change (0.1 : ℝ) < _
    norm_num

lemma bare [BasicAPI] [LabelAPI] (H : S.High 20) (hκ : ∀ i, S.p.κ i < 1 / ((n:ℝ) + 5))
    (hc : ∀ i, S.p.c i ≠ -1) : Course.Bare n 1 S.g :=
  (make H hκ).bare hc

end Round

/-- Small spoke perturbations of close probes at close stations remain close
to the original station. -/
lemma ball {g h : Fabric} {f k : Hy Fabric} {u ε : Hy ℝ}
    (ch : (cdGauge 20).mem h)
    (tf : Ev (cdGauge 20 (f-g) ε)) (tk : Ev (cdGauge 20 (k-h) ε))
    (tε : Tendsto (@ε) uf (𝓝 0)) (tu : Tendsto (@u) uf (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Ev (cdGauge 5 ((f + u • k) - g) δ) := by
  obtain ⟨M, hM⟩ := ch
  have t := tε.add (tu.abs.mul (tε.add_const M))
  rw [abs_zero, zero_mul, add_zero] at t
  filter_upwards [tf, tk, t.eventually (ge_mem_nhds hδ)] with i hf hk hlt
  have hc := (cdGauge_valid _).add hk hM
  rw [sub_add_cancel] at hc
  rw [add_sub_right_comm]
  exact CdBall.lower (CdBall.mono ((cdGauge_valid _).add hf ((cdGauge_valid _).smul _ hc)) hlt)
    (by decide)

def Found (m : Met) : Prop :=
  ∃ F : Sheet, F.Valid m ∧ (∀ t x, F.r t x < radius) ∧
    ∃ n s, F.NS m (-1) (fun _ => n) (fun _ => s)

lemma stirred [Course.API] {g : Fabric} (b : Course.Bare n 1 g)
    (h : ∀ i, Found (shrink i g)) : Course n 1 g := by
  refine ⟨b, fun i => ?_⟩
  obtain ⟨F, v, s, x, y, ns⟩ := h i
  have p : Poles g i 1 (fun _ => x) (fun _ => y) :=
    ⟨by rw [b.sheet_eq_of_valid v (fun t x => (s t x).le)]; exact ns, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨e, e'⟩ := b.poles_eq p
  rwa [e,e']

lemma path_eq (g h : Fabric) (i : Bool) (t : ℝ) :
    shrink i (g + t • h) = path g h i t := by
  change gi (face i (g + t • h)) = _
  rw [face_add, face_smul, gi, back_add, back_smul]
  rfl

variable [RayAPI] [CSSAPI] [ParameterAPI]

variable [BasinAPI] [LabelAPI] [BasicAPI] [Course.API]

/-- From bare geometry and good readings at the station, the full geometry is
guaranteed locally on the stirred path. Here positive amplitude must be
small; it can be arbitrarily small relative to the other closeness data. -/
lemma stir (H : S.High 20)
    (hκ : ∀ i, S.p.κ i < 1 / ((n:ℝ) + 5))
    (hc : ∀ i, S.p.c i ≠ -1)
    {h : Fabric} (ch : IsCd 20 h) (css : ∀ a : ℝ, 0 < a → ∀ x, h (a • x) = h x)
    (rh : GoodRead S.g h) :
    ∃ ε > 0, ∀ (S' : Box), S'.High 20 → cdGauge 20 (S'.g - S.g) ε →
      ∀ k : Fabric, (∀ a : ℝ, 0 < a → ∀ x, k (a • x) = k x) →
        cdGauge 20 (k - h) ε → ∀ t : ℝ, 0 < t → t < ε →
          Course n 1 (S'.g + t • k) := by
  obtain ⟨δ, hδ, robust⟩ := (bare H hκ hc).bare_robust
  apply tiny_exists; intro ε hε
  apply ev_forall.mpr; intro S'
  apply ev_imp.mpr; intro H'
  apply ev_imp.mpr; intro b'
  apply ev_forall.mpr; intro k
  apply ev_imp.mpr; intro ck
  apply ev_imp.mpr; intro bk
  apply ev_forall.mpr; intro t
  apply ev_imp.mpr; intro pos
  apply ev_imp.mpr; intro lt
  have ht : Tendsto (@t) uf (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε.tendsto
      (pos.mono fun p => p.le) (lt.mono fun p => p.le)
  have turn (i) : Turns S.g h i S'.g k :=
    ⟨still H i, g_steady i css,
      (H'.and ck).mono fun p => ⟨still p.1 i, g_steady i p.2⟩,
      fun z => (tiny_g (by decide) (tiny_ball hε b' (cd H)) i z).of_le (by decide),
      fun z => (tiny_g (by decide) (tiny_ball hε bk ch) i z).of_le (by decide)⟩
  have found : Ev (∀ i, Found (path S'.g k i t)) :=
    eventually_all.mpr fun i => (turn i).ns rh ht pos
  filter_upwards [found, H', ck,
    ball ((css_echo css).cd_mem (by decide) ch) b' bk hε.tendsto ht hδ] with j f a e d
  refine stirred (robust _ d (fun x => ?_)) (fun i => by rw [path_eq]; exact f i)
  simp only [Pi.add_apply, Pi.smul_apply, echo a x, css_echo e x]

public theorem provider [Damping.CycleAPI] [ReverseAPI] : API where
  gentle H := gentle H
  bare H := bare H
  ef H h cd i v Z ss sa g := ef H i g h cd v Z ss sa
  target _ _ _ := target
  mix H := mix H
  neighborhood H := neighborhood H
  stir H := stir H

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Eye.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

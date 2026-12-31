module

public import OAI.NumberTheory.Langlands.PassiveReading
public import OAI.NumberTheory.Langlands.EN.Screen.ScreenLimit
public import OAI.NumberTheory.Langlands.EN.Screen.Keys

/-!
# Turning passive cuts

Macro gates from sequences of micro gates. Equivariance of cuts of
passive rays, in particular horizontal poles. Used in W before/after shear.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Screen.Limit

open Langlands

open Langlands.Lab _root_.Filter
open scoped _root_.Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K}
variable {Gs : (i : I) → Geo (F.K i)} {G : Geo K} {A : Lab K}
variable {Xs : I → BTProb} {X : BTProb} {D : I → PosReal} {σ : ULScale I}
variable {L : GeoUL E σ Gs G} {H : BTProb.Limit F.U D Xs X}
variable {s : ∀ i, Screen (Gs i) (E.seq A i) (Xs i)} {S : Screen G A X}
variable (sm : SmoothingAPI.{0}) (h : Screen.Limit L H s S)
variable (key : ∀ i, (s i).Keys) (w : PosReal)
variable {e : Gate A A} {g : ∀ i, Gate (E.seq A i) (E.seq A i)}
variable (he : (E.base A).Reps (E.base A) e (fun i => g i))

include sm h he in
lemma cuts_push {r r' : ℝ → State G A}
    (hr : IsBTRay 0 (fun t => S.view (r t))) (hr' : IsBTRay 0 (fun t => S.view (r' t)))
    (eqn : ∀ t : ℝ, 0 ≤ t → push e (r t) = r' t) {c}
    (hc : (H.win w).Cuts c (H.flag w (fun t => S.view (r t)))) :
    (H.win w).Cuts (fun i t => (key i).win (g i) (w * D i) (c i t))
      (H.flag w (fun t => S.view (r' t))) := by
  -- Induced map on passive limit windows
  let f (i : I) := (key i).win (g i) (w * D i)
  let m : (H.win w).Map (H.win w) :=
    CutSeq.Map.ofExact (fun i => f i) (.of_forall fun i => (f i).monotone)
      (.of_forall fun i x => ((f i).rk_apply x).trans (one_mul _))
      (.of_forall fun i => (f i).map_top')
  have isom := m.isometry (m.isHom_of_sup (.of_forall fun i => (f i).map_sup'))
  -- Every smoothed flag of screen view is transformed accordingly
  let A₁ (x : State G A) := H.winFlag w (smth 0 w (S.view x))
  have map (x) : m.flag (A₁ x) = A₁ (push e x) := by
    dsimp only [A₁]
    apply (H.win w).flag_ext
    intro t
    rw [m.ge_flag, H.ge_winFlag, H.ge_winFlag, sm.ge_smth, sm.ge_smth]
    obtain ⟨xs, hx⟩ := L.exists_rep x
    have ht : Tendsto (fun i => ((w.val / 2 - t) * (D i).val) / (D i).val)
        F.U.f (𝓝 (w.val / 2 - t)) :=
      tendsto_const_nhds.congr fun i => (mul_div_cancel_right₀ _ (D i).property.ne').symm
    rw [H.winHom_lim w (H.clip_winRep w (H.rep_shift (h.view hx) ht)),
      H.winHom_lim w (H.clip_winRep w (H.rep_shift (h.view
        (GeoUL.RepAt.push hx e g he)) ht))]
    exact m.map_lim_of_eq (.of_forall fun i => ((key i).win_clip ..).trans
      (congrArg _ (((key i).map_shift ..).trans (by rw [(key i).view]))))
  -- Thus transform limiting flags
  have tend (s : ℝ → State G A) (hs : IsBTRay 0 (fun t => S.view (s t))) :
      Tendsto (fun t => dilate t⁻¹ (A₁ (s t))) atTop
        (𝓝 (H.flag w (fun t => S.view (s t)))) :=
    (((H.isometry_winFlag w).continuous.tendsto _).comp (sm.tendsto_rayFlag w hs)).congr
      fun _ => (H.isometry_winFlag w).dilate (H.winFlag_zero w) _ _
  have eq : m.flag (H.flag w (fun t => S.view (r t))) =
      H.flag w (fun t => S.view (r' t)) :=
    tendsto_nhds_unique
      (((isom.continuous.tendsto _).comp (tend _ hr)).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (m.contraction.map_dilate ..).trans
          (congrArg _ ((map (r t)).trans (congrArg A₁ (eqn t ht))))))
      (tend _ hr')
  rw [← eq]
  exact hc.map m

end OAI.NumberTheory.Langlands.EN.Screen.Limit

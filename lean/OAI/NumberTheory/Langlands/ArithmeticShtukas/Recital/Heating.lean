module

public import OAI.NumberTheory.Langlands.EN.RackLantern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
public import OAI.NumberTheory.Langlands.Jensen.MarkMotion
public import OAI.NumberTheory.Langlands.MarkLimits
public import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.EN.HeatOps

/-! # Carrying the mark through a catalyst experiment -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

section
open _root_.Filter

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Zero X]

def carry (f : X → Y) (ξ : Tits X) : Tits Y :=
  titsEnd (fun t => f (ξ.ray 0 t))

variable {f : X → Y} [CAT0 Y] [CompleteSpace Y] (h : Isometry f)
include h

lemma carry_ray (ξ : Tits X) (x) {t : ℝ} (ht : 0 ≤ t) :
    (carry f ξ).ray (f x) t = f (ξ.ray x t) := by
  have ray x : IsGeoRay (fun t => f (ξ.ray x t)) := by
    intro s t hs ht
    simp only [h.dist_eq]
    exact ξ.isGeoRay x hs ht
  have eq s (hs : 0 ≤ s) : (carry f ξ).ray (f 0) s = f (ξ.ray 0 s) := by
    simpa [carry] using (ray 0).titsEnd_ray hs
  have le : ∀ᶠ s in atTop, dist (f (ξ.ray x s)) ((carry f ξ).ray (f 0) s) ≤ dist x 0 := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [eq _ hs, h.dist_eq]
    exact ξ.ray_dist_le ..
  simpa using ((ray x).asymptotic_bounded _ _ _ le ht).symm

variable [CAT0 X]

lemma carry_iso : Isometry (carry f) := by
  refine Isometry.of_dist_eq fun ξ η => tendsto_nhds_unique
    (Tits.tendsto_ratio _ _ (f 0) (f 0)) ((Tits.tendsto_ratio ξ η 0 0).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [carry_ray h _ _ ht, carry_ray h _ _ ht, h.dist_eq]

omit [CAT0 X] in
lemma carry_zero : carry f 0 = 0 :=
  Tits.unique (f 0) fun _ ht => by rw [carry_ray h _ _ ht]; simp

lemma carry_busemann (ξ : Tits X) (x y : X) :
    (carry f ξ).busemann (f x) (f y) = ξ.busemann x y := by
  refine tendsto_nhds_unique (Tits.tendsto_Q ..) ((ξ.tendsto_Q x y).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Tits.Q, carry_ray h _ _ ht, h.dist_eq,
    show dist (carry f ξ) 0 = dist ξ 0 by rw [← carry_zero h, (carry_iso h).dist_eq]]

end

open BLine Jensen EN Rack Pulse

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {G : Geo finiteKit} (r : RackLantern G S)
  {A : Lab finiteKit}

lemma draw_centered (x : State G A) : S.Centered (r.draw x) := by
  unfold LMS.Centered
  rw [← S.dist_act (r.zip A A), S.act_zero, ← r.tens, ← r.zero, r.dist_draw,
    dist_tens_zero_sq, ← r.zero, r.dist_draw]
  ring

theorem mark_heard [DeleteAPI.{0,0}] [MarkGeoAPI.{0,0}]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {U : Set (BLine K)} {g : Gens S K}
    {D : ALab finiteKit} {x : K → State G D.lab} {y : K → State G A}
    (hU : IsOpen U) (tap : A → D) {T : ℝ} (ht : 0 ≤ T)
    (hx : MarkOn S U g (fun z => r.draw (x z)))
    (k : ∀ z, pt z ∈ U → Heard D tap T (x z) (y z)) :
    MarkOn S U g (fun z => r.draw (y z)) := by
  let f z := listen D tap (x z)
  have hf : MarkOn S U g (fun z => r.draw (f z)) := by
    simp only [f, listen, r.push, r.tens]
    exact (((MarkOn.const _).mul hx).act _).act _
  let d := readDir G (.snd A D.lab)
  have iso := Isometry.of_dist_eq (r.dist_draw (A:=A.prod D.lab))
  have hb : HarmOn U (fun z => (carry r.draw d).busemann (r.draw 0) (r.draw (f z))) := by
    simp only [carry_busemann iso]
    refine (harmOn_const 0).congr fun w hw => ⟨U, hU.mem_nhds hw, fun z hz => ?_⟩
    change 0 = entropy (.snd A D.lab) (listen D tap (x z))
    have e := entropy_heat (.snd ..) (listen D tap (x z)) ht
    rw [k z hz, entropy_snd, lon_anchor] at e
    linarith
  have hm := hf.ray_const _ _ hb T
  simp only [carry_ray iso _ _ ht] at hm
  refine MarkOn.delete (y:=fun _ => r.draw (anchor G D.lab T))
    ((hm.act (r.zip A D.lab).symm).congr hU ?_) hU (fun _ _ => draw_centered ..)
  intro z hz
  have e : d.ray (f z) T = _ := k z hz
  rw [e, r.tens, LMS.act_symm_act]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

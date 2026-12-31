module

public import OAI.NumberTheory.Langlands.EN.RackLantern.Bright
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
Marking a compression trial at variable harmonic duration.
-/

public section

universe u v

namespace OAI.NumberTheory.Langlands
open EN

namespace LatticeModifications.Compression

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit} {D : ALab finiteKit}
variable {G : Geo finiteKit} {w : ℝ} {m : Msg ι B M} {K : Mark ι B D}

lemma OK.good_trial {t} {x : State G D.lab} (h : OK w m K t x)
    (s : Trial ι B M) : OK w (s.msg m) (s.mark K) t x :=
  ⟨h.good, s.msg_valid h.msg, s.mark_valid h.mark, h.caps⟩

end LatticeModifications.Compression

open LatticeModifications.Compression

namespace EN.RackLantern.Bright

variable {G : Geo finiteKit}
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {Ω : Type v}
variable {r : RackLantern G S} {J : JensenTest Ω} {g : Rack.Gens S Ω}

variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
variable {M : Lab finiteKit} {D : ALab finiteKit} {w : ℝ}
variable {K : Mark ι B D} {m : Msg ι B M} {x : Ω → State G D.lab}
variable {H : ℝ} {d : Ω → ℝ}
variable [Rack.MarkGeoAPI.{u,v}]

lemma heat [ThermalAPI] (hd : d ∈ J.h) (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 < H)
    (h : Good G w) (b : Box ι) (o : Option (Smooth ι M)) :
    r.Bright J g (fun i => b.state G o (d i)) := by
  have hd₁ : (fun i => d i / H) ∈ J.h := by
    simp_rw [div_eq_inv_mul]
    exact J.h.smul_mem H⁻¹ hd
  have hd₂ i : d i / H ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (hd' i).1 hH.le, (div_le_one hH).2 (hd' i).2⟩
  refine (segment hd₁ hd₂ 0 (b.state G o H)).congr fun i => ?_
  rw [← h.thermal.ray b o hH.le (hd₂ i).1 (hd₂ i).2, div_mul_cancel₀ _ hH.ne']

variable [FiniteAPI] [ThermalAPI]

lemma stage (hd : d ∈ J.h) (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 < H)
    (hx : r.Bright J g x) (h : ∀ i, OK w m K (d i) (x i))
    {s : Stage ι B} (hs : s.Valid m K) :
    r.Bright J g (fun i => s.input m K (d i) (x i)) := by
  unfold Stage.input
  apply push
  refine tens ?_ (heat hd hd' hH (h J.center).good _ _)
  have l := FiniteAPI.covers (h J.center).mark hs.covers
  obtain ⟨R,P,e,he⟩ := l.chart
  refine (((anchor hd hd' hH.le R).tens (hx.tens (const 0))).push e.symm).congr fun i => ?_
  rw [← l.signal he (h i).good (h i).caps]
  simp

lemma trial (hd : d ∈ J.h) (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 < H)
    (hx : r.Bright J g x) (h : ∀ i, OK w m K (d i) (x i))
    {s : Trial ι B M} {ε : ℝ} (hs : s.Good m K ε) :
    r.Bright J g (fun i => s.input m K (d i) (x i)) :=
  hx.stage hd hd' hH (fun i => (h i).good_trial s) hs.valid

end EN.RackLantern.Bright
end OAI.NumberTheory.Langlands

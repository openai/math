module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReadingGlow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CaseData.BoxCost

/-!
# Physical and ordinary certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Filter First Measurements Epoch
open scoped Topology

namespace Drum

variable {o : OrdFrame} (d : Drum o) [VerticalSystem]

def shotOrd (c : Case o) :
    Grant (fun n => (d.ordinary n).register
      (Double (d.I n) (c.m.ι n) (CaseData.cube c n).lab)) :=
  fun n l m t => belt (d.ordinary n) _ fun j =>
    echo (d.I n) <| echo (c.m.ι n) <| l.r.tone l.e (CaseData.cube c n) m t j

lemma paid_ord {E} (c : Case o) (h : Boxable E c) (sch) :
    Grant.Paid E sch o.U.f (d.shotOrd c) (d.rate * c.cost sch.C) := by
  refine Eventually.of_forall fun ε t ht => ?_
  filter_upwards [eventually_ge_atTop 0] with m hm
  obtain ⟨K,e⟩ := CaseData.enough c h hm ht sch
  refine ⟨_,CaseData.cost c d m t K sch,?_⟩
  filter_upwards [e] with n hn
  let x := CaseData.trip c m t n
  exact ⟨x.stamp (d.I n) (c.m.ι n) (d.w n) K, rfl,
    x.valid _ _ hn (d.nonneg n) ε,
    fun l => x.shows _ _ n.factorial_pos (d.w n) K l.r l.e⟩

lemma illum_ord [TestAPI] [ReadingGlow] {E} (c : Case o) (h : Boxable E c) :
    Grant.Illum E o.U.f (d.shotOrd c)
      (d.rate * (c.m.ρ * c.b.μ)) (d.rate * (c.m.ρ * c.b.μ)) := by
  unfold Bin.μ
  rw [← mul_assoc c.m.ρ, ← mul_assoc]
  have k := (CaseData.mass c d).mul_const c.b.ℓ
  refine ⟨_,_,k,k,Eventually.of_forall fun n l hl => ?_⟩
  simpa only [shotOrd,CaseData.width,weight,mul_assoc] using!
    ((((drawn_cube l _ (CaseData.valid c h n) hl n.factorial).echo (c.m.ι n)).echo (d.I n)).belt
      (d.ordinary_calibrated n))

variable (K : ℕ → Type) [∀ n, Finite (K n)]

def shotPhys (x : Reading) (c : Crest) :
    Grant (fun n => (d.phys n).register (Double (d.I n) (K n) x.lab)) :=
  fun n l m t => belt (d.phys n) _ fun _ =>
    echo (d.I n) <| echo (K n) <| l.r.physical l.e x c.σ m t

lemma paid_phys {a} (h : Tendsto (fun n => Nat.card (K n) / o.R n) o.U.f (𝓝 a))
    (x : Reading) (c : Crest) (g : Gauge x) (E sch) :
    Grant.Paid E sch o.U.f (d.shotPhys K x c) (d.rate * (a * g.bill)) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (pow_pos g.pos 2))] with ε he
  intro t ht
  filter_upwards [eventually_ge_atTop 0] with m hm
  let v : Travel := ⟨x,g,c.σ,m,t⟩
  rw [show d.rate * (a * g.bill) * t = d.rate * a * t * g.bill by ring]
  exact ⟨_,d.travel K h v sch,Eventually.of_forall fun n =>
    ⟨_, rfl, v.valid _ _ _ _ hm ht sch E ε he, fun l => v.shows _ _ _ _ l.r l.e⟩⟩

omit [VerticalSystem] in
lemma phys_congr (n) (l : Listener) (A : Lab finiteKit)
    (x y : Drawer n.factorial → l.r.Clip (fun _ => A)) (h : x none = y none) :
    belt (d.phys n) A x = belt (d.phys n) A y := by
  funext s
  rw [belt_eq,belt_eq]
  apply iSup_congr
  rintro (_|_)
  · rw [h]
  · exact iSup_congr fun i => i.elim

lemma illum_phys [TestAPI] [ReadingGlow] {a}
    (h : Tendsto (fun n => Nat.card (K n) / o.R n) o.U.f (𝓝 a))
    (x : Reading) (c : Crest) (E) :
    Grant.Illum E o.U.f (d.shotPhys K x c)
      (d.rate * (a * x.mass c)) (d.rate * (a * x.long c)) := by
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_,_,(d.spread h).mul_const _,(d.spread h).mul_const _,
    Eventually.of_forall fun n l _ => ?_⟩
  simp only [weight,mul_assoc]
  convert ((((drawn_phys l x c n.factorial).echo (K n)).echo (d.I n)).belt
    (d.phys_calibrated n)) using 1
  funext m t
  exact d.phys_congr n l _ _ _ (by simp [Drawer.reds])

end Drum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RaysPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Pressure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GuardAPI


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Bound Depth _root_.CategoryTheory CategoryTheory Rays Time Topology Filter
variable {I : Type} {C : Context}

namespace Ribbon

variable {u v : I → ℝ} {X Y : I → Ribbon} {s : I → Times}

namespace Speed

lemma unclip_pressure (hx : Speed C u v X) (hy : Speed C u v Y)
    (g : ∀ i, (X i).Clip (Y i) (s i))
    (hs : ∀ i, RectSector (X i).star.face (s i)) :
    Pressure u v 0 (fun i => (hx.valid i).unclip (hy.valid i) (g i)) := by
  exact hx.unclip_mosaic hy g (hx.mosaic_rect hs)

lemma prism_pressure (hx : Speed C u v X)
    (hs : ∀ i, RectSector (X i).star.face (s i)) :
    Pressure u v 0 (fun i => (hx.valid i).prism.cut (s i)) := by
  have g (i) := Clip.refl _ (hs i).isSector
  rw [← funext fun i => (hx.valid i).trim_unclip (hx.valid i) (g i)]
  simp only [Valid.trim_refl, Category.id_comp]
  exact hx.unclip_pressure hx g hs

/-- Per-place RWt with geometric budget, including log regularity. -/
lemma prism_rwt (hx : Speed C u v X)
    (hs : ∀ i, RectSector (X i).star.face (s i))
    {p : I → Place ℚ} (hp : Moderate u (fun i => (p i).sizeR)) :
    ∃ l, Cruise v 0 0 l ∧ Regular u l ∧
      RWt C.tame .L u l (fun i => (((hx.valid i).prism.cut (s i)).localMap (p i)).mat) :=
  let ⟨c,g⟩ := hx.prism_pressure hs
  ⟨_, beam_cruise v c, beam_regular hx.poly c, g.rwt hp⟩

lemma unclip_rwt (hx : Speed C u v X) (hy : Speed C u v Y)
    (g : ∀ i, (X i).Clip (Y i) (s i))
    (hs : ∀ i, RectSector (X i).star.face (s i))
    {p : I → Place ℚ} (hp : Moderate u (fun i => (p i).sizeR)) :
    ∃ l, Cruise v 0 0 l ∧ Regular u l ∧
      RWt C.tame .L u l (fun i =>
        (((hx.valid i).unclip (hy.valid i) (g i)).localMap (p i)).mat) :=
  let ⟨c,k⟩ := hx.unclip_pressure hy g hs
  ⟨_, beam_cruise v c, beam_regular hx.poly c, k.rwt hp⟩

lemma prism_fee (hx : Speed C u v X)
    (hs : ∀ i, RectSector (X i).star.face (s i)) :
    ∃ K : I → ℝ, ExpLin v K ∧ (∀ i, 0 ≤ K i) ∧ ∀ i p k,
      (atFinite ((hx.valid i).prism.cut (s i)) p).Allows k (k - K i) :=
  let ⟨c,g⟩ := hx.prism_pressure hs
  ⟨_, rate_expLin v c, fun _ => (rate_pos ..).le, fun _ _ => g.allows _ _ _⟩

lemma unclip_fee (hx : Speed C u v X) (hy : Speed C u v Y)
    (g : ∀ i, (X i).Clip (Y i) (s i))
    (hs : ∀ i, RectSector (X i).star.face (s i)) :
    ∃ K : I → ℝ, ExpLin v K ∧ (∀ i, 0 ≤ K i) ∧ ∀ i p k,
      (atFinite ((hx.valid i).unclip (hy.valid i) (g i)) p).Allows k (k - K i) :=
  let ⟨c,a⟩ := hx.unclip_pressure hy g hs
  ⟨_, rate_expLin v c, fun _ => (rate_pos ..).le, fun _ _ => a.allows _ _ _⟩

end Speed

namespace Valid

variable {x y : Ribbon}
    (hx : x.Valid C) (hy : y.Valid C)

lemma prism_uniform (hs : ∀ i, RectSector x.star.face (s i)) :
    Atlantic.Uniform (fun i => hx.prism.cut (s i)) := by
  refine ((Speed.fixed hx).prism_pressure hs).uniform x.reef ?_
  rintro i (p|_) off _
  · exact hx.prism_strict (hx.off_reef.mp off) _
  exact (off hx.infinite_mem_reef).elim

lemma unclip_uniform (g : ∀ i, x.Clip y (s i))
    (hs : ∀ i, RectSector x.star.face (s i)) :
    Atlantic.Uniform (fun i => hx.unclip hy (g i)) := by
  refine ((Speed.fixed hx).unclip_pressure (.fixed hy) g hs).uniform x.reef ?_
  rintro i (p|_) off _
  · exact hx.unclip_strict _ _ (hx.off_reef.mp off)
  exact (off hx.infinite_mem_reef).elim

/-- A common fee for *all* rectangles. -/
lemma prism_fee :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, RectSector x.star.face s →
      ∀ p k, (atFinite (hx.prism.cut s) p).Allows k (k - K) := by
  obtain ⟨c,k⟩ := (Speed.fixed hx).prism_pressure
    (fun s : {s // RectSector x.star.face s} => s.property)
  exact ⟨rate 0 c, (rate_pos ..).le, fun s h _ => k.allows ⟨s,h⟩ _ _⟩

lemma unclip_fee :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, RectSector x.star.face s → ∀ (g : x.Clip y s) p k,
      (atFinite (hx.unclip hy g) p).Allows k (k - K) := by
  obtain ⟨c,k⟩ := (Speed.fixed hx).unclip_pressure (.fixed hy)
    (fun s : {s // RectSector x.star.face s ∧ x.Clip y s} => s.property.2)
    (fun s => s.property.1)
  exact ⟨rate 0 c, (rate_pos ..).le, fun s h g _ => k.allows ⟨s,h,g⟩ _ _⟩

/-- Thin slabs fade on every Laurent system, and thus on
section and quotient streams. -/
lemma prism_fades {a b} (ha : a ∈ x.star.face) (hb : b ∈ x.star.face)
    (ne : a ≠ b) (z : ℝ) :
    Atlantic.Fades (𝓝[>] 0) (fun ε => hx.prism.cut (slab a b z ε)) := by
  exact hx.slab_fades ha hb ne z (fun ε => hx.prism_pure (.Icc ha hb _ _))

end Valid
end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

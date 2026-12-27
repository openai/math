module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Settings

/-!
# Parallel line interpolation

Inputs on a fixed aperture: we pretruncate to total degree at most
half the Z aperture; this restriction loosens as we make Z wider.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

lemma cardFp : Fintype.card (Fp p) = p := by simp [Fp,ZMod.card]

namespace Stroke
variable (g : Stroke p)

def baseAt (i : Fp p) := bud (g.base - digit i)
def tilt := bud g.slope.val

end Stroke

namespace Dial.Medium

variable {D : Dial p} {z : Ori} (m : D.Medium z)

def cap (_m : D.Medium z) := z.aperture / 2

lemma cap_pos : 0 < m.cap := half_pos z.aperture_pos
lemma cap_le : m.cap ≤ z.aperture := half_le_self z.aperture_pos.le
lemma wideZ : D.breadth + m.cap ≤ z.aperture := by
  unfold cap
  linarith [D.wide',m.wide,z.aperture_pos]

variable (W)

def domain := (m.plane W).total 1 m.cap

def crop := (m.plane W).chop 1 m.cap

lemma cropped (f) : m.crop W ❯ f ∈ m.domain W := ((m.plane W).chop_spec zero_le_one ..).1

lemma fan (g : Stroke p) : (m.plane W).Fan g.baseAt D.s :=
  ⟨m.cool W,(D.ready g.base).apart,D.pos,by rw [cardFp]; exact D.breadth_ok⟩

def rule (g : Stroke p) := (m.plane W).comb g.baseAt D.s g.tilt m.cap

/-- Interpolation through s along parallel lines g(Z)−T=i. -/
def gradient (g : Stroke p) :=
  (m.rule W g).solve (fun i => (m.rule W g).read i * (ink i) * m.crop W)

variable {W} {f : El W.room} (g : Stroke p)

lemma crop_fix (hf : f ∈ m.domain W) : m.crop W ❯ f = f :=
  (m.plane W).chop_fix zero_le_one hf

lemma fits (hf : f ∈ m.domain W) : f ∈ (m.plane W).total 1 z.aperture :=
  mem_of_le ((m.plane W).total_mono 1 m.cap_le) hf

lemma interpolate (f : El W.room) :
    m.gradient W g ❯ f ∈ (D.panel W).deg D.breadth ∧
    m.gradient W g ❯ f ∈ (m.plane W).total 1 z.aperture ∧
    ∀ i, m.gradient W g ❯ f - ink i • (m.crop W ❯ f) ∈
      (m.plane W).order (g.through (digit i)) D.s := by
  let P := m.plane W
  have crt : (m.rule W g).Fits (fun _ => P.strip g.tilt D.s m.cap) :=
    (m.fan W g).crt _ m.cap_pos.le (by rw [cardFp]; exact m.wideZ)
  obtain ⟨hf,he⟩ := crt.solve_spec
    (fun i => (m.rule W g).read i * (ink i) * m.crop W)
    (fun x i => by
      rw [mul_act,mul_act,intCast_act]
      exact (m.cool W).strip_read _ _ _ _ _ <| (m.cool W).strip_of_total _
        (Plane.zsmul_mem (ink i) (m.cropped W x)) le_rfl m.cap_le) f
  change m.gradient W g ❯ f ∈ P.strip _ _ _ at hf
  simp only [Plane.strip,FM.mem_inf,cardFp] at hf
  refine ⟨hf.1.1,hf.2,fun i => ?_⟩
  refine (((m.cool W).through g _).remainder_zero (Subobject.sub_mem _ hf.2
    (m.fits (Plane.zsmul_mem (ink i) (m.cropped W f))))).mp ?_
  rw [map_sub,sub_eq_zero]
  simpa only [mul_act,intCast_act] using! he i

lemma readings (hf : f ∈ m.domain W) (i) :
    m.gradient W g ❯ f - ink i • f ∈ (m.plane W).order (g.through (digit i)) D.s := by
  simpa only [m.crop_fix hf] using (m.interpolate g f).2.2 i

lemma detect (ht : f ∈ (D.panel W).deg D.breadth)
    (hv : ∀ i, f ∈ (m.plane W).order (g.through (digit i)) D.s) : f = 0 :=
  (m.fan W g).detect (by rw [cardFp]; exact ht) hv

lemma unique {y} (ht : y ∈ (D.panel W).deg D.breadth)
    (hv : ∀ i, y - ink i • (m.crop W ❯ f) ∈ (m.plane W).order (g.through (digit i)) D.s) :
    m.gradient W g ❯ f = y := by
  refine sub_eq_zero.mp (m.detect g (Subobject.sub_mem _ (m.interpolate g f).1 ht)
    (fun i => ?_))
  simpa using Subobject.sub_mem _ ((m.interpolate g f).2.2 i) (hv i)

lemma gradient_links {W' : Window p C} {a : W.room ⟶ W'.room}
    (ha : (m.plane W).Carries a) :
    Links a (m.gradient W g) (m.gradient W' g) := by
  have cut : Links a (m.crop W) (m.crop W') := ha.chop zero_le_one _
  intro f
  refine (m.unique g (ha.degX (m.interpolate g f).1) (fun i => ?_)).symm
  rw [← cut, ← map_zsmul, ← map_sub]
  exact ha ((m.interpolate g f).2.2 i)

lemma gradient_rod (hf : f ∈ m.domain W)
    {R d} (hr : f ∈ W.order (aux z) R d) :
    m.gradient W g ❯ f ∈ W.order (aux z) R d :=
  (m.fan W g).preserve_rod (m.interpolate g f).2.1
    (by rw [cardFp]; exact (m.interpolate g f).1) (fun i => ink i • f)
    (fun _ => Plane.zsmul_mem _ (m.fits hf)) (m.readings g hf)
    (fun _ => Plane.zsmul_mem _ hr)

/-- Coarse degree growth p s. -/
lemma coarse {B} (hf : f ∈ (m.plane W).total 1 B) :
    m.gradient W g ❯ f ∈ (m.plane W).total 1 (D.breadth + B) := by
  obtain ⟨ht,hfull,hr⟩ := m.interpolate g f
  rcases le_total z.aperture B with hi|hi
  · exact mem_of_le ((m.plane W).total_mono 1 (hi.trans
      (le_add_of_nonneg_left D.breadth_pos.le))) hfull
  have hb := (m.cool W).strip_of_total g.tilt
    ((m.plane W).chop_total zero_le_one hf m.cap) le_rfl hi
  simp only [Plane.strip,FM.mem_inf] at hb
  refine (m.cool W).strip_total (s := g.tilt) ?_
  simp only [Plane.strip,FM.mem_inf]
  exact ⟨⟨ht,(m.fan W g).preserve_skinny hfull (by rw [cardFp]; exact ht)
    (fun i => ink i • (m.crop W ❯ f)) (fun _ => Plane.zsmul_mem _ hb.2)
    hr (fun _ => Plane.zsmul_mem _ hb.1.2)⟩,hfull⟩

end Dial.Medium

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

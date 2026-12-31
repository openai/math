module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# From aperture to tuner

An open aperture automatically scans, since its stencil
maps upper to upper.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
open _root_.CategoryTheory Filter DG LatticeModifications PIT Supply Emission Probe Galley Lab

set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} [Fintype σ]

section Stencil

variable {ι : Type} [Fintype ι]

def Flow (s : Stencil σ ι) := Monotone s.mat

private lemma gain {x : ℚ} (p : 0 < x) (b : ℚ) : ∃ n : ℕ, b < n * x :=
  (exists_nat_gt (b/x)).imp fun _ => (div_lt_iff₀ p).mp

omit [Fintype ι] in
private lemma flow {s : Stencil σ ι} {b : ι → ℚ} (h : ∀ᶠ t in atTop, b ≤ s.label t) :
    Flow s := by
  obtain ⟨c,u⟩ := eventually_atTop.mp h
  intro x y m i
  by_contra! p
  obtain ⟨n,w⟩ := gain (sub_pos.mpr p) (s.label c i - b i)
  have t := u (c + n • (y-x)) (le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.mpr m) n)) i
  simp only [Stencil.label,map_add,map_nsmul,map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at w t
  rw [nsmul_eq_mul] at t
  linarith

open Euler

private lemma axes {s : Stencil σ ι} (f : Flow s) (c : s.Covers (orthant ι)) (i) :
    (∀ j, 0 ≤ s.mat (Euler.axis j) i) ∧ (∃ j, 0 < s.mat (Euler.axis j) i) := by
  classical
  have n (j) : 0 ≤ s.mat (Euler.axis j) i := by
    have r := f (show 0 ≤ Euler.axis j from fun k => by
      by_cases h : k = j <;> simp [axis_eq_single,h]) i
    rwa [map_zero] at r
  refine ⟨n,?_⟩
  obtain ⟨w,m⟩ := Scene.tube_nonempty (orthant ι)
  obtain ⟨z,_,rfl⟩ := c m
  rw [mem_tube,Stencil.im_route, ← sum_smul_axis (Lab.im z)] at m
  have p := m i
  by_contra! h
  have e j : s.mat (Euler.axis j) i = 0 := le_antisymm (h j) (n j)
  have k j : s.dir j i = 0 := by simpa using e j
  simp [Finset.sum_apply,k] at p

lemma Flow.upper {s : Stencil σ ι} (f : Flow s) (c : s.Covers (orthant ι)) :
    Set.MapsTo s.route (orthant σ).tube (orthant ι).tube := by
  intro w h
  rw [mem_tube,Stencil.im_route, ← sum_smul_axis (Lab.im w)]
  intro i
  obtain ⟨n,j,p⟩ := axes f c i
  simp only [map_sum,map_smul,rx_axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (h k).le (Rat.cast_nonneg.mpr (n k)))
    ⟨j,Finset.mem_univ _,mul_pos (h j) (Rat.cast_pos.mpr p)⟩

lemma Flow.wide {s : Stencil σ ι} (f : Flow s) (c : s.Covers (orthant ι)) (b : ι → ℚ) :
    ∀ᶠ t in atTop, b ≤ s.label t := by
  refine eventually_all.mpr ?_
  intro i
  obtain ⟨_,j,p⟩ := axes f c i
  obtain ⟨n,w⟩ := gain p (b i - s.origin i)
  filter_upwards [eventually_ge_atTop (n • Euler.axis j)] with _ m
  change b i ≤ s.origin i + _
  apply sub_le_iff_le_add'.mp
  refine le_trans ?_ (f m i)
  rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  exact w.le

end Stencil

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}
variable {d : σ → ℕ} {a : Aperture z F d} {b : Dock z F L}

lemma flow_opens (h : a.Opens b) : Flow a.stencil := by
  let y : z.Y F L := ∅
  have e : ∀ᶠ t in atTop, a.Sees y (bundle d t) := h.high y
  apply flow (b := fun i : F => -y.width i)
  filter_upwards [e] with t m i
  have r : 0 ≤ y.width i + F.extend (a.stencil.label t) i := m.nonneg _
  simpa using neg_le_iff_add_nonneg'.mpr r

variable [Db.Law]

@[instance_reducible]
def tuner (b : Dock z F L) (a : Aperture z F d) (zone : Set (σ → ℚ)) :
    Tuner b.D where
  metal := x.metal
  σ := σ
  d := d
  light := a.light b 1
  zone := zone

variable [InkLaw] [U.CI] [Cache.ScannerLaw] [PricingAPI]

def Full (b : Dock z F L) :=
  ∀ w ∈ F.cone.tube, (b.price w).DirectComplete

lemma dash_inked {ν} (h : a.Inked b ν) (c : Full b)
    {w} (m : w ∈ F.cone.tube) : Dash (b.price w) (a.light b ν) := by
  obtain ⟨z,t,rfl⟩ := h.opens.cover m
  exact ⟨⟨_,t,h.shines t m⟩,Cache.ScannerLaw.good x.good fun _ e =>
    let n := (flow_opens h.opens).upper h.opens.cover e
    ⟨_,_,c _ n,(h.shines e n).shows x.good⟩⟩

lemma tiny_inked (h : a.Inked b 1) (c : Full b) : (mainStand b).Tiny := by
  obtain ⟨_,m⟩ := Scene.tube_nonempty F.cone
  have u (q : z.Cell F L) : (Cache.Scanner.scan x.metal (a.light b 1)).Warm ((mainStand b).vertex q) :=
    Eventually.mono (h.lit q.y q.X) (fun _ => Metal.ok_zero x.good)
  exact fun _ _ => (dash_inked h c m).scan.noNeg (u _) (u _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

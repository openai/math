module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Manual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Snowglobe

/-!
# Comparing synchronized ideals across times in the ultrapower

Maps between dramas may live only at ultraproduct level.
We must be careful: an arbitrary join need not transport to the ultraproduct.
Instead we can use finitely many print generators to compare after inflating the profile,
and then use the profile L¹ bound for uniform continuity in the inflation parameter.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology
namespace BSD.P3.Timepiece.Escapement
open SharedCat P2 Ramp

namespace Sky
variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n n' : ℕ}
variable {I : Type} [Fintype I] [LinearOrder I]
variable (u : Ultrafilter ℕ) (A : ℕ → Drama R z c p n) (B : Block z I)
variable {i j : I} {s s' : State p I}

abbrev beamRange (i j : I) {X Y} {f} (q : Print X Y f) (s : State p I) :=
  imageSubobject ((reel R u).rawArrow (uObj u A B (q.light i j s)) (uObj u A B s)
    fun l => (A l).arr B (q.beam i j s))

abbrev marks (i j) (X Y) (f) (s : State p I) :=
  (reel R u).rawCut (uObj u A B s) fun l => (A l).sync B i j X Y f s

lemma beam_le (i j) {X Y} {f} (q : Print X Y f) (s : State p I) :
    beamRange u A B i j q s ≤ marks u A B i j X Y f s := by
  rw [beamRange, ← Ultra.rawCut_image]
  exact (reel R u).rawCut_mono _ fun l => (A l).beam_le_sync ..

lemma scale_le (X Y) (hij : i ≠ j) (hl : s.AllLive) {f} (hf : 0 ≤ f) {M}
    (h : ∀ q : Print X Y f, beamRange u A B i j q s ≤ M)
    {r : ℝ} (hr : 1 < r) :
    marks u A B i j X Y (r • f) s ≤ M := by
  obtain ⟨K,_,q,hq⟩ := Drama.finite_prints (R := R) (c := c) (n := n) B X Y hij hl hf hr
  let S (k : K) (l : ℕ) : Subobject ((uObj u A B s).rep l) :=
    imageSubobject ((A l).arr B ((q k).beam i j s))
  have h₀ (l) :
      (A l).sync B i j X Y (r • f) s ≤ Finset.univ.sup fun k => S k l :=
    (hq (A l)).trans <| iSup_le fun k => Finset.le_sup (f := fun a => S a l) (Finset.mem_univ k)
  refine le_trans ((reel R u).rawCut_mono _ h₀) ?_
  rw [Ultra.rawCut_finset_sup]
  refine Finset.sup_le fun k _ => ?_
  have := h (q k)
  rw [beamRange,← Ultra.rawCut_image] at this
  exact this

open scoped ERankMetric

lemma marks_le (X Y) (hij : i ≠ j) (hl : s.AllLive)
    {f} (hf : 0 ≤ f) {M}
    (h : ∀ q : Print X Y f, beamRange u A B i j q s ≤ M) :
    marks u A B i j X Y f s ≤ M := by
  suffices t : Tendsto (fun r : ℝ => marks u A B i j X Y (r • f) s) (𝓝 1)
      (𝓝 (marks u A B i j X Y f s)) from
    le_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
      (eventually_mem_nhdsWithin.mono fun _ => scale_le u A B X Y hij hl hf h)
  obtain ⟨_,rate,h⟩ := Drama.sync_scale_bound (R := R) (c := c) (n := n) B X Y hij hl hf
  exact Ultra.std_rawCut_tendsto _ _ rate (h.mono fun _ h l => h (A l))

variable {u A B} {A' : ℕ → Drama R z c p n'} {α : ℝ}

/-- Rotating and relabeling synchronized ideals along a sky map. -/
public theorem push_sync {θ} (η : Sky u A A' B α θ) (hs : s.rot α = s')
    (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    {f f' : Prof p} (hf : 0 ≤ f)
    (d : ℤ) (g h : WeilGroup p) (hg : g.deg = d) (hh : h.deg = d)
    (hprof : ∀ σ σ' : inert p, σ'.val = g⁻¹ * σ.val * h →
      f' σ' = (p : ℝ)^d * Real.exp (-α) * f σ) :
    ((reel R u).rawCut (uObj u A B s) (fun l => (A l).sync B i j X Y f s)).push (η.app hs) ≤
      (reel R u).rawCut (uObj u A' B s') (fun l =>
        (A' l).sync B i j ((X.rot α).shift g) ((Y.rot α).shift h) f' s') := by
  rw [Subobject.push_le_iff_le_pull]
  refine marks_le u A B X Y hij hl hf fun q => ?_
  let r : Print ((X.rot α).shift g) ((Y.rot α).shift h) f' := {
    lx := (dial α • ·) ⁻¹' q.lx
    ly := (dial α • ·) ⁻¹' q.ly
    ink := q.ink
    mx := q.mx.preimage (dial_pres p α).measurable
    my := q.my.preimage (dial_pres p α).measurable
    compact := q.compact
    high := fun _ x _ y =>
      (high_transport_iff X Y α d g h hg hh hprof ..).mpr (q.high _ x _ y) }
  have hr : (q.light i j s).rot α = r.light i j s' := by
    rw [← hs, Print.light,← State.bend_rot,← State.shade_rot _ _ q.my,← State.shade_rot _ _ q.mx]
    rfl
  rw [beamRange,← Subobject.push_le_iff_le_pull,← Subobject.image_comp,
    η.naturality hr hs (q.beam ..) (r.beam ..)]
  exact (imageSubobject_comp_le ..).trans (beam_le u A' B i j r s')

end Sky

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer

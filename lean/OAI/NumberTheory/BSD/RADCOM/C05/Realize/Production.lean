module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.FocusSpec
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Cultivation
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Project
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support

/-!
# Grid production from two laws and single-instance realization
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Sheet Energy Law Filter Topology

variable {T : Tower} {C : Sheet} {k : Kinds} {p : Pairs} {pool : Set ℕ}

section Album

variable [FocusSpec] [C.Length] [C.Linear KB]
    {r : Finset ℕ} {l : Ultrafilter ℕ}
    {v : ℕ → Dims kindBlocks} {O : ∀ i, Orchard (v i)}
    {n : ℕ} {P : Album O n} {β : ℝ} {M : ℕ → ℝ} {H : Labels n P.E}

private lemma err (hp : p.Valid k pool) (hr : p.axes n ⊆ r)
    (s : P.Success l β M H)
    {Z : ∀ i, (P.E i).α → Grid T C}
    (step : ∀ i e, Motion k r (focus hp n) (P i) e (Z i e))
    {F A} (hf : (k.coord r).Node F) (ha : (k.coord r).Valid true A) :
    Tendsto (fun i => (P.E i).avg fun e =>
        |((Z i e).X F A).rk - (k.coord r).cap F (A + (focus hp n).lift (H i e))|) l (𝓝 0) := by
  rcases FocusSpec.node hf with h | ⟨c,x,h⟩
  · refine tendsto_const_nhds.congr fun i => ?_
    rw [← (P.E i).avg_const 0]
    refine Deck.avg_congr _ fun e => ?_
    rw [(step i e).point h ha, FocusSpec.point h (A + _), sub_self, abs_zero]
  let K := (k.coord r).cap F (k.coord r).I
  have lim := (s.err (sample (focus hp n) c x) (A.quad x)).const_mul |K|
  rw [mul_zero] at lim
  refine lim.congr fun i => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hg : (k.coord r).Valid true ((focus hp n).lift (H i e)) :=
    (((focus_fits hp).valid _).mono ((focus_axes hp).trans hr)).coord
  dsimp only
  rw [FocusSpec.cap h (ha.add hg), HMat.add_quad, focus_quad hp h.pin.graded]
  have aux {w k r a b : ℝ} (hw : 0 ≤ w) (h : w * r = k * a) :
      |k| * |a - w * b| = w * |r - k * b| := by
    rw [← abs_mul, mul_sub, ← h, mul_left_comm k, ← mul_sub, abs_mul, abs_of_nonneg hw]
  exact aux ((P.E i).nonneg _) ((step i e).curve h ha)

private lemma runs [C.Tensor] (hp : p.Valid k pool) (hl : (l : Filter ℕ) ≤ atTop)
    (hM : ∀ j, 1 ≤ M j) (s : P.Success l β M H) {Y : PadGrid T C}
    (film : ∀ i, ∃ R S, Film Y k (p.axes n) p.pad (focus hp n) (P i) R S) :
    ∃ R S, GridRuns k p Y n β M l R S := by
  choose U V h using film
  let R : GridRun T C := ⟨P.D, U, fun i a => (focus hp n).lift (P.G i a)⟩
  let S : GridRun T C := ⟨P.E, V, fun i e => (focus hp n).lift (H i e)⟩
  exact ⟨R, S, {
    free := hl
    lane ha := {
      regular i x := ((h i).lane ha x).regular
      cuts i x := ((h i).lane ha x).cuts
      rk i x := ((h i).lane ha x).rk }
    step ha := {
      regular i x := ((h i).step ha x).regular
      cuts i x := ((h i).step ha x).cuts
      tendsto := err hp Finset.subset_union_left s (fun i => (h i).step ha) }
    split i x := (h i).split x
    compare ha i _ := (h i).compare ha
    moment := focus_input hp hM s.moments
  }⟩

end Album

public theorem production [UPTheory] [TwoLaws.{0,1}] [Cultivation]
    [Reel] [FocusSpec] : GridProduction := by
  constructor
  intro T _ C _ _ _ _ _ _ _ _ _ scales W _ p hp warm U _
  obtain ⟨K, hK, γ, hg, h⟩ := warm
  choose n hn R hr G ok hw _ seed using h
  have axis (i c j) : p.axis c j ∈ W.pool \ (G i).work := by
    rw [hw i]
    exact ⟨hp.axis_mem c j, fun hi => hi.2.2 c j rfl⟩
  have reel := fun i => Reel.get scales U (ok i)
    (fun c => ⟨_, axis i c 0, hp.kind_axis ..⟩)
  have hl := FreeUl.le_atTop U
  have large : Tendsto n U atTop :=
    (tendsto_atTop_mono hn tendsto_id).mono_left hl
  have small : Tendsto (fun i : ℕ => (i + 1 : ℝ)⁻¹) U (𝓝 0) := by
    simp_rw [← one_div]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  obtain ⟨β,M,hb,hM,get⟩ := TwoLaws.get U hl hr (fun i => (G i).orchard W)
    (fun i => (ok i).good) (fun i => (reel i).1) hK hg large small seed
  refine ⟨β,hb,M,?_⟩
  intro d hd
  obtain ⟨P,H,s⟩ := get d hd
  refine ⟨U, runs hp hl hM s (fun i => ?_)⟩
  refine (reel i).2 (hp.disjoint_axes_pad d) ?_ ?_ (focus_fits hp) (focus_axes hp) (P i)
  · intro j hj
    obtain ⟨_,_,_,rfl⟩ := Pairs.mem_axes_iff.mp hj
    exact axis ..
  · rw [hw i]
    exact fun _ hj => ⟨hp.pad_sub hj, fun h => h.2.1 hj⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Realize

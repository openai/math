module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Fill.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Wide

/-!
# Rare fills on tuned crews
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Paired Dyad
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated]

open Ban Blocks Jensen.JImpl Potential

variable {c : ℂ}

def cap (z : ℂ) := z / (max 1 ‖z‖ : ℝ)

lemma cap_le (z : ℂ) : ‖cap z‖ ≤ 1 := by
  rw [cap,norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
  exact le_max_right _ _

lemma cap_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : cap z = z := by simp [cap,max_eq_left hz]

lemma cap_continuous : Continuous cap := by
  unfold cap
  exact Continuous.div continuous_id' (by fun_prop) (by intro; exact_mod_cast ne_of_gt (by positivity))

def Meter.wheel {X Y : Ban ℂ S} {a : Series X Y} {f : ℂ → (X ⟶ Y)}
    (r : X ⟶ Y) (h : Meter c a (fun z => f z - r)) : Wheel X Y where
  series := a + Formal.const r
  val z := f (c + cap z)
  continuous := by
    have h' : ContinuousOn f (Metric.closedBall c 1) := by simpa using h.continuousOn.add_const r
    exact h'.comp_continuous (continuous_const.add cap_continuous)
      (fun z => by simpa [dist_eq_norm] using cap_le z)
  agrees z hz := by
    simpa [cap_eq hz,smul_add] using (h.agrees hz).add ((Wheel.const r).agrees z hz)

variable {R : ZMod 2 → Ban ℂ S} {F : Crew R} {b : Notes R}

abbrev whole (x : Blocks R) (i : ZMod 2) := x.block i (bin _ _) (bin _ _)

abbrev written (b : Notes R) (i) :=
  b.block i ((bin _ _).image (Formal.embed _)) ((bin _ _).image (Formal.embed _))

namespace Tune

variable (h : Tune F c b)
include h

lemma meter_whole (i) :
    Meter c (written b i) (fun z => whole (F.d z) i - whole (.basic _) i) := by
  simp only [whole, ← sub_block]
  exact ((((h.meter .a i).pre ocost_bin_fst).add ((h.meter .p (i+1)).pre ocost_bin_snd)).post
    ocost_bin_inl).add
    ((((h.meter .b i).pre ocost_bin_fst).add ((h.meter .c (i+1)).pre ocost_bin_snd)).post
      ocost_bin_inr)

def wh (i) := (h.meter_whole i).wheel _

lemma link (i) : Link (h.wh i) (h.wh (i+1)) := by
  have e j : (h.wh j).series = written (b + .basic _) j := by
    change written b j + (Formal.embed _).map (whole (.basic _) j) = _
    rw [whole, map_block,map_basic, written, written,add_block]
    rfl
  constructor
  · rw [e,e]; exact h.diff.block_sq ..
  · intro z
    exact (F.diff (c + cap z)).block_sq ..

lemma edge (i) : ∃ p, Edge (h.wh i) p := by
  refine edge_of (h.meter_whole i).marked fun k hk => ?_
  cases k; · contradiction
  simp [wh,Meter.wheel]

abbrev cost (F : Crew R) (i : ZMod 2) (z : ℂ) :=
  fill (differential (F.ev z) i) (differential (F.ev z) (i+1))

abbrev V (F : Crew R) (c : ℂ) (i : ZMod 2) (z : ℂ) :=
  cost F i (c + cap (z-c))

lemma v0 (z : ℂ) :
    V F c 0 z = fill (val (wh h 1) (z-c)) (val (wh h 0) (z-c)) := by
  unfold V cost differential Blocks.d
  erw [block'_rfl, block'_rfl]
  rfl

lemma v1 (z : ℂ) :
    V F c 1 z = fill (val (wh h 0) (z-c)) (val (wh h 1) (z-c)) := by
  unfold V cost differential Blocks.d
  erw [block'_rfl, block'_rfl]
  rfl

lemma rare
    (hc : Acyclic (F.ev c)) (i : ZMod 2) : Fill.Rare c (V F c i) := by
  obtain ⟨p,hp⟩ := edge h 0
  obtain ⟨q,hq⟩ := edge h 1
  have hf (i : ZMod 2) : Tendsto (V F c i c) atTop (𝓝 0) := by
    rw [V, sub_self, cap_eq (by simp),add_zero]
    exact (acyclic_iff_fill _).mp hc i
  have h0 := hf 0
  have h1 := hf 1
  rw [v0 h, sub_self] at h0
  rw [v1 h, sub_self] at h1
  rcases (show i = 0 ∨ i = 1 from by revert i; decide) with rfl|rfl
  · rw [funext (v0 h)]
    exact Fill.rare (wh h 1) (wh h 0) hq hp
      (link h 1) (link h 0) h0 h1 c
  · rw [funext (v1 h)]
    exact Fill.rare (wh h 0) (wh h 1) hp hq
      (link h 0) (link h 1) h1 h0 c


end Tune

lemma Tuned.select (h : Tuned F c) (hc : Acyclic (F.ev c))
    (p : ℂ → Prop) (hp : ∃ᶠ z in ap c, p z) :
    ∃ a : ℕ → ℂ, (∀ n, p (a n)) ∧ Tendsto a atTop (𝓝 c) ∧ TightFill (F.ev ∘ a) := by
  have hp' := hp.and_eventually ((ap_le_nhds c) (Metric.closedBall_mem_nhds c zero_lt_one))
  obtain ⟨a,ha,ht,hf⟩ := Fill.select (h.choose_spec.rare hc)
    (S := {z | p z ∧ z ∈ Metric.closedBall c 1}) hp'
  refine ⟨a,fun n => (ha n).1,ht,fun i ε he => ?_⟩
  obtain ⟨t,ht⟩ := hf i ε he
  refine ⟨t,fun n => ?_⟩
  have hz : ‖a n - c‖ ≤ 1 := by simpa [dist_eq_norm] using (ha n).2
  simpa [Tune.V,cap_eq hz] using ht n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

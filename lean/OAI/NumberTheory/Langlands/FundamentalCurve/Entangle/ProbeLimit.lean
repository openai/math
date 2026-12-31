module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ChargeCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ProbePad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! Closing rectangles by continuity. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Filter Topology

namespace Probes

variable {ι I J : Type} {α : Type*}

/-- Convergence of probe families with fixed block labels. -/
structure Conv (l : Filter α) (g : α → Probes ι I) (X : Probes ι I) : Prop where
  block (a) : (g a).block = X.block
  col : Tendsto (fun a => (g a).col) l (𝓝 X.col)

variable {l : Filter α} {g : α → Probes ι I} {X : Probes ι I}
  {h : α → Probes ι J} {Y : Probes ι J}

lemma conv_const : Conv l (fun _ => X) X := ⟨fun _ => rfl,tendsto_const_nhds⟩

namespace Conv

lemma scale (hg : Conv l g X) {s : α → ℝ} {t} (hs : Tendsto s l (𝓝 t)) :
    Conv l (fun a => (g a).scale (s a)) (X.scale t) :=
  ⟨hg.block, hs.smul hg.col⟩

lemma sum (hg : Conv l g X) (hh : Conv l h Y) :
    Conv l (fun a => (g a).sum (h a)) (X.sum Y) := by
  constructor
  · intro a; simp [Probes.sum,hg.block,hh.block]
  · apply tendsto_pi_nhds.mpr
    rintro (i|i)
    exact tendsto_pi_nhds.mp hg.col i
    exact tendsto_pi_nhds.mp hh.col i

variable [Fintype I] [Fintype J]

lemma allowed (hg : Conv l g X) (hh : Conv l h Y) {p} (hp : X.Allowed Y p)
    (a) : (g a).Allowed (h a) p := by
  simpa only [Allowed,Supported,hg.block,hh.block]


private lemma probe_lim (b) {x : α → ι → ℝ} {x₀} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun a => probe b (x a)) l (𝓝 (probe b x₀)) := by
  apply tendsto_pi_nhds.mpr
  intro c
  simp only [probe_apply]
  split_ifs
  · exact ((continuous_id.matrix_vecMulVec continuous_id).tendsto x₀).comp hx
  · exact tendsto_const_nhds

lemma test (hg : Conv l g X) :
    Tendsto (fun a => (g a).test) l (𝓝 X.test) := by
  simp only [Probes.test,hg.block]
  exact tendsto_finsetSum _ fun i _ => probe_lim _ (tendsto_pi_nhds.mp hg.col i)

omit [Fintype I] [Fintype J] in
lemma z (hg : Conv l g X) (hh : Conv l h Y) (κ k) :
    Tendsto (fun a => (g a).z (h a) κ k) l (𝓝 (X.z Y κ k)) := by
  simp only [Probes.z,hg.block,hh.block,mix_polar]
  split_ifs; swap
  · exact tendsto_const_nhds
  have hi := tendsto_pi_nhds.mp hg.col k.1
  have hj := tendsto_pi_nhds.mp hh.col k.2
  exact tendsto_const_nhds.smul (tendsto_const_nhds.smul
    (((probe_lim _ (hi.add hj)).sub (probe_lim _ hi)).sub (probe_lim _ hj)))

variable [Fintype ι]
lemma val (hg : Conv l g X) (hh : Conv l h Y) (κ d) :
    Tendsto (fun a => (g a).val (h a) κ d) l (𝓝 (X.val Y κ d)) := by
  have hd := fun x => d.continuous_of_finiteDimensional.tendsto x
  exact ((hd _).comp hg.test).prodMk_nhds (((hd _).comp hh.test).prodMk_nhds
    (tendsto_pi_nhds.mpr fun k => (hd _).comp (hg.z hh κ k)))

end Conv
end Probes

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

namespace Chart

lemma packet_charge_a (c : Chart L ι) (κ e)
    (X : Probes ι I) (Y : Probes ι J) (u : K → L) (r) :
    ((c.packet κ e X Y).charge u r).a =
      c.d X.test + bill u (fun i => (r i).1) := by
  funext x
  simp [Packet.a,Packet.charge,packet,Probes.val,d,bill,Prod.fst_sum]

lemma packet_charge_b (c : Chart L ι) (κ e)
    (X : Probes ι I) (Y : Probes ι J) (u : K → L) (r) :
    ((c.packet κ e X Y).charge u r).b =
      c.d Y.test + bill u (fun i => (r i).2.1) := by
  funext x
  simp [Packet.b,Packet.charge,packet,Probes.val,d,bill,Prod.fst_sum,Prod.snd_sum]

lemma packet_charge_mix (c : Chart L ι) (κ e)
    (X : Probes ι I) (Y : Probes ι J) (u : K → L) (r) (t : ℝ) :
    ((c.packet κ e X Y).charge u r).a + t • ((c.packet κ e X Y).charge u r).b =
      c.d (X.test + t • Y.test) + bill u (fun i => (r i).1 + t * (r i).2.1) := by
  rw [packet_charge_a, packet_charge_b, smul_add, add_add_add_comm, d_add,d_smul]
  congr 1
  funext x
  simp [bill,mul_add,mul_left_comm t, Finset.sum_add_distrib, Finset.mul_sum]

variable {α : Type*} {l : Filter α}

lemma packet_charge_limit (c : Chart L ι) (κ e)
    {X : Probes ι I} {Y : Probes ι J} {g h}
    (hg : Probes.Conv l g X) (hh : Probes.Conv l h Y)
    (u : K → L) (r) :
    Tendsto (fun a => ((c.packet κ e (g a) (h a)).charge u r).e) l
      (𝓝 ((c.packet κ e X Y).charge u r).e) := by
  simp only [packet,Packet.charge]
  refine ((Form.tendsto tendsto_const_nhds hg.test hh.test).add
    (tendsto_finsetSum _ fun i _ => ?_)).add tendsto_const_nhds
  have hc : Continuous (Lor.pair (r i)) := by unfold Lor.pair; fun_prop
  exact (hc.tendsto _).comp (hg.val hh κ _)

/-- Continuity input for rectangles with fixed charges. -/
def Tracks (c : Chart L ι) (l : Filter α) (g : α → Test ι) (X : Test ι) : Prop :=
  ∀ (K : Type) [Fintype K] (u : K → L) (s : K → ℝ), (∀ i, 0 ≤ s i) →
    Tendsto (fun a => (fuel c.reg (c.d (g a) + bill u s)).toReal) l
      (𝓝 (fuel c.reg (c.d X + bill u s)).toReal)

lemma Rect.limit [l.NeBot] {c : Chart L ι} {κ e}
    {X : Probes ι I} {Y : Probes ι J} {g h}
    (hg : Probes.Conv l g X) (hh : Probes.Conv l h Y)
    (hf : ∀ t : ℝ, 0 ≤ t → c.Tracks l
      (fun a => (g a).test + t • (h a).test) (X.test + t • Y.test))
    (hr : ∀ᶠ a in l, c.Rect κ e (g a) (h a)) :
    c.Rect κ e X Y := by
  intro K _ u r hu ha t ht
  have h0 : c.Tracks l (fun a => (g a).test) X.test := by
    intro K _ u s hs; simpa using hf 0 le_rfl _ u s hs
  rw [packet_charge_mix, packet_charge_a]
  refine le_of_tendsto_of_tendsto ((h0 _ u _ (fun i => (ha i).causal.1)).add
    ((packet_charge_limit c κ e hg hh u r).const_mul (2*t)))
    (hf t ht.le _ u _ (fun i => add_nonneg (ha i).causal.1
      (mul_nonneg ht.le (ha i).causal.2.1))) ?_
  filter_upwards [hr] with a ha'
  have z := ha' u r hu (fun i => hg.allowed hh (ha i) a) t ht
  rwa [packet_charge_mix, packet_charge_a] at z

lemma ofPD_aux {c : Chart L ι} {κ e} (h : BaseAX c κ e)
    (ht : ∀ X ∈ tests ι, ∀ Z ∈ tests ι,
      c.Tracks (𝓝[>] (0 : ℝ)) (fun s => X + s^2 • Z) X)
    (hr : ∀ {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J),
      X.test ∈ interior (tests ι) → Y.test ∈ interior (tests ι) → c.Rect κ e X Y) :
    AX c κ e := by
  refine ⟨h, ?_⟩
  intro I J _ _ X Y
  classical
  obtain ⟨Z,hZ⟩ := Probes.exists_eq (interior_subset (one_interior (ι:=ι)))
  have hpd : Z.test ∈ interior (tests ι) := by
    rw [hZ]
    simpa using (one_interior (ι:=ι))
  have h0 : (Z.scale 0).test = 0 := by simp
  apply Rect.unpad h0 h0
  have hz : Probes.Conv (𝓝[>] (0 : ℝ)) (fun s => Z.scale s) (Z.scale 0) :=
    Probes.conv_const.scale (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  let C := tests_cone ι
  apply Rect.limit (Probes.conv_const.sum hz) (Probes.conv_const.sum hz)
  · intro t hpos
    have he (s : ℝ) :
        (X.sum (Z.scale s)).test + t • (Y.sum (Z.scale s)).test =
        X.test + t • Y.test + s^2 • (Z.test + t • Z.test) := by
      simp only [Probes.sum_test, Probes.scale_test]
      module
    simp only [he, zero_pow (by norm_num : 2 ≠ 0), zero_smul, add_zero]
    exact ht _ (C.add X.mem (C.smul hpos Y.mem)) _
      (C.add Z.mem (C.smul hpos Z.mem))
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    apply hr <;>
      rw [Probes.sum_test, Probes.scale_test] <;>
      exact C.add_int (Probes.mem _) (C.smul_int (pow_pos hs _) hpd)

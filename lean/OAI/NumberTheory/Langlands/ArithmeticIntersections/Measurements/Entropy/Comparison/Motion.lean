module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Transit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# Concluding the motion estimates

* For a job on a board (game rates), compare the ideal seat
  with an enlarged seat. Glide between ideal patterns; on the
  right-going leg pay the enlargement excess.
* Moves for each kind of slot, hence the full `Motion` estimate.
* `of_packet`: reduces `Theorem` to the KRIN `PacketBound`.

Uses W APIs (`Pricing`, `TestAPI`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

open MeasureTheory
namespace Job

variable (r : Job) (g : Show) (s : ℕ) (u : Rise)

def cost (X : Type) := (r.M + g.κ * r.T) * log (Nat.card X)

def excess (f : Support) (μ : Measure Plane) :=
  ∫ q, r.cap g s f q - r.cap g s (r.ideal g s u) q ∂μ

variable {r}

lemma Valid.base_le (h : r.Valid) : r.M ≤ r.M + g.κ * r.T :=
  le_add_of_nonneg_right (mul_nonneg g.κ_pos.le h.T_pos.le)

lemma Valid.frame_le (h : r.Valid) :
    r.frame g s g.κ ≤ curtain (-(g.h s)) (r.M + g.κ * r.T) := by
  intro q
  rw [frame, curtain, Show.γ, Show.h, base]
  have := mul_le_mul_of_nonneg_right (h.base_le g) (posPart_nonneg q.re)
  linarith

lemma Valid.head_le (h : r.Valid) :
    r.readHead g s u g.κ ≤ curtain (-(g.h s)) (r.M + g.κ * r.T) := by
  intro q
  rw [readHead, step, curtain, Show.γ, Show.h, base]
  have := mul_le_mul_of_nonneg_left (tent_le_pos u r.a r.b q.re)
    (mul_nonneg g.κ_pos.le h.T_pos.le)
  rw [posPart_def]
  linarith

namespace Board
variable [VerticalSystem] [Pricing] [TestAPI]
variable {p : ℕ} [Fact p.Prime] {X : Type} [Finite X] [Nonempty X]
variable {G : Game p X Unit} (H : r.Board G)
include H
variable {N : Type} [Nontrivial N] (c : LocalScene p N) (ap : Apt N)
variable {g s u} {f : Support}

lemma enlarge (hf : r.Candidate g s u f) {t : ℝ} (ht : 0 ≤ t) :
    let ideal := (r.seat g s c ap G.r (r.ideal g s u) t).val
    let actual := (r.seat g s c ap G.r f t).val
    ideal ≤ actual ∧
      actual ≤ ideal.shift ↑(G.r.weight * (t * r.excess g s u f G.μ)) := by
  have hle : t • r.readMid g s (r.ideal g s u) ≤ t • r.readMid g s f :=
    fun q => mul_le_mul_of_nonneg_left (add_le_add_right (hf.larger q) _) ht
  simp only [excess, ← integral_const_mul t]
  convert enlarged H.game (H.seat c ap (H.job.candidate_ideal ..) ht)
    (H.seat c ap hf ht) hle using 5
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, readMid]
  ring

lemma dance (hf : r.Candidate g s u f)
    {err : ℝ} (he : G.r.weight * r.excess g s u f G.μ ≤ err) :
    Dance g
      (fun t v => (r.layer u c ap G.r (-(v * g.H s)) t v).val)
      (fun t => (r.layer u c ap G.r 0 t 0).val)
      (fun t => (r.hood c ap X t).val)
      (fun t => (r.seat g s c ap G.r f t).val)
      (c.D.record (0, -(g.h s)) id).val (c.D.record 0 id).val
      (r.ref g s u X G.r.weight) err (r.cost g X) := by
  rw [← H.ref_eq g s u c ap]
  have hi := H.job.candidate_ideal g s u
  have hp := H.outer g s u c ap zero_le_one g.κ_pos.le
  rw [Job.outer, one_mul] at hp
  constructor
  · intro t _
    rw [layer_zero _ _ _ _ _ H.game.valid]
  · have ht := g.zpos.le
    have ha := H.outer g s u c ap ht zero_le_one
    rw [Job.outer, mul_one] at ha
    have hb := H.hood c ap ht
    refine ⟨_, price_joint H.game ha hb, ?_⟩
    rw [joint_smul ht]
    apply (leg H.game ht (H.seat c ap hi ht) ha hb
      (r.frame_left g s) (H.job.read_left g s u)).trans
    exact Probe.shift_mono (H.enlarge c ap hf ht).1 le_rfl
  · have hb := H.hood c ap zero_le_one
    refine ⟨_, price_joint H.game hp hb, ?_⟩
    rw [joint_smul zero_le_one]
    have hj := leg H.game zero_le_one hp (H.seat c ap hi zero_le_one) hb
      (r.frame_right g s) (H.job.read_right g s u)
    apply ((H.enlarge c ap hf zero_le_one).2.trans (Probe.shift_mono hj le_rfl)).trans
    rw [Probe.shift_shift, ← EReal.coe_add]
    simp only [one_mul]
    exact Probe.shift_mono le_rfl (EReal.coe_le_coe (add_le_add_right he _))
  · simp only [one_smul] at hp
    exact cut H.game hp (H.job.M_nn.trans (H.job.base_le g))
      (le_sup_of_le_left le_sup_left) (H.job.frame_le g s) (H.job.head_le g s u)
  · rw [Job.hood, one_mul]
    exact cut_heat H.game 0 H.job.M_nn (H.job.base_le g)

end Board
end Job

section

variable {g : Show} {S : Story.Schedule} {x : Story} {l : Filter ℕ}

lemma drawer_valid {b : Story.Box} (h : b.Valid S g.E l)
    (j : Fin b.J) : (b.drawer j).Valid g.E :=
  h.cube.dil (alpha_pos ..)

lemma boxJob_valid {b : Story.Box} (h : b.Valid S g.E l)
    (j : Fin b.J) : (boxJob b j).Valid :=
  ⟨(drawer_valid h j).a_pos, (drawer_valid h j).lt,
    div_nonneg h.base (alpha_pos ..).le, div_pos h.duration (alpha_pos ..)⟩

variable [VerticalSystem] [Pricing] [TestAPI]

lemma phys_moves (h : x.Valid S g.E l g.e) (i : x.P) :
    ∃ cost, ∀ s k, Offers g x s (.inl ⟨i, k⟩) 0 cost := by
  let b := x.phys i
  let r := physJob b
  refine ⟨r.cost g b.r.lab, fun s k => ⟨r.ref g s (b.slope s) b.r.lab 1, ?_⟩⟩
  intro N _ B ap p hp j
  simp only [Dance.Slot, Line.low, Line.full, Samples.vert, Photo.apply_pack]
  let G := b.r.game ((hopper B p j).ang _)
  let d := Photo.canopy b g s
  have hd : d.Valid := Photo.valid _ _ (h.phys i) _
  have hb : r.Board G := ⟨hd.job, b.r.valid_game _, rfl, le_rfl, b.r.le⟩
  refine hb.dance (B.loc p j) ap hd.candidate ?_
  change G.r.weight * d.r.excess _ _ _ _ _ ≤ _
  simp [Job.excess, hd.cap]

lemma box_moves (h : x.Valid S g.E l g.e) (i : x.O) (j : Fin (x.box i).J) :
    ∃ (cost : ℝ) (err : ℕ → ℝ), Tendsto (fun s => err s * scale s) atTop (𝓝 0) ∧
      ∀ s k, Offers g x s (.inr (.inl ⟨i, j, k⟩)) (err s) cost := by
  let b := x.box i
  let r := boxJob b j
  have hr : r.Valid := boxJob_valid (h.box i) j
  refine ⟨r.cost g b.c.letters,
    fun s => b.c.q * (g.e * r.T * r.b * (r.flux g s / scale s)), ?_, ?_⟩
  · simp only [mul_assoc, div_mul_cancel₀ _ (scale_pos _).ne']
    simpa using ((((hr.flux_zero g).const_mul r.b).const_mul r.T).const_mul g.e).const_mul (b.c.q:ℝ)
  intro s k
  refine ⟨r.ref g s (rise s) b.c.letters b.c.q, ?_⟩
  intro N _ B ap p hp j'
  let G := b.c.game ((hopper B p j').ang _) r.a
  have hb : r.Board G := by
    refine ⟨hr, b.c.valid_game _ hr.a_pos ((h.box i).cube.dvd _ hp), rfl, le_rfl, ?_⟩
    exact (drawer_valid (h.box i) j).b_small.le.trans
      (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (p.val:ℝ) by exact_mod_cast p.2.two_le)
        hr.a_pos.le)
  exact hb.dance (B.loc p j') ap (hr.candidate_sharp g s (rise s))
    (mul_le_mul_of_nonneg_left (hr.integral_diff_le g s Measure.restrict_le_self)
      (Nat.cast_nonneg _))
end

namespace Heat
variable (g : Show) (s : ℕ) (h : Story.Heat)

def goal := h.M + g.κ * h.T
def ceiling := max h.M (goal g h)

def cost := ceiling g h * log (Nat.card (h.lab s))

def first : Support := curtain (-(g.H s)) (h.M+h.T)
def top : Support := curtain 0 h.M
def last : Support := curtain (-(g.h s)) (goal g h)

lemma between (q : Plane) :
    last g s h q ∈ Set.uIcc (first g s h q) (top h q) := by
  have he : last g s h q = top h q + g.κ * (first g s h q - top h q) := by
    unfold last goal first top curtain Show.h; ring
  have ha := g.κ_pos
  have hb := g.κ_lt.trans g.e_lt
  rw [he]
  rcases le_total (first g s h q) (top h q) with h|h
  · exact Set.mem_uIcc_of_le (by nlinarith) (by nlinarith)
  · exact Set.mem_uIcc_of_ge (by nlinarith) (by nlinarith)

def ref :=
  let G := Game.heat 2 (h.lab s) 2 1
  G.rate (h.lab s) * ∫ q, (last g s h ⊔ top h) q ∂G.μ

lemma ref_eq (p : ℕ) [Fact p.Prime] :
    ref g s h = joint (Game.heat p (h.lab s) 2 1) (last g s h) (last g s h) (top h) := by
  rw [joint, Game.bill_diag]
  rfl

variable {g s h} {l : Filter ℕ}
lemma goal_nonneg (g) (hv : h.Valid l) : 0 ≤ goal g h := by
  unfold goal
  nlinarith [hv.base, hv.target, g.κ_pos, g.κ_lt.trans g.e_lt]

lemma growth (g) (hv : h.Valid l) : Growth l (fun s => cost g s h) := by
  have h₀ : 0 ≤ ceiling g h := le_max_of_le_left hv.base
  obtain ⟨K,hK⟩ := hv.growth
  refine ⟨ceiling g h * K, ?_⟩
  filter_upwards [hK] with s hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs h₀

variable [VerticalSystem] {p : ℕ} [Fact p.Prime]
variable {N : Type} [Nontrivial N] (c : LocalScene p N) (ap : Apt N)

lemma hot {X : Type} [Finite X] (G : Game p X Unit) (T M : ℝ) (hm : 0 ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    G.Play c ap (putHeat c ap X (-(t*T)) (t*M))
      (t • curtain (-T) M) (t • curtain (-T) M) (t • curtain (-T) M) := by
  refine (G.play_putHeat' c ap _ (mul_nonneg ht hm)).congr ?_ ?_ ?_
  all_goals
    intro q
    rw [Pi.smul_apply, smul_eq_mul, curtain]
    ring

variable [Pricing]

lemma dance (g s) (hv : h.Valid l) :
    Dance g
      (fun u v => (h.ply c ap s (-(v * g.H s)) u v).val)
      (fun t => (h.ply c ap s 0 t 0).val)
      (fun t => (putHeat c ap (h.lab s) 0 (t*h.M)).val)
      (fun t => (putHeat c ap (h.lab s) (-(t*g.h s)) (t*goal g h)).val)
      (c.D.record (0,-g.h s) id).val (c.D.record 0 id).val
      (ref g s h) 0 (cost g s h) := by
  rw [ref_eq g s h p]
  let G := Game.heat p (h.lab s) 2 1
  have vh : G.Valid := Game.valid_heat zero_lt_one one_lt_two
  have hz := g.zpos.le
  have top := hot c ap G 0 _ hv.base hz
  simp only [mul_zero, neg_zero] at top
  have nn := goal_nonneg g hv
  unfold Story.Heat.ply
  constructor
  · simp
  · have a := hot c ap G (g.H s) _ hv.target hz
    have b := hot c ap G (g.h s) _ nn hz
    rw [← mul_add]
    refine ⟨_, price_joint vh a top, ?_⟩
    rw [joint_smul hz]
    exact leg vh hz b a top (between g s h) (between g s h)
  · simp only [one_mul]
    refine ⟨_, price_joint vh (G.play_putHeat' _ _ _ nn)
      (G.play_putHeat' _ _ _ hv.base), ?_⟩
    change _ ≤ Probe.shift _ ↑(joint G (last g s h) (last g s h) (Heat.top h) -
      joint G (last g s h) (last g s h) (Heat.top h) + 0)
    rw [sub_self, add_zero, EReal.coe_zero, Probe.shift_zero]
    exact le_rfl
  · rw [one_mul]
    exact cut_heat vh _ nn (le_max_right ..)
  · rw [one_mul]
    exact cut_heat vh _ hv.base (le_max_left ..)

end Heat

variable {g : Show} {S : Story.Schedule} {x : Story} {l : Filter ℕ}
variable [VerticalSystem] [Pricing]

lemma heat_moves (h : x.Valid S g.E l g.e) (i : x.H) :
    ∃ cost, Growth l cost ∧ ∀ s, Offers g x s (.inr (.inr i)) 0 (cost s) := by
  refine ⟨_, Heat.growth g (h.heat i), fun s => ⟨Heat.ref g s (x.heat i), ?_⟩⟩
  intro N _ B ap p hp j
  simp only [Dance.Slot, Line.low, Line.full, Line.stripped, heatPack, Samples.vert,
    ← Scene.vertState_val, vert_putHeat, zero_add]
  exact Heat.dance _ _ _ _ (h.heat i)


variable [TestAPI]

lemma motion : Motion S :=
  motion_of_solo fun _ _ _ h => ⟨phys_moves h, heat_moves h, box_moves h⟩

theorem of_packet : PacketBound S → Theorem S :=
  reduction motion

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

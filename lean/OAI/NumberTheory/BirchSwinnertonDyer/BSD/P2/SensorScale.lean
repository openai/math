module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recognition


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open SharedCat Filter Topology

variable {I J L K : Type*} [CompleteLattice L] [CompleteLattice K]
  [MetricSpace L] [MetricSpace K] [LengthLattice L] [LengthLattice K]

structure TailScale (p : L → Prop) (φ : L → K) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  hasTop : p ⊤
  hasBot : p ⊥
  top : φ ⊤ = ⊤
  bot : φ ⊥ = ⊥
  gap {x y} : p x → p y → dirDist (φ x) (φ y) = r * dirDist x y

namespace TailScale

open OrderDual

variable {p : L → Prop} {φ : L → K} {r : ℝ}
variable (h : TailScale p φ r)
include h

theorem dual : TailScale (fun x : Lᵒᵈ => p (ofDual x))
    (fun x => toDual (φ (ofDual x))) r := by
  refine ⟨h.nonneg,h.hasBot,h.hasTop,h.bot,h.top,?_⟩
  intro x y hx hy
  rw [dirDist_toDual, h.gap hy hx, ← dirDist_toDual (ofDual x)]
  rfl

variable {x y : L}

theorem mono (hx : p x) (hy : p y) (le : x ≤ y) : φ x ≤ φ y := by
  rw [← dirDist_eq_zero, h.gap hx hy, dirDist_eq_zero.mpr le, mul_zero]

theorem size_eq (hx : p x) : size (φ x) = r * size x := by
  simpa [h.bot, dirDist] using h.gap hx h.hasBot

theorem size_inf (hx : p x) (hy : p y) :
    size (φ x ⊓ φ y) = r * size (x ⊓ y) := by
  have e := h.gap hx hy
  rw [dirDist, dirDist, h.size_eq hx, mul_sub] at e
  exact sub_right_inj.mp e

theorem of_inf (hx : p x) (hy : p y) {z} (hz : p z) (e : z = x ⊓ y) :
    φ z = φ x ⊓ φ y := by
  subst z
  exact eq_of_le_of_size_eq
    (le_inf (h.mono hz hx inf_le_left) (h.mono hz hy inf_le_right))
    ((h.size_eq hz).trans (h.size_inf hx hy).symm)

theorem of_sup (hx : p x) (hy : p y) {z} (hz : p z) (e : z = x ⊔ y) :
    φ z = φ x ⊔ φ y :=
  h.dual.of_inf (x := toDual x) (y := toDual y) (z := toDual z) hx hy hz e

theorem dist_eq (hx : p x) (hy : p y) :
    dist (φ x) (φ y) = r * dist x y := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, h.gap hx hy, h.gap hy hx, mul_add]

theorem tendsto (hx : p x) {z : J → L} (hz : ∀ i, p (z i))
    {l : Filter J} (ht : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => φ (z i)) l (𝓝 (φ x)) := by
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  simp only [h.dist_eq (hz _) hx]
  simpa only [mul_zero] using ht.const_mul r

variable [CompleteSpace L] [CompleteSpace K]
variable {f g z : Score L}

theorem valid (hf : ∀ a, p (f.level a)) :
    Score.Valid (fun a => φ (f.level a)) := by
  refine Score.valid_of_limits (fun _ _ le => h.mono (hf _) (hf _) (f.antitone le))
    (fun a => h.tendsto (hf a) hf (f.tendsto_level_left _)) ?_ ?_
  · rw [← h.top]
    exact h.tendsto h.hasTop hf f.tendsto_level_atBot
  · rw [← h.bot]
    exact h.tendsto h.hasBot hf f.tendsto_level_atTop

/-- Send a flag, assuming its levels are in the working domain. -/
def push (hf : ∀ a, p (f.level a)) : Score K := .ofValid _ (h.valid hf)

variable (hf : ∀ a, p (f.level a)) (hg : ∀ a, p (g.level a))
  (hz : ∀ a, p (z.level a))

theorem level (a) : (h.push hf).level a = φ (f.level a) := rfl

theorem strict {a} (ha : p (f.strict a)) :
    (h.push hf).strict a = φ (f.strict a) :=
  tendsto_nhds_unique ((h.push hf).tendsto_level_right a)
    (h.tendsto ha hf (f.tendsto_level_right a))

/-- Relating two orientations of the transfer. -/
theorem dual_push (hs : ∀ a, p (f.strict a)) :
    h.dual.push (f := f.op) (fun _ => hs _) = (h.push hf).op := by
  apply Score.ext; intro a
  rw [Score.level_op, h.strict hf (hs _), level, Score.level_op]
  rfl

theorem bounded (bf : f.Bounded) : (h.push hf).Bounded := by
  obtain ⟨a,b,ha,hb⟩ := bf
  rw [Score.const_le_iff] at ha
  rw [Score.le_const_iff] at hb
  have hs : p (f.strict b) := hb.symm ▸ h.hasBot
  refine ⟨a,b,?_,?_⟩
  · rw [Score.const_le_iff, level, ha, h.top]
  · rw [Score.le_const_iff, h.strict hf hs, hb, h.bot]

theorem pair :
    (h.push hf).pair (h.push hg) = ENNReal.ofReal r • f.pair g :=
  Score.pair_of_tails h.nonneg fun a b => h.size_inf (hf a) (hg b)

private theorem pair_reflect (hr : 0 < r) :
    f.pair g = ENNReal.ofReal r⁻¹ • (h.push hf).pair (h.push hg) := by
  rw [h.pair, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_smul]

/-- Addition is respected because pair laws recognize the sum. -/
theorem push_add (bf : f.Bounded) (bg : g.Bounded) (e : z = f+g) :
    h.push hz = h.push hf + h.push hg := by
  subst z
  exact (Score.recognize_add (h.bounded hf bf).l2 (h.bounded hg bg).l2
    (h.bounded hz (bf.add bg)).l2 (h.pair ..) (h.pair ..) (h.pair ..)).symm

theorem reflects_add (hr : 0 < r)
    (bf : f.Bounded) (bg : g.Bounded) (bz : z.Bounded)
    (e : h.push hz = h.push hf + h.push hg) : z = f + g := by
  symm
  refine Score.recognize_add bf.l2 bg.l2 bz.l2 (h.pair_reflect hf hg hr) ?_ ?_
  · rw [← e]
    exact h.pair_reflect hf hz hr
  · rw [← e]
    exact h.pair_reflect hg hz hr

end TailScale

variable [CompleteSpace L]

structure SensorScale (v : I → Score L) (φ : L → K) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  top : φ ⊤ = ⊤
  inf {x y} : IsSensor v x → IsSensor v y → φ (x ⊓ y) = φ x ⊓ φ y
  size_eq {x} : IsSensor v x → size (φ x) = r * size x

variable {v : I → Score L} {φ : L → K} {r : ℝ}

namespace SensorScale

variable (h : SensorScale v φ r)
variable {x y : L}
include h

theorem bot : φ ⊥ = ⊥ := by
  rw [← size_eq_zero, h.size_eq (.bot _), size_bot, mul_zero]

theorem dirDist_eq (hx : IsSensor v x) (hy : IsSensor v y) :
    dirDist (φ x) (φ y) = r * dirDist x y := by
  rw [dirDist, dirDist, ← h.inf hx hy, h.size_eq hx, h.size_eq (hx.inf hy), mul_sub]

theorem tails : TailScale (IsSensor v) φ r :=
  ⟨h.nonneg,.top v,.bot v,h.top,h.bot,h.dirDist_eq⟩

variable [CompleteSpace K]
variable {f g : Score L}

/-- Transfer a readable score. -/
def map (hf : Readable v f) : Score K :=
  h.tails.push fun _ => (hf.level _).isSensor

@[simp] theorem level_map (hf : Readable v f) (a) :
    (h.map hf).level a = φ (f.level a) := rfl

theorem map_const (c) : h.map (.const v c) = .const c := by
  apply Score.ext; intro a
  rw [level_map, Score.level_const, Score.level_const]
  split <;> [exact h.top; exact h.bot]

theorem map_zero : h.map (.zero v) = 0 := h.map_const 0

theorem map_shift (hf : Readable v f) (c) :
    h.map (hf.shift c) = (h.map hf).shift c :=
  Score.ext fun _ => rfl

theorem map_scale (hf : Readable v f) (c) :
    h.map (hf.scale c) = (h.map hf).scale c := by
  apply Score.ext; intro a
  rw [level_map]
  rcases le_or_gt c 0 with hc|hc
  · rw [Score.scale_of_nonpos _ hc, Score.scale_of_nonpos _ hc]
    exact congrArg (fun u : Score K => u.level a) h.map_zero
  rw [Score.level_scale _ hc, Score.level_scale _ hc, level_map]

theorem map_inf (hf : Readable v f) (hg : Readable v g) :
    h.map (hf.inf hg) = h.map hf ⊓ h.map hg :=
  Score.ext fun a => h.inf (hf.level a).isSensor (hg.level a).isSensor

/-- Canonical score system induced by a sensor scaling. -/
def scores (i : I) : Score K := h.map (.atom v i)

theorem level_scores (i t) : (h.scores i).level t = φ ((v i).level t) := rfl

variable (hv : ∀ i, (v i).Bounded)
include hv

theorem bounded_scores (i) : (h.scores i).Bounded :=
  h.tails.bounded (fun _ => ((Readable.atom v i).level _).isSensor) (hv i)

/-- Transfer of score addition. -/
theorem map_add (hf : Readable v f) (hg : Readable v g) :
    h.map (hf.add hg) = h.map hf + h.map hg :=
  h.tails.push_add _ _ _ (hf.bounded hv) (hg.bounded hv) rfl

/-- Transfer of score expressions on readable inputs, specified by their levels. -/
theorem map_eval {f : J → Score L} {g : J → Score K} (hf : ∀ i, Readable v (f i))
    (hg : ∀ i t, φ ((f i).level t) = (g i).level t) (e : Term J) :
    h.map ((Readable.eval f e).transfer hf) = e.eval g := by
  induction e with
  | atom i => exact Score.ext (hg i)
  | const c => exact h.map_const c
  | shift e c ih =>
    change _ = (e.eval g).shift c
    rw [← ih, ← h.map_shift]
  | scale e c ih =>
    change _ = (e.eval g).scale c
    rw [← ih, ← h.map_scale]
  | inf e e' ih ih' =>
    change _ = e.eval g ⊓ e'.eval g
    rw [← ih, ← ih', ← h.map_inf]
  | add e e' ih ih' =>
    change _ = e.eval g + e'.eval g
    rw [← ih, ← ih', ← h.map_add hv]

theorem level_eval {f : J → Score L} {g : J → Score K} (hf : ∀ i, Readable v (f i))
    (hg : ∀ i t, φ ((f i).level t) = (g i).level t) (e : Term J) (t) :
    φ ((e.eval f).level t) = (e.eval g).level t :=
  congrArg (fun s => s.level t) (h.map_eval hv hf hg e)

theorem size_level_eval {f : J → Score L} {g : J → Score K} (hf : ∀ i, Readable v (f i))
    (hg : ∀ i t, φ ((f i).level t) = (g i).level t) (e : Term J) (t) :
    size ((e.eval g).level t) = r * size ((e.eval f).level t) := by
  rw [← h.level_eval hv hf hg]
  exact h.size_eq ((((Readable.eval f e).transfer hf).level t).isSensor)

theorem eval_scores (e : Term I) :
    e.eval h.scores = h.map (.eval v e) :=
  (h.map_eval hv (.atom v) (fun _ _ => rfl) e).symm

theorem map_readable (hf : Readable v f) :
    Readable h.scores (h.map hf) := by
  obtain ⟨e,rfl⟩ := hf
  exact ⟨e,h.eval_scores hv e⟩

theorem isGate (hx : IsGate v x) : IsGate h.scores (φ x) := by
  obtain ⟨e,rfl⟩ := hx
  exact (h.map_readable hv (.eval v e)).level 0

theorem isSensor (hx : IsSensor v x) : IsSensor h.scores (φ x) := by
  obtain ⟨s,hs,ht⟩ := hx.seq_gate
  exact .of_tendsto (h.tails.tendsto hx (fun n => (hs n).isSensor) ht)
    (.of_forall fun n => (h.isGate hv (hs n)).isSensor)

end SensorScale
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

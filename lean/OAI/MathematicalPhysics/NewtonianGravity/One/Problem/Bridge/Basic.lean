module

public import OAI.MathematicalPhysics.NewtonianGravity.One.JoinSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth

/-!
# Using the joining ranges

Basic properties at query filters, in particular API for applying half results
at the ranges occurring in the joining theorem (`GoodJoin`).

* `Batch`: we have bridges, at arbitrarily good scenarios.
* `Scene`: also fix a reference group element `g` within the chart; allows
  using `GoodHalf`.
* `Roster`: also fix an allowed count. We'll prepare an implicit solve near the
  reference for every such roster.
* `Range`: a batch with a seat in the working range; also gives a scene.
* `Booked`: a batch with a seat, count and key in range; also gives a roster.
-/

noncomputable section

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

open Filter
open scoped RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord

set_option maxSynthPendingDepth 3

variable {P : Problem}

section
variable (b : P.Bridge) (s : Side)

@[simp] lemma half_dep : (b.half s).dep = b.d := by
  cases s
  · rfl
  · exact b.d.next_prev

def wind (g : Gr P.D.d) : ℝ := g.zeta * b.d.ω

lemma half_refCount (g : Gr P.D.d) : (b.half s).refCount g = b.wind g / 2 := by
  rw [Half.refCount, half_dep, wind]

lemma half_count (n : ℕ) : (b.half s).count n = b.ωn n / 2 := by
  rw [Half.count, half_dep, ωn]
  ring

end

variable {α β : Type} {l : Filter α} {m : Filter β} {r : β → α}
  {b : α → P.Bridge} {g : α → Gr P.D.d} {n : α → ℕ}
  {c : α → Seat P.D.p P.D.d} {η : α → Key P.D.d}

local notation "A" => fun i => Query.a (d (b i))
local notation "W" => fun i => Query.w (d (b i))

namespace Batch

variable (h : Batch l b)
include h

lemma reindex (hr : Tendsto r m l) : Batch m (fun i => b (r i)) :=
  ⟨h.query.comp hr, hr.eventually h.valid⟩

lemma tendsto (s : Side) : Tendsto (fun i => (b i).q s) l P.queries := by
  cases s
  · exact h.query
  · exact P.tendsto_next.comp h.query

lemma active (s : Side) : Half.Active l (fun i => (b i).half s) where
  query := h.tendsto s
  panel := h.valid.mono fun _ ⟨ζ, e⟩ => ⟨ζ, (e s).symm⟩

lemma tiny_w : Tiny l A W :=
  P.tiny_w.comp_tendsto h.query

lemma compare (s : Side) {f : P.Query → ℝ} (hf : Regular f) :
    ModBoth l A (fun i => f (b i).d) (fun i => f ((b i).q s)) := by
  cases s
  · exact ⟨.refl .., .refl ..⟩
  · exact (hf.next.scale (P.sep_h_u.trans P.sep_u_a).subscale).comp_tendsto h.query

lemma subscale (s : Side) : Subscale l (fun i => ((b i).q s).a) A :=
  Moderate.self.of_modLe (h.compare s P.a_regular).2

lemma w2 : ModLe l A (fun i => (W) i ^ 2) W := by
  growth [h.tiny_w]

lemma levels (s : Side) :
    ModLe l A (fun i => ((b i).energy s, ((b i).q s).ang)) (fun i => (W) i ^ 2) := by
  have he : ModLe l A (fun i => ((b i).energy s, ((b i).q s).ang))
      (fun i => ((b i).q s).w ^ 100) := .of_bound <| by
    filter_upwards [(h.tendsto s).eventually P.query_valid] with i hv
    exact (max_le (((b i).q s).e_le hv) (((b i).q s).ang_le hv)).trans (le_abs_self _)
  exact he.trans (by growth [h.compare s P.w_regular, h.tiny_w])

lemma energy (s : Side) : Tiny l A (fun i => (b i).energy s) :=
  h.tiny_w.of_modLe ((h.levels s).fst.trans h.w2)

end Batch

variable (l b g) in
structure Scene : Prop extends Batch l b where
  mem : ∀ᶠ i in l, g i ∈ Half.box P.D.d

lemma Scene.reindex (h : Scene l b g) (hr : Tendsto r m l) :
    Scene m (fun i => b (r i)) (fun i => g (r i)) :=
  ⟨h.toBatch.reindex hr, hr.eventually h.mem⟩

lemma Scene.near (h : Scene l b g) (s) {x}
    (hx : Tiny l A (fun i => x i - ((b i).half s).ref (g i))) :
    Half.Near l (fun i => (b i).half s) g x :=
  ⟨h.active s, h.mem, hx.scale (h.subscale s)⟩

lemma Scene.ref (h : Scene l b g) (s) :
    Half.Near l (fun i => (b i).half s) g (fun i => ((b i).half s).ref (g i)) :=
  h.near s <| by simp only [sub_self]; exact .zero

lemma Scene.moderate (h : Scene l b g) : Moderate l A g :=
  .of_bounded (0.02 + ‖gb P.D.d‖) <| h.mem.mono fun _ hi =>
    (norm_le_norm_sub_add _ (gb _)).trans (add_le_add_left (by rwa [← dist_eq_norm]) _)

variable (l b g n) in
structure Roster : Prop extends Scene l b g where
  count : ModLe l A (fun i => (b i).ωn (n i) - (b i).wind (g i)) W

lemma Roster.reindex (h : Roster l b g n) (hr : Tendsto r m l) :
    Roster m (fun i => b (r i)) (fun i => g (r i)) (fun i => n (r i)) :=
  ⟨h.toScene.reindex hr, h.count.comp_tendsto hr⟩

lemma Roster.count_le (h : Roster l b g n) (s) : ModLe l A
    (fun i => ((b i).half s).count (n i) - ((b i).half s).refCount (g i)) W := by
  simp only [half_count, half_refCount, ← sub_div]
  growth [h.count]

lemma Roster.countNear (h : Roster l b g n) (s) :
    Half.CountNear l (fun i => (b i).half s) g n :=
  (h.tiny_w.of_modLe (h.count_le s)).scale (h.subscale s)

lemma Range.scene (h : Range l b c) : Scene l b (fun i => (c i).gr) :=
  ⟨h.toBatch, h.gr.mono fun _ hi => hi.trans (by norm_num)⟩

lemma Booked.roster (h : Booked l b n c η) : Roster l b (fun i => (c i).gr) n :=
  ⟨h.scene, h.count⟩

lemma Booked.countNear (h : Booked l b n c η) (s) :
    Half.CountNear l (fun i => (b i).half s) (fun i => (c i).gr) n :=
  h.roster.countNear s

lemma Range.center_le (h : Range l b c) :
    ModLe l A (fun i => c i - Seat.center _ (c i).gr) W := by
  have h0 : ModLe l A (fun _ => (0 : Gr P.D.d)) W := .zero
  exact ((h0.prod h.xi).prod h.beta).congr_left (.of_forall fun i => by
    change _ = (((c i).gr - (c i).gr, (c i).xi - 0), (c i).beta - 0)
    rw [sub_self, sub_zero, sub_zero])

lemma Range.base_le (h : Range l b c) (s) :
    ModLe l A (fun i => (((b i).q s).ang, c i) - base P (c i).gr) W :=
  ((h.levels s).snd.trans h.w2).sub_zero.prod h.center_le

lemma Range.near (h : Range l b c) (s) {t : α → Ticket P.D.d}
    (ht : Tiny l A (fun i => t i - (b i).ticket s)) :
    Half.Near l (fun i => (b i).half s) (fun i => (c i).gr)
      (fun i => (((b i).q s).e, (((b i).q s).ang, c i), t i)) :=
  h.scene.near s <| (h.tiny_w.of_modLe ((h.levels s).fst.trans h.w2).sub_zero).prod
    ((h.tiny_w.of_modLe (h.base_le s)).prod ht)

lemma Booked.actual_le (h : Booked l b n c η) (s) :
    ModLe l A (fun i => (b i).actual s (c i) (η i) - (base P (c i).gr, 0)) W :=
  (h.base_le s).prod h.key.sub_zero

lemma Flights.near {s} (hf : Flights l b s n c η) (h : Booked l b n c η) :
    Half.Near l (fun i => (b i).half s) (fun i => (c i).gr)
      (fun i => (b i).args s (n i) (c i, η i)) :=
  h.near s (h.tiny_w.of_modLe hf.ticket_err)

lemma wind_sub {g' : α → Gr P.D.d} {v : α → ℝ}
    (hω : Moderate l A (fun i => (b i).d.ω))
    (d : ModLe l A (fun i => g i - g' i) v) :
    ModLe l A (fun i => (b i).wind (g i) - (b i).wind (g' i)) v := by
  have e : ModLe l A (fun i => (g i).zeta - (g' i).zeta) v := d.snd.snd
  simp only [wind, ← sub_mul]
  growth [e, hω]

lemma Booked.flip (h : Booked l b n c η) {s} (hf : Flights l b s n c η)
    (gr : ∀ᶠ i in l, dist (c i).gr (gb _) ≤ 0.009)
    (hω : Moderate l A (fun i => (b i).d.ω)) :
    Booked l b n (fun i => ((b i).flip s (n i) (c i, η i)).1)
      (fun i => ((b i).flip s (n i) (c i, η i)).2) := by
  let g' := fun i => ((b i).across s (n i) (c i) (η i)).gr
  have d : ModLe l A (fun i => g' i - (c i).gr) W := hf.drift.fst.fst
  refine
    { toBatch := h.toBatch
      gr := ?_
      xi := h.xi.move hf.drift.fst.snd
      beta := h.beta.move hf.drift.snd
      key := h.beta.prod h.key.snd
      count := h.count.trans_sub (wind_sub hω d).symm_sub }
  have hd : ∀ᶠ i in l, dist (g' i) (c i).gr ≤ 0.001 := by growth [d, h.tiny_w]
  filter_upwards [hd, gr] with i h1 h2
  exact (dist_triangle ..).trans ((add_le_add h1 h2).trans (by norm_num))

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Natural
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Single-side transport
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Elim

variable {I : Type} {c : Clock I} {O : Arith}
  {s : Screen O} {k d : Hub O} {P : Bases s} {F : Frame c O.B}

/-- A copy of k inside s whose light cuts were included as seeds. -/
structure Rail (h : F.Ground) (T : Channel s P d) (k : Hub O) where
  i : k.wire.Emb s.W
  seeds {A} {p : k.wire.pred A} : Smooth A → k.Light p → P (i p)

variable {h : F.Ground} {T : Channel s P d}

namespace Rail

local notation "G" => F.field k
local notation "H" => F.field d

variable (r : Rail h T k) {X Y : PureWire c}

structure On (x : (G).Flag X) (x' : (H).Flag X) : Prop where
  white : k.White x
  center : x.mean = 0
  via : T.link (r.i.pushF x) x'

theorem send (x : (G).Flag X) (w : k.White x) (c : x.mean = 0) :
    ∃ x', r.On x x' := by
  obtain ⟨y,t⟩ := T.transmit ((r.i.mean_pushF x).trans c)
    (fun b => r.seeds (h.smooth X) (w b))
  exact ⟨y,w,c,t⟩

variable {r} {x y : (F.field k).Flag X} {x' y' : (F.field d).Flag X}

namespace On

variable (hx : r.On x x') (hy : r.On y y')
include hx

theorem leads : T.leads (r.i.pushF x) x' := T.lead hx.via

theorem unique (hy : r.On x y') : x' = y' := T.unique hx.leads hy.leads

theorem law : x'.law = x.law :=
  (T.law hx.via).trans (((r.i.rankHom _).law_mapScore _).trans (by simp))

theorem norm : x'.pair x' = x.pair x := by
  rw [Score.pair_self_eq_integral, Score.pair_self_eq_integral, hx.law]

include hy in
theorem add : r.On (x+y) (x'+y') := by
  obtain ⟨z,hz⟩ := r.send (x+y) (hx.white.add hy.white (h.smooth X)) (by
    rw [Score2.toScore_add, Score.mean_add x.l2.l1 y.l2.l1, hx.center, hy.center, add_zero])
  have sum := hz.via
  rw [r.i.pushF_add] at sum
  exact T.addEq hx.via hy.via sum ▸ hz

include hy in
theorem dist_sq : dist x' y' ^ 2 = dist x y ^ 2 := by
  have t := (hx.add hy).norm
  rw [Score2.toScore_add, Score2.toScore_add,
    Score.add_pair_self x'.l2 y'.l2, Score.add_pair_self x.l2 y.l2,
    hx.norm, hy.norm] at t
  rw [Score2.dist_sq_pair, Score2.dist_sq_pair, hx.norm, hy.norm]
  linarith

theorem slide (e : IsoA (F X) (F Y)) :
    r.On (k.wire.slide e x) (d.wire.slide e x') where
  white := hx.white.slide e
  center := (k.wire.mean_slide ..).trans hx.center
  via := (r.i.pushF_slide ..).symm ▸ T.slide _ (h.smooth _) hx.via

theorem act (p : Relabel X Y) :
    r.On (p.act (h.field k) x) (p.act (h.field d) x') := by
  rw [Relabel.onField h, Relabel.onField h]
  exact hx.slide _

theorem near (Y) : r.On (F.near k.wire X Y x) (F.near d.wire X Y x') where
  white := h.white_near hx.white Y
  center := (k.wire.mean_slide ..).trans ((k.wire.mean_fstF ..).trans
    (by rw [hx.center, mul_zero]))
  via := by rw [Frame.pushF_near]; exact h.near_link T hx.via Y

theorem far (Y) : r.On (F.far k.wire Y X x) (F.far d.wire Y X x') where
  white := h.white_far hx.white Y
  center := (k.wire.mean_slide ..).trans ((k.wire.mean_sndF ..).trans
    (by rw [hx.center, mul_zero]))
  via := by rw [Frame.pushF_far]; exact h.far_link T hx.via Y

theorem pack {y : (G).Flag Y} {y' : (H).Flag Y} (hy : r.On y y') :
    r.On ((G).pack _ _ x y) ((H).pack _ _ x' y') := by
  rw [Frame.field_pack, Frame.field_pack]
  exact (hx.near Y).add (hy.far X)

theorem motion_eq (g : Control Y X) :
    motion (h.field d).toLaw g x' = motion (h.field k).toLaw g x := by
  unfold motion
  rw [Frame.field_right, Frame.field_right]
  exact (hx.far Y).dist_sq ((hx.far Y).act g.relabel)

end On

theorem zero (r : Rail h T k) (X : PureWire c) : r.On (0 : (G).Flag X) 0 := by
  obtain ⟨y,hy⟩ := r.send 0 (Hub.White.zero (h.smooth X)) (by simp)
  have z : dist y 0 ^ 2 = 0 := by
    rw [Score2.dist_sq_pair, hy.norm]; simp
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp z) ▸ hy

theorem On.scale (hx : r.On x x') {a : ℝ} (ha : 0 ≤ a) :
    r.On (x.scale a) (x'.scale a) := by
  rcases ha.eq_or_lt with e|p
  · have z {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (f : Score2 L) :
        f.scale 0 = 0 := Score2.toScore_injective (Score.scale_zero _)
    rw [← e, z, z]
    exact r.zero X
  · refine ⟨hx.white.scale (h.smooth X) a, ?_, ?_⟩
    · rw [Score2.toScore_scale, Score.mean_scale _ ha, hx.center, mul_zero]
    rw [r.i.pushF_scale]
    exact T.scale p hx.via

theorem On.ray (hx : r.On x x') (hy : r.On y y') (a) :
    r.On (Kite.ray x y a) (Kite.ray x' y' a) :=
  (hx.scale a.1.coe_nonneg).add (hy.scale a.2.coe_nonneg)

theorem On.left (p : Kite c) {x : (G).Flag p.X} {x'}
    (hx : r.On x x') (a) : r.On (p.left (h.field k) x a) (p.left (h.field d) x' a) := by
  have hp : r.On (p.port x) (p.port x') := (r.zero _).pack (hx.pack (r.zero _))
  exact hp.ray (hp.act p.gate) a

theorem On.right (p : Kite c) {y : (G).Flag p.Y} {y'}
    (hy : r.On y y') (b) : r.On (p.right (h.field k) y b) (p.right (h.field d) y' b) := by
  have hp : r.On (p.starboard y) (p.starboard y') := (r.zero _).pack ((r.zero _).pack hy)
  exact hp.ray (hp.act p.gate) b

variable {n : ℕ}

theorem star {f : Fin n → (G).Flag c.bit} {f'}
    (hf : ∀ i, r.On (f i) (f' i)) (a : Star n) :
    r.On (a.score G f) (a.score H f') := by
  induction a with
  | skip _ ih => exact ih (fun i => hf i.succ)
  | one w => exact (hf 0).scale w.coe_nonneg
  | cons w _ ih => exact ((hf 0).scale w.coe_nonneg).pack (ih (fun i => hf i.succ))

theorem motionLaw {f : Fin n → (G).Flag c.bit} {f'}
    (hf : ∀ i, r.On (f i) (f' i)) (p : MotionLaw (h.field k).toLaw f) :
    MotionLaw (h.field d).toLaw f' := by
  intro a
  rw [(star hf a).motion_eq, p]
  exact congrArg a.cost (funext fun i => ((hf i).motion_eq _).symm)

private theorem regular {x : Assignment G} {y : Assignment H}
    (hr : x.Regular) (on : ∀ X, r.On (x.flag X) (y.flag X)) : y.Regular where
  tensor X Y := by
    apply (on _).unique
    rw [hr.tensor]
    exact (on X).pack (on Y)
  iso {X Y} e := by
    obtain ⟨a,ha⟩ := F.field_lift d e
    apply Eq.symm
    apply (on Y).unique
    rw [← ha, ← hr.iso (a.atStage k)]
    exact (on X).slide a.toIsoA
  short X d := by
    apply (on X).unique
    rw [hr.short _ d]
    exact r.zero X

theorem transport (r : Rail h T k) {x : Assignment G} (hg : x.Gaussian 1) (hc : x.Clear) :
    ∃ y : Assignment H, y.Gaussian 1 ∧ y.Clear ∧ r.On (x.flag c.bit) (y.flag c.bit) := by
  choose f hf using fun X => r.send _ (hc X) (hg.mean_flag X)
  let y : Assignment H := ⟨f⟩
  have hr : y.Regular := regular hg.regular hf
  exact ⟨y,
    ⟨hr.charge (h.field d), zero_le_one, fun X => (hf X).law.trans (hg.law X)⟩,
    (fun X => T.white (hf X).via), hf c.bit⟩

end Rail
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

module

public import OAI.NumberTheory.Langlands.BlochKato.Display
import OAI.NumberTheory.Langlands.ScoreTensorSpace
public import OAI.NumberTheory.Langlands.BlochKato.World
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
public import OAI.NumberTheory.Langlands.BoothUnit
public import OAI.NumberTheory.Langlands.SquareHeat
import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.Score2Dual
import OAI.NumberTheory.Langlands.Mark.Register

public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI
public import OAI.NumberTheory.Langlands.BlochKato.Tone
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneRel
import OAI.NumberTheory.Langlands.BlochKato.World.Bare
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Heating the marker gates in a World

The temperature on a marker register is carried by a static climate.
We land all its displayed states in the fresh lattice; pass to scores
in the opposite lattice by duality (the same temperature parameter;
threshold `t` corresponds to threshold `-t`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open GaloisReciprocity ArithmeticIntersections Packet Mark EN

variable {R : Arith}

/-- Input for the marker heater. -/
structure Furnace (r : Regs finiteKit.groupoid R) where
  rack : Static
  mount : Mounting rack r
  C : Climate rack
  valid : C.Valid
  centered {A : Alphabet} (x : State C.G A) : (C.embed x).mean = 0

namespace World

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)
  [HaveMarker]
  [E.R.Ambient] (F : Furnace s.regs)
  {A D : Alphabet}

abbrev heatDisplay (p : Mark.Place A) : RankHom (F.rack.Cut A) (W.fresh.space.pred Mat.one) :=
  W.marker.display F.mount W.full.realizes p

def light (p : Mark.Place A) (x : State F.C.G A) : Centered W.Ext :=
  ((W.heatDisplay F p).mapCentered ⟨F.C.embed x, F.centered x⟩).dual

theorem val_light (p : Mark.Place A) (x : State F.C.G A) :
    (W.light F p x).val = ((W.heatDisplay F p).mapScore2 (F.C.embed x)).dual := rfl

@[simp] theorem light_zero (p : Mark.Place A) : W.light F p 0 = 0 := by
  apply Centered.val_injective
  rw [val_light, F.valid.embed_zero, Centered.val_zero, ← Score2.dual_zero]
  exact congrArg _ (Score2.toScore_injective (W.heatDisplay F p).mapScore_zero)

theorem light_dist (p : Mark.Place A) (x y : State F.C.G A) :
    dist (W.light F p x) (W.light F p y) = dist x y := by
  rw [Centered.dist_eq, val_light, val_light, Score2.dist_dual, RankHom.dist_mapScore2]
  rw [heatDisplay, MarkerBridge.display_scale, Real.sqrt_one, one_mul, F.valid.dist_embed]

theorem light_sends {p q : Mark.Place A} {c} (hc : p.Sends q c) (x : State F.C.G A) :
    c • W.light F p x = W.light F q x := by
  apply Centered.val_injective
  rw [Centered.val_smul, val_light, val_light, ← Score2.dual_smul]
  refine congrArg _ (Score2.ext (funext fun u => ?_))
  exact W.marker.act_display _ _ hc ((F.C.embed x).ge u)

theorem light_sym (g : Sym) (p : Mark.Place A) (x : State F.C.G A) :
    g • W.light F p x = W.light F (g • p) x := by
  apply Centered.val_injective
  rw [Centered.val_smul, val_light, val_light, ← Score2.dual_smul]
  exact congrArg _ (Score2.ext (funext fun u =>
    W.marker.smul_display _ _ g p ((F.C.embed x).ge u)))

theorem light_on (p : Mark.Place A) (x : State F.C.G A) : On p.wires (W.light F p x) :=
  ⟨p.isReg,
    fun g h => by rw [W.light_sym, p.supports g h],
    fun c hc => W.light_sends F ((p.sends_self_iff).mpr hc) x⟩

theorem light_gate (p : Mark.Place A) (e : A.Gate A) (x : State F.C.G A) :
    p.gate e.toEquiv • W.light F p x = W.light F p (push e x) := by
  apply Centered.val_injective
  rw [Centered.val_smul, val_light, val_light, ← Score2.dual_smul, F.valid.embed_push]
  exact congrArg _ (Score2.ext (funext fun u =>
    W.marker.gate_display _ _ p e ((F.C.embed x).ge u)))

theorem light_relabel (p : Mark.Place A) (e : A.Gate D) (x : State F.C.G A) :
    W.light F (p.relabel e) (push e x) = W.light F p x := by
  apply Centered.val_injective
  rw [val_light, val_light, F.valid.embed_push]
  exact congrArg _ (Score2.ext (funext fun u =>
    W.marker.display_relabel _ _ p e ((F.C.embed x).ge u)))

theorem light_push (p : Mark.Place D) (e : A.Gate D) (x : State F.C.G A) :
    W.light F p (push e x) = W.light F (p.relabel e.symm) x := by
  have : (p.relabel e.symm).relabel e = p :=
    Mark.Place.ext rfl (funext fun z => e.apply_symm_apply (p z))
  rw [← W.light_relabel F (p.relabel e.symm) e, this]

theorem light_times (p : Mark.Place A) (q : Mark.Place D) (d)
    (x : State F.C.G A) (y : State F.C.G D) :
    W.light F (p.times q d) (x ⊗ₑ y) = W.light F p x + W.light F q y := by
  let f := W.heatDisplay F (p.times q d)
  have h (a b : F.rack.Flag (A.prod D)) :
      f.mapScore2 (a + b) = f.mapScore2 a + f.mapScore2 b :=
    Score2.toScore_injective (f.mapScore_add ..)
  apply Centered.val_injective
  rw [val_light, Centered.val_add, val_light, val_light, ← Score2.dual_add,
    F.valid.embed_tens, h]
  exact congrArg _ (congrArg₂ (· + ·)
    (Score2.ext (funext fun u => W.marker.display_left _ _ p q d ((F.C.embed x).ge u)))
    (Score2.ext (funext fun u => W.marker.display_right _ _ p q d ((F.C.embed y).ge u))))

def heat : Heat W.Ext where
  line s a := Classical.epsilon fun x =>
    ∀ {A : Alphabet} (p : Mark.Place A),
      p.wires = s → x = W.light F p (anchor F.C.G A a)

theorem heat_line (p : Mark.Place A) (a : ℝ) :
    (W.heat F).line p.wires a = W.light F p (anchor F.C.G A a) := by
  let t := W.light F p (anchor F.C.G A a)
  let P := fun x => ∀ {D : Alphabet} (q : Mark.Place D),
    q.wires = p.wires → x = W.light F q (anchor F.C.G D a)
  refine Classical.epsilon_spec (p := P) ⟨t, ?_⟩ p rfl
  intro D q hw
  obtain ⟨e,rfl⟩ := p.exists_relabel q hw.symm
  unfold t
  rw [← push_anchor F.C.G e, W.light_relabel]

theorem heat_law : (W.heat F).Law where
  line_on a hs := by
    obtain ⟨A,p,rfl⟩ := hs.exists_place
    rw [W.heat_line]
    exact W.light_on ..
  line_zero hs := by
    obtain ⟨A,p,rfl⟩ := hs.exists_place
    rw [W.heat_line, anchor_zero, W.light_zero]
  dist_line a b hs := by
    obtain ⟨A,p,rfl⟩ := hs.exists_place
    rw [W.heat_line, W.heat_line, W.heat_line, ← W.light_zero F p, W.light_dist, W.light_dist,
      dist_anchor, dist_anchor_one]
  line_tensor a hs ht d := by
    obtain ⟨A,p,rfl⟩ := hs.exists_place
    obtain ⟨D,q,rfl⟩ := ht.exists_place
    rw [← Mark.Place.wires_times p q d, W.heat_line, W.heat_line, W.heat_line,
      anchor_prod, W.light_times]
  control c _ _ hs ht d m h le := by
    obtain ⟨A,p,rfl⟩ := hs.exists_place
    obtain ⟨D,q,rfl⟩ := ht.exists_place
    obtain ⟨e,rfl⟩ := (p.times q d).exists_gateLab m
    rw [W.heat_line, W.heat_line, ← W.light_times F p q d,
      W.light_gate, push_anchor_control _ e _ le]
    intro x
    obtain ⟨z,rfl⟩ := (p.times q d).surj x
    rw [← Lab.Gate.toEquiv_apply, ← Mark.Place.read_gate]
    exact p.eq_iff.mpr (h z)

variable [StabilizeAPI]

/-- Temperature in the external lattice agrees with the corresponding
mounted climate state, at any thermal pattern. -/
theorem eval_heat (p : Mark.Place A) (t : Tone A) :
    (W.heat F).ambient.eval p (t.state _) = W.light F p (t.state _) := by
  let M := (W.heat F).ambient
  have h : M.StabSpec := ((W.heat_law F).ambient W.bare).stabSpec
  refine Tone.state_rel
    (fun A x y => ∀ q : Mark.Place A, M.eval q x = W.light F q y) ?_ ?_ ?_ t p
  · intro A u q
    exact (h.anchor A q u).trans (W.heat_line F q u)
  · intro A D e x y eq q
    rw [h.push, W.light_push, eq]
    rfl
  · intro A D x y x' y' eq eq' q
    let p₁ : Mark.Place A := Classical.ofNonempty
    obtain ⟨p₂,d⟩ := Mark.Place.exists_disjoint D (.of_finite p₁.finite)
    obtain ⟨c,hc⟩ := (p₁.times p₂ d.symm).exists_sends q
    have hw := h.tens p₁ p₂ d.symm x x'
    rw [eq, eq'] at hw
    rw [← h.sends hc, ← W.light_sends F hc, W.light_times]
    exact congrArg (c • ·) hw

/-- Marker-space formula for the level cut. Left side uses
the external temperature score (so `Cart.temp` in the booth cart). -/
theorem heat_temp_ge (p : Mark.Place A) (t : Tone A) (u : ℝ) :
    W.fresh.emb (OrderDual.ofDual (((W.heat F).ambient.eval p (t.state _)).val.ge u)) =
      W.marker.putCut p (F.mount.showCut A ((F.C.embed (t.state _)).gt (-u))) := by
  rw [W.eval_heat, W.val_light, Score2.toScore_dual, Score.ge_dual]
  have e := (W.heatDisplay F p).gt_mapScore (F.C.embed (t.state _)).toScore (-u)
  exact (congrArg (fun x => W.fresh.emb x) e).trans (W.marker.emb_display ..)

end World
end OAI.NumberTheory.Langlands.BlochKato

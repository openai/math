module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Blend
public import OAI.NumberTheory.RankCircuits.Aero.Wire
public import OAI.NumberTheory.RankCircuits.Aero.Decode

/-!
# Local NA price laws

Including diagonal wire value and sharp copy via RC Aero.Wire,
sensor decoding/zero-size effect via RC Aero.Decode;
shift invariance argument adapted from RC Aero.Contact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Config (rangeLog)
open NumberField

variable {K L α β : Type} [Field K] [Field L] {D : Deck}
variable {d : Aero.Inner K L}

section
variable {S : Scene}


lemma shift_mix (x : XCfg S K α) (t r s) :
    Mix t (shift r x) (shift s x) (shift ((1-t)*r+t*s) x) := by
  induction x using XCfg.induction_on with
  | zero => simp; exact .refl _
  | add _ _ a b => simpa using a.add b
  | record p f =>
    simp only [shift_record]
    exact Mix.record _ (by
      unfold Scene.shift
      convert Scene.Mix.horiz p.2 t (p.1+r) (p.1+s) using 2
      ring)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring
  | play =>
    simp only [shift_play]
    convert Mix.play using 2 <;> ring

lemma shift_constant {f : XCfg S K α → ℝ} {x : XCfg S K α}
    (hc : ∀ ⦃x y z⦄, x.Valid → y.Valid → ∀ ⦃t⦄, t ∈ Set.Icc 0 1 →
      Mix t x y z → f z ≤ (1-t)*f x + t*f y)
    (hx : x.Valid) (hb : ∃ C, ∀ r, f (shift r x) ≤ C) (c : ℝ) :
    f (shift c x) = f x := by
  let g r := f (shift r x)
  have h : BddAbove (Set.range g) := hb.imp fun _ h => by rintro _ ⟨r,rfl⟩; exact h r
  have eq (r) : g r = ⨆ s, g s := by
    apply le_antisymm (le_ciSup h _)
    suffices ⨆ s, g s ≤ (g r + (⨆ s, g s)) / 2 by linarith
    apply ciSup_le
    intro s
    have m := shift_mix x (1/2) r (2*s-r)
    rw [show _*r + _ = s by ring] at m
    have he : g s ≤ (1-1/2)*g r + 1/2*g (2*s-r) :=
      hc ((valid_shift _).mpr hx) ((valid_shift _).mpr hx) (by constructor <;> norm_num) m
    linarith [le_ciSup h (2*s-r)]
  simpa [g] using (eq c).trans (eq 0).symm

end

namespace Frost

variable (r : Frost D d)
variable [Finite α] [Nonempty α] {x y : XCfg D.S K α}

lemma price_shift (solid : r.Solid) (hx : x.Valid) (b) :
    r.price (shift b x) = r.price x := by
  obtain ⟨a,h⟩ := bounded_shift d hx
  exact shift_constant (fun _ _ _ hx hy _ ht m => convex solid hx hy m ht)
    hx ⟨a,h r⟩ b

lemma transfer (hx : x.Valid) (hy : y.Valid) {a}
    (h : r.Trade a (fun i => rawX d i x) (fun i => rawX d i y)) :
    r.price x ≤ r.price y + a := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add]
  exact h.cost (r.tendsto hx) (r.tendsto hy)

lemma compare (hx : x.Valid) (hy : y.Valid)
    (h : r.Trade 0 (fun i => rawX d i x) (fun i => rawX d i y)) :
    r.price x ≤ r.price y := by simpa using r.transfer hx hy h

lemma mono (hx : x.Valid) (hy : y.Good) : r.price x ≤ r.price (x+y) :=
  r.compare hx (hx.add hy) (r.rawX_more hy)

lemma free (hx : x.Valid) {p} {f : α → β} (h : x.Holds p f) :
    r.price (x + record p f) = r.price x := by
  refine le_antisymm (r.compare hx.record hx (.of_le fun i => ?_)) (r.mono hx good_record)
  rw [map_add, rawX_record, (rawX_hand d i h).eq]

lemma play_zero (hx : x.Valid) (q : XCfg.Script K) {f : α → q.A} {c}
    (h : x.Holds (D.S.core c) f) :
    r.price (x + play q f c 0) = r.price x :=
  le_antisymm (r.compare (hx.add (by simp)) hx (r.rawX_play_free q h))
    (r.mono hx (by simp))

lemma held_sensor (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (D.S.core z.plus) z.read) :
    r.price (x + sensor z) = r.price x := by
  have g := good_sensor (S:=D.S) |>.mpr hz
  refine le_antisymm (r.compare (hx.add g) hx (.of_le fun i => ?_)) (r.mono hx g)
  rw [map_add, rawX_sensor]
  exact (rawX_hand d i h).take (d.lens_le i hz)

lemma price_pull [Finite β] [Nonempty β] (hx : x.Valid) (e : β ≃ α) :
    r.price (pull e x) = r.price x := by
  refine tendsto_nhds_unique (r.converges (hx.pull e.injective)) ?_
  simpa [single] using r.converges hx

lemma price_prod [Finite β] [Nonempty β] {y : XCfg D.S K β} (hx : x.Valid) (hy : y.Valid) :
    r.price (x.prod y) = r.price x + r.price y := by
  refine tendsto_nhds_unique (r.converges (hx.prod hy))
    (((r.converges hx).add (r.converges hy)).congr' ?_)
  filter_upwards [r.exact_single hx, r.exact_single hy] with i h g
  symm
  rw [single, prod, map_add, rawX_pull, rawX_pull, cost_prod,
    h, g, ← EReal.coe_add, EReal.toReal_coe]

lemma record_trade {p q : D.S.Site} {a} (h : Scene.Step p q a) (f : α → β) :
    r.Trade (a * rangeLog f) (fun i => rawX d i (record q f)) (fun i => rawX d i (record p f)) :=
  ⟨_, (r.metric h).mul_const (rangeLog f), .of_forall fun i => by
    simp only [rawX_record]
    exact stamp_move ..⟩

omit [Finite α] [Nonempty α] in
lemma context {a} (h : r.Trade a (fun i => rawX d i x) (fun i => rawX d i y)) (z) :
    r.Trade a (fun i => rawX d i (z+x)) (fun i => rawX d i (z+y)) := by
  simpa using h.context (fun i => rawX d i z)

lemma move {p q : D.S.Site} {a} (h : Scene.Step p q a) {f : α → β} (hx : (x + record p f).Valid) :
    r.price (x + record q f) ≤ r.price (x + record p f) + a * rangeLog f :=
  r.transfer ((valid_move_record q).mp hx) hx (r.context (r.record_trade h f) x)

lemma zero_sensor_trade (b : Band) (f : α → 𝓞 K) (c) :
    let y := mask (S:=D.S) b f c 0
    let recd := record (K:=K) (D.S.core c) f
    r.Trade 0 (fun i => rawX d i y) (fun i => rawX d i recd) ∧
    r.Trade 0 (fun i => rawX d i recd) (fun i => rawX d i y) := by
  let z : Sensor K α := ⟨b,f,c,0⟩
  have hz : 0 ≤ z.size := le_rfl
  have e : z.plus = c := add_zero _
  simp only [mask, rawX_sensor, rawX_record]
  constructor
  · exact .of_le fun i => by simpa only [e] using d.lens_le i hz
  have t := d.spill_tendsto hz r.toRep
  rw [show d.tollLoss z = 0 from loss_zero _] at t
  exact ⟨_, t, .of_forall fun i => by simpa only [e] using d.decode_lens i hz⟩

lemma mask_zero (hx : x.Valid) (b : Band) (f : α → 𝓞 K) (c) :
    r.price (x + mask b f c 0) = r.price (x + record (D.S.core c) f) := by
  obtain ⟨a,e⟩ := r.zero_sensor_trade b f c
  exact le_antisymm (r.compare (hx.add (by simp)) hx.record (r.context a x))
    (r.compare hx.record (hx.add (by simp)) (r.context e x))

/-! Wire formulas as in RC Aero.Wire. -/

open scoped OAI.NumberTheory.RankCircuits.Aero.Inner

private lemma wire {I : Type} [Fintype I] [Nonempty I] (a : I → D.S.Site) {w}
    (t : Tendsto (fun i => i.price.width (Finset.univ.image a)) r.f (𝓝 w)) :
    r.price (∑ j, record (a j) (@id α)) = w * Real.log (Nat.card α) := by
  classical
  have hx : (∑ j, record (K:=K) (a j) (@id α)).Valid := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Classical.arbitrary I))]
    exact valid_id.add (by simp)
  apply tendsto_nhds_unique (r.converges hx)
  simp only [single, map_sum, rawX_record, cost_stamps, EReal.toReal_coe,
    fun i => d.width i (Finset.univ_nonempty.image a)]
  exact t.mul_const _

lemma pair {p q : D.S.Site} {w} (h : Scene.Step p q w) :
    r.price (record p (@id α) + record q id) = w * Real.log (Nat.card α) := by
  let a (b : Bool) := if b then p else q
  simpa [a] using r.wire (α:=α) a (w:=w)
    (by simpa [a, QPrice.dist] using r.good.step h)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (a : D.S.Apt E)
  {s g : Finset (FloorSpace E)}

lemma diag (hs : s.Nonempty) :
    r.price (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α) := by
  have := hs.to_subtype
  rw [← Finset.sum_coe_sort]
  apply r.wire
  rw [show Finset.univ.image (fun j : s => a.site j) = s.image a.site by ext; simp]
  exact d.limit_width r.toRep a hs

lemma copy_trade (hs : s.Nonempty) (hg : s ⊆ g)
    {f : α → β} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    r.Trade ((gwidth g - gwidth s) * rangeLog f)
      (fun i => rawX d i (x + ∑ p ∈ g, record (a.site p) f))
      (fun i => rawX d i x) := by
  refine ⟨_, ((d.limit_width r.toRep a (hs.mono hg)).sub
    (d.limit_width r.toRep a hs)).mul_const _, .of_forall fun i => ?_⟩
  have u := d.raw_copy i (x:=x.base) a.site hs hg h
  rw [map_add, map_sum] at u
  simp only [Inner.raw_record] at u
  simp only [map_add, map_sum, rawX_record]
  rw [rawX_def, add_right_comm, add_right_comm _ _ (coin _)]
  exact add_le_add u le_rfl

lemma copy (hx : x.Valid) (hs : s.Nonempty) (hg : s ⊆ g)
    {f : α → β} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    r.price (x + ∑ p ∈ g, record (a.site p) f)
      ≤ r.price x + (gwidth g - gwidth s) * rangeLog f :=
  r.transfer (hx.add (by simp)) hx (r.copy_trade a hs hg h)

end Frost

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

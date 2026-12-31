module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Elementary wind operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Config

variable (g s)

/-- Yearwise motion of clocks. -/
def relag (h : I → s.Packet → TimeGroup K) (t : I → g.clock.Color) (i : I) :=
  g.clock.shift (g.lag s (h i)) (t i)

/-- Yearwise motion of a ramp. -/
abbrev relagRamp (h : I → s.Packet → TimeGroup K) (x : Ramp g.clock I) :=
  x.shift (fun i => g.lag s (h i))

variable {g s} {t : I → g.clock.Color} {x : Ramp g.clock I}
    {h k : I → s.Packet → TimeGroup K}

omit [Evaluators K]

section Lag

omit [GalCompact K] [TopologicalSpace K]

@[simp] lemma relag_one : g.relag (K := K) s 1 t = t := by
  funext i
  simp [relag]

lemma relag_relag :
    g.relag s k (g.relag s h t) = g.relag s (h * k) t := by
  funext i
  simp [relag, lag_mul, ClockData.shift_shift]

lemma relagRamp_one : g.relagRamp (K := K) s 1 x = x := by
  refine Ramp.ext rfl ?_
  funext i a
  exact congrFun (relag_one (K := K) (s := s) (t := x.col a)) i

lemma relagRamp_relagRamp :
    g.relagRamp s k (g.relagRamp s h x) = g.relagRamp s (h * k) x := by
  refine Ramp.ext rfl ?_
  funext i a
  exact congrFun (relag_relag (k := k) (h := h) (t := x.col a)) i

end Lag

omit [GalCompact K] [Group K] in
lemma tendsto_relag {z c} (hh : Tendsto h U.f (𝓝 z)) (ht : Tendsto t U.f (𝓝 c)) :
    Tendsto (g.relag s h t) U.f (𝓝 (g.clock.shift (g.lag s z) c)) :=
  (g.clock.continuous_shift.tendsto (g.lag s z, c)).comp
    ((((g.continuous_lag s).tendsto z).comp hh).prodMk_nhds ht)

omit [GalCompact K] [Group K] in
lemma Packet.relag (ht : g.Packet s U.f t) (hh : ∃ z, Tendsto h U.f (𝓝 z)) :
    g.Packet s U.f (g.relag s h t) := by
  obtain ⟨_, ht, hp⟩ := ht
  obtain ⟨z, hh⟩ := hh
  exact ⟨_, tendsto_relag hh ht, hp.shift (fun a => (z a).1.toAdd)⟩

lemma Weave.relagRamp (hh : g.Weave s U h) (hx : g.Variegated s U x) :
    g.Variegated s U (g.relagRamp s h x) :=
  ⟨hx.nonempty, fun _ ha => (hx.all _ ha).relag hh.lim⟩

lemma Weave.map (hh : g.Weave s U h) (r : V.Reindex U) :
    g.Weave s V (h ∘ r) :=
  ⟨r.tendsto.eventually hh.stabilizes,
   hh.lim.imp fun _ hz => hz.comp r.tendsto⟩

lemma Weave.one : g.Weave s U (K := K) 1 :=
  ⟨.of_forall fun _ => .one, 1, tendsto_const_nhds⟩

lemma Weave.mul (hh : g.Weave s U h) (hk : g.Weave s U k) :
    g.Weave s U (h * k) := by
  obtain ⟨_, hz⟩ := hh.lim
  obtain ⟨_, hz'⟩ := hk.lim
  exact ⟨hh.stabilizes.mp (hk.stabilizes.mono fun _ hk hh => hh.mul hk), _, hz.mul hz'⟩

lemma Weave.inv (hh : g.Weave s U h) : g.Weave s U h⁻¹ := by
  obtain ⟨_, hz⟩ := hh.lim
  exact ⟨hh.stabilizes.mono fun _ hh => hh.inv, _, hz.inv⟩

lemma Weave.const {e : s.Packet → TimeGroup K} (he : g.Stabilizes s e) :
    g.Weave s U (fun _ => e) :=
  ⟨.of_forall fun _ => he, e, tendsto_const_nhds⟩

variable {b : U.Branch V} {p q : J → s.Packet → TimeGroup K}
    {y : J → g.clock.Color}

omit [GalCompact K] [TopologicalSpace K] in
lemma Weft.relag_iff :
    g.Weft s b p (g.relag s h t) y ↔ g.Weft s b ((h ∘ b.base) * p) t y := by
  apply eventually_congr
  refine .of_forall fun i => tendsto_congr' ?_
  filter_upwards [b.back i] with j hj
  simp [Config.relag, ClockData.shift_shift, lag_mul, hj]

omit [GalCompact K] [TopologicalSpace K] [Group K] in
lemma Weft.exact : g.Weft s b p t (g.relag s p (t ∘ b.base)) := by
  refine .of_forall fun i => tendsto_const_nhds.congr' ?_
  filter_upwards [b.back i] with j hj
  simp [Config.relag, hj]

omit [GalCompact K] in
lemma WindNear.refl : g.WindNear s b p p :=
  .of_forall fun _ => by simp [tendsto_const_nhds]

lemma WindNear.symm (h : g.WindNear s b p q) : g.WindNear s b q p :=
  h.mono fun i hi => by simpa using hi.inv

lemma WindNear.trans {r} (h : g.WindNear s b p q) (k : g.WindNear s b q r) :
    g.WindNear s b p r := by
  filter_upwards [h, k] with i hi ki
  simpa [mul_assoc] using hi.mul ki

omit [GalCompact K] in
lemma WindNear.weft (h : g.WindNear s b p q) (w : g.Weft s b p t y) :
    g.Weft s b q t y := by
  filter_upwards [h, w] with i hi wi
  have e := tendsto_relag hi (t := fun _ => 0) tendsto_const_nhds
  rw [lag_one, ClockData.shift_zero] at e
  have hw := wi.add e
  rw [zero_add] at hw
  refine hw.congr fun j => ?_
  simp only [relag, lag_mul, lag_inv]
  funext a
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Pi.neg_apply,
    ClockData.shift_apply, ClockData.extend_add, ClockData.extend_neg]
  abel

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas

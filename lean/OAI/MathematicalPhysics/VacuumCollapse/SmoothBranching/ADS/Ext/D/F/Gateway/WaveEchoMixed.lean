module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoMany
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Mixing momentum sectors

The station table of `Rig` for mixed labels, also with a variable
glider contribution (to handle mirrors). D, E, G sums studied
separately in Solo, Many and Walls. D dominates in size. Single
D with E or G gives a large cross term; for G, this uses the meridian
projection of the apex (pointwise estimate throughout the hood at a
**common price**, from Pedestal). Multiple D: D square already
dominates. E and G alone: the cross term dominates both individual
squares, again by meridian estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

open scoped XPay

abbrev murmur (f : Gateway) (ℓ : f.register.Label) (G : Chance.Covector)
    (x : Place) := f.eSum ℓ.E x + G x

/-- Mixed momentum P with any G contribution. -/
structure Layer (f : Gateway) (ℓ : f.register.Label) (P G : Chance.Covector) : Prop where
  glare : f.Glare G
  eqn {x} : f.RigStage ℓ x → P x = f.dSum ℓ.D x + f.murmur ℓ G x

variable [ArcTheory] [MeridianTheory]
variable {f : Gateway} {z : Place} {ℓ : f.register.Label} {P G : Chance.Covector}
variable (s : f.Sturdy) (h : f.RigStage ℓ z) (a : f.Layer ℓ P G)
variable {i : f.Carrier} {n : ℤ}

namespace Layer
include s h a

theorem murmur_price : Price (-1.01 * f.c.ω) (f.murmur ℓ G z) :=
  ((s.eSum_price h).mono (by xpay f.c.y.pos [])).add
    ((a.glare.raw_price h.glow).mono (by xpay f.c.y.pos []))

theorem diff : Price (-1.01 * f.c.ω) (P z - f.dSum ℓ.D z) := by
  rw [a.eqn h, add_sub_cancel_left]; exact a.murmur_price s h

theorem murmur_square :
    Price (-1.01 * f.c.ω + -1.01 * f.c.ω) (f.c.square (f.murmur ℓ G) z) :=
  (s.pillar h.rock).price_meet (a.murmur_price s h) (a.murmur_price s h)

theorem dp_error (j) :
    Price (-1.021 * f.c.ω) (f.c.dp j P z - f.c.dp j (f.dSum ℓ.D) z) := by
  have e : P =ᶠ[nhdsZ z] (fun x => f.dSum ℓ.D x + (f.eSum ℓ.E x + G x)) :=
    (s.near h).mono fun _ hx => a.eqn hx
  have d := s.dSum_hol h
  have b := s.eSum_hol h
  have g := a.glare.hol h.glow
  unfold Chance.dp
  rw [difZ_congr e, d.difZ_add (b.add g), b.difZ_add g, add_sub_cancel_left]
  exact ((s.eSum_dp h j).mono (by xpay f.c.y.pos [])).add (a.glare.dp h.glow j)

theorem murmur_aimed (hn : n ≠ 0) (hi : ℓ.E = Finsupp.single i n) :
    f.c.Aimed z (f.murmur ℓ G z) false (f.eeKey i) :=
  (s.eSum_aimed h hn hi).add ((a.glare.raw_price h.glow).mono
    (by xpay f.c.y.pos [And.intro (s.ee_mem i).1 (s.ee_mem i).2]))

theorem base_e (hd : ℓ.D = 0) (hn : n ≠ 0) (hi : ℓ.E = Finsupp.single i n) :
    f.c.RigBase false P (f.eeKey i) z := by
  refine Chance.base_of (s.pillar h.rock) ?_ (fun j => ?_)
  · rw [a.eqn h, hd, dSum_zero, Pi.zero_apply, zero_add]
    exact a.murmur_aimed s h hn hi
  · have d : f.c.dp j (f.dSum ℓ.D) z = 0 := by
      rw [hd, dSum_zero]
      exact difZ_const ..
    have e := a.dp_error s h j
    rw [d, sub_zero] at e
    exact e.mono (by simp; xpay f.c.y.pos [And.intro (s.ee_mem i).1 (s.ee_mem i).2])

theorem base_d (hd : ℓ.D ≠ 0) : f.c.RigBase true P (f.ddKey ℓ) z := by
  have m := And.intro (s.dd_mem h hd).1 (s.dd_mem h hd).2
  refine Chance.base_of (s.pillar h.rock) ?_ (fun j => ?_)
  · rw [a.eqn h]
    exact (s.dSum_aimed h hd).add ((a.murmur_price s h).mono (by xpay f.c.y.pos [m]))
  · have d := (s.dSum_dp h j).add ((a.dp_error s h j).mono (by xpay f.c.y.pos []))
    rw [add_sub_cancel] at d
    exact d.mono (by simp; xpay f.c.y.pos [m])

theorem many (hd : ℓ.D ≠ 0) {p} (hp : p ≤ -2 * f.c.Hfreq + 0.402 * f.c.ω)
    (e : ExactPrice p (f.c.square (f.dSum ℓ.D) z)) :
    ExactPrice p (f.c.square P z) := by
  have pil := s.pillar h.rock
  change ExactPrice _ (f.c.meet z _ _)
  rw [a.eqn h, pil.sq_add, add_comm (2 * _)]
  have d := ((s.dSum_aimed h hd).price pil).mono (s.dd_mem h hd).1
  have m := (show Price 0 (2 : K) by zprice []).mul (pil.price_meet d (a.murmur_price s h))
  exact (e.add (m.high (hp.trans_lt (by xpay f.c.y.pos [])))).add
    ((a.murmur_square s h).high (hp.trans_lt (by xpay f.c.y.pos [])))

theorem single (hd : ℓ.D ≠ 0) (ho : ℓ.OneLeaf)
    {p} (hp : p ≤ -f.c.Hfreq - 0.99 * f.c.ω)
    (e : ExactPrice p (f.c.meet z (f.dSum ℓ.D z) (f.murmur ℓ G z))) :
    ExactPrice p (f.c.square P z) := by
  have null := s.dSum_one_null h hd ho
  change f.c.meet z _ _ = 0 at null
  change ExactPrice _ (f.c.meet z _ _)
  rw [a.eqn h]
  exact Chance.sq_exact (s.pillar h.rock) e (by rw [null]; exact .zero)
    ((a.murmur_square s h).high (hp.trans_lt (by xpay f.c.y.pos [])))

theorem de (hd : ℓ.D ≠ 0) (ho : ℓ.OneLeaf) (hn : n ≠ 0) (hi : ℓ.E = Finsupp.single i n) :
    ExactPrice (-f.c.Hfreq + f.eeKey i) (f.c.meet z (f.dSum ℓ.D z) (f.murmur ℓ G z)) := by
  rw [← s.dd_one h hd ho]
  exact (s.dSum_aimed h hd).meet (s.pillar h.rock) (a.murmur_aimed s h hn hi)

variable (g : f.Glint G z) {x} (hx : x ∈ f.road.hood .glow z)
include g hx

theorem faces {v : KV 4} {d} {p} (hv : f.c.Aimed x v d p) :
    ExactPrice (p + f.c.gKey z d) (f.c.meet x v (G x)) :=
  hv.cross (s.pillar (s.move h hx).rock) (a.glare.raw_price (s.move h hx).glow)
    (a.glare.facing s.geometry g h.glow (s.pillar h.rock) s.rock
      (High.price (dCell_disc s.valid hx.2)) d)
    ((gKey_le s.geometry h.glow d).trans_lt (by xpay f.c.y.pos []))

theorem dg (hd : ℓ.D ≠ 0) (ho : ℓ.OneLeaf) (he : ℓ.E = 0) :
    ExactPrice (-f.c.Hfreq + f.c.gKey z true)
      (f.c.meet x (f.dSum ℓ.D x) (f.murmur ℓ G x)) := by
  rw [← s.dd_one h hd ho, murmur, he, eSum_zero, Pi.zero_apply, zero_add]
  exact a.faces s h g hx (s.dSum_aimed (s.move h hx) hd)

theorem eg (hd : ℓ.D = 0) (he : ℓ.E ≠ 0) (hn : n ≠ 0) (hi : ℓ.E = Finsupp.single i n) :
    ExactPrice (f.eeKey i + f.c.gKey z false) (f.c.square P x) := by
  have h' := s.move h hx
  have pil := s.pillar h'.rock
  have hp := add_le_add (s.ee_mem i).2 (gKey_le s.geometry h.glow false)
  have pg := a.glare.raw_price h'.glow
  change ExactPrice _ (f.c.meet x _ _)
  rw [a.eqn h', hd, dSum_zero, Pi.zero_apply, zero_add]
  exact Chance.sq_exact pil (a.faces s h g hx (s.eSum_aimed h' hn hi))
    ((s.eSum_defect h' he).high (hp.trans_lt (by xpay f.c.y.pos [])))
    ((pil.price_meet pg pg).high (hp.trans_lt (by xpay f.c.y.pos [])))

end Layer

namespace Sturdy
include s h

theorem rig_d (hd : ℓ.D ≠ 0) {C} {mixed}
    (hC : ∀ Q ∈ C, ∃ G, f.Layer ℓ Q G ∧ (mixed → ℓ.E = 0 → f.Glint G z)) :
    f.RigD ℓ z C mixed := by
  have many (ho : ¬ ℓ.OneLeaf) :
      ∃ p ≤ -2 * f.c.Hfreq + 0.402 * f.c.ω,
      ∀ Q ∈ C, ∀ x ∈ f.road.hood .glow z, ExactPrice p (f.c.square Q x) := by
    obtain ⟨_, hp, e⟩ := s.dSum_exact h hd ho
    refine ⟨_, hp, fun _ hq x hx => ?_⟩
    obtain ⟨_, a, -⟩ := hC _ hq
    exact a.many s (s.move h hx) hd hp (e x hx)
  refine ⟨⟨_, s.dd_mem h hd, s.dd_one h hd, fun _ hq _ hx => ?_⟩, many, ?_, ?_⟩
  · obtain ⟨_, a, -⟩ := hC _ hq
    exact a.base_d s (s.move h hx) hd
  · intro mix
    by_cases ho : ℓ.OneLeaf
    swap
    · obtain ⟨_, hp, e⟩ := many ho
      exact ⟨_, hp.trans (by xpay f.c.y.pos []), e⟩
    by_cases he : ℓ.E = 0
    · have hp : -f.c.Hfreq + f.c.gKey z true ≤ -f.c.Hfreq - 0.99 * f.c.ω :=
        add_le_add_right ((gKey_le s.geometry h.glow true).trans (by xpay f.c.y.pos [])) _
      refine ⟨_, hp, fun _ hq _ hx => ?_⟩
      obtain ⟨_, a, g⟩ := hC _ hq
      exact a.single s (s.move h hx) hd ho hp (a.dg s h (g mix he) hx hd ho he)
    · obtain ⟨j, _, hn, -, hj⟩ := h.e_leaf s.won he
      have hp : -f.c.Hfreq + f.eeKey j ≤ -f.c.Hfreq - 0.99 * f.c.ω :=
        add_le_add_right ((s.ee_mem j).2.trans (by xpay f.c.y.pos [])) _
      refine ⟨_, hp, fun _ hq _ hx => ?_⟩
      obtain ⟨_, a, -⟩ := hC _ hq
      exact a.single s (s.move h hx) hd ho hp (a.de s (s.move h hx) hd ho hn hj)
  · intro _ _ ho _ hq _ hx
    obtain ⟨_, a, -⟩ := hC _ hq
    rw [← s.dSum_one (s.move h hx) hd ho]
    exact a.diff s (s.move h hx)

omit h [MeridianTheory] in
theorem layer (ℓ) : f.Layer ℓ (f.road.momentum ℓ) (f.gSum ℓ.G) where
  glare := s.won.glare_sum s.geometry ℓ.G
  eqn hx := by rw [s.won.decompose hx, add_assoc]

omit h [MeridianTheory] in
theorem layer_mira {j A} (b : f.Mira j A) (hg : ℓ.G = 0) :
    f.Layer ℓ (f.road.momentum ℓ + A ∘ Prod.snd) (A ∘ Prod.snd) where
  glare := glare_mira b
  eqn hx := by
    rw [Pi.add_apply, s.won.decompose hx, hg, gSum_zero, Pi.zero_apply, add_zero, add_assoc]

theorem rig_at : f.RigAt ℓ z where
  space := s.won.wake_space s.valid (h.wake s.won)
  hol := (s.won.wake_hol s.valid (h.wake s.won)).mono fun _ hx => ⟨trivial, hx.2⟩
  deck := s.won.wake_deck s.valid (h.wake s.won)
  diff := by
    simp only [momentum_beam]; exact (s.layer ℓ).diff s h
  d hd := by
    apply s.rig_d h hd
    rintro _ rfl
    exact ⟨_, s.layer ℓ, fun hm he => s.won.glint_sum s.valid s.geometry h
      (hm.resolve_left (not_not_intro he))⟩
  mira hd _ hg _ hx := by
    apply s.rig_d h hd
    rintro _ ⟨_, b, rfl⟩
    exact ⟨_, s.layer_mira b hg, fun _ _ => glint_mira b hx⟩
  e hd he := by
    obtain ⟨j, _, hn, -, hj⟩ := h.e_leaf s.won he
    exact ⟨_, s.ee_mem j, fun _ hx => (s.layer ℓ).base_e s (s.move h hx) hd hn hj⟩
  eg hd he hg := by
    obtain ⟨j, _, hn, -, hj⟩ := h.e_leaf s.won he
    have p := add_le_add (s.ee_mem j).2 (gKey_le s.geometry h.glow false)
    exact ⟨_, p.trans (by xpay f.c.y.pos []), fun _ hx => (s.layer ℓ).eg s h
      (s.won.glint_sum s.valid s.geometry h hg) hx hd he hn hj⟩

end Sturdy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway

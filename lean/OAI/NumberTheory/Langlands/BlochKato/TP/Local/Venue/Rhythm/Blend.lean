module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Linked
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Mud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vista.VistaCover

/-!
# Blend through colors

An arbitrary color-indexed family of bank elements need not glue in
the bank, but it does glue after multiplying by one Teichmüller
of sufficient depth.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}


namespace Rhythm

variable {g : V.Rhythm} {I J : Gap p}

lemma natural_loop {u : g.hall.Family} (hu : g.hall.Natural u) : g.Loop u where
  natural hf := hu (Edge.step hf)
  move i a z := (hu (Edge.loop (g.stride_loop a) i) z).symm

namespace Linked

variable {b : ℝ} (hl : g.Linked b)
variable {F : GField} (w : F.G → g.vault I J)

private structure Blend (i : V.Box) (x y : i.obj) : Prop where
  mud (σ : F.G) : y - (w σ).act i x ∈ Rhythm.mud i (V.pc F σ)
  fixed : (g.band I J).project i y = y

private lemma Blend.map {i j : V.Box} {f : i.obj →+ j.obj} {x y}
    (hf : g.Edge f) (h : Blend w i x y) : Blend w j (f x) (f y) where
  mud σ := by
    rw [← (w σ).natural hf, ← map_sub]
    exact edge_mud hf (g.pc_nonneg ..) (h.mud σ)
  fixed := by rw [← (g.band I J).natural hf,h.fixed]

private def ColorMatch (a : g.vault I J) : Prop :=
  ∀ (i : V.Box) (σ : F.G), V.Tagged i.n i.s F σ →
    g.pay I J i a = g.pay I J i (w σ)

include hl

private lemma blend (total : ∀ i x, ∃ y, Blend w i x y) :
    ∃ a, ColorMatch w a := by
  suffices hs : (g.band I J).Soluble (Blend w) by
    obtain ⟨a,ha⟩ := hs.resolve
    refine ⟨a,fun i σ tag => Hom.ext_apply fun x => ?_⟩
    rw [pay_act,pay_act]
    exact sub_eq_zero.mp (mud_zero tag ((ha i x).mud σ))
  refine ⟨total,fun h => h.fixed,?_,Blend.map w,?_,?_⟩
  · intro i x y x' y' h h'
    exact ⟨fun σ => by
      rw [map_sub,sub_sub_sub_comm]
      exact AddSubgroup.sub_mem _ (h.mud σ) (h'.mud σ),
      by rw [map_sub,h.fixed,h'.fixed]⟩
  · intro u i x y hu
    exact Blend.map w (Edge.loop (natural_loop hu) i)
  intro j
  obtain ⟨s,hs,k⟩ := g.X.to_exists j
  obtain ⟨t,le,h⟩ := hl.joint j.n j.d F hs
  let c := (W.F j.n).shortenTo g.X.e {V.cut} j.d hs le
  refine ⟨g.X.win j.n j.d (hs.trans le), (c.trans k).map.f.toAddMonoidHom,
    g.X.cover j (hs.trans le) (c.trans k), fun y hy => ?_⟩
  have hh : c.map.f y = 0 := by
    apply h
    intro σ
    refine (g.mud_sprout _ _ _ _ (hs.trans le) _).mp ?_
    simpa using hy.mud σ
  change (c.trans k).map.f y = 0
  rw [← c.map_trans k, hh,map_zero]

variable (F)

private lemma viaWin
    (h : ∀ n d {t} (ht : 0 ≤ t) x, ∃ y, Blend w (g.X.win n d ht) x y) :
    ∃ a, ColorMatch w a := by
  apply blend hl
  intro i x
  obtain ⟨t,ht,k⟩ := g.X.to_exists i
  obtain ⟨x,rfl⟩ := k.same_surj x
  obtain ⟨y,hy⟩ := h i.n i.d ht x
  exact ⟨_,Blend.map w (Edge.step (g.X.to_straight _ ht k)) hy⟩

local notation "T" => WittVector.teichmuller p

public lemma lift_pay (I J : Gap p)
    (n d) {c : TiltO p} (hc : c ≠ 0) (cost : 4*(b/I.slow) * F.toll ⟨p,Fact.out⟩ < tv c)
    {t} (ht : 0 ≤ t) (z : ∀ σ, (g.twig F σ n d ht).obj) :
    ∃ y : (g.X.win n d ht).obj,
      (g.band I J).project (g.X.win n d ht) y = y ∧
      ∀ σ, (g.sprout F σ n t d).map.f y =
        (g.pay I J (g.twig F σ n d ht) (g.deposit I J (Duet.x p (T c)))).f (z σ) := by
  obtain ⟨y,hy⟩ := hl.lift n d F I hc cost ht z
  refine ⟨_, (g.band I J).idem (g.X.win n d ht) y, fun σ => ?_⟩
  change (g.sprout F σ n t d).map.f ((g.run (g.X.win n d ht) (Duet.gap I J)).f y) = _
  rw [g.run_move (g.X.view n d ht) (g.pc_over F σ n d ht) le_rfl (g.sprout F σ n t d),
    hy, g.pay_deposit]
  have eqn : Duet.gap I J * Duet.x p (T c) =
      Duet.gap I J * Duet.L (I.zone.ind * Light.teich c) := by
    rw [map_mul,← mul_assoc, Duet.gap, Duet.box, mul_right_comm _ _ (Duet.L I.zone.ind),
      ← map_mul Duet.L, Sector.ind_mul_self]
    rfl
  rw [eqn, map_mul (g.run _)]
  rfl

public theorem blend_colors
    {c : TiltO p} (hc : c ≠ 0) (cost : 4*(b/I.slow) * F.toll ⟨p,Fact.out⟩ < tv c) :
    ∃ a, ∀ (i : V.Box) (σ : F.G), V.Tagged i.n i.s F σ →
      g.pay I J i a = g.pay I J i (g.deposit I J (Duet.x p (T c)) * w σ) := by
  apply viaWin hl F (fun σ => g.deposit I J (Duet.x p (T c)) * w σ)
  intro n d t ht x
  obtain ⟨y,fixed,hy⟩ := hl.lift_pay F I J n d hc cost ht
    (fun σ => (g.pay I J (g.twig F σ n d ht) (w σ)).f ((g.sprout F σ n t d).map.f x))
  refine ⟨y, fun σ => ?_, fixed⟩
  apply (g.mud_sprout _ _ _ _ ht _).mpr
  rw [map_sub, ← pay_act, pay_sprout, hy, map_mul]
  exact sub_self _

end Linked
end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.DepthChart
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.SignalFlag

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
open Filter
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G} (hp : z.cfg.Has p)
include hp

abbrev hood (p : HPrime) (m : z.Mask) := z.mute p z.mast (z.blind z.bull m)

lemma sonar_blind {a : z.H.Pin o z.Sock} {m}
    (ha : a ∈ₕ z.flood p z.mast) (h : a ∈ₕ z.hood p m) :
    ∀ᶠ ω in z.sonar p o, z.morse hp ω.cell ∈ m →
      ω.color (z.H.act z.pull a) ∈ₗ z.cfg.sea := by
  refine z.sonar_reach z.aboard ha (fun b g k => ?_)
  filter_upwards [k.blind hp (m := m) h z.pull,
    z.reading z.aboard ha hp k (b.bench.short_cube z.size_master k.projects)] with D l e
  exact fun hm => e.holds.mpr (l hm)

omit hp [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma flip (m : z.Mask) (l : z.feed.loc) (h : l ∉ m) : l ∈ z.feed.flip m := by
  standardize with h; exact h

lemma sonar_prune [z.Starry] {U : z.H.Zone z.String} {i : z.Bit o}
    (l : U ≤ z.fleet p) (hi : i ∈ₕ U) (f : IPred (z.cfg.k.fin p)) :
    ∃ j ∈ₕ U, ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      ((z.cfg.prune (z.cfg.placeFlag f)).hit (ω.color i)) (ω.color j) := by
  obtain ⟨m,e⟩ := z.morse_exists hp f
  obtain ⟨x,hx,rfl⟩ := (z.anchor p).lift (l hi)
  let W := (z.flood p z.mast).whereIn z.pull U
  have eq : (W ⊓ z.hood p m) ⊔ (W ⊓ z.hood p (z.feed.flip m)) = W :=
    z.press.mute_split _ z.aboard.listen m W (by intro _ _ h; exact (Zone.mem_whereIn.mp h).1)
  have h : x ∈ₕ W := Zone.mem_whereIn.mpr ⟨hx,hi⟩
  rw [← eq,Zone.mem_sup] at h
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  rw [Zone.mem_inf,Zone.mem_whereIn] at ha hb
  rw [HX.act_add]
  refine ⟨_,hb.1.2,?_⟩
  filter_upwards [z.sonar_add hp (l ha.1.2) (l hb.1.2),
    z.sonar_blind hp ha.1.1 ha.2, z.sonar_blind hp hb.1.1 hb.2]
    with ω add pa pb

  by_cases k : ω.cell ∈ z.cfg.placeFlag f
  · rw [z.cfg.prune_on k]
    apply add.trans
    rw [Same,add_sub_cancel_right]
    exact pa ((e _).mp k)
  · rw [z.cfg.prune_off k]
    apply Same.symm
    rw [Same,sub_zero]
    rw [e] at k
    exact pb (z.flip _ _ k)

end Run

end OAI.NumberTheory.EllipticRank.Casting

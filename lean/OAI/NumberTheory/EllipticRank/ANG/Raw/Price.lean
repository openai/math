module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Kit

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

/-- Aligned station, ambient mode and fixed vertical reads. The ordinary
deliberation takes place here; auxiliary taps are Configs. -/
structure Booth (C : Costs S K) (α : Type) where
  x : Station C α
  v : Option (FinPlace K)
  lab : Lab C (flavor v) (ports S v)
  t : Test (ports S v) α

namespace Booth

variable (b : Booth C α)

abbrev R := b.x.reel
abbrev L := b.lab

def raw (a : Config S K α) (s : Clock) :=
  b.L.meter 0 (b.R.trial a s).cfg b.R.port b.t - (b.R.shot s).q

/-- Not subtracting station baseline (at zero `t` agrees with reel price on good configs). -/
def q (a : Config S K α) := limUnder Clock.horizon (b.raw a)

variable {a u : Config S K α}

lemma plug (h : a.Good) {s : Clock} (hs : 0 ≤ s) :
    Plug 0 (b.R.trial a s).cfg b.R.port :=
  ⟨b.x.ready.roll.trial_valid h hs, (b.x.ready.ported hs).add⟩

lemma raw_plain (h : a.Good) (ht : tape b.t = 0) :
    Tendsto (b.raw a) Clock.horizon
      (𝓝 (b.R.price (flavor b.v) (a + manifest S K b.t))) := by
  refine (b.x.ready.roll.tendsto _ (h.add (good_manifest _ _ _))).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [raw, Lab.meter_plain _ (b.plug h hs) ht, stage, Shot.bill,
    Reel.trial_cfg, Reel.trial_cfg, Reel.trial_q, map_add, add_assoc]

lemma plain (h : a.Good) (ht : tape b.t = 0) :
    b.q a = b.R.price (flavor b.v) (a + manifest S K b.t) :=
  (b.raw_plain h ht).limUnder_eq

lemma bounds : ∃ t, tape t = 0 ∧ ∀ {a : Config S K α}, a.Good →
    ({b with t := 0}).raw a ≤ᶠ[Clock.horizon] b.raw a ∧
    b.raw a ≤ᶠ[Clock.horizon] ({b with t}).raw a := by
  obtain ⟨t,ht,g⟩ := b.L.meter_majorant (Ω := b.x.Ω) b.t
  refine ⟨t,ht,fun h => ⟨?_,?_⟩⟩
  · filter_upwards [Clock.eventually_ge 0] with s hs
    exact sub_le_sub (by simpa using b.L.meter_add (b.plug h hs) 0 b.t) le_rfl
  · filter_upwards [Clock.eventually_ge 0] with s hs
    exact sub_le_sub (by simpa using g (b.plug h hs) 0) le_rfl

lemma tendsto (h : a.Good) : Tendsto (b.raw a) Clock.horizon (𝓝 (b.q a)) := by
  obtain ⟨t,ht,g⟩ := b.bounds
  have lo := ({b with t := 0}).raw_plain h (map_zero _)
  have hi := ({b with t}).raw_plain h ht
  have ev := ((g h).1.and (g h).2).and
    ((lo.eventually (le_mem_nhds (sub_lt_self _ one_pos))).and
      (hi.eventually (ge_mem_nhds (lt_add_of_pos_right _ one_pos))))
  have light : Clock.Light (b.raw a) :=
    b.x.ready.roll.light.map fun shot =>
      b.L.meter 0 (shot.cfg + pull b.R.port a) b.R.port b.t - shot.q
  obtain ⟨_,_,k⟩ := light.compact isCompact_Icc (ev.mono (fun _ h => ⟨le_trans h.2.1 h.1.1,
    le_trans h.1.2 h.2.2⟩))
  rwa [q,k.limUnder_eq]

lemma cold_bound :
    ∃ u : Config S K α, u.Good ∧ ∀ {a}, a.Good →
      b.q a ≤ b.R.price .cold (a + u) := by
  obtain ⟨t,ht,g⟩ := b.bounds
  refine ⟨manifest S K t,good_manifest _ _ _,fun {a} h => ?_⟩
  apply (le_of_tendsto_of_tendsto (b.tendsto h) (({b with t}).raw_plain h ht) (g h).2).trans
  suffices ∀ v, b.R.price (flavor v) (a + manifest S K t) ≤ b.R.price .cold (a + manifest S K t)
    from this _
  rintro (_ | v)
  · exact le_rfl
  · exact b.x.ready.roll.fin_le _ (h.add (good_manifest _ _ _))

lemma mono (h : a.Good) (g : u.Good) : b.q a ≤ b.q (a + u) := by
  refine le_of_tendsto_of_tendsto (b.tendsto h) (b.tendsto (h.add g)) ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  refine sub_le_sub ?_ le_rfl
  rw [Lab.meter,Lab.meter]
  rw [show stage _ b.R.port b.t =
      stage (b.R.trial a s).cfg b.R.port b.t + pull b.R.port u from
      show stage (b.R.trial (a+u) s).cfg .. = _ by
      simp only [stage,Reel.trial_cfg,map_add]; abel]
  exact b.L.mono_cfg (((b.plug h hs).stage _).legit _) ((good_pull _).mpr g)

lemma free (h : a.Good) {p : S.Site} {f : α → A}
    (g : a.Holds p f ∨ p = 0) : b.q (a + record p f) = b.q a := by
  refine tendsto_nhds_unique (b.tendsto (h.add good_record)) ((b.tendsto h).congr' ?_)
  filter_upwards [Clock.eventually_ge 0] with s hs
  have gp : (b.R.trial a s).cfg.Holds p (f ∘ b.R.port) := by
    rcases g with g|rfl
    · exact (g.pull _).add_left
    · exact (b.x.ready.ported hs).add.comp f
  rw [raw,raw,Lab.meter,Lab.meter,
    show stage (b.R.trial (a+record p f) s).cfg b.R.port b.t =
      stage (b.R.trial a s).cfg b.R.port b.t + record p (f ∘ b.R.port) by
      rw [stage,stage,Reel.trial_cfg,Reel.trial_cfg,map_add,pull_record]
      abel,
    b.L.free (((b.plug h hs).stage _).legit _) gp.add]

lemma convex {z : Config S K α} (h : a.Good) (g : u.Good)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (m : Mix t a u z) :
    b.q z ≤ (1-t) * b.q a + t * b.q u := by
  have r := m.good ht h g
  refine le_of_tendsto_of_tendsto (b.tendsto r)
    (((b.tendsto h).const_mul _).add ((b.tendsto g).const_mul _)) ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  have he := b.L.convex (((b.plug h hs).stage b.t).legit (tape b.t))
    (((b.plug g hs).stage b.t).legit (tape b.t)) (((b.plug r hs).stage b.t).legit (tape b.t)) ht
    (.add (.add (.refl _) (m.pull _)) (.refl _)) (.refl _)
  unfold raw Lab.meter
  linarith only [he]

lemma pay_vertical (y : Exact α) :
    b.L.pay b.R (widen y + b.t) =
    b.q (manifest S K y) - b.R.price (flavor b.v) 0 := by
  have h : b.q (manifest S K y + send 0 id) = b.q (manifest S K y) :=
    b.free (good_manifest _ _ _) (.inr (by simp))
  rw [Lab.pay_eq _ b.x.ready.run (b.x.ready.anchor le_rfl), ← h, add_comm _ (send ..)]
  congr 1
  unfold Lab.mount q
  congr 1
  funext s
  rw [Lab.raw,raw,Lab.meter_add_plain _ (widen_tape ..),stage,widen_manifest,Reel.trial_cfg,
    map_add,pull_send,Function.id_comp,add_assoc]

end Booth
end OAI.NumberTheory.EllipticRank.ANG

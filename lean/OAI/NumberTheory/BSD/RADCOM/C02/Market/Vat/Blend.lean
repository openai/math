module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cask
public import OAI.NumberTheory.RankCircuits.Aero.Moving

/-!
# Mixing NA ledger values

RC convoy transport through configuration mixes. A hit also travels
in a convoy with no fee when base distances are exact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open OAI.NumberTheory.Transcendence.Tensor Bose OAI.NumberTheory.ExtendedRiemannHypothesis WireGeometry

section

variable {K S T L α ξ : Type} [Field K] [Field L]
variable {v : AbsoluteValue L ℝ} {W : Finset S → ℝ}
variable {p : Price W v} {t : ℝ} {w : Window p t T}

private lemma hide_convoy [Finite ξ] {x y z : Ledger (sectorMarket p) (α × ξ)}
    {a} (h : Convoy w x y z a) :
    Convoy w (hide x) (hide y) (hide z) a := by
  obtain ⟨d,b,hb,rfl,rfl,rfl,h⟩ := h
  refine ⟨{ d with val := fun i => blind (d.val i) }, b.map blind, hb,
    hide_mint _, hide_mint _, hide_mint _, ?_⟩
  have u := hide_mono h
  rw [hide_coin, hide_mint, hide_mint] at u
  exact u

private lemma stamp_convoy [Finite α] [Nonempty α]
    {l r m} (hp : w.Paths l r m) (f : α → ξ) :
    Convoy w (stamp _ l f) (stamp _ r f) (stamp _ m f) 0 := by
  simpa using convoy_stamp (w:=w) ⟨_,_,_,hp⟩ f m

private lemma hit_convoy (C : Charge.Card K) (σ : K →+* L)
    (n : ℕ+) (f : α → C.X) {l r m l' r' m'}
    (hp : w.Paths l r m) (hq : w.Paths l' r' m')
    {a b c : ℝ} (hc : c = (1-t)*a+t*b) :
    Convoy w (C.ledger σ _ n f l l' a a)
      (C.ledger σ _ n f r r' b b) (C.ledger σ _ n f m m' c c) 0 := by
  refine Convoy.plus ?_ ((convoy_coin ..).weaken (le_of_eq (by rw [hc]; ring)))
  let u := C.dev n f (S:=Lane w) ⟨_,_,_,hp⟩ ⟨_,_,_,hq⟩
  let d : Truck w (α → L) :=
    ⟨_, (u a a).loc, Layout.finite_supp _, fun i x => σ ((u a a).val i x),
     (u a a).w, (u b b).w, (u c c).w, (u a a).isScore, (u b b).isScore, (u c c).isScore,
     by intro; rw [hc]; dsimp [u, Charge.Card.dev, Charge.Card.render]; apply le_of_eq; ring⟩
  refine ⟨d, _, ?_, ?_, ?_, rfl, ?_⟩
  · exact Layout.finite_supp _
  · exact congrArg _ (dev_congr (by rw [Layout.map_prod, Layout.map_atom, Layout.map_atom]))
  · exact congrArg _ (dev_congr (by rw [Layout.map_prod, Layout.map_atom, Layout.map_atom]))
  rw [map_zero, add_zero]
  exact le_of_eq (congrArg _ (dev_congr (by
    rw [Layout.map_prod, Layout.map_prod]
    simp only [Layout.map_atom])))

end

variable {K L α β : Type} [Field K] [Field L] {D : Deck}
variable (d : Aero.Inner K L)

variable {t : ℝ} (ht : t ∈ Set.Icc 0 1) (i : d.State D.S)

private lemma token_convoy (q : XCfg.Script K) (f : α → q.A)
    {c s c' s' c'' s'' : ℝ}
    (hs : s'' = (1-t)*s+t*s')
    (hr : ∀ p, (d.window ht i).Paths (put D c s p) (put D c' s' p) (put D c'' s'' p)) :
    Convoy (d.window ht i)
      ((castNA d i).token q f c s)
      ((castNA d i).token q f c' s')
      ((castNA d i).token q f c'' s'') 0 := by
  unfold Casting.token pre
  apply Convoy.issue
  apply hide_convoy
  refine Convoy.plus (convoy_sum fun j _ => ?_) (convoy_sum fun j _ => stamp_convoy (hr _) _)
  exact hit_convoy _ _ _ _ (hr _) (hr _) hs

private lemma extras_stasis (x : XCfg D.S K α) :
    Convoy (d.window ht i) (extras d i x) (extras d i x) (extras d i x) 0 := by
  induction x using XCfg.induction_on with
  | add _ _ a b => rw [map_add]; exact a.plus b
  | play =>
    rw [extras_play]
    exact token_convoy _ _ _ _ _ (by ring) fun _ => Window.paths_refl ..
  | _ => simp only [map_zero, extras_record, extras_sensor, XCfg.mask]; exact convoy_zero

lemma stasisX [Finite α] [Nonempty α] (x : XCfg D.S K α) :
    Convoy (d.window ht i) (rawX d i x) (rawX d i x) (rawX d i x) 0 :=
  (d.stasis ht i x.base).plus (extras_stasis d ht i x)

variable {x y z : XCfg D.S K α}

private lemma extras_couple
    (e : ∀ p q, i.price.dist (D.a.site p) (D.a.site q) = dist p q)
    (h : Mix t x y z) :
    Convoy (d.window ht i) (extras d i x) (extras d i y) (extras d i z) 0 := by
  induction h with
  | refl => exact extras_stasis ..
  | add _ _ a b => simp only [map_add]; exact a.plus b
  | play =>
    simp only [extras_play]
    refine token_convoy _ _ _ _ _ rfl fun p => ?_
    rw [Window.Paths, Between]
    simp only [Inner.window_dist, put, e, spot_mix]
    exact mix_dist ht ..
  | _ => simp only [extras_record, extras_sensor, XCfg.mask]; exact convoy_zero

variable [Finite α] [Nonempty α] {d}
variable {r : Frost D d}

lemma coupleX (solid : r.Solid) (hx : x.Good) (hy : y.Good) (h : Mix t x y z) :
    ∃ fee, Tendsto fee r.f (𝓝 0) ∧ ∀ᶠ i in r.f,
      Convoy (d.window ht i) (rawX d i x) (rawX d i y) (rawX d i z) (fee i) := by
  obtain ⟨fee, hf⟩ := d.couple ht hx.base hy.base h.base
  refine ⟨fee, (hf r.toRep).1, ?_⟩
  filter_upwards [(hf r.toRep).2, solid] with i hi he
  exact (hi.add (extras_couple d ht i he h)).weaken (add_zero _).le

namespace Frost

def single (d : Aero.Inner K L) (i : d.State D.S) (x : XCfg D.S K α) : ℝ :=
  (cost (rawX d i x)).toReal

variable (r)

lemma exact_single (hx : x.Valid) :
    ∀ᶠ i in r.f, cost (rawX d i x) = single d i x := by
  filter_upwards [(r.tendsto hx).eventually_ne (EReal.coe_ne_top _),
    (r.tendsto hx).eventually_ne (EReal.coe_ne_bot _)] with i ht hb
  exact (EReal.coe_toReal ht hb).symm

lemma converges (hx : x.Valid) :
    Tendsto (fun i => single d i x) r.f (𝓝 (r.price x)) :=
  EReal.tendsto_coe.mp ((r.tendsto hx).congr' (r.exact_single hx))

variable {r}

lemma convex (solid : r.Solid) (hx : x.Valid) (hy : y.Valid) (h : Mix t x y z) :
    t ∈ Set.Icc 0 1 → r.price z ≤ (1-t)*r.price x + t*r.price y := by
  intro ht
  have hz := h.valid ht hx hy
  obtain ⟨fee, hf, conv⟩ := coupleX ht solid hx.good hy.good h
  rw [← add_zero (_ + _)]
  apply le_of_tendsto_of_tendsto (r.converges hz)
    ((((r.converges hx).const_mul _).add ((r.converges hy).const_mul _)).add hf)
  filter_upwards [conv, r.exact_single hx, r.exact_single hy, r.exact_single hz] with i hi a b c
  exact EReal.coe_le_coe_iff.mp (c.ge.trans (hi.le _ a.le b.le))

end Frost

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

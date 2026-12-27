module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Board
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Sections

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

/-!
# Assembling the packet

The same plates and mixing are used for all the moving matrices,
including both sides of a walk. Compare any two such matrices using
a tiled input.
-/

open Geo Common P2 Filter

variable {k : Knob} {p : Stage k} {d : Grain}
variable {O : Type} [CommRing O] {g n s : ℕ} {X : Sketch O n} {P : X.Pins g}
variable {K : Level} {i : O →+* K} {I menu : Type} {H : Grid X i s I menu}
variable {Y : Type} {b : BinGame p K Y}
variable {C δ lo hi J M : ℝ} {ht : X.G.pt i → ℝ}

theorem width_nonneg {t : Tariff K} (hJ : 0 < J) (ht : 0 ≤ t) :
    0 ≤ width J t :=
  fun v => mul_nonneg (by positivity : 0 ≤ 2*J) (ht v)

theorem width_bound {t : Tariff K} (hJ : 0 < J) {r : ℝ} (ht : t.total ≤ r) :
    (width J t).total ≤ 2*J * r := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Tariff.total,Tariff.total,mul_finsum]
  exact (finsum_congr (fun v => mul_left_comm _ (2*J) (t v))).le

theorem total_add (t t' : Tariff K) :
    Tariff.total (t+t') = t.total + t'.total := by
  have fin (t : Tariff K) : (Function.support fun v => K.mass v * t v).Finite :=
    t.hasFiniteSupport.subset (Function.support_mul_subset_right ..)
  rw [Tariff.total,Tariff.total,Tariff.total,← finsum_add_distrib (fin t) (fin t')]
  exact finsum_congr (fun _ => mul_add ..)

section

variable [Fintype I] [DecidableEq I]

structure Setup (b : BinGame p K Y) (sound : H.Sound P b.test)
    (d : Grain) (C δ lo hi J M : ℝ) (ht : X.G.pt i → ℝ) where
  rates : Budget p d g s C δ lo hi J M
  bound : ∃ c, X.Bounds i g P.r c
  m : Mix sound
  estimates : P.Estimates i ht C
  zero : ht 0 = 0
  all : ∀ u, ht (H.z u) ≤ hi
  label : I → Y
  base : menu
  low : ht (H.z base) ≤ lo

namespace Setup

variable {sound : H.Sound P b.test} (S : Setup b sound d C δ lo hi J M ht)
variable {w w' : Visit X i} {u u' : menu} {cap : ℝ}

def Priced (cap : ℝ) (w : Visit X i) (u : menu) : Prop :=
  w.center = H.z u ∧
  ∃ t : Tariff K, 0 ≤ t ∧ t.total ≤ cost C s δ cap ∧ P.Prices H w δ S.m.k S.m.ink t

theorem priced (hw : w.center = H.z u) (hu : ht (H.z u) ≤ cap)
    {x : X.G.pt i} (hx : ht x ≤ 4*cap) (cheap : P.Cheap x w) :
    S.Priced cap w u := by
  obtain ⟨t,hp,hb,hv⟩ := S.estimates H sound w cheap u hw δ
    S.rates.mesh_pos S.rates.mesh_le S.m.k S.m.ink S.m.fin
  refine ⟨hw,t,hp,hb.trans ?_,hv⟩
  rw [hw,cost]
  have := S.rates.c_pos
  gcongr

theorem priced_still (hc : 0 < cap) (hu : ht (H.z u) ≤ cap) :
    S.Priced cap (Visit.still (H.z u)) u :=
  S.priced rfl hu (by rw [S.zero]; positivity) (P.cheap_still _)

variable [Nonempty I]

abbrev packet : Packet d b menu where
  base := S.base
  axis := axis I g J
  Site := I
  label := S.label
  coord _ := Prod.fst
  V := S.m.board J
  fits u := by
    obtain ⟨_,t,hp,hb,hv⟩ := S.priced_still S.rates.hi_pos (S.all u)
    have hj := S.rates.jet_pos
    have hs := S.m.movie_slanted hj hp hv le_rfl
    rw [S.m.movie_still] at hs
    exact ⟨_,width_nonneg hj hp,(width_bound hj hb).trans S.rates.fee,bound_of_onProbe hs⟩
  unit u _ hv := S.m.board_unitAt J u hv

theorem good {t h : Tariff K} (hp : 0 ≤ t) (prices : P.Prices H w δ S.m.k S.m.ink t)
    (hh : t ≤ h) {v : IPlace K} {L D : Fin n → K}
    (hL : ∀ i, v.abs (L i) ≤ 3) (hD : ∀ i, v.abs (D i) ≤ 3)
    (hd : ∀ t, SafeForm D (X.ps (H.site t + w.center))) {q : I → Prop}
    (hq : ∀ t, q t → Sharp v δ (X.ps (H.site t + w.center)) L D) :
    S.packet.GoodMul (cut P H J M w L D q) v (width J h) h :=
  ⟨cut_moderate S.rates.jet_pos S.rates.mul_pos prices hd, cut_lower,
    cut_sharp S.rates.jet_pos S.rates.gain hp prices hh hL hD hq⟩

theorem select_eq (q : I → Prop) : S.packet.select q = mask q := rfl

variable [AddCommGroup Y]

theorem compare (hw : S.Priced lo w u) (hw' : S.Priced lo w' u')
    {e : Y} (tile : Tiled H δ d b S.label u u' e) :
    S.packet.Compare (S.m.movie J w) (S.m.movie J w') e := by
  obtain ⟨he,t,hp,hb,hv⟩ := hw
  obtain ⟨he',t',hp',hb',hv'⟩ := hw'
  have h₀ := add_nonneg hp hp'
  have h₁ : t ≤ t+t' := le_add_of_nonneg_right hp'
  have h₂ : t' ≤ t+t' := le_add_of_nonneg_left hp
  have hs : Tariff.total (t+t') ≤ 2 * cost C s δ lo := by
    rw [total_add,two_mul]; exact add_le_add hb hb'
  have hj := S.rates.jet_pos
  refine ⟨S.m.movie_lower .., S.m.movie_lower .., width J (t+t'), t+t', width_nonneg hj h₀,
    h₀, (width_bound hj hs).trans (le_trans (le_of_eq ?_) S.rates.width),
    hs.trans S.rates.slope, S.m.movie_slanted hj hp hv h₁,
    S.m.movie_slanted hj hp' hv' h₂, fun v => ?_⟩
  · ring
  obtain ⟨c,hc⟩ := tile v
  refine ⟨c, fun a b hn => ?_⟩
  have h := hc a b hn
  rw [← he, ← he'] at h
  obtain ⟨D,D',hD,hD',hd,-,-,hd',hq,hq'⟩ := h
  obtain ⟨_,bound⟩ := S.bound
  refine ⟨_,_, S.good hp' hv' h₂ hD hD' hd' hq', S.good hp hv h₁ hD' hD hd hq,
    ?_⟩
  rw [select_eq,select_eq]
  exact S.m.movie_rank he bound hj S.rates.mul_pos S.rates.rank₁ S.rates.rank₂ hd hd'
    (fun t => c.source t = a) (fun t => c.target t = b)

theorem path (r : Request b) {π : ringAt r.v} (hπ : inc r.v π = r.π)
    {w : Visit X (sound.fits r.test).base}
    (hw : w.center = X.lift (sound.fits r.test) (H.z u))
    (hu : ht (H.z u) ≤ lo) {x : X.G.pt i} (hx : ht x ≤ 4*lo)
    (cheap : P.Cheap x (w.map (inc r.v) (sound.fits r.test).compat (inc r.v π)))
    (tile : Tiled H δ d b S.label u u 0) :
    S.packet.Path r u
      (S.m.movie J (w.map (inc r.v) (sound.fits r.test).compat (inc r.v π))) := by
  refine ⟨S.m.movie_localUnit r.test hw π, ?_, ?_⟩
  · rw [← hπ]
    exact S.m.rescale_localUnit r.test hw (hπ.symm ▸ r.ne)
  have priced := S.priced (by simp only [Visit.map,hw,Sketch.map_inc_lift]) hu hx cheap
  have h := S.compare (S.priced_still S.rates.lo_pos hu) priced tile
  rw [Mix.movie_still] at h
  exact h

theorem delivers : Delivers sound δ lo J ht S.label S.base S.packet where
  at_base := rfl
  endpt _ _ hu tile := by
    have h := S.compare (S.priced_still S.rates.lo_pos S.low)
      (S.priced_still S.rates.lo_pos hu) tile
    rw [Mix.movie_still,Mix.movie_still] at h
    exact h
  walk r π hπ _ _ hc hu hu' hx tile tile' := by
    have hb : r.v.abs (inc r.v π) ≤ Real.exp (-r.κ) := hπ.symm ▸ r.deep
    have hz : res r.v π = 0 :=
      (residue_ringAt _).mpr (hb.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos r.pos)))
    obtain ⟨_,_,hw,hw',cheap,cheap',hd⟩ := P.exists_walk _ π hz _ _ hc
    refine ⟨_,_, S.path r hπ hw hu hx cheap tile, S.path r hπ hw' hu' hx cheap' tile', ?_⟩
    rw [← hπ]
    exact S.m.movie_deep r.test hw (hπ.symm ▸ r.ne) hw' hd hb
  skips _ hv _ _ _ hj hε hπ hc :=
    Eventually.of_forall (S.m.board_skip hv hj hε hπ hc)

end Setup
end

variable [AddCommGroup Y] [Finite menu]

public theorem deliver_impl
    (rates : Budget p d g s C δ lo hi J M) (b : BinGame p K Y)
    (sound : H.Sound P b.test) (prices : P.Estimates i ht C)
    (zero : ht 0 = 0) (all : ∀ u, ht (H.z u) ≤ hi)
    (label : I → Y) (base : menu) (low : ht (H.z base) ≤ lo) :
    ∃ q : Packet d b menu, Delivers sound δ lo J ht label base q := by
  classical
  obtain ⟨_,_⟩ := Nat.card_pos_iff.mp sound.card_pos
  let := Fintype.ofFinite I
  have hr : Residual sound := by
    intro v hv u
    have := (Nat.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt (sound.big hv))).2
    exact P.interpolate _ s _ (sound.inj hv) (sound.over_reduction hv) _ _
      (fun t => sound.frame_reduction hv t u)
  obtain ⟨m⟩ := hr.mix
  let S : Setup b sound d C δ lo hi J M ht :=
    ⟨rates,P.exists_bounds i,m,prices,zero,all,label,base,low⟩
  exact ⟨S.packet,S.delivers⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

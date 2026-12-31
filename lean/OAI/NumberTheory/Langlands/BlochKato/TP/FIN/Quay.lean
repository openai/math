module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Report

/-!
# Finite/infinite tags

At any site, a wide section splits as hot + stake iff its tag at
infinity lies in the sum of cold tails. Also a wide section viewed
this way gives every principal part modulo the cold.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function

section Generic
variable {R V : Type} [Ring R] [Fintype V]

lemma pile_mono {M : Type} [AddCommGroup M] [Module R M]
    {m n : V → Submodule R M} (l : ∀ i, m i ≤ n i) :
    pile m ≤ pile n := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,fun i => l i (hz i),rfl⟩

namespace Wharf
variable {P : Ob R}
variable (W H S C : Wharf P V)

structure Box (v : V) (h : H.G →ₗ[R] W.G) (s : S.G →ₗ[R] W.G) : Prop
    extends W.Pair H S v h s where
  finiteRoom (i) : i ≠ v → H.room i = C.room i
  infiniteRoom : S.room v = C.room v

variable {W H S C} {v h s}
namespace Box

variable (b : W.Box H S C v h s)
include b

lemma reach (hr : H.Rich) (sr : S.Rich) (x) :
    ∃ y, W.tag v y - x ∈ pile C.room := by
  obtain ⟨y,hy⟩ := b.cover hr sr (fun i hi => (b.finiteRoom i hi).le) b.infiniteRoom.le x
  exact ⟨y, by simpa only [neg_sub] using (pile _).neg_mem hy⟩

lemma hot_tag (x) : W.tag v (h x) = H.tag v x := by
  obtain ⟨_,f,_⟩ := b.warm v
  exact f.tag x

lemma stakeTag (x) : W.tag v (s x) ∈ C.room v := by
  obtain ⟨_,f,_⟩ := b.wet v
  rw [f.tag, ←b.infiniteRoom]
  exact S.tag_mem ..

lemma splits (x) :
    W.tag v x ∈ pile C.room ↔ ∃ y z, h y + s z = x := by
  constructor
  · exact b.peel' x C.room (fun i hi => (b.finiteRoom i hi).ge) b.infiniteRoom.ge
  · rintro ⟨y,z,rfl⟩
    rw [map_add,b.hot_tag]
    exact add_mem (b.hot.pile_of v (fun i hi => (b.finiteRoom i hi).le) y)
      (single_pile _ v (b.stakeTag z))

end Box
end Wharf
end Generic

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open scoped NNReal Tower

lemma Beam.loadL {R : Type} [Ring R] {N M : Node K R} {d e} (a : Beam N d M e)
    (p : ℕ) (u x z) :
    (M.load e u x).L p (a.Γ.L p z) =
      (a.tail u x).L p ((N.load d u x).L p z) := by
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L, a.load, Tower.Hom.comp_L]; rfl

lemma Node.Handle.up_surj {R : Type} [Ring R] {N : Node K R} {p : ℕ} {T}
    (h : N.Handle p T) {u : Tuner} {d e} (i : e ≤ d) (hv : e u.v = d u.v) :
    Surjective ((N.rise i u).L p) :=
  (LinearMap.range_eq_top).mp <|
    (h.fog_eq_up u i (sub_eq_zero.mpr hv.symm)).symm.trans (N.fog_zero ..)

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
    {P : Q.Principal} {k : ℝ}

lemma Cool.is_day (g : Q.Cool ok) (v : Q.Places) :
    v ≠ g.night ↔ v.u.v ≠ arch := by
  apply not_congr
  constructor
  · rintro rfl; exact Mode.night_place ..
  · intro h; exact Mode.ext_v (h.trans (Mode.night_place ..).symm)

/-- Dummy finite width. -/
structure Dummy (Q : Bench A p I) (w : VPlace) : Prop where
  mem : w ∈ Q.S
  fin : arch ≠ w

namespace Principal.Complete
variable (c : P.Complete g k)
  {X x L r} (s : Q.Site X x L) (t : Level Q.b r)

include c s t

lemma widen {d d'} (a : Here Q.S d) (b : Here Q.S d') (i : d' ≤ d) (v : Q.Places) :
    (P.harbor X x r L d).Flight (P.harbor X x r L d')
      (((Q.socket x r L).up i).Γ.L p)
      LinearMap.id v (((Q.socket x r L).rise i v.u).L p) :=
  ⟨Beam.loadL _ _ _ x, c.up s t a b i v⟩

lemma room_eq {d d'} (a : Here Q.S d) (b : Here Q.S d') (i : d' ≤ d)
    {v : Q.Places} (eq : d' v.u.v = d v.u.v) :
    (P.harbor X x r L d').room v = (P.harbor X x r L d).room v := by
  have f := c.widen s t a b i v
  exact le_antisymm (f.room_le ((s.handle g.toRig t).up_surj i eq)) f.le_room


lemma box_of {cold hot stake wide : Holes}
    (a : Here Q.S cold) (b : Here Q.S hot)
    (d : Here Q.S stake) (e : Here Q.S wide)
    (hc : hot ≤ cold) (sc : stake ≤ cold)
    (wh : wide ≤ hot) (ws : wide ≤ stake)
    (f : ∀ v, v ≠ arch → hot v = cold v)
    (n : stake arch = cold arch)
    (f' : ∀ v, v ≠ arch → wide v = stake v)
    (n' : wide arch = hot arch) :
    (P.harbor X x r L wide).Box
      (P.harbor X x r L hot) (P.harbor X x r L stake)
      (P.harbor X x r L cold) g.night
      (((Q.socket x r L).up wh).Γ.L p)
      (((Q.socket x r L).up ws).Γ.L p) where
  w := c.runs s t e
  hot := c.runs s t b
  stake := c.runs s t d
  warm v := by
    refine ⟨_,c.widen s t b e wh v, ?_⟩
    rintro rfl
    apply (s.handle g.toRig t).up_surj
    have eq : g.night.u.v = arch := Mode.night_place ..
    rwa [eq]
  wet v := ⟨_,c.widen s t d e ws v,
    fun hv => (s.handle g.toRig t).up_surj _ (f' _ ((g.is_day v).mp hv))⟩
  finiteRoom v hv := c.room_eq s t a b hc (f _ ((g.is_day v).mp hv))
  infiniteRoom := c.room_eq s t a d sc (by
    have eq : g.night.u.v = arch := Mode.night_place ..
    rwa [eq])


lemma box {w} (d : Q.Dummy w) (h) :
    (P.harbor X x r L (Q.wide w h)).Box
      (P.harbor X x r L (Q.hot h)) (P.harbor X x r L (Q.stake w h))
      (P.harbor X x r L Q.cold) g.night
      (((Q.socket x r L).up Q.wide_le_hot).Γ.L p)
      (((Q.socket x r L).up Q.wide_le_stake).Γ.L p) :=
  c.box_of s t Q.cold_here (Q.hot_here g.infinity) (Q.stake_here d.mem)
    (Q.wide_here g.infinity d.mem) Q.hot_le_cold Q.stake_le_cold _ _
    (fun _ => Q.hot_ne) (Q.stake_ne d.fin)
    (fun _ => Q.wide_eq_stake) (Q.wide_ne d.fin)

lemma day_box {w} (d : Q.Dummy w) (h) :
    (P.harbor X x r L (Q.wide w h)).Box
      (P.harbor X x r L (Q.hot h)) (P.harbor X x r L (Q.sunStake w h))
      (P.harbor X x r L Q.day) g.night
      (((Q.socket x r L).up Q.wide_le_hot).Γ.L p)
      (((Q.socket x r L).up Q.wide_le_sunStake).Γ.L p) :=
  c.box_of s t (Q.day_here g.infinity) (Q.hot_here g.infinity)
    (Q.sunStake_here g.infinity d.mem)
    (Q.wide_here g.infinity d.mem) Q.hot_le_day Q.sunStake_le_day _ _
    (fun _ e => (Q.hot_ne e).trans (Q.day_ne e).symm) (Q.sunStake_ne d.fin)
    (fun _ => Q.wide_eq_sunStake) (Q.wide_ne d.fin)

end Principal.Complete
end Bench


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN

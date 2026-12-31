module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Feed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Tune
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Spacing
import OAI.NumberTheory.Langlands.RankPP.RankExchange
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Production of tapes from huts at kernel sources. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Filter WireSys ArithmeticIntersections Arith
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]

variable {R : Arith} [R.Ambient]
variable {S : WireSys R.N} {I M : Type}
variable {k : KernelSource R G} {w e : ℝ}

variable {v : I → R.Place} {u : S.Emb R.wires}
variable {r : M → S.Emb S} {z : M → TimeGroup G}
variable {t : Request M I} {l : Filter M}
variable {H : k.RankLaws} {hw : 0 ≤ w} {f : Profile G}

private theorem bus_mass (u : S.Emb R.wires) (H : k.RankLaws) (hw : 0 ≤ w) :
    S.mass (bus H hw) = k.mult * w := by
  rw [← S.rk_top, ← u.rk_app, u.app_top]
  change rk (⊤ : (k.T w).Cut) = _
  rw [Sb.rk_top]
  exact H.source.rank hw

private theorem dim {p : S.pred (bus H hw)} (hm : f.mass ≤ w) (hp : u p = notch H hw f) :
    S.mass (bus H hw) - rk p = k.mult * f.mass := by
  have e : rk (notch H hw f) = k.mult * (w - f.mass) := H.rk_ker_of_le hm
  rw [bus_mass u, ← u.rk_app p, hp, e]
  ring

private theorem threaded {x : ℝ} {hx : 0 ≤ x}
    {q : Mor (bus H hx) (bus H hw)} (hq : R.wires.pre q (notch H hw f) = notch H hx f)
    (hm : f.mass ≤ w) (he : f.mass = x)
    {p : S.pred (bus H hw)} (hp : u p = notch H hw f) :
    S.Needle q p := by
  have eq : S.mass (bus H hx) = S.mass (bus H hw) - rk p := by
    rw [dim hm hp, bus_mass u, he]
  refine ⟨eq, ?_⟩
  have h0 : S.pre q p = ⊥ := by
    apply u.injective
    rw [u.app_bot, u.app_pre, hp, hq]
    exact (H.ker_eq_bot hx).mpr he.ge
  apply eq_of_le_of_rk_ge le_top
  have h := S.rk_exchange q ⊤ p
  rw [top_inf_eq, h0, S.rk_top, S.rk_bot, eq] at h
  rw [S.rk_top]
  linarith

private theorem slicing
    (hz : Tendsto (fun i => (z i).1.toAdd) l atTop)
    (mp : 0 < f.mass) (slim : f.mass ≤ e * w)
    {p : M → S.pred (bus H hw)} (hp : ∀ a, u (p a) = notch H hw (f.right (z a))) :
    S.Slices l (k.mult * f.mass) e p := by
  intro P hP
  obtain ⟨n,ι,h,c,hbot⟩ := gather_all H hw hz hP mp
  refine ⟨n,ι,h,?_,?_⟩
  · rw [bus_mass u, mul_left_comm, mul_left_comm (1+e)]
    exact mul_le_mul_of_nonneg_left (by linarith only [c, slim]) H.mult_pos.le
  · apply u.injective
    rw [u.app_bot]
    have hb : Finset.univ.inf (fun i => notch H hw (f.right (z (ι i)))) = ⊥ := hbot
    refine bot_unique (le_trans (Finset.le_inf fun i hi => ?_) hb.le)
    rw [← hp]
    exact u.mono (Finset.inf_le hi)

variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI] [OptimizationAPI] [FocusSlopeAPI]
variable {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

private theorem roll (hk : k.Good s m) (hw : 0 < w) (he : 0 < e)
    (rad : Radial k) (car : Carried u r z k)
    (hz : Tendsto (fun i => (z i).1.toAdd) l atTop)
    {g : Profile G} {n : ℕ} {b : Fin n → M} (hut : Hut v z t l k e w g b) :
    ∃ tape, Serves v u l (fun a => (z a).scale) r t e w tape := by
  have : (k.focusing w 1).NeBot := KernelSource.CanFocus.neBot hk.canFocus hw 1
  obtain ⟨f,hf,hcol⟩ := ((eventually_tuned hk hw he).and hut.collects).exists
  let H := hk.toRankLaws
  obtain ⟨q,hq⟩ := rad hf.mass_pos.le hw.le hf.fit H
  obtain ⟨p,_,hp⟩ := car H hw.le f
  obtain ⟨o,_,ho⟩ := car H hw.le g
  refine ⟨⟨_,_,q,n,b,fun i => r (b i) o,p⟩, ?_, ?_, hut.low, ?_, ?_, ?_, ?_⟩
  · exact (bus_mass u H hw.le).symm ▸ mul_pos H.mult_pos hw
  · exact (bus_mass u H hf.mass_pos.le).symm ▸ mul_pos H.mult_pos hf.mass_pos
  · change (∑ i, (S.mass (bus H hw.le) - rk (r (b i) o))) ≤ (1+4*e) * S.mass (bus H hw.le)
    have h := fun a => dim (by simpa using hut.fit) (ho a)
    simp only [h, Profile.mass_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [bus_mass u, mul_left_comm, mul_left_comm (1+4*e)]
    exact mul_le_mul_of_nonneg_left hut.used H.mult_pos.le
  · intro a
    exact threaded (hq _) (by simpa using hf.fit) (by simp) (hp a)
  · change S.Slices l (S.mass (bus H hf.mass_pos.le)) e (fun a => r a p)
    rw [bus_mass u]
    exact slicing hz hf.mass_pos hf.slim hp
  · filter_upwards [hcol] with a ha
    obtain ⟨d,h₁,h₂,h₃⟩ := ha
    refine ⟨?_,d,h₁,h₂,?_⟩
    · rw [hp, bus_mass u]
      exact ⟨hf.rational _, hf.profit _⟩
    · intro i hi
      change charged v u d i (r (b (d.label i)) o) ≤ charged v u d i (r a p)
      unfold charged
      rw [hp, ho]
      exact h₃ i hi

theorem servable_of_housing (hk : k.Good s m)
    (rad : Radial k) (car : Carried u r z k)
    (hz : Tendsto (fun i => (z i).1.toAdd) l atTop)
    (housing : Housing v z t l k) :
    Servable v u l (fun a => (z a).scale) r t := by
  intro e he he'
  refine ((housing e he he').and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro w ⟨⟨_,_,_,hut⟩,hw⟩
  exact roll hk hw he rad car hz hut

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

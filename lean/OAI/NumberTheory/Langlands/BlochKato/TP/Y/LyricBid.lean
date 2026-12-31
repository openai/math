module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricPrism
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Scene.LyricReply

/-!
# Deep proxies for ordinary replies, with bids at a common joint kernel

Compare replies termwise *after widening*, where joint-wall detect
identifies all proxies modulo the widened joint kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {W : World (Chart.little K) w χ.weight}

namespace Seat.Proxy
omit [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {s : Seat R w z} {a a' b b' : Pulse W.B (J M)}

theorem sub (p : s.Proxy W a b) (q : s.Proxy W a' b') :
    s.Proxy W (a-a') (b-b') := by
  refine ⟨sub_mem p.1 q.1,?_⟩
  filter_upwards [p.2,q.2] with t x y
  rw [sub_sub_sub_comm]
  exact ⟨sub_mem x.1 y.1,sub_mem x.2 y.2⟩

theorem zsmul (p : s.Proxy W a b) (n : ℤ) : s.Proxy W (n • a) (n • b) := by
  refine ⟨zsmul_mem p.1 _,?_⟩
  filter_upwards [p.2] with t x
  rw [← smul_sub]
  exact ⟨zsmul_mem x.1 _,zsmul_mem x.2 _⟩

theorem act (p : s.Proxy W a b) (m : W.E.R) : s.Proxy W (m • a) (m • b) := by
  refine ⟨Submodule.smul_mem _ _ p.1,?_⟩
  filter_upwards [p.2] with t x
  rw [← smul_sub]
  exact ⟨Submodule.smul_mem _ _ x.1,Submodule.smul_mem _ _ x.2⟩

theorem sum {ι : Type} [Fintype ι] {a b : ι → Pulse W.B (J M)}
    (p : ∀ i, s.Proxy W (a i) (b i)) :
    s.Proxy W (∑ i, a i) (∑ i, b i) := by
  refine ⟨Submodule.sum_mem _ (fun i _ => (p i).1),?_⟩
  filter_upwards [eventually_all.mpr fun i => (p i).2] with t x
  rw [← Finset.sum_sub_distrib]
  exact ⟨Submodule.sum_mem _ (fun i _ => (x i).1), Submodule.sum_mem _ (fun i _ => (x i).2)⟩

end Seat.Proxy

variable (W) in
def Seat.chant (s : Seat R w z) :
    (d → GaussRat) × (d → GaussRat) →+ Line W.B.Trunc where
  toFun p := hum W s.x p.1 + hum W s.y p.2
  map_zero' := by simp
  map_add' _ _ := by rw [Prod.fst_add,Prod.snd_add,map_add,map_add,add_add_add_comm]

namespace Scene
variable [RadAPI] [NeZero M] [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]
variable (h : Scene R W) (s : Seat R w z) (car : Carol W M z) (r : Request W M)
include h

theorem lyric_raw {p a} (reply : s.Reply car p r.inputKey a) :
    ∃ b, s.Proxy W a b ∧
      Bid W.E (s.prism W).score s.air (tack K z (dock false)) r.t
        (s.vol*r.p.price) r.p.loss b (note W (s.turn car p)) := by
  let g := s.turn car p
  have hit : Paint χ.weight M g.w := car.paint
  have du : Duet w g := s.duet car p

  have roll : Rolling W (s.prism W) g (Fiber.full M) 0 s.air (dock false) s.vol := by
    rw [← s.vol4]
    exact h.opens du hit s.fair4 s.slip4 _
  obtain ⟨b,ans⟩ := Port.Opened.get roll W.excellent.radial.closed r.inputKey.property
  refine ⟨b,⟨reply.1,?_⟩,roll.bid r ans⟩
  filter_upwards [ans,reply.2,h.joint_detect du hit s.fair s.slip s.box_deck]
    with t plan ordinary detect
  let D := 0 + t • s.air
  have feed (k) {D'} (le : D ≤ D') :
      b - offer W.B W.E k r.inputKey ∈
        (s.kernel W M D' ⊔ noteWall W g M D' k : Submodule W.E.R _) :=
    SetLike.le_def.mp (sup_le_sup (h.lyric_widen s le)
      ((h.note_wall_sound hit k).toRegular.slot_mono le le_rfl)) (plan k)
  constructor
  · have p0 := feed 0 le_rfl
    rw [map_zero,LinearMap.zero_apply,sub_zero] at p0
    exact SetLike.le_def.mp (sup_le (h.joint_le s.gently s.slip.nonneg D)
      ((h.note_wall_sound hit 0).toRegular.slot_le_budget _ _)) p0
  · apply detect
    rw [Submodule.mem_iInf]
    intro k
    rw [← sub_sub_sub_cancel_right a b (offer W.B W.E k r.inputKey)]
    exact sub_mem (ordinary k) (feed k (s.back_le t))

theorem lyric_centered {p a} (reply : s.Reply car p r.inputKey a) :
    ∃ b, s.Proxy W (a-car.base r.inputKey) b ∧
      Bid W.E (s.prism W).score s.air (tack K z (dock false)) r.t
        (2*(s.vol*r.p.price)) (30*r.p.loss) b (s.chant W p) := by
  obtain ⟨b,pr,bid⟩ := h.lyric_raw s car r reply
  obtain ⟨b₀,pr₀,bid₀⟩ := h.lyric_raw s car r (h.base_reply s car r.inputKey)
  have actor : s.chant W p = note W (s.turn car p) - note W (s.turn car 0) := by
    simp [Seat.chant,note,Rail.turn]
  rw [actor,two_mul]
  exact ⟨_,pr.sub pr₀,
    Bid.sub (h.lyric_sound s).toRegular (tack_nonneg ..) s.air_nn bid bid₀⟩

theorem lyric_row {ι : Type} [Fintype ι] {p : ι → (d → GaussRat) × (d → GaussRat)}
    {a : ι → Pulse W.B (J M)}
    (reply : ∀ i : ι, s.Reply car (p i) r.inputKey (a i))
    {m : ι → ℤ} {u : ℝ} (hu : 1 ≤ u) (bd : ∀ i, |(m i : ℝ)| ≤ u)
    (cancel : ∑ i, m i • p i = 0) :
    ∃ b, s.Proxy W (∑ i, m i • (a i - car.base r.inputKey)) b ∧
      Bid W.E (s.prism W).score s.air (tack K z (dock false)) r.t
        (Fintype.card ι * (2*(s.vol*r.p.price)))
        (10^Fintype.card ι * ((3*u^2)*(30*r.p.loss))) b 0 := by
  choose b pr bid using fun i => h.lyric_centered s car r (reply i)
  refine ⟨_,Seat.Proxy.sum (fun i => (pr i).zsmul (m i)),?_⟩
  have zero : ∑ i, m i • s.chant W (p i) = 0 := by
    simp_rw [← map_zsmul,← map_sum,cancel,map_zero]
  rw [← zero]
  have reg := (h.lyric_sound s).toRegular
  have tack := tack_nonneg K z (dock false)
  exact Bid.sum reg tack s.air_nn (by unfold Fare.loss; positivity)
    fun i => Bid.zsmul reg tack s.air_nn (bid i) (bd i) hu

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y

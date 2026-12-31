module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.ValveRaw
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.RankedCentered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic

/-!
# Coupled valve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Combinatorics.Langlands

open ArithmeticIntersections.Packet _root_.Filter _root_.Topology

namespace Descent.Dial

variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] (q : Dial E)

def calibrated : Dial E :=
  ⟨q.ι, q.frame, fun i => q.f i - q.up.mean, fun _ _ e => q.inj (sub_left_injective e)⟩

lemma accuracy (unit : rk (⊤ : E) = 1) :
    dist q.up q.calibrated.up = |q.up.mean| ∧ q.calibrated.up.mean = 0 := by
  constructor
  · apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [sq_abs]
    have s := q.frame.dist_sq_point q.f (fun i => q.f i - q.up.mean)
    simpa [← Finset.sum_mul,q.frame.sum_rk_cell,unit] using! s
  · have s := q.frame.mean_point (fun i => q.f i - q.up.mean)
    simpa [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,q.frame.sum_rk_cell,unit,
      ← q.frame.mean_point q.f, up] using! s

variable [MulAction Sym E] [RankAction Sym E]

lemma fixed_part {x y : Score2 E} (h : q.Trims x y)
    (g : Sym) (a : g • x = x) (b : g • y = y) (s) :
    g • q.frame s = q.frame s := by
  have p t :
      g • q.frame (q.north t) = q.frame (q.north t) ∧
      g • q.frame (q.north t)ᶜ = q.frame (q.north t)ᶜ := by
    rw [← q.ge_up,← q.gt_down]
    rcases h t with ⟨u,v⟩ | ⟨u,v⟩ | ⟨r,u,v⟩
    · rw [u,v]; exact ⟨RankAction.top .., RankAction.bot ..⟩
    · rw [u,v]; exact ⟨RankAction.bot .., RankAction.top ..⟩
    · rw [u,v]
      exact ⟨by simpa using congrArg (fun z => z.ge r) a,
        ((RankAction.map E g).gt_mapScore y _).symm.trans (congrArg (fun z => z.gt (-r)) b)⟩
  classical
  have cell (i) : g • q.frame {i} = q.frame {i} := by
    let s := Finset.univ.filter fun j => q.f i < q.f j
    by_cases k : s.Nonempty
    · obtain ⟨j,m,l⟩ := Finset.exists_min_image s q.f k
      have d : q.f i < q.f j := (Finset.mem_filter.mp m).2
      rw [show {i} = q.north (q.f i) ∩ (q.north (q.f j))ᶜ from ?_,q.frame.inter,
        RankAction.inf,(p _).1,(p _).2]
      ext r; simp [north]
      refine ⟨by rintro rfl; exact ⟨le_rfl,d⟩,fun ⟨a,b⟩ => q.inj (le_antisymm ?_ a)⟩
      exact le_of_not_gt fun z => b.not_ge (l r (by simp [s,z]))
    · rw [show {i} = q.north (q.f i) from ?_,(p _).1]
      ext r; simp [north]
      exact ⟨fun e => e ▸ le_rfl,fun a => q.inj (le_antisymm
        (le_of_not_gt fun z => k ⟨r,by simp [s,z]⟩) a)⟩
  rw [← s.coe_toFinset]
  generalize s.toFinset = k
  induction k using Finset.induction with
  | empty => simpa using (RankAction.bot g (L:=E))
  | @insert i k _ ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, q.frame.union, RankAction.sup,cell,ih]

end Descent.Dial
open Section Fam Scope Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)

lemma dividend_tendsto [F.Sound] [OrdinaryAPI] [SunAPI] [Fintype B.Bad]
    (D : B.D) {x : ℕ → Score2 C.Ext} {y} (hx : Tendsto x atTop (𝓝 y))
    {k : ℕ → Money F} {z} (hk : Tendsto k atTop (𝓝 z)) :
    Tendsto (fun n => C.dividend D (k n) (x n)) atTop (𝓝 (C.dividend D z y)) := by
  have c : LipschitzWith 1 C.hom.mapScore2 :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [C.hom.dist_mapScore2]
  exact (((hx.dist tendsto_const_nhds).pow 2).mul tendsto_const_nhds).add
    (tendsto_finsetSum _ fun p _ => tendsto_const_nhds.mul
      ((lamp F p).valid.orbit_J ((c.continuous.tendsto _).comp hx)
        (tendsto_pi_nhds.mp hk p)))

namespace Meter

open ArithmeticGeometry.Langlands Langlands

variable {C} (A : C.Meter)
variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]
variable [OrdinaryAPI] [RoomAPI]
variable [Fintype B.Bad] {ι : Type} [Fintype ι] {d : ι → B.D}
variable {x : ι → Score2 C.Ext}
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] [SunAPI]
variable (bare : BareProduct C.Ext) (t : Tray d) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
include A bare t hc

lemma valve {z : Money F} (hz : Rich z)
    {y w : Score2 C.Ext} (o : ConeOpposite y w) (center : y.mean = 0)
    (fresh : Apart x (y,w))
    (gloss : ∀ p, C.Gloss (lamp F p) y w (z p)) :
    C.price d (fun i => x i + y.scale (c i)) z - C.price d x z =
      C.dividend (∑ i, c i • d i) z y := by
  obtain ⟨q,trim,hq⟩ := Dial.exists_approx o
  obtain ⟨m,hm,l⟩ := hz.approx
  let k n := A.spin (q n) ∘ m n
  have ck n : Coin (k n) := (A.wheels _).coin_batch _ (hm n)
  have lk : Tendsto (cash ∘ k) atTop (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have warm : C.Warms (lamp F p) y w (z p) (z p) := ⟨gloss p, by simp⟩
    exact (A.roll_limit (lamp F p) o trim hq warm (tendsto_pi_nhds.mp l p)).congr fun n =>
      A.turn_pt (lamp F p) (q n) (m:=m n p) (hm n p).near
  let u n i := (x i).binApprox n
  have lu : Tendsto u atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i => (x i).tendsto_binApprox
  have fu n : Fine (u n) := fun i => (x i).finiteStep_binStep n
  let Y n := (q n).calibrated.up
  have ly : Tendsto Y atTop (𝓝 y) := by
    refine hq.congr_dist ?_
    simp_rw [Y,((q _).accuracy A.std.top).1]
    simpa [center] using ((continuous_scoreMean.tendsto y).comp hq).abs
  have lv : Tendsto (fun n i => u n i + (Y n).scale (c i)) atTop
      (𝓝 fun i => x i + y.scale (c i)) := by
    simp_rw [← Score2.dilate_eq,← Score2.coneAdd_eq,coneAdd]
    exact tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.dilate
      ((tendsto_pi_nhds.mp lu i).interp (tendsto_const_nhds.dilate ly) tendsto_const_nhds)
  have hz' : ∀ᶠ n in atTop, Rich ((cash ∘ k) n) := .of_forall fun n => (ck n).rich
  refine tendsto_nhds_unique_of_eventuallyEq
    ((A.tendsto t hz hz' lv lk).sub (A.tendsto t hz hz' lu lk))
    (C.dividend_tendsto _ ly lk) (.of_forall fun n => ?_)
  refine A.valve_raw (q n).calibrated bare t hc ?_ ((q n).accuracy A.std.top).2
    (fu n) (ck n) (fun p => A.splits_spin (q n) (m n p))
  intro s
  have a : Apart x ((q n).frame s) := fresh.imp fun g h =>
    (q n).fixed_part (trim n) g (congrArg Prod.fst h) (congrArg Prod.snd h) s
  refine apart_comm.mpr (a.symm.imp fun g h => ?_)
  funext i
  have e := congrFun h i
  rw [Pi.smul_apply] at e ⊢
  simp only [u]
  ext r
  simp only [Score2.toScore_smul,Score.ge_smul,Score2.toScore_binApprox,Score.ge_binStep]
  split_ifs
  · exact RankAction.top ..
  · have eq s : g • (x i).ge s = (x i).ge s := by simpa using congrArg (fun x => x.ge s) e
    exact eq _
  · exact RankAction.bot ..

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato

module

public import OAI.NumberTheory.Langlands.BlochKato.TurnBill
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Quantitative D2

Heat transfers over approximate meetings with a linear error bound at a
fixed radius. Also quadratic global Lipschitz bound for D1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Descent.Board

open Section
variable {M : Type} {D : DivSys} {ι : Type} [Fintype ι]
variable [Lattice M] [Twists M D] (V : Board M ι)

def loud := |∑ i, |(V i).solo| * 2| + |V.swing 1 1|

lemma loud_nonneg : 0 ≤ V.loud := by unfold loud; positivity

namespace Law

variable {V} {adm : M → Prop} {o : M} {χ : M → ℝ} (L : V.Law adm o χ)
include L

lemma loudness {x y} (hx : V.Ready x) (hy : V.Ready y)
    {r e} (hr : 0 ≤ r) (he : 0 ≤ e)
    (a : ∀ i, dist (x i) 0 ≤ r)
    (b : ∀ i, dist (y i) 0 ≤ r)
    (c : ∀ i, dist (x i) (y i) ≤ e) :
    |V.pay o χ x - V.pay o χ y| ≤ V.loud * (r * e) := by
  rw [loud,add_mul,← sub_add_cancel (_ - _) (V.solo x - V.solo y),add_comm]
  refine (abs_add_le ..).trans (add_le_add ?_ ((L.osc hx hy).trans ?_))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    rw [solo,solo,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ dist (x i) 0 + dist (y i) 0)]
    calc
      _ ≤ |(V i).solo| * ((r+r)*e) := by
          gcongr
          · exact a i
          · exact b i
          · exact (abs_dist_sub_le ..).trans (c i)
      _ = _ := by ring
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    simp only [shake, swing, Pi.one_apply, mul_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have u := (L.loc i).nonneg (V.d j)
    have v := (L.loc j).nonneg (V.d i)
    calc
      _ ≤ (V i).coeff (V.d j) * e * ((V j).coeff (V.d i) * r) := by
          gcongr
          · exact c i
          · exact max_le (a j) (b j)
      _ = _ := by ring

end Law
end Descent.Board

open Section Fam ArithmeticIntersections.Packet Descent Trace _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable {ι : Type} [Fintype ι]
open Scope

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)

/-- After rolling, the child point should be within this distance of
the target. For slot temperatures often `Warms` holds instead. -/
def NearHeat (g : F.Glint) (x y : Score2 C.Ext) (e : ℝ) (z w : g.R.Room) : Prop :=
  C.Gloss g x y w ∧ ∀ ε > e, ∃ t, 0 ≤ t ∧ dist
    ((C.tip g x).ray z t) ((C.tip g x).ray w t) < ε

variable {C} {g : F.Glint} {x y : Score2 C.Ext}

lemma Warms.nearHeat {z w} (h : C.Warms g x y z w) {e} (p : 0 ≤ e) :
    C.NearHeat g x y e z w :=
  ⟨h.1,fun _ lt => ((eventually_ge_atTop 0).and
    (h.2.eventually (gt_mem_nhds (p.trans_lt lt)))).exists⟩

namespace Meter

open Langlands

variable [F.Sound] [AxisAPI] [BasicAPI] [OrdinaryAPI] [RoomAPI]
variable (A : C.Meter) {d : ι → B.D}
lemma roll_error [SunAPI] {z w e} (h : C.NearHeat g x y e z w)
    {q : ℕ → Dial C.Ext} (o : ConeOpposite x y) (trim : ∀ n, (q n).Trims x y)
    (approx : Tendsto (fun n => (q n).up) atTop (𝓝 x))
    {a : ℕ → g.R.Room} (ha : Tendsto a atTop (𝓝 z)) {ε} (lt : e < ε) :
    ∀ᶠ n in atTop, dist (A.turn g (q n) (a n)) w < ε := by
  obtain ⟨t,p,b⟩ := h.2 ε lt
  have L : LipschitzWith 1 (C.tip g) := LipschitzWith.of_dist_le_mul fun u v => by
    simpa [tip,C.hom.dist_mapScore2] using g.valid.sf.dir_dist
      (C.hom.mapScore2 u) (C.hom.mapScore2 v)
  have s := (L.continuous.tendsto _).comp approx
  have wlim := (s.tits_ray ha (tendsto_const_nhds (x:=t))).dist
    (s.tits_ray (tendsto_const_nhds (x:=w)) (tendsto_const_nhds (x:=t)))
  filter_upwards [wlim.eventually (gt_mem_nhds b)] with n m
  rw [← A.turn_fixed g _ o (trim n) h.1]
  exact (A.dist_turn g _ _ w p).trans_lt m

variable [RRAPI] [Fintype B.Bad] (t : Tray d)
variable {a b : ι → Score2 C.Ext} {z w : Money F} {r e : ℝ}
include A t

lemma resonance (hz : Rich z) (hw : Rich w) (hr : 0 ≤ r) (he : 0 ≤ e)
    (rb : ∀ i, dist (b i) 0 ≤ r)
    (rw : ∀ p, dist (w p) 0 ≤ r)
    (ea : ∀ i, dist (a i) (b i) ≤ e)
    (ez : ∀ p, dist (z p) (w p) ≤ e) :
    |C.price d a z - C.price d b w| ≤ (C.board d).loud * ((e + r) * e) := by
  let x := C.point d a z
  let y := C.point d b w
  have close : ∀ i, dist (x i) (y i) ≤ e
    | .inl i => ea i
    | .inr p => ez p
  have bd : ∀ i, dist (y i) 0 ≤ r
    | .inl i => rb i
    | .inr p => rw p
  exact (A.law t).loudness (A.ready t a hz) (A.ready t b hw)
    (add_nonneg he hr) he
    (fun i => (dist_triangle _ (y i) _).trans (add_le_add (close i) (bd i)))
    (fun i => (bd i).trans (le_add_of_nonneg_left he))
    close

lemma price_nearHeat [PaintAPI] [SunAPI] (iso : Isometry (C.image g))
    (o : ConeOpposite x y) (hz : Rich z) (hw : Rich w)
    (hr : 0 ≤ r) (he : 0 ≤ e)
    (rb : ∀ i, dist (b i) 0 ≤ r)
    (rw : ∀ p, dist (w p) 0 ≤ r)
    (wa : ∀ i, C.NearHeat g x y e (C.image g (a i)) (C.image g (b i)))
    (wz : ∀ p, C.NearHeat (lamp F p) x y e (z p) (w p)) :
    C.price d a z - C.price d b w ≤ (C.board d).loud * ((e + r) * e) := by
  obtain ⟨q,h,l⟩ := Dial.exists_approx o
  obtain ⟨m,hm,lz⟩ := hz.approx
  let u n i := (a i).binApprox n
  have lu : Tendsto u atTop (𝓝 a) := tendsto_pi_nhds.mpr fun i => (a i).tendsto_binApprox
  have fu n : Fine (u n) := fun i => (a i).finiteStep_binStep n
  let k n := A.spin (q n) ∘ m n
  have hk n : Coin (k n) := (A.wheels (q n)).coin_batch _ (hm n)
  choose v fv ev eb using fun n => A.turn_bill g (q n) t (fu n) (hm n)
  have ge n : C.price d (u n) (cash (m n)) ≤ C.price d (v n) (cash (k n)) := by
    rw [A.pay t (fu n) (hm n), A.pay t (fv n) (hk n)]
    refine EReal.toReal_le_toReal ?_ (A.adm t (fu n) (hm n)).finite (F.ax.chi_ne_top _)
    unfold k
    rw [← eb n]
    exact (A.wheels (q n)).chi_batch (q n).cuts _
  have lim := A.tendsto t hz (y:=cash ∘ m) (.of_forall fun n => (hm n).rich) lu lz
  have c : Continuous fun ε => (C.board d).loud * ((ε + r) * ε) := by fun_prop
  apply ge_of_tendsto (c.continuousWithinAt (x:=e) (s:=Set.Ioi e))
  filter_upwards [self_mem_nhdsWithin] with ε lt
  change e < ε at lt
  have eu : ∀ᶠ n in atTop, ∀ i, dist (v n i) (b i) ≤ ε := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [A.roll_error (wa i) o h l
      ((iso.continuous.tendsto _).comp (tendsto_pi_nhds.mp lu i)) lt] with n a
    rw [← iso.dist_eq, ev]
    exact a.le
  have ek : ∀ᶠ n in atTop, ∀ p, dist (cash (k n) p) (w p) ≤ ε := by
    refine eventually_all.mpr fun p => ?_
    filter_upwards [A.roll_error (wz p) o h l (tendsto_pi_nhds.mp lz p) lt] with n b
    have eq : _ = cash (k n) p := A.turn_pt (lamp F p) (q n) (m:=m n p) (hm n p).near
    rw [← eq]
    exact b.le
  refine le_of_tendsto (lim.sub_const _) ?_
  filter_upwards [eu,ek] with n i j
  apply (sub_le_sub_right (ge n) _).trans
  exact le_of_abs_le (A.resonance t (hk n).rich hw hr (he.trans lt.le) rb rw i j)

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato

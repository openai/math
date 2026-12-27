module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Cabinet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Attune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shaft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Precision.Early

/-!
# The performances used in P6

* `X`, the single global choice over which we run the strict
  snake construction. It includes both adjacencies and all
  probe tests. The resulting coefficients must be made on the
  global family and cannot be constructed separately just at
  each test or depth.
* `tour R`, the chamber used to actually check that the
  coefficients are equivariant for a test R.

Includes geometry for adjacencies and equivariance.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open P2 P4 P4.Snake P3.Stars Cable _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Epoch Motion Log

namespace Grid

abbrev rhythm : Rhythm u :=
  ⟨high,low,fun i => ⟨i.2.pos_close,i.2.neg_close⟩⟩

@[instance_reducible]
def scale : Scale u (Budget.basic u).u where
  idx := id
  lin := Budget.basic_lin_inv u
  place := Prod.fst
  cost := (Budget.basic_lin_inv u).trans len_cost

end Grid

abbrev visit (R : Lens) : Rhythm lamp :=
  ⟨⟨R.depth,R.depth_expLin⟩,⟨R.depth,R.depth_expLin⟩,
   fun _ => ⟨Nat.le_succ _,Nat.le_succ _⟩⟩

namespace Era

variable {e : Epoch} {t : Theme} {q : ℝ → ℝ}
  (E : Era e t q)

section

variable {I J : Type} {v : I → ℝ} {u : J → ℝ}
  (r : Rhythm v) (s : Scale v (Budget.basic u).u)

@[instance_reducible]
def perform : Perf e.toContext t v u :=
  ⟨E.song r,s⟩

lemma funded (P : Rail u) (h : ∀ j, P.N j ≤ E.d r (s.idx j)) :
    (E.perform r s).Funded P where
  paid l := by
    obtain ⟨ε,p,m⟩ := E.breath.funding l
    refine ⟨_,envelope t _, ε,p, fun j => ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (m _ (E.zd r _) _ (h j)) (s.place j).len_pos.le
  positive _ _ h := t.pos.le.trans (timing _ _ h).1

lemma vesper_gate (a : ↥t.A) {n : Rise u} (hn : ∀ j, E.z ≤ n j) :
    ((E.perform r s).vesper e a).Gate n :=
  fun j => (E.vcover a).trans (hn j)

lemma night (a : ↥t.A) {n : Rise u} (hn : ∀ j, E.n r (s.idx j) = n j) :
    (E.perform r s).pitch (s := t.A) (.a a.prop) (t.night a) =
      ((E.perform r s).vesper e a).hat n :=
  (E.perform r s).pitch_vesper e a n fun j => by
    rw [← hn]; exact E.cap_neg r a.prop _

end

/-- Global performance. -/
@[instance_reducible] def X := E.perform Grid.rhythm Grid.scale

lemma bank : E.X.Funded Grid.rail :=
  E.funded _ _ _ (fun j => Nat.cast_le.mpr (E.top_le Grid.rhythm j))

@[instance_reducible] def M : E.X.Orchestra :=
  E.bank.orchestra

@[instance_reducible] def deep := E.d Grid.rhythm
@[instance_reducible] def deeperX := E.d' Grid.rhythm
@[instance_reducible] def far := E.n Grid.rhythm
@[instance_reducible] def sky (x) := E.high Grid.rhythm x

section
variable (R : Lens)

/-- Test performance. -/
@[instance_reducible]
def tour := E.perform (visit R) (Scale.cab lamp R.t)

lemma fundTour : (E.tour R).Funded (R.shaft false) :=
  E.funded _ _ _ (fun j => Nat.cast_le.mpr (E.top_le (visit R) j.1))

lemma applyTour : E.X.Attune (E.tour R) (Grid.here R) where
  lin := Grid.here_lin R
  coeff := rfl
  place _ := rfl
  fee _ _ := le_rfl


lemma equalTour : (E.applyTour R).Equal := by
  intro x _
  refine Ctrl.ext (funext fun j => ?_)
  rw [Perf.Attune.caps_apply, Perf.cap_apply, Perf.cap_apply]
  change _ • e.station.low (E.level Grid.rhythm x (Grid.here R j)) =
    _ • e.station.low (E.level (visit R) x j.1)
  by_cases m : x ∈ t.A <;> simp only [level,m,↓reduceIte] <;> rfl
end

variable (r : Beat.Turn)

lemma deepen_turn (j) : E.deep j ≤ E.deep (r.row j) :=
  max_le_max (r.pos j.2) le_rfl

lemma far_turn (j) : E.far (r.row j) ≤ E.far j :=
  max_le_max (r.neg j.2) le_rfl

lemma sky_turn (x j) : E.sky x (r.row j) ≤ E.sky x j :=
  Nat.mul_le_mul_left _ (E.far_turn r j)

lemma turn : E.X.Attune E.X r.row where
  lin := r.lin
  coeff := rfl
  place _ := rfl
  fee _ j := mul_le_mul_of_nonneg_left
    (rate_mono t (E.deepen_turn r j)) (E.X.place j).len_pos.le

lemma steady : E.X.Attune E.X id where
  lin := Lin.refl _
  coeff := rfl
  place _ := rfl
  fee _ _ := le_rfl

lemma equal_steady : E.steady.Equal := fun _ _ => rfl

open scoped Perf

lemma rise : (E.turn r).Rise E.steady where
  pos {x} hx j := by
    change E.X.cap x (r.row j) ≤ E.X.cap x j
    rw [Perf.cap_apply,Perf.cap_apply]
    apply smul_le_smul_of_nonneg_left _ (E.X.place j).len_pos.le
    exact le_trans (E.cap_pos Grid.rhythm hx (r.row j)).le
      (le_trans (e.station.low_anti (E.deepen_turn r j))
        (E.cap_pos Grid.rhythm hx j).ge)
  neg {a} ha j := by
    change E.X.cap a j ≤ E.X.cap a (r.row j)
    rw [Perf.cap_apply,Perf.cap_apply]
    apply smul_le_smul_of_nonneg_left _ (E.X.place j).len_pos.le
    exact le_trans (E.cap_neg Grid.rhythm ha j).le
      (le_trans (e.station.low_anti (E.far_turn r j))
        (E.cap_neg Grid.rhythm ha (r.row j)).ge)

lemma pitch_turn (o : Voice) (σ : State t (o.axes t)) (f) :
    (E.turn r).tm o (E.X.pitch σ f) ≤ E.X.pitch σ f :=
  ((E.rise r).pitch o σ f).trans (E.equal_steady.pitch o σ f).le


/-! ### Precision and the low cutoff adjustment

At observed coefficients we don't want a depth floor — this would
be a harmless enlargement almost everywhere but we'd rather that the
samples are literally unchanged. The cutoff readjustment is an
isomorphism, compatible with the transition maps, and will be
incorporated in the comparison of arithmetic faces.
-/

open _root_.CategoryTheory CategoryTheory P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C] {W : C}
  (s : Region W) (Y : PCat s.stage)

lemma deep_cut : Grid.high ≤ E.deep := E.top_le Grid.rhythm
lemma far_cut : Grid.low ≤ E.far := E.low_le Grid.rhythm

section
omit [CostLinear ℝ C]
lemma early : (Grid.prec s).Ahead E.deep Grid.high :=
  ⟨_, fun _ h => max_le le_rfl (Nat.cast_le.mp h.le)⟩

lemma early_neg : (Grid.prec s).Ahead E.far Grid.low := by
  refine ⟨(E.z : ℝ), fun i h => max_le le_rfl ?_⟩
  have : E.z < i.2.pos := Nat.cast_lt.mp h
  exact Nat.le_of_lt_succ (this.trans_le i.2.pos_close)

end
/-- Projection down to the requested positive cut. -/
def front :
    (Grid.prec s).obj ((Grid.point s).obj Y) E.deep ⟶ Grid.upper s Y :=
  (Grid.prec s).π _ _ Grid.high

instance : IsIso (E.front s Y) :=
  (Grid.prec s).π_iso _ (E.early s) ((Grid.prec s).ahead E.deep_cut)

/-- Projection down to the requested negative cut. -/
def aft :
    (Grid.prec s).obj ((Grid.point s).obj Y) E.far ⟶ Grid.lower s Y :=
  (Grid.prec s).π _ _ Grid.low

instance : IsIso (E.aft s Y) :=
  (Grid.prec s).π_iso _ (E.early_neg s) ((Grid.prec s).ahead E.far_cut)

private lemma turn_square (d k : Rise Grid.u)
    (h : (Grid.prec s).Ahead d k)
    (g : k ≤ d) :
    (r.spin s).map ((Grid.prec s).π ((Grid.point s).obj Y) d k) ≫
        (Grid.prec s).π ((Grid.point s).obj Y) (r.shift k) k =
      (Grid.prec s).π ((Grid.point s).obj Y) (r.shift d) d ≫
        (Grid.prec s).π _ d k := by
  have m : (Grid.prec s).Ahead (r.shift d) (r.shift k) :=
    let ⟨c,h⟩ := h; ⟨c, fun i l => h (r.row i) (l.trans_le (Nat.cast_le.mpr (r.pos i.2)))⟩
  have z :
      (r.spin s).map ((Grid.prec s).π ((Grid.point s).obj Y) d k) =
        (Grid.prec s).π ((Grid.point s).obj Y) (r.shift d) (r.shift k) :=
    (r.precChange s).re_π _ _ _
  rw [z]
  exact ((Grid.prec s).π_comp_ahead _ (.inl m)).trans
    ((Grid.prec s).π_comp_ahead _ (.inr ((Grid.prec s).ahead g))).symm

lemma front_turn :
    (r.spin s).map (E.front s Y) ≫ r.π s Y =
      (Grid.prec s).π _ (r.shift E.deep) E.deep ≫ E.front s Y :=
  turn_square r s Y E.deep Grid.high (E.early s) E.deep_cut

lemma aft_turn :
    (r.spin s).map (E.aft s Y) ≫ r.ι s Y =
      (Grid.prec s).π _ (r.shift E.far) E.far ≫ E.aft s Y :=
  turn_square r s Y E.far Grid.low (E.early_neg s) E.far_cut

lemma front_natural {Y Z : PCat s.stage} {f : Y ⟶ Z} (hf : Forward f) :
    (Grid.prec s).cut E.deep E.deep ((Grid.point s).map f)
      ((Grid.stable s (hf.map _)).ok) ≫ E.front s Z =
      E.front s Y ≫ (Grid.forward s).map (s.read hf) :=
  Grid.project s hf E.deep_cut

end Era
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Selector
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

/-!
# Scalar action on windows

An array of real scalars of uniform quasipolynomial growth (`Aqp I`) acts on X,
via rounding. Can be used with rows indexing coordinates of a batch.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

abbrev Zrows (I : ℕ → Type) := ∀ n, I n → ℤ

variable {I : ℕ → Type}

/-- `z/d` approximates x to precision ~1/Q. -/
structure Round (d : HZ) (z : Zrows I) (x : Aqp I) : Prop where
  den : Den d
  error (a : Selector I) : QP (Q.intReal * ((a.eval z).intReal / d.intReal - a.eval x.val))

lemma intReal_sub (s t : HZ) : (s - t).intReal = s.intReal - t.intReal := by ultra; simp
lemma intReal_zero : (0 : HZ).intReal = 0 := by ultra; simp

variable {d e : HZ}

namespace Round
variable {x y : Aqp I} {z w : Zrows I}

lemma bound (h : Round d z x) (a : Selector I) : QP ((a.eval z).intReal / d.intReal) := by
  growth [h.error a, mem_Aqp.mp x.property a, den_Q.one_le, huge_N]

lemma sub (h : Round d z x) (k : Round d w y) : Round d (z-w) (x-y) := by
  refine ⟨h.den, fun a => ?_⟩
  rw [map_sub,intReal_sub,sub_div,show (x-y).val = x.val-y.val from rfl,map_sub,sub_sub_sub_comm,mul_sub]
  exact QP.sub (h.error a) (k.error a)

lemma mul (h : Round d z x) (k : Round e w y) : Round (d*e) (z*w) (x*y) := by
  refine ⟨h.den.mul k.den, fun a => ?_⟩
  rw [map_mul,intReal_mul,intReal_mul,← div_mul_div_comm,Subring.coe_mul,map_mul]
  rw [show ∀ q s t p r : HR, q*(s*t-p*r) = s*(q*(t-r))+(q*(s-p))*r from by intros; ring]
  exact QP.add ((h.bound a).mul (k.error a)) ((h.error a).mul (mem_Aqp.mp y.property a))

theorem self (h : Den d) : Round (I := I) d (fun n _ => d.rep n) 1 := by
  refine ⟨h, fun a => ?_⟩
  rw [a.eval_repeat, Subring.coe_one, map_one, div_self
    (one_pos.trans_le h.one_le).ne', sub_self, mul_zero]
  exact qp_zero

def floor (x : Aqp I) : Zrows I :=
  fun n i => ⌊(q n : ℝ) * x.val n i⌋

theorem floor_round (x : Aqp I) : Round Q (floor x) x := by
  refine ⟨den_Q, fun a => qp_one.of_abs_le ?_⟩
  rw [mul_sub, mul_div_cancel₀ _ (one_pos.trans_le den_Q.one_le).ne']
  unfold Q
  ultra [a.large,a.eval_eq (floor x),a.eval_eq x.val] with n hn hz hx
  rw [hz hn,hx hn]
  unfold floor
  rw [Int.cast_natCast]
  exact abs_sub_le_iff.mpr ⟨(sub_nonpos.mpr (Int.floor_le _)).trans zero_le_one, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩

end Round

variable {R : Type} [Ring R]
variable {V : Type} [AddCommGroup V] [Module R V]

/-- A controlled action on Raw by integer row arrays. -/
structure RowAction (I : ℕ → Type) (B : Ball R V) where
  op : Zrows I →+* Module.End R V
  uniform (d : HZ) : op (fun n _ => d.rep n) = B.hz d
  small {r s : HR} (hr : 1 ≤ r) (hs : 1 ≤ s) {z : Zrows I}
    (hz : ∀ a : Selector I, QP ((a.eval z).intReal * r/s))
    {v : V} (hv : v ∈ B.b r) : op z v ∈ B.b s

variable {X : Type} [AddCommGroup X] [Module R X] {B : Ball R V}
variable {z w : Zrows I} {x y : Aqp I}

namespace RowAction

variable (H : RowAction I B)

theorem map (h : Round d z x) : B.Map B d (H.op z) where
  den := h.den
  bound hr _ hv := H.small hr (h.den.raise hr) (fun a => by
    rw [mul_div_mul_right _ _ (one_pos.trans_le hr).ne']
    exact h.bound a) hv
  comm d v := by
    rw [← H.uniform d, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]

variable (W : Window B X)

/-- Scale map from one rounding. -/
def ofRound (h : Round d z x) : Module.End R X := (H.map h).scaled W W

theorem rep (h : Round d z x) (v : B.b topCut) :
    W.Rep d (H.op z v) (H.ofRound W h (W.π v)) :=
  (H.map h).scaled_π W W v

theorem ofRound_mul (h : Round d z x) (k : Round e w y) :
    H.ofRound W (h.mul k) = H.ofRound W h * H.ofRound W k := by
  apply LinearMap.ext
  intro t
  obtain ⟨v,rfl⟩ := W.surj t
  have j := H.rep W (h.mul k) v
  rw [map_mul,Module.End.mul_apply] at j
  exact j.unique ((H.map h).scaled_rep W k.den (H.rep W k v)) (h.mul k).den

theorem ofRound_sub (h : Round d z x) (k : Round d w y) :
    H.ofRound W (h.sub k) = H.ofRound W h - H.ofRound W k := by
  apply LinearMap.ext
  intro t
  obtain ⟨v,rfl⟩ := W.surj t
  have j := H.rep W (h.sub k) v
  rw [map_sub, LinearMap.sub_apply] at j
  exact j.unique ((H.rep W h v).sub (H.rep W k v)) h.den

theorem ofRound_one (h : Den d) :
    H.ofRound W (Round.self h) = 1 := by
  apply LinearMap.ext
  intro t
  obtain ⟨v,rfl⟩ := W.surj t
  have j := H.rep W (Round.self h) v
  rw [H.uniform] at j
  exact j.unique (W.rep_π d v) h

theorem ofRound_zero (h : Round d z x) (hx : x = 0) :
    H.ofRound W h = 0 := by
  subst x
  apply LinearMap.ext
  intro t
  obtain ⟨v,rfl⟩ := W.surj t
  refine ((H.rep W h v).zero_iff h.den).2 (H.small topCut_ge h.den.one_le ?_ v.property)
  intro a
  have he := h.error a
  rw [Subring.coe_zero, map_zero, sub_zero] at he
  rw [mul_comm _ topCut, mul_div_assoc, topCut, mul_right_comm]
  exact he.mul (by growth [huge_N])

private theorem unique_same (h : Round d z x) (k : Round d w y) (he : x = y) :
    H.ofRound W h = H.ofRound W k := by
  rw [← sub_eq_zero, ← ofRound_sub]
  exact H.ofRound_zero W _ (by rw [he, sub_self])

theorem unique (h : Round d z x) (k : Round e w y) (he : x = y) :
    H.ofRound W h = H.ofRound W k := by
  have hh := H.unique_same W (h.mul (Round.self k.den)) ((Round.self h.den).mul k) (by simpa)
  rwa [H.ofRound_mul W h (Round.self k.den), H.ofRound_mul W (Round.self h.den) k,
    H.ofRound_one W k.den, H.ofRound_one W h.den, mul_one, one_mul] at hh

/-- Action on a window. -/
def act : Aqp I →+* Module.End R X :=
  let f : Aqp I →+ Module.End R X := AddMonoidHom.ofMapSub (fun x => H.ofRound W (Round.floor_round x))
    fun x y => (H.unique W (Round.floor_round _) _ rfl).trans
      (H.ofRound_sub W (Round.floor_round x) (Round.floor_round y))
  { f with
    map_one' := (H.unique W (Round.floor_round _) _ rfl).trans (H.ofRound_one W den_Q)
    map_mul' x y :=
      (H.unique W (Round.floor_round _) _ rfl).trans (H.ofRound_mul W (Round.floor_round x) (Round.floor_round y)) }

theorem act_rep (h : Round d z x) (he : Den e) {v t} (hv : W.Rep e v t) :
    W.Rep (d*e) (H.op z v) (H.act W x t) := by
  have eq : H.act W x = H.ofRound W h := H.unique W (Round.floor_round x) h rfl
  rw [eq]
  exact (H.map h).scaled_rep W he hv

end RowAction

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale

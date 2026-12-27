module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.LowFill

/-!
# Filling the post-horizon kernel

The same turn method works here by making a vertex mandatory by
its distance. Thus we do not first need one-step restrictions or
a sequence of paired complexes before taking limits.

Take a full packet at unrestricted spans, complete for the span
filtration. When we clip it and apply the finite-horizon pairing, it
remains to contract the high-span kernel. We construct the `Extra`
data by taking limits of turn homotopies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
open CategoryTheory Preadditive Limits
open SharedCat SplitCube

variable {C : Type*} [Category* C] [Preadditive C] {R : Packet C}
variable {T : C} {I J : Relay.Face}

lemma diff_span (x y : Vec R.X T) (H : ℝ) (J : Relay.Face)
    (h : ∀ {i I}, Adds i I J → x I ≫ R.spanProj H I = y I ≫ R.spanProj H I) :
    R.diff x J ≫ R.spanProj H J = R.diff y J ≫ R.spanProj H J := by
  rw [D_apply, D_apply, sum_comp, sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  let e := Adds.of_mem hi
  rw [up_eq _ _ e, up_eq _ _ e, zsmul_comp, zsmul_comp, Category.assoc, Category.assoc,
    ← R.span_ins_span H e, ← Category.assoc, h e, Category.assoc]

lemma act_full (h : R.Full) (x : Vec R.X T) : R.act x = x := by
  funext I
  rw [diag_apply, h, Category.comp_id]

namespace High

variable {s : Scale} {n : ℕ}

def stop (s : Scale) (n : ℕ) (H : ℝ) : ℕ :=
  (⌊H / s.lo⌋₊+1) * (n+1+1)

def gauge (s : Scale) (n : ℕ) : Gauge := Gauge.far s (n+1) (n+1)

def Above (s : Scale) (x : Vec R.X T) :=
  ∀ I, x I ≫ R.spanProj s.horizon I = 0

variable (w : R.Window s.lo s.hi) (h : R.Full)
include w h

lemma spin_high (x : Vec R.X T) (hx : Above s x) (l : ℕ) :
    ∀ I, I.card = n → R.Deep (gauge s n) l (R.spin (n+1) l x I) := by
  refine deep_spin (G := gauge s n) w le_rfl (Nat.le_succ _) (fun _ => Nat.lt_succ_self _) ?_ l
  exact fun I _ => Deep.high trivial (congrFun (act_full h x) I) (hx I)

lemma g_high (x : Vec R.X T) (hx : Above s x) (hI : I.card+1 = n) (l : ℕ) :
    R.Deep (gauge s n) l (R.split.g (n+1) (R.spin (n+1) l x) I) := by
  refine deep_g (G := gauge s n) w (by rw [hI]; exact Nat.le_succ _) ?_
  exact fun J hJ => spin_high w h x hx l J (hJ.trans hI)

lemma trace_high (x : Vec R.X T) (hx : Above s x) (hI : I.card+1 = n) (l : ℕ) :
    R.traceG (n+1) l x I ≫ R.spanProj s.horizon I = 0 := by
  rw [trace_apply, Finset.sum_apply, sum_comp]
  exact Finset.sum_eq_zero fun i _ => (g_high w h x hx hI i).high_clip trivial

lemma trace_stable (x : Vec R.X T) (hx : Above s x) (hI : I.card+1 = n)
    (H : ℝ) (l : ℕ) (hl : stop s n H ≤ l) :
    R.traceG (n+1) (stop s n H) x I ≫ R.spanProj H I =
    R.traceG (n+1) l x I ≫ R.spanProj H I := by
  simp only [trace_apply, Finset.sum_apply, sum_comp]
  refine Finset.sum_subset (Finset.range_mono hl) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  exact (g_high w h x hx hI i).vanishing (by change I.card ≤ n+1; omega) hi

lemma exists_limit (c : R.SpanComplete s.horizon)
    (x : Vec R.X T) (hx : Above s x) (hI : I.card+1 = n) :
    ∃ y : T ⟶ R.X I, ∀ m : ℕ,
      y ≫ R.spanProj (s.horizon+m) I =
      R.traceG (n+1) (stop s n (s.horizon+m)) x I ≫ R.spanProj (s.horizon+m) I := by
  refine c.lift _ fun i j hle => ?_
  have hij := add_le_add_right (by exact_mod_cast hle : (i:ℝ) ≤ j) s.horizon
  rw [Category.assoc, R.span_span (by simpa only [add_comm] using hij)]
  refine (trace_stable w h x hx hI _ _ ?_).symm
  refine Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.floor_mono ?_) _)
  exact div_le_div_of_nonneg_right (by simpa only [add_comm] using hij) s.pos.le

lemma limit_fills (c : R.SpanComplete s.horizon)
    (x y : Vec R.X T) (hx : Above s x) (hc : R.diff x = 0)
    (eq : ∀ I : Relay.Face, I.card+1 = n → ∀ m : ℕ,
      y I ≫ R.spanProj (s.horizon+m) I =
      R.traceG (n+1) (stop s n (s.horizon+m)) x I ≫ R.spanProj (s.horizon+m) I) :
    (∀ J : Relay.Face, J.card = n → R.diff y J = x J) ∧
    (∀ I : Relay.Face, I.card+1 = n → y I ≫ R.spanProj s.horizon I = 0) := by
  constructor
  · intro J hJ
    refine c.ext _ _ fun m => ?_
    let H := s.horizon+m
    let l := stop s n H
    have hz : R.spin (n+1) l x J ≫ R.spanProj H J = 0 :=
      (spin_high w h x hx l J hJ).vanishing (by rw [hJ]; exact Nat.le_succ _) le_rfl
    rw [diff_span y (R.traceG (n+1) l x), R.diff_trace x (act_full h x) hc, Pi.sub_apply,
      sub_comp, hz, sub_zero]
    exact fun e => eq _ (e.card_eq.symm.trans hJ) m
  · intro I hI
    specialize eq I hI 0
    rw [Nat.cast_zero, add_zero] at eq
    exact eq.trans (trace_high w h x hx hI _)

end High

namespace Driver

variable [cell.HasCochain C] (d : R.Driver)
variable (s : Scale) (w : R.Window s.lo s.hi)
variable {i j : ℤ}

lemma vec_d_full (h : R.Full) (e : i+1 = j) (x : T ⟶ d.source.X i) :
    d.vec (x ≫ d.source.d i j) = R.diff (d.vec x) := by
  simpa only [d.low_full h] using d.low_d e x

lemma clip_low_eq (x : T ⟶ d.source.X i) (I : Relay.Face) :
    (d.clip s w).low x I = d.vec x I ≫ R.spanProj s.horizon I := by
  rw [low, diag_apply, R.clip_unit]
  rfl

lemma clip_low_zero (x : T ⟶ d.source.X i) :
    (d.clip s w).low x = 0 ↔ High.Above s (d.vec x) :=
  ⟨fun h I => (d.clip_low_eq s w x I).symm.trans (congrFun h I),
    fun h => funext fun I => (d.clip_low_eq s w x I).trans (h I)⟩

def high (x : T ⟶ d.source.X i) : Vec R.X T :=
  d.vec x - (d.clip s w).low x

lemma high_above (x : T ⟶ d.source.X i) : High.Above s (d.high s w x) := by
  intro I
  rw [high, Pi.sub_apply, clip_low_eq, sub_comp, Category.assoc, R.span_span le_rfl,
    sub_self]

lemma high_comp {T' : C} (f : T' ⟶ T) (x : T ⟶ d.source.X i) :
    d.high s w (f ≫ x) = pull f (d.high s w x) := by
  rw [high, high, vec_comp, low_comp, map_sub]
  rfl

lemma card_iff (e : i+1 = j) (I : Relay.Face) :
    I.card+1 = j.toNat ↔ cell.deg I = i := by
  rw [cell, cube_deg]; omega

def spanLaw (x : T ⟶ d.source.X j) (y : T ⟶ d.source.X i) : Prop :=
  ∀ I : Relay.Face, I.card+1 = j.toNat → ∀ m : ℕ,
    d.vec y I ≫ R.spanProj (s.horizon+m) I =
    R.traceG (j.toNat+1) (High.stop s j.toNat (s.horizon+m)) (d.high s w x) I ≫
      R.spanProj (s.horizon+m) I

lemma spanLaw_comp {T' : C} (f : T' ⟶ T) (x : T ⟶ d.source.X j) (y : T ⟶ d.source.X i)
    (h : d.spanLaw s w x y) : d.spanLaw s w (f ≫ x) (f ≫ y) := by
  intro I hI m
  rw [vec_comp, high_comp, ← pull_trace, pull_app, pull_app,
    Category.assoc, Category.assoc, h I hI m]

variable (h : R.Full) (c : R.SpanComplete s.horizon)
include h c

lemma spanLaw_exists (e : i+1 = j) (x : T ⟶ d.source.X j) :
    ∃ y : T ⟶ d.source.X i, d.spanLaw s w x y := by
  have f := fun (I : Relay.Face) (hI : cell.deg I = i) =>
    High.exists_limit w h c _ (d.high_above s w x) ((card_iff e I).mpr hI)
  refine ⟨cell.lift d.diagram i (fun I hI => (f I hI).choose), ?_⟩
  intro I hI m
  rw [vec, cell.lift_π _ _ _ ((card_iff e I).mp hI)]
  exact (f I ((card_iff e I).mp hI)).choose_spec m

lemma spanLaw_fills (e : i+1 = j) (x : T ⟶ d.source.X j) (y : T ⟶ d.source.X i)
    (he : d.spanLaw s w x y)
    (hc : x ≫ d.source.d j (j+1) = 0) (hx : (d.clip s w).low x = 0) :
    y ≫ d.source.d i j = x ∧ (d.clip s w).low y = 0 := by
  unfold spanLaw high at he
  rw [hx,sub_zero] at he
  have above := (d.clip_low_zero s w x).mp hx
  have cy : R.diff (d.vec x) = 0 := by rw [← d.vec_d_full h rfl, hc, vec_zero]
  obtain ⟨a,b⟩ := High.limit_fills w h c _ _ above cy he
  constructor
  · apply d.vec_ext
    funext J
    by_cases hJ : cell.deg J = j
    · rw [d.vec_d_full h e]
      exact a J (by rw [← hJ, cell, cube_deg, Int.toNat_natCast])
    · rw [d.vec_ne _ hJ, d.vec_ne _ hJ]
  · apply (d.clip_low_zero s w y).mpr
    intro I
    by_cases hI : cell.deg I = i
    · exact b I ((card_iff e I).mpr hI)
    · rw [d.vec_ne _ hI, zero_comp]

/-- The high-layer filler on completed cochains. -/
def highF (j i : ℤ) (e : i+1 = j) : d.source.X j ⟶ d.source.X i :=
  (d.spanLaw_exists s w h c e (𝟙 _)).choose

lemma highF_spec (e : i+1 = j) (x : T ⟶ d.source.X j) :
    d.spanLaw s w x (x ≫ d.highF s w h c j i e) := by
  have hs := (d.spanLaw_exists s w h c e (𝟙 _)).choose_spec
  have := d.spanLaw_comp s w x _ _ hs
  rw [Category.comp_id] at this
  exact this

/-- Extra contraction data for the clipped driver, using completeness and fullness
of the original packet. -/
def extraClip : (d.clip s w).Extra where
  g := d.highF s w h c
  fills e _ x := d.spanLaw_fills s w h c e x _ (d.highF_spec s w h c e x)

end Driver
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet

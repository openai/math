module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L.Arrows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L

open Common Hodge SharedCat Filter Two Patch Space Current R
open scoped NNReal Topology

variable {p : Nat.Primes} {σ : Bench p} (P : Panel σ)

/-!
# Finite duration bounds near a fixed representative pair

The two `Frame` pins take **window** amounts. The scale factors are the
corresponding shift amounts per valuation for the two oriented scalar actions,
computed at the limiting representatives.
-/
variable (σ) in
abbrev pin (i : Side) : Pin σ.Tw := (σ.win i).toAddMonoidHom

private theorem stops {i j : Side} (h : σ.axis j ≠ σ.axis i) :
    Stops (test P.X P.F) (pin σ i) (pin σ j) := by
  apply stops_of_slot
  intro a b
  -- As in Current.Layer.box_regular
  have reg : QSlot.Regular P.X [pin σ i a, pin σ j b] := by
    simpa [h] using P.layer.measured.regular_window_list [σ.axis i,σ.axis j]
      (by simp [h.symm]) (fun k => if k = σ.axis i then a else b)
  exact ⟨_,_,test_isSlot ..,injective_test_shift _ _ _ reg.head⟩

theorem fenced (m) : Fenced (P.Box m) (pin σ .fst) (pin σ .snd) m :=
  Solid.fenced ⟨stops P σ.ne.symm,stops P σ.ne⟩ (test_isSlot ..)

theorem π_surj {m n} (h : m ≤ n) : Function.Surjective (P.π h) :=
  surjective_testNat _ _

theorem π_kill {m n} (h : m ≤ n) {x}
    (hx : x ∈ ran (P.Box n) (pin σ .fst m) ⊔ ran (P.Box n) (pin σ .snd m)) :
    P.π h x = 0 := by
  have e (i) : (P.Box m).shift (pin σ i m) = 0 := test_shift_zero _ _ _ (P.killed m i)
  obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,hh⟩ := AddSubgroup.mem_sup.mp (sup_map (P.π h) hx)
  rw [← hh, e, e]
  exact add_zero 0

theorem kill (m) (x : P.Box m) : (p:ℕ)^σ.n • x = 0 := by
  rw [← Map.natCast_apply, Nat.cast_pow, P.p_pow, Map.zero_apply]

/-- Pair focus and orientation. -/
structure Setting (p : Nat.Primes) where
  U : ℕ → Set (Pair p)
  a : Dial
  h : Focus U a
  r : GalAbs ℚ_[p]
  s : GalAbs ℚ_[p]
  d : ℤ

namespace Setting

variable (S : Setting p)

def q : Scale := ⟨qx S.a, qy p S.a S.d, qx_pos _,qy_pos ..⟩

variable (m : ℝ≥0)

private def xleg : AInf p →+* P.Op m :=
  (P.scalar m .fst).comp (MulSemiringAction.toRingHom _ _ S.r)

private def yleg : AInf p →+* P.Op m :=
  (P.scalar m .snd).comp <| (MulSemiringAction.toRingHom _ _ S.s).comp
    (AInf.phi ^ S.d).toRingHom

@[no_expose] def act : Ax p →+* P.Op m :=
  Ax.lift (x := S.xleg P m) (y := S.yleg P m) (fun a b =>
    P.scalar_commute m .fst .snd (S.r • a) (S.s • ((AInf.phi ^ S.d) b)))

theorem act_xi (a) : S.act P m (xi a) = P.scalar m .fst (S.r • a) :=
  Ax.lift_xi ..

theorem act_yi (a) : S.act P m (yi a) = P.scalar m .snd (S.s • ((AInf.phi ^ S.d) a)) :=
  Ax.lift_yi ..

theorem act_X (a) : S.act P m (X a) = P.scalar m .fst (AInf.teich (S.r • a)) := by
  rw [AInf.teich_smul]
  exact S.act_xi ..

theorem act_Y (a) :
    S.act P m (Y a) = P.scalar m .snd (AInf.teich (S.s • ((TiltInt.phi ^ S.d) a))) := by
  rw [AInf.teich_smul, ← AInf.phi_zpow_teich]
  exact S.act_yi ..

theorem act_step (i z n) :
    S.act P m (step z i ^ n) = P.Dop m S.r S.s S.d i z n := by
  rw [map_pow,step,gap,map_sub,S.act_X,S.act_Y]
  rfl

theorem comm (s a) : Commute (P.proj m s) (S.act P m a) := by
  induction a using Ax.induction with
  | zero => simp
  | prod a b =>
    rw [map_mul,S.act_xi,S.act_yi]
    exact (P.proj_scalar ..).mul_right (P.proj_scalar ..)
  | add _ _ h k => rw [map_add]; exact h.add_right k

@[instance_reducible] def frame (n : ℝ≥0) (i : ℕ) :
    Frame p (Chart σ.I) (pin σ .fst) (pin σ .snd) S.q where
  n := n
  width := m
  space := P.Box m
  fenced := fenced ..
  act := S.act P m
  P := P.proj m (S.U i)
  idem x := by rw [← Map.mul_apply, Events.mul_self]
  comm z x := by rw [← Map.mul_apply,(S.comm ..).eq,Map.mul_apply]

section

variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {u v : Pin T} {q : Scale}

/-- Scalar with exact duration after localizing. -/
private theorem localized {F : Frame p C u v q} {z : Ax p} {d} {b : Map F.space F.space}
    (h : b.HasDuration d) (hc : Commute F.P b) (he : F.P * F.act z = F.P * b) :
    (∀ x, F.act z (F.P x) ∈ ran F.space d) ∧ F.Spans z d := by
  rw [hc.eq] at he
  obtain ⟨g,hg,-,eg⟩ := h
  have e (x) : F.act z (F.P x) = F.space.shift d (g (F.P x)) := by
    rw [← F.comm, ← Map.mul_apply, he, eg]
    rfl
  refine ⟨fun x => ⟨_, (e x).symm⟩, ?_, g.inverse hg, fun x => ?_⟩
  · intro x
    use F.P (g.inverse hg x)
    rw [← F.comm, ← Map.mul_apply, he, ←hc.eq, eg, Map.mul_apply, Map.mul_apply,
      Map.apply_inverse, Map.map_shift]
  · rw [e, Map.map_shift, Map.inverse_apply]

end

private theorem localized_watch {z} {d} {b : Ops P.X σ.x σ.y} {j : ℕ} (n)
    (h : Reads (TowerEnd.slot _ (P.live m) b) d)
    (hc : Commute (P.layer.proj (S.U j)) b)
    {a} (he : P.layer.proj (S.U j) * a = P.layer.proj (S.U j) * b)
    (ez : S.act P m z = P.watch m a) :
    (∀ x, S.act P m z (P.proj m (S.U j) x) ∈ ran (P.Box m) d) ∧
    (S.frame P m n j).Spans z d := by
  refine localized (F := S.frame P m n j) (b := P.watch m b) ?_ ?_ ?_
  · exact NatDuration.testNat h P.F
  · exact hc.map (P.watch m)
  · change P.proj m _ * S.act P m z = _
    rw [ez,Panel.proj_eq,← map_mul,he,map_mul]
    rfl

def weight : Side → Dial → ℝ
| .fst => fun x => Real.exp (-x.1.t)
| .snd => fun x => Real.exp (-x.2.t)

private theorem weight_cont (i) (r : ℝ) : Continuous (fun x => weight i x * r) := by
  cases i <;> unfold weight <;> fun_prop

private theorem cost (i : Side) (u : Pair p) (r : ℝ) :
    r * (i.proj u).delta = weight i (reps u) * r * Phase.period p := by
  have h : Real.exp (-(i.proj u).time) = weight i (reps u) := by cases i <;> simp [Side.proj,reps,weight]
  rw [Phase.delta, h]
  ring

attribute [local irreducible] QSlot test

section
private theorem at_zero {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {M : Space C T} (x : M) : x ∈ ran M 0 :=
  in_ran.mpr ⟨x,by simp⟩

variable (i : Side) {a : TiltInt p} {r h : ℝ} (e : Cyc.v a = ↑r)
  {z : Ax p} (ez : ∀ m, S.act P m z = P.scalar m i (AInf.teich a))
  (cost_eq : weight i S.a * r = h)
  (s : ℝ≥0)

include e ez cost_eq

private theorem lower (hs : s = 0 ∨ s < h) :
    ∀ᶠ j in atTop, ∀ m x, S.act P m z (P.proj m (S.U j) x) ∈ ran (P.Box m) (pin σ i s) := by
  rcases hs with rfl | hs
  · rw [map_zero (pin σ i)]
    exact Eventually.of_forall fun j m x => at_zero (S.act P m z (P.proj m (S.U j) x))
  rw [← cost_eq] at hs
  filter_upwards [S.h.near ((weight_cont i r).continuousAt (Ioi_mem_nhds hs))]
    with j hj m x
  obtain ⟨d,b,hd,hb,hc,he⟩ := P.layer.spend_lower (P.live m) (S.h.meas j) i e s
    (Eventually.of_forall fun u hu => by
      rw [cost]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hj u hu)) (Phase.period_pos p).le)
  exact ran_anti hd ((S.localized_watch P m 0 hb hc he ((ez m).trans (P.scalar_eq ..))).1 x)

private theorem upper (hs : h < s) :
    ∀ᶠ j in atTop, ∀ m n, (S.frame P m n j).Spans z (pin σ i s) := by
  rw [← cost_eq] at hs
  filter_upwards [S.h.near ((weight_cont i r).continuousAt (Iio_mem_nhds hs))]
    with j hj m n
  obtain ⟨d,b,hd,hb,hc,he⟩ := P.layer.spend_upper (P.live m) (S.h.meas j) i e s
    (Eventually.of_forall fun u hu => by
      rw [cost]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hj u hu)) (Phase.period_pos p).le)
  exact (S.localized_watch P m n hb hc he ((ez m).trans (P.scalar_eq ..))).2.mono hd

end

variable {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {w n : ι → ℝ≥0} (hj : Tendsto j l atTop)

private theorem zero {s : ℝ≥0} {r : ℝ} (h : s = 0 ∨ s < r * (0:ℝ)) : s = 0 :=
  h.resolve_right (by simp)

private theorem le_sum {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (a b : Cut T) : a ≤ a + b ∧ b ≤ a + b := by
  change (a:T) ≤ ↑a + ↑b ∧ (b:T) ≤ ↑a + ↑b
  exact ⟨le_add_of_nonneg_right b.2, le_add_of_nonneg_left a.2⟩

include hj

private theorem x_bounds {a : TiltInt p} {r : ℝ} (e : Cyc.v a = ↑r) :
    Bounds l (fun i => S.frame P (w i) (n i) (j i)) (X a) r 0 := by
  have e' : Cyc.v (S.r • a) = ↑r := by rwa [Cyc.v_smul]
  constructor
  · intro s t hs ht
    rw [zero ht,map_zero,add_zero]
    filter_upwards [hj.eventually (S.lower P .fst e' (fun _ => S.act_X ..) rfl s hs)] with i hi
    exact hi _
  · intro s t hs _
    filter_upwards [hj.eventually (S.upper P .fst e' (fun _ => S.act_X ..) rfl s hs)] with i hi
    exact (hi _ _).mono (le_sum ..).1

private theorem y_bounds {a : TiltInt p} {r : ℝ} (e : Cyc.v a = ↑r) :
    Bounds l (fun i => S.frame P (w i) (n i) (j i)) (Y a) 0 r := by
  have e' : Cyc.v (S.s • ((TiltInt.phi ^ S.d) a)) = ↑(r * (p:ℝ)^S.d) := by
    rw [Cyc.v_smul]
    exact WeilGroup.v_phi e _
  have hw : weight .snd S.a * (r * (p:ℝ)^S.d) = S.q.y*r := by
    rw [mul_comm r,← mul_assoc]
    rfl
  constructor
  · intro s t hs ht
    rw [zero hs,map_zero,zero_add]
    filter_upwards [hj.eventually (S.lower P .snd e' (fun _ => S.act_Y ..) hw t ht)] with i hi
    exact hi _
  · intro s t _ ht
    filter_upwards [hj.eventually (S.upper P .snd e' (fun _ => S.act_Y ..) hw t ht)] with i hi
    exact (hi _ _).mono (le_sum ..).2

theorem stable (h : Wide l (fun i => S.frame P (w i) (n i) (j i))) :
    Stable l (fun i => (S.frame P (w i) (n i) (j i)).cell) where
  x e := (S.x_bounds P hj e).translation h
    (WithTop.coe_le_coe.mp (by rw [← e]; exact Cyc.v_nonneg _)) le_rfl
  y e := (S.y_bounds P hj e).translation h le_rfl
    (WithTop.coe_le_coe.mp (by rw [← e]; exact Cyc.v_nonneg _))

end Setting

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L

module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Temp
public import OAI.NumberTheory.Langlands.BlochKato.Section.Unfold
public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Flow
public import OAI.NumberTheory.Langlands.BlochKato.Site
public import OAI.NumberTheory.Langlands.BlochKato.TurnBill
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.NumberTheory.Langlands.BlochKato.Passive
import OAI.NumberTheory.Langlands.BlochKato.Monomial
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace

/-!
# Thermal antipodes

Elementary temperature gadgets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.Filter _root_.Topology Section Mark ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A U V : Lab finiteKit}
  {Y Z : ALab finiteKit}

/-- First-register heater. -/
def heater (U V : Lab finiteKit) (a : ℝ) : Tone (U.prod V) :=
  (Tone.full _ a).product 0

theorem heater_good (a : ℝ) : (heater U V a).Good :=
  (Tone.good_full _ _).product Tone.good_zero

@[simp] theorem heater_state (X : Geo finiteKit) (a : ℝ) :
    (heater U V a).state X = anchor X U a ⊗ₑ 0 := by
  rw [heater, Tone.state_product _ (Tone.good_full _ _) Tone.good_zero, Tone.state_full, Tone.state_zero]

namespace Cart.Valid

variable [StabilizeAPI] {C : Cart F} (h : C.Valid)
include h

lemma temp_product (p : Place U) (q : Place V) (d)
    {u : Tone U} {v : Tone V} (hu : u.Good) (hv : v.Good) :
    C.temp (p.prod q d) (u.product v) = C.temp p u + C.temp q v := by
  rw [temp, Tone.state_product _ hu hv, h.stabHeat.tens]
  rfl

lemma temp_supports (p : Place U) (u : Tone U) :
    Supports p.wires (C.temp p u) :=
  fun g k => congrArg Centered.val ((h.stabHeat.on p (u.state _)).2.1 g k)

variable [Fam.SweepAPI]

lemma temp_norm (p : Place U) (u : Tone U) :
    dist (C.temp p u) 0 = dist (u.state C.X) 0 := by
  simpa [h.temp_zero] using h.temp_dist p u 0

lemma temp_poles (p : Place U) {u : Tone U} (hu : u.Good) :
    ∃ v : Tone U, v.Good ∧ ConeOpposite (C.temp p u) (C.temp p v) := by
  obtain ⟨ι, _, L, q, s, rfl⟩ := hu
  refine ⟨Tone.ofParts q (-s), Tone.good_ofParts .., ConeOpposite.of_dist_eq ?_ ?_⟩
  all_goals
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    simp only [h.temp_norm, h.temp_dist, Tone.state_eq_flat]
    have z : Tone.flat C.X q (fun _ => 0) = 0 := by rw [Tone.flat_const, anchor_zero]
    rw [← z]
    simp only [mul_pow, Tone.flat_dist_sq, Finset.mul_sum, Pi.neg_apply]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma temp_full_poles (p : Place U) :
    ConeOpposite (C.temp p (Tone.full U 1)) (C.temp p (Tone.full U (-1))) := by
  apply ConeOpposite.of_dist_eq <;>
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_ <;>
    simp only [h.temp_norm, h.temp_dist, Tone.state_full, mul_pow, dist_anchor_sq,
      dist_anchor_zero_sq, lon_anchor] <;> ring

lemma temp_heater_poles (p : Place (U.prod V)) :
    ConeOpposite (C.temp p (heater U V 1)) (C.temp p (heater U V (-1))) := by
  apply ConeOpposite.of_dist_eq
  all_goals
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    simp only [h.temp_norm, h.temp_dist, heater_state, mul_pow, dist_tens_tens_right,
      dist_tens_zero_sq, dist_self, dist_anchor_sq, dist_anchor_zero_sq, lon_anchor]
    ring

end Cart.Valid
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Site heaters

Warm along a quotient thermal ray.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.Filter _root_.Topology Section Mark ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A U V : Lab finiteKit}
  {Y Z : ALab finiteKit}

namespace Cart

/-- Realized thermometer geometry in a positive room. -/
structure Kiln {C : Cart F} (m : F.Glint) (S : C.Site m.R) : Prop extends S.Realizes where
  cart : C.Valid
  law : S.J.Law

namespace Kiln

variable [StabilizeAPI] [Fam.SweepAPI] {C : Cart F} {m : F.Glint}
  {S : C.Site m.R} (k : Kiln m S)
include k

lemma image (p : Place A) (t : Tone A) :
    C.image m (C.temp p t) = S.hall p (t.state S.H) := by
  rw [Cart.image, k.cart.temp_eval, k.tone]

lemma interaction (p : Place A) (t : Tone A) (z) :
    m.R.J (C.hom.mapScore2 (C.temp p t)) (S.hall p z) = S.J (t.state C.X) z := by
  rw [k.cart.temp_eval, k.value]

lemma j_split (p : Place (U.prod V)) (x : State S.H U) (y : State S.H V) (r) :
    m.R.J (C.hom.mapScore2 (C.temp p (heater U V r))) (S.hall p (x ⊗ₑ y)) =
      r * lon x := by
  rw [k.interaction, heater_state, k.law.passive_right, anchor, k.law.warm_left,
      k.law.zero_left, zero_add]

lemma gloss_split (p : Place (U.prod V)) (x : State S.H U) (y : State S.H V) :
    C.Gloss m (C.temp p (heater U V 1)) (C.temp p (heater U V (-1)))
      (S.hall p (x ⊗ₑ y)) := by
  simp [Gloss, k.j_split]

variable [F.Sound] [Fam.OrdinaryAPI] [Scope.SunAPI]

lemma ray_gate (p : Place (U.prod V)) (x : State S.H U) (y : State S.H V)
    (e : Gate (U.prod V) (U.prod V)) (he : ∀ a, (e a).1 = a.1)
    {t : ℝ} (ht : 0 ≤ t) :
    (C.tip m (C.temp p (heater U V 1))).ray (S.hall p (push e (x ⊗ₑ y))) t =
      S.hall p (push e (warm x t ⊗ₑ y)) := by
  have sp (a : Score2 C.Ext) :
      dist (C.tip m a) 0 = dist (C.image m a) 0 := by
    rw [tip, Cart.image, m.valid.sf.dir_norm, m.valid.sf.sun_norm]
  have speed : dist (C.tip m (C.temp p (heater U V 1))) 0 ^ 2 = rate S.H U := by
    rw [sp, k.image, ← k.zero p, k.dist, heater_state, dist_tens_zero_sq,
      dist_anchor_zero_sq, dist_self]
    ring
  refine (Tits.eq_ray _ _ _ ht ?_ ?_).symm
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, speed, k.dist, dist_push, dist_tens_tens_right, dist_comm, dist_warm_self_sq]
  · have b (x : State S.H U) :
        (C.tip m (C.temp p (heater U V 1))).busemann 0
          (S.hall p (push e (x ⊗ₑ y))) = -lon x := by
      have eq : push e ((heater U V 1).state C.X) = (heater U V 1).state C.X := by
        rw [heater_state, ← anchor_zero C.X V, push_anchor_control C.X e he zero_le_one]
      apply neg_injective
      rw [tip, ← m.valid.sf.J_eq, k.interaction, ← eq, k.law.push_both, ← k.interaction p,
        k.j_split, neg_neg, one_mul]

    rw [speed]
    have z := (C.tip m (C.temp p (heater U V 1))).busemann_add 0
      (S.hall p (push e (x ⊗ₑ y))) (S.hall p (push e (warm x t ⊗ₑ y)))
    rw [b, b, lon_warm] at z
    linarith
 
lemma ray_split (p : Place (U.prod V)) (x : State S.H U) (y : State S.H V)
    {t : ℝ} (ht : 0 ≤ t) :
    (C.tip m (C.temp p (heater U V 1))).ray (S.hall p (x ⊗ₑ y)) t =
      S.hall p (warm x t ⊗ₑ y) := by
  simpa using k.ray_gate p x y (.refl _) (fun _ => rfl) ht

lemma slide (p : Place (U.prod V)) {u : Tone U} {v : Tone V}
    (hu : u.Good) (hv : v.Good) {t} (ht : Tone.Slide t u v) :
    C.Warms m (C.temp p (heater U V 1)) (C.temp p (heater U V (-1)))
      (C.image m (C.temp p t)) (C.image m (C.temp p (u.product v))) := by
  obtain ⟨e, he, rfl, heats⟩ := ht
  rw [k.image, k.image, Tone.state_pull _ e (hu.product hv), Tone.state_product _ hu hv]
  refine ⟨k.gloss_split .., tendsto_const_nhds.congr' ?_⟩
  filter_upwards [heats, eventually_ge_atTop 0] with T h hT
  have ie a : (e.symm a).1 = a.1 := by simpa using (he (e.symm a)).symm
  have eq := congrArg (Tone.state S.H) h
  rw [Tone.state_pull _ e ((hu.shift T).product hv), Tone.state_product _ (hu.shift T) hv,
      Tone.state_shift _ hu] at eq
  rw [k.ray_gate _ _ _ e.symm ie hT, k.ray_split _ _ _ hT, eq, dist_self]

end Kiln

lemma Valid.kilnIso [WindowAPI] {C : Cart F} (h : C.Valid) (m : F.Glint) :
    Isometry (C.image m) :=
  (h.window m.nonneg m.pos).sun_ext

end Cart

omit [Scene F] [Gates F] in
theorem glint_exists : Nonempty F.Glint := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨⟨_, true, B.pole_nonneg true p zero_le_one, ?_⟩⟩
  rw [B.coe_pole]
  simpa using logPrime_pos p

namespace Kit

lemma Basic.kiln [SiteAPI] {K : Kit F} (h : K.Basic) (m : F.Glint) :
    Cart.Kiln m (K.site m.i m.d) :=
  ⟨(h.site _ _).pos m.nonneg m.pos, h.toValid, (h.site _ _).law⟩

lemma Basic.kilnFar [SiteAPI] {K : Kit F} (h : K.Basic) (p : Descent.Bank B) :
    Cart.Kiln (Descent.lamp F p) (K.farSite p.1 p.2) :=
  ⟨(h.far _ _).toRealizes, h.toValid, (h.far _ _).law⟩

variable [Fam.SweepAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [Cart.WindowAPI] [Fam.UnfoldAPI]
  {K : Kit F} (h : K.Basic) {i : Bool} {p : B.Bad}
include h

lemma Basic.far_J_fresh {x : Score2 K.Ext} (hx : x.mean = 0)
    {z : (F.farScope i p).Room} (hz : z ∈ (K.small i p).set)
    (d : Apart x z) :
    (F.farScope i p).J (K.hom.mapScore2 x) z = 0 := by
  have := h.toValid.sound
  have b := B.far_nonneg i p
  have a := B.deg_far_pos i p
  have L : K.Loft _ (K.small i p) :=
    ⟨h.toValid, (h.toValid.window b a).toBeam, Fam.UnfoldAPI.axis h.toValid.sweep b a,
      (h.small _ _).valid, (h.small _ _).sun⟩
  obtain ⟨s, t, hs, ht, on_x, on_z, d⟩ := d
  have supp := on_x.map K.hom.mapScore2 (fun g => by ext; exact K.hom_sym g _)
  have m : (K.hom.mapScore2 x).mean = 0 :=
    (K.hom.mapCentered ⟨x, hx⟩).mean_zero
  have zero : Supports s (0 : (F.farScope i p).Room) :=
    fun g _ => Scope.liftAction_zero _ _ g
  rw [← L.pool.zero_tensor hz,
      L.passive_right hs supp m zero L.pool.zero_mem ⟨hz, hs.apart_set.mpr ⟨_, ht, on_z, d.symm⟩⟩,
      L.valid.sf.J_zero_right]

end Kit
end OAI.NumberTheory.Langlands.BlochKato

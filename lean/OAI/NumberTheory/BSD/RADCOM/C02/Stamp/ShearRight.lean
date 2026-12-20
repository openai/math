module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Normalization
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear
import OAI.NumberTheory.HeckeWeil.T.Norm.Scalar

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Shear

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type} [Fintype R] [Fintype A] {b : ℝ}

def columns (z : Gen K A) (g : Gen K (R × A)) (p : R × z.X × g.X) : K :=
  ∑ a, z.T a p.2.1 * g.T (p.1,a) p.2.2

lemma mobile_columns (na : ¬ C.arch) {g : Gen K (R × A)}
    (h : Gen.Close C g (Gen.wire K _ 0) b) (z : Gen K A) :
    Mobile C g.s (columns z g) (2*b) := by
  obtain ⟨M,mc,me⟩ := h.fwd.extract
  intro i j
  refine ⟨Matrix.of (fun y w => ∑ a, g.T (i,a) y * M (j,a) w), ?_, ?_⟩
  · intro y w
    rw [Matrix.of_apply]
    refine (C.scalar_sum _).trans ?_
    rw [C.c_nonarch na, add_zero, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    refine Finset.sup_le fun a _ => ?_
    rw [C.scalar_mul]
    refine (add_le_add (h.rev.cost_of_wire _ _) (mc _ _)).trans ?_
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    exact le_of_eq (by ring)
  · intro r x y
    let := Fintype.ofFinite g.X
    simp only [finsum_eq_sum_of_fintype] at me ⊢
    have aux (a : A) : ∑ w, M (j,a) w * columns z g (r,x,w) =
        if r = j then z.T a x else 0 := by
      simp only [columns, Finset.mul_sum, mul_left_comm (M _ _) (z.T _ _)]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,me]
      by_cases e : r = j <;> simp [e]
    simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, aux]
    split
    · simp [columns,mul_comm]
    · simp

lemma q_pin [ScoreAPI] [C.Full] (P : Price Site C) (dir : Plane) (J : ℝ)
    (z : Gen K A) {g : Gen K (R × A)} (center : g.Centered) :
    q P (z.view.map (cloud 1)) z.s g.s (columns z g) (cloud 1 (-dir)) J =
      Gen.pin P z (Gen.contract dir J (Gen.wire K R 0) g) +
        ↑(-(J * Real.log (Nat.card R))) := by
  let p := 0 - J • dir
  let h : Gen K Unit :=
    { X := R × z.X × g.X
      view := (View.atom p R).prod (z.view.prod g.view)
      sep := (View.separates_atom ..).prod (z.sep.prod g.sep)
      s := fun x => z.s x.2.1 + g.s x.2.2
      hs := (z.hs.prod g.hs).comap _ (fun _ _ _ h => h.2)
      T := Matrix.of (fun _ => columns z g) }
  unfold q
  congr 1
  trans Gen.ask P h
  · have ep : cloud 1 p = J • cloud 1 (-dir) := by simp [cloud,p, ← WithLp.toLp_smul]
    have e0 : cloud 1 0 = 0 := by simp [cloud]
    simp only [Gen.ask, h, View.map_prod, center.view_eq, View.map_atom, ep, e0]
    rfl
  · let e : R × z.X × g.X ≃ z.X × R × g.X :=
      ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩
    rw [Gen.pin_eq]
    refine Gen.ask_iso P (e := e) ⟨?_,?_,?_⟩
    · rintro a ⟨r,x,y⟩ ⟨s,X,Y⟩
      change ((View.atom p R).rel a r s ∧ z.view.rel a x X ∧ g.view.rel a y Y) ↔
        (z.view.rel a x X ∧ ((View.atom 0 R).map (· - J • dir)).rel a r s ∧ g.view.rel a y Y)
      rw [View.map_atom]
      exact and_left_comm
    · rintro ⟨r,x,y⟩
      change z.s x + g.s y = z.s x + (0 + g.s y)
      rw [zero_add]
    · rintro _ ⟨r,x,y⟩
      change (∑ a, z.T a x * g.T (r,a) y) =
        ∑ᶠ a, z.T a x * ∑ s, (Gen.wire K R 0).T s r * g.T (s,a) y
      simp [finsum_eq_sum_of_fintype, Gen.wire_apply]

omit [Fintype R] [Fintype A] in
lemma fees {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    (x y : WithBot G) (u v c : G) :
    x + ↑(-u) ≤ y + ↑(-v) + ↑c ↔ x ≤ y + ↑(-v + c + u) := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := u)),
    add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero,
    add_assoc y, ← WithBot.coe_add, add_assoc y, ← WithBot.coe_add]

lemma cheaper_pair [Estimate] [ScoreAPI] [CharZero K] [Nonempty R]
    (na : ¬ C.arch) {g : Gen K (R × A)} (hb : 0 ≤ b)
    (close : Gen.Close C g (Gen.wire K _ 0) b)
    {dir : Plane} (unit : ‖dir‖ = 1) {J H : ℝ} (hJ : 0 < J) (h : J ≤ H) :
    let x t := Gen.contract dir t (Gen.wire K R 0) g
    let u t := t * Real.log (Nat.card R)
    Gen.Cheaper C (x H) (x J) (-u J + 0 + u H) ∧
      Gen.Cheaper C (x J) (x H) (-u H + 8*b^2/J + u J) := by
  intro x u
  let : C.Full := ⟨fun h => (na h).elim⟩
  have e : ‖cloud 1 (-dir)‖ = 1 := by simp [cloud, unit]
  constructor <;> intro P z
  all_goals
    have p := Estimate.bound na P (z.sep.map (cloud 1)) (z.hs.map _) hb
      (mobile_columns na close z) e hJ h
    rw [q_pin P dir _ z close.fwd.left, q_pin P dir _ z close.fwd.left] at p
    rw [← fees]
  · rw [WithBot.coe_zero, add_zero]; exact p.1
  · exact p.2

end OAI.NumberTheory.BSD.RADCOM.Stamp.Shear

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

/-- Right input convertible at the center to the right origin. -/
structure Reed (S : Setup K I) (D : Decor τ) where
  lay : Layout τ
  rows : Rows I
  y : ∀ i, Gen K (rows i × D.Let lay)
  b : ℝ
  nonneg : 0 ≤ b
  close : SeqClose S y (origin K _) b

namespace Reed

variable (g : Reed S D) (F : Hand s D) {J H : ℝ}

@[instance_reducible] def ticket (J : ℝ) : Ticket D K I :=
  ⟨g.lay, g.rows, J, origin K _, g.y⟩

def adj (J : ℝ) : ℝ := (g.ticket J).adjusted F

lemma valid (hJ : 0 < J) : (g.ticket J).Valid S g.b :=
  ⟨hJ,caged_origin,live_origin,g.close⟩

variable [ScoreAPI] [WidthAPI]

lemma base (hJ : 0 < J) : (g.ticket J).baseCash s = s.rowPrice J g.rows := by
  apply WithBot.coe_injective
  rw [← (g.valid hJ).ask_peel s]
  exact s.ask_peel_origin D hJ.le _

variable [GetsAPI]

lemma q (hJ : 0 < J) :
    F.q J (origin K g.rows) g.y = ↑(Money.cast s.u (g.adj F J)) := by
  refine ((g.valid hJ).q_eq F).trans ?_
  change F.q J (origin K g.rows) (origin K (fun i => g.rows i × D.Let g.lay)) + _ = _
  rw [F.q_origin _ hJ.le, zero_add]; rfl

lemma bound (hJ : 0 < J) : |g.adj F J| ≤ g.b :=
  (g.valid hJ).abs_adjusted F

lemma adj_le (hJ : 0 < J) (hH : 0 < H) (c : ℝ)
    (p : ∀ᶠ i in S.u, Gen.Cheaper (S.C i) ((g.ticket J).card i) ((g.ticket H).card i)
      (-(H * Real.log (Nat.card (g.rows i))) + c + J * Real.log (Nat.card (g.rows i)))) :
    g.adj F J ≤ g.adj F H + c := by
  have h := F.cheaper (c := fun i =>
    -(H * Real.log (Nat.card (g.rows i))) + c + J * Real.log (Nat.card (g.rows i)))
    (g.valid hJ).card_caged (g.valid hH).card_caged p
  have e : s.mkMoney (fun i =>
      -(H * Real.log (Nat.card (g.rows i))) + c + J * Real.log (Nat.card (g.rows i))) =
      -s.rowPrice H g.rows + Money.cast s.u c + s.rowPrice J g.rows := by
    unfold Spec.rowPrice Spec.mkMoney
    rw [← Money.mk_const, ← map_neg, ← map_add, ← map_add]
    rfl
  rw [(g.valid hJ).val, (g.valid hH).val, g.base hJ, g.base hH, e,
    ← WithBot.coe_add, WithBot.coe_le_coe] at h
  rw [← Money.cast_le (U := s.u), map_add, ← add_le_add_iff_right (s.rowPrice J g.rows),
    ← add_le_add_iff_right (F.tax g.lay)]
  refine h.trans ?_
  apply le_of_eq
  unfold adj; simp only [ticket]; abel

variable [Shear.Estimate]

lemma shear (hJ : 0 < J) (h : J ≤ H) :
    g.adj F H ≤ g.adj F J ∧ g.adj F J ≤ g.adj F H + 8*g.b^2/J := by
  constructor
  · obtain ⟨c,hc⟩ := exists_gt g.b
    rw [← add_zero (g.adj F J)]
    apply g.adj_le F (hJ.trans_le h) hJ
    filter_upwards [g.close c hc] with i p
    exact (Shear.cheaper_pair (S.na i) (g.nonneg.trans hc.le) p D.unit hJ h).1
  · have t : Tendsto (fun c => g.adj F H + 8*c^2/J) (𝓝[>] g.b) (𝓝 (g.adj F H + 8*g.b^2/J)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id |>.pow 2)).div_const J)
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with c (hc : g.b < c)
    apply g.adj_le F hJ (hJ.trans_le h)
    filter_upwards [g.close c hc] with i p
    exact (Shear.cheaper_pair (S.na i) (g.nonneg.trans hc.le) p D.unit hJ h).2

def limit : ℝ := limUnder atTop (g.adj F)

omit [ScoreAPI] [WidthAPI] [GetsAPI] [Shear.Estimate] in
lemma tendsto_helper {u : ℝ → ℝ} {b : ℝ} (anti' : ∀ x, 0 < x → ∀ y, x ≤ y → u y ≤ u x)
    (lower : ∀ x, 0 < x → b ≤ u x) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) := by
  let f := fun t => u (max t 1)
  have pos (t : ℝ) : 0 < max t 1 := zero_lt_one.trans_le (le_max_right ..)
  have anti : Antitone f := fun x y h =>
    anti' _ (pos x) _ (max_le_max h le_rfl)
  have bd : BddBelow (Set.range f) := by
    refine ⟨b,?_⟩
    rintro _ ⟨t,rfl⟩
    exact lower _ (pos t)
  have e : f =ᶠ[atTop] u :=
    (eventually_ge_atTop 1).mono fun _ h => congrArg u (max_eq_left h)
  have lim := (tendsto_atTop_ciInf anti bd).congr' e
  rwa [lim.limUnder_eq]

lemma tendsto : Tendsto (g.adj F) atTop (𝓝 (g.limit F)) :=
  tendsto_helper (fun _ hx _ h => (g.shear F hx h).1)
    (fun _ hx => (abs_le.mp (g.bound F hx)).1)

lemma estimate (hJ : 0 < J) :
    g.limit F ≤ g.adj F J ∧ g.adj F J ≤ g.limit F + 8*g.b^2/J := by
  constructor
  · exact le_of_tendsto (g.tendsto F)
      ((eventually_ge_atTop J).mono fun _ h => (g.shear F hJ h).1)
  · exact ge_of_tendsto ((g.tendsto F).add_const _)
      ((eventually_ge_atTop J).mono fun _ h => (g.shear F hJ h).2)

lemma abs_limit : |g.limit F| ≤ g.b :=
  le_of_tendsto (g.tendsto F).abs ((eventually_gt_atTop 0).mono fun _ => g.bound F)

end Reed
end OAI.NumberTheory.BSD.RADCOM.Stamp

module

public import OAI.NumberTheory.BSD.C02.Mark.Extension
public import OAI.NumberTheory.BSD.C02.Mark.Voucher

/-!
# Fixed parks

A park (constant comparison contraction) pays within a fixed error
for row rent + wire, **also in every probe test**. Hence offers on parks
at finite cost are suitable sponsors for funding. This argument tolerates
characteristic change: the matrix and its inverse are integral.

The error can depend on the scores but not on the row distance.
-/

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.HeckeWeil.T (Price)
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

variable {I : Type*} {K : Type} [Field K] {D : Catalog Arena2}
  {R : Rack D} {C : Canvas I K}

namespace Park

open Matrix

variable (x : Park R) (C)

/-- Change just the center column codes. -/
@[implicit_reducible] def panel (A : Slot) (f : A → ℝ)
    (M : Matrix (x.row × R) A ℤ) (I : Type*) (K : Type) [Field K] : Tile I K R where
  fmt _ := Format.atom (wall x.H) x.row * Format.atom 0 A f
  data _ (t : x.row × A) r := ↑(M (t.1,r) t.2)

theorem int_free (i : I) (z : ℤ) : (C.tariff i).scalar z ≤ 0 := by
  have h := ((C.tariff i).ultra (C.na i)).apply_intCast_le_one (n := z) (by simp) (by simp) (by simp)
  exact ((C.tariff i).charge_mono ((C.tariff i).abv.nonneg _) h).trans_eq (by simp)

variable [Price.ScoreRules] (i : I) (G : Format Arena2)
  (L : G → (R → K) →ₗ[K] K)

theorem probe_panel (A : Slot) (f : A → ℝ) (M : Matrix (x.row × R) A ℤ) :
    C.probe i G L (x.panel A f M I K) =
      (Format.atom 0 A f * (G * Format.atom (wall x.H) x.row)).cost (C.price i)
        (fun z => L z.2.1 (fun r => ↑(M (z.2.2,r) z.1))) := by
  have := C.full i
  rw [Canvas.probe_cost]
  unfold panel
  rw [Format.cost_assoc, Format.cost_comm, Format.cost_assoc]

theorem recode (A B : Slot) (f : A → ℝ) (g : B → ℝ)
    (M : Matrix (x.row × R) A ℤ) (N : Matrix (x.row × R) B ℤ)
    (Q : Matrix A B ℤ) (h : M * Q = N) (c : ℝ) (hc : ∀ a b, g b ≤ c + f a) :
    C.probe i G L (x.panel B g N I K) ≤
      C.probe i G L (x.panel A f M I K) + ↑c := by
  rw [x.probe_panel, x.probe_panel]
  let Q' : Matrix B A K := .of fun b a => Q a b
  refine Format.cost_op _ (Format.isBox_atom _ _ _) (Format.isBox_atom _ _ _) (C.na i)
    (Format.isLocal_atom _ _ _ _ _ Q') ?_ ?_
  · exact fun b a => (int_free C i (Q a b)).trans (WithBot.coe_le_coe.mpr (sub_nonneg.mpr (hc a b)))
  · intro b t
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
    refine congrArg (L t.1) (funext fun r => ?_)
    rw [← h]
    change (↑((M * Q) (t.2,r) b) : K) = (∑ a : A, Q' b a • (fun r : R => (↑(M (t.2,r) a) : K))) r
    simp [mul_apply, Q', mul_comm]

@[implicit_reducible] def bare (I : Type*) (K : Type) [Field K] : Tile I K R :=
  x.panel (x.row * R.slot) 0 (1 : Matrix (x.row × R) (x.row × R) ℤ) I K

/-- Radius of column scores. -/
def margin (x : Park R) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |x.comb.score i|)

omit [Price.ScoreRules] in
theorem score_le_margin (i : x.comb.col) : |x.comb.score i| ≤ x.margin :=
  Finset.le_sup' (f := fun i => |x.comb.score i|) (Finset.mem_univ i)

theorem bare_upper :
    C.probe i G L (x.tile I K) ≤
      C.probe i G L (x.bare I K) + ↑x.margin :=
  x.recode C i G L (x.row * R.slot) x.comb.col 0 x.comb.score
    (1 : Matrix (x.row × R) (x.row × R) ℤ) x.comb.mat x.comb.mat
    (Matrix.one_mul _) _
    (fun _ b => by simpa using (le_abs_self _).trans (x.score_le_margin b))

theorem bare_lower :
    C.probe i G L (x.bare I K) ≤
      C.probe i G L (x.tile I K) + ↑x.margin :=
  x.recode C i G L x.comb.col (x.row * R.slot) x.comb.score 0
    x.comb.mat (1 : Matrix (x.row × R) (x.row × R) ℤ) x.comb.inv
    (@Comb.right _ _ _ x.comb (inferInstanceAs (DecidableEq (x.row × R)))) _
    (fun a _ => neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (x.score_le_margin a)))

omit [Price.ScoreRules] in
theorem bare_data (a b : x.row) (r t : R) :
    (x.bare I K).data i (a,b,t) r = (if a = b ∧ t = r then 1 else 0) := by
  change (↑((1 : Matrix (x.row × R) (x.row × R) ℤ) (a,r) (b,t)) : K) = _
  simp [Matrix.one_apply, eq_comm]

omit [Price.ScoreRules] in
theorem bare_match :
    let W := (Tile.wire I K R).pad (fun _ => Tile.tag x.H x.row)
    (W.fmt i).Match ((x.bare I K).fmt i) (W.data i) ((x.bare I K).data i) := by
  intro W
  refine Format.Emb.match_of (e := fun y => (y.1,y.1,y.2)) ⟨?_, fun _ => rfl⟩ ?_ ?_
  · intro s y z
    simp only [W, Tile.pad, Tile.wire, Tile.tag, bare, panel, Format.rel_mul,
      Format.rel_atom, Format.rel_shared, Finset.mem_insert, Finset.mem_singleton]
    rw [Prod.ext_iff, imp_and, or_imp, ← and_assoc]
    exact and_congr and_comm Iff.rfl
  · intro y
    funext r
    rw [x.bare_data]
    change _ = if (y.2 : R) = r then (1 : K) else 0
    exact if_congr (and_iff_right rfl) rfl rfl
  · rintro ⟨a,b,t⟩ h
    have he : a = b := by
      by_contra k
      refine h (funext fun r => ?_)
      rw [x.bare_data]
      exact ite_eq_right (fun h => k h.1)
    cases he
    exact ⟨(a,t),rfl⟩

variable [HeckeWeil.T.WidthRules]

theorem bare_cost :
    C.probe i G L (x.bare I K) = C.probe i G L (Tile.wire I K R) + ↑x.rent := by
  have := C.full i
  simp only [Canvas.probe_cost]
  rw [← Format.Match.cost_eq (C.price i) ((x.bare_match i).attach G
    (fun x z => L z x) (fun _ => map_zero _))]
  simp only [Tile.pad]
  rw [Format.cost_assoc]
  have tag : (Tile.tag x.H x.row).cost (C.price i) (fun _ => 1) = ↑x.rent := by
    rw [Tile.tag, Format.cost_shared_ones _ (C.na i), HeckeWeil.T.width_pair, dist_zero_left,
      LinearIsometry.norm_map, Real.norm_of_nonneg x.pos.le, rent]
  rw [← tag, add_comm, ← Format.cost_mul]
  simp only [one_mul]

theorem probe_upper :
    C.probe i G L (x.tile I K) ≤
      C.probe i G L (Tile.wire I K R) + ↑(x.rent + x.margin) := by
  rw [WithBot.coe_add, ← add_assoc, ← x.bare_cost]
  exact x.bare_upper C i G L

theorem probe_lower :
    C.probe i G L (Tile.wire I K R) ≤
      C.probe i G L (x.tile I K) + ↑(x.margin - x.rent) := by
  refine (WithBot.add_le_add_iff_right (z := ↑x.rent) WithBot.coe_ne_bot).mp ?_
  rw [← x.bare_cost, add_assoc, ← WithBot.coe_add, sub_add_cancel]
  exact x.bare_lower C i G L

variable {C} {p : Ink C D}

theorem upper (hp : p.Sound) :
    p.val (x.tile I K) ≤ ↑(p.fee R + Cost.real C.U (x.rent + x.margin)) := by
  rw [WithBot.coe_add, ← hp.val_wire]
  exact hp.test_le (fun _ => x.rent + x.margin) (Eventually.of_forall fun i G L => x.probe_upper C i G L)

theorem lower (hp : p.Sound) :
    ↑(p.fee R + Cost.real C.U (x.rent - x.margin)) ≤ p.val (x.tile I K) := by
  have h : p.val (Tile.wire I K R) ≤ p.val (x.tile I K) + ↑(Cost.real C.U (x.margin - x.rent)) :=
    hp.test_le _ (Eventually.of_forall fun i G L => x.probe_lower C i G L)
  rw [WithBot.coe_add, ← hp.val_wire]
  refine (add_le_add h le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, ← map_add, sub_add_sub_cancel, sub_self, map_zero,
    WithBot.coe_zero, add_zero]

/-- Park realizing the wire. -/
def flat (R : Rack D) : Park R where
  row := 1
  H := 1
  pos := one_pos
  comb := Comb.diag _ _ 0

omit [Price.ScoreRules] [HeckeWeil.T.WidthRules] in
theorem rent_flat : (flat R).rent = 0 := by
  change 1 * Real.log (Fintype.card Unit) = _
  simp

omit [Price.ScoreRules] [HeckeWeil.T.WidthRules] in
theorem margin_flat : (flat R).margin = 0 := by
  have h (i : (flat R).comb.col) : |(flat R).comb.score i| = 0 := abs_zero
  simp_rw [margin, h, Finset.sup'_const]

theorem flat_fee (hp : p.Sound) :
    p.val ((flat R).tile I K) = ↑(p.fee R) := by
  have h := (flat R).lower hp
  have k := (flat R).upper hp
  rw [rent_flat, margin_flat, sub_zero, map_zero, add_zero] at h
  rw [rent_flat, margin_flat, add_zero, map_zero, add_zero] at k
  exact k.antisymm h

omit [Price.ScoreRules] [HeckeWeil.T.WidthRules] in
theorem near (C : Canvas I K) : (x.tile I K).Near C.U :=
  Tile.Near.of_const_fmt _ _ _ (fun _ => rfl)

theorem valid (C : Canvas I K) : (x.voucher C).Valid (R.drag + x.margin) := by
  have h := C.orig_sound D
  refine ⟨x.near C, le_trans ?_ (x.lower h), (x.upper h).trans ?_⟩
  · rw [WithBot.coe_le_coe]
    refine le_trans ?_ (add_le_add (h.fee_lower R) le_rfl)
    simp only [voucher, ← map_sub, ← map_add, Cost.real_le_real]
    exact le_of_eq (by abel)
  · rw [WithBot.coe_le_coe]
    have hb := C.cash_wire_le R
    rw [h.val_wire, WithBot.coe_le_coe] at hb
    refine (add_le_add hb le_rfl).trans ?_
    simp only [voucher, ← map_add, Cost.real_le_real]
    exact le_of_eq (by abel)

/-- Any finite-fee price has finite park prices. -/
theorem real_val (hp : p.Sound) (hf : p.FiniteFee) :
    ∃ r : ℝ, p.val (x.tile I K) = ↑(Cost.real C.U r) := by
  obtain ⟨f,he⟩ := hf R
  have lo := x.lower hp
  have hi := x.upper hp
  rw [he, ← map_add] at lo hi
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp ((WithBot.bot_lt_coe _).trans_le lo).ne'
  rw [← hc, WithBot.coe_le_coe] at lo hi
  exact ⟨_, hc.symm.trans (congrArg _ (Cost.eq_real_of_bdd lo hi))⟩

end Park

namespace Pin

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Equivariance from identical factors at each repeated kind. -/
private theorem symmetry (t : ∀ k : D.kind, Tile I K (Rack.single k)) (k : J → D.kind)
    (i : I) (e : (Rack.pi (fun j => Rack.single (k j))).Aut) :
    let T := Tile.pi (fun j => t (k j))
    ∃ f : T.fmt i ≃ T.fmt i, (T.fmt i).Emb (T.fmt i) f ∧
      ∀ x r, T.data i (f x) (e.perm r) = T.data i x r := by
  let g : J ≃ J :=
    ⟨fun j => (e.pos ⟨j,()⟩).1, fun j => (e.pos.symm ⟨j,()⟩).1,
      fun j => congrArg Sigma.fst (e.pos.symm_apply_apply ⟨j,()⟩),
      fun j => congrArg Sigma.fst (e.pos.apply_symm_apply ⟨j,()⟩)⟩
  have localSym {p q : D.kind} (eq : q = p) :
      ∃ f : (t p).fmt i ≃ (t q).fmt i, ((t p).fmt i).Emb ((t q).fmt i) f ∧
        ∀ x r s, (⟨q,s⟩ : Σ k, D.alphabet k) = ⟨p,r⟩ →
          (t q).data i (f x) s = (t p).data i x r := by
    cases eq
    exact ⟨_,Format.emb_refl _,fun x r s h =>
      congrArg _ (eq_of_heq (Sigma.mk.inj h).2)⟩
  choose f he hd using fun j => localSym (show k (g j) = k j from e.kind_eq ⟨j,()⟩)
  simp only [Tile.pi]
  refine ⟨g.piCongr f, ⟨?_,?_⟩, ?_⟩
  · intro s x y
    rw [Format.rel_pi, Format.rel_pi, g.surjective.forall]
    exact forall_congr' fun j => by
      rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply, (he j).rel]
  · intro x
    rw [Format.score_pi, Format.score_pi, ← g.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Equiv.piCongr_apply_apply, (he j).score]
  · intro x r
    rw [← g.prod_comp]
    exact Finset.prod_congr rfl fun j _ => by
      rw [Equiv.piCongr_apply_apply]
      exact hd j _ _ _ (e.comm r ⟨j,()⟩)

private theorem absorb (U : Ultrafilter I) (T : Tile I K R) (a : ℝ)
    (support : ∀ i, (T.fmt i).supp ⊆ {0, wall a})
    (sym : ∀ i (e : R.Aut),
      ∃ f : T.fmt i ≃ T.fmt i, (T.fmt i).Emb (T.fmt i) f ∧
        ∀ x r, T.data i (f x) (e.perm r) = T.data i x r) :
    Tile.Match U (T.mark a) (T.pad (fun _ => Tile.tag a (Slot.of R.Aut))) := by
  refine Eventually.of_forall fun i => ?_
  choose f he hd using sym i
  let g : R.Aut × T.fmt i ≃ R.Aut × T.fmt i :=
    ⟨fun x => (x.1,f x.1 x.2), fun x => (x.1,(f x.1).symm x.2),
      fun x => Prod.ext rfl ((f x.1).symm_apply_apply x.2),
      fun x => Prod.ext rfl ((f x.1).apply_symm_apply x.2)⟩
  refine Format.Match.of_equiv g ?_ (fun x => congrArg (_ + ·) ((he x.1).score x.2)) ?_
  · rintro s ⟨e,x⟩ ⟨p,y⟩
    simp only [g, Tile.pad, Tile.tag, Tile.mark, Format.rel_mul, Format.rel_shared,
      Equiv.coe_fn_mk]
    by_cases hs : s ∈ (T.fmt i).supp
    · have h : s ∈ ({0, wall a} : Finset Arena2) := by simpa using support i hs
      rw [imp_iff_right h]
      by_cases eq : e = p
      · subst p
        rw [(he e).rel]
      simp only [eq, false_and]
    · have all (x y : T.fmt i) : (T.fmt i).rel s x y := by_contra fun h => hs ⟨_,_,h⟩
      simp only [all]
  · rintro ⟨e,x⟩
    funext r
    obtain ⟨r,rfl⟩ := (e : R.Aut).perm.surjective r
    change T.data i (f e x) _ = T.data i x _
    rw [Equiv.symm_apply_apply, hd]

variable [Price.ScoreRules] [HeckeWeil.T.WidthRules]

/-- Simultaneous offers on contact tensors at ordinary prices are legal. -/
theorem spot_admissible (C : Canvas I K) (seed : Family D) {a : ℝ} (ha : 0 < a)
    (k : J → D.kind) :
    (C.orig D).d a (Tile.pi fun j => (spot seed (k j) ha).tile I K) =
      ∑ j, (C.orig D).val ((spot seed (k j) ha).tile I K) := by
  let t (k : D.kind) := (spot seed k ha).tile I K
  let T := Tile.pi fun j => t (k j)
  have support (i : I) : (T.fmt i).supp ⊆ {0, wall a} := by
    simp only [T, t, Tile.pi, Park.tile, Park.fmt, Format.supp_pi, Format.supp_mul]
    exact Set.iUnion_subset fun j =>
      Set.union_subset ((Format.supp_atom _ _ _).trans
        (Set.singleton_subset_iff.mpr (Or.inr rfl)))
        ((Format.supp_atom _ _ _).trans (Set.singleton_subset_iff.mpr (Or.inl rfl)))
  have h := C.orig_sound D
  rw [← h.pi]
  change (C.orig D).d a T = _
  rw [Ink.d, h.match_eq (absorb C.U T a support (symmetry t k)),
    h.pad_tag T ha.le, add_assoc, ← WithBot.coe_add, ← map_add, add_neg_cancel,
    map_zero, WithBot.coe_zero, add_zero]

end Pin

/-! ## Canvas-independent original prices -/

namespace Backdrop

/-- Reference canvas over the rationals. -/
def base (P : Backdrop) : Canvas PUnit.{2} ℚ where
  U := pure PUnit.unit
  tariff _ := .cold ℚ
  na _ := not_false
  price _ := P

theorem tuned (P : Backdrop) : (base P).Tuned P := by
  intro F t
  simp
  change Cost.mkB _ (fun _ => P.score F.view F.score t) = _
  cases P.score F.view F.score t
  · exact Cost.mkB_bot_iff.mpr (Eventually.of_forall fun _ => rfl)
  rw [Cost.mkB_coe, Cost.mk_const, WithBot.map_coe]

def askPrice (P : Backdrop) (T : Tile Unit ℚ R) : WithBot ℝ :=
  ((T.fmt () * R.format).cost P) (fun x => T.data () x.1 x.2)

def constraint (P : Backdrop) (a : ℝ) (T : Tile Unit ℚ R) : WithBot ℝ :=
  askPrice P (T.mark a) + ↑(-(a * Real.log (Fintype.card R.Aut)))

/-- Real unmarked park price; value established by `park_value`. -/
def parkPrice (P : Backdrop) (x : Park R) : ℝ :=
  (askPrice P (x.tile Unit ℚ)).unbotD 0

end Backdrop

namespace Tile

@[implicit_reducible]
def liftQ (T : Tile Unit ℚ R) (I : Type*) (K : Type) [Field K] : Tile I K R where
  fmt _ := T.fmt ()
  data _ x r := T.data () x r

variable [CharZero K]

theorem liftQ_pi {J : Type} [Fintype J] [DecidableEq J]
    {r : J → Rack D} (T : ∀ j, Tile Unit ℚ (r j)) :
    (pi T).liftQ I K = pi (fun j => (T j).liftQ I K) := by
  unfold liftQ pi
  simp only [Rat.cast_prod]

omit [CharZero K] in
theorem liftQ_park (x : Park R) :
    (x.tile Unit ℚ).liftQ I K = x.tile I K := by
  unfold liftQ Park.tile
  simp

end Tile

namespace Canvas.Tuned

variable [CharZero K] {P : Backdrop}

theorem liftQ (h : C.Tuned P) (T : Tile Unit ℚ R) :
    (C.orig D).val (T.liftQ I K) = WithBot.map (Cost.real C.U) (P.askPrice T) :=
  h (T.fmt () * R.format) (fun x => T.data () x.1 x.2)

theorem d_liftQ (h : C.Tuned P) (T : Tile Unit ℚ R) (a : ℝ) :
    (C.orig D).d a (T.liftQ I K) = WithBot.map (Cost.real C.U) (P.constraint a T) := by
  rw [Ink.d, Backdrop.constraint, show (T.liftQ I K).mark a =
    (T.mark a).liftQ I K from rfl, h.liftQ]
  cases P.askPrice (T.mark a)
  · simp
  rw [← WithBot.coe_add, WithBot.map_coe, WithBot.map_coe, map_add, WithBot.coe_add]

theorem park_value [Price.ScoreRules] [HeckeWeil.T.WidthRules] (h : C.Tuned P) (x : Park R) :
    (C.orig D).val (x.tile I K) = ↑(Cost.real C.U (P.parkPrice x)) := by
  have eq := h.liftQ (x.tile Unit ℚ)
  rw [Tile.liftQ_park] at eq
  unfold Backdrop.parkPrice
  rw [eq]
  cases e : P.askPrice (x.tile Unit ℚ)
  · obtain ⟨_,he⟩ := x.real_val (C.orig_sound D) (C.orig_finite_fee D)
    rw [he, e, WithBot.map_bot] at eq
    exact (WithBot.coe_ne_bot eq).elim
  rfl

/-- The cap constraints on all parks are independent of the tuned canvas. -/
theorem bound_iff (h : C.Tuned P) (a : ℝ) {J : Type} [Fintype J] [DecidableEq J]
    {r : J → Rack D} (x : ∀ j, Park (r j)) (b : J → ℝ) :
    (C.orig D).d a (Tile.pi fun j => (x j).tile I K) ≤
        ∑ j, (↑(Cost.real C.U (b j)) : WithBot (Cost C.U)) ↔
      P.constraint a (Tile.pi fun j => (x j).tile Unit ℚ) ≤ ↑(∑ j, b j) := by
  have eq := h.d_liftQ (Tile.pi fun j => (x j).tile Unit ℚ) a
  simp only [Tile.liftQ_pi, Tile.liftQ_park] at eq
  rw [eq, ← WithBot.coe_sum, ← map_sum, ← WithBot.map_coe]
  exact WithBot.map_le_iff (Cost.real C.U) Cost.real_le_real

end Canvas.Tuned
end OAI.NumberTheory.BSD.C02

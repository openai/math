module

public import OAI.NumberTheory.BSD.C02.Mark.Motion
public import OAI.NumberTheory.BSD.C02.Mark.Sym

/-!
# Basic laws for ink

Via the testing principle, rules for matched tiles, faces, joint convexity,
movement, and local operators. Wire and tag prices.
-/

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.HeckeWeil.T (Price)
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

variable {I : Type*} {K : Type} [Field K] {D : Catalog Arena2} {R S : Rack D}

namespace Canvas

variable (C : Canvas I K)

theorem full (i : I) : (C.tariff i).Full :=
  (C.tariff i).full_of_nonarch (C.na i)

theorem score_cost (i : I) (F : Format Arena2) (t : F → K) :
    C.score i F t = F.cost (C.price i) t := rfl

theorem probe_cost (i : I) (G : Format Arena2)
    (L : G → (R → K) →ₗ[K] K) (T : Tile I K R) :
    C.probe i G L T = (T.fmt i * G).cost (C.price i)
      (fun x => L x.2 (T.data i x.1)) := rfl

end Canvas

namespace Cost

theorem mixB_self {H : Type*} [AddCommGroup H] [Module ℝ H] {a b : ℝ}
    (hab : a + b = 1) (x : WithBot H) :
    mixB a b x x = x := by
  cases x
  · exact mixB_left_bot ..
  rw [mixB_coe, ← add_smul, hab, one_smul]

end Cost

variable {C : Canvas I K} {p : Ink C D}

namespace Ink.Sound

variable (hp : p.Sound)
include hp

theorem test_le {T V : Tile I K R} (c : I → ℝ)
    (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T ≤ C.probe i G L V + ↑(c i)) :
    p.val T ≤ p.val V + ↑(Cost.mk C.U c) := by
  have h' := hp.test (T := T) (V := V) (W := V) (a := 1) (b := 0) zero_le_one le_rfl
    (add_zero _) c
  simp only [Cost.mixB_self (add_zero (1 : ℝ))] at h'
  exact h' h

theorem test_mono {T V : Tile I K R}
    (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T ≤ C.probe i G L V) :
    p.val T ≤ p.val V := by
  have h' := hp.test_le (T := T) (V := V) 0
  simpa using h' (by simpa using h)

theorem test_eq {T V : Tile I K R} (c : I → ℝ)
    (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T = C.probe i G L V + ↑(c i)) :
    p.val T = p.val V + ↑(Cost.mk C.U c) := by
  refine le_antisymm (hp.test_le c (h.mono fun _ e G L => (e G L).le)) ?_
  have k : p.val V ≤ p.val T + ↑(Cost.mk C.U (-c)) := hp.test_le _ <|
    h.mono fun i e G L => by
      rw [e, add_assoc, ← WithBot.coe_add, Pi.neg_apply, add_neg_cancel,
        WithBot.coe_zero, add_zero]
  refine (add_le_add k le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, map_neg, neg_add_cancel, WithBot.coe_zero, add_zero]

theorem wire_ne_bot (R : Rack D) : p.val (Tile.wire I K R) ≠ ⊥ := by
  intro h
  obtain ⟨i, hi⟩ := ((hp.eq_bot _).mp h).exists
  let r : R := Classical.ofNonempty
  have e := congrFun (congrFun hi r) r
  have h1 : (Tile.wire I K R).data i r r = 1 := ite_eq_left rfl
  exact one_ne_zero (h1.symm.trans e)

theorem val_wire (R : Rack D) : p.val (Tile.wire I K R) = ↑(p.fee R) := by
  have h := hp.wire_ne_bot R
  unfold fee
  cases e : p.val (Tile.wire I K R)
  · contradiction
  rfl

variable [Price.ScoreRules]

theorem matchLE_le {T V : Tile I K R}
    (h : ∀ᶠ i in C.U, (T.fmt i).MatchLE (V.fmt i) (T.data i) (V.data i)) :
    p.val T ≤ p.val V := by
  apply hp.test_mono
  filter_upwards [h] with i hi
  intro G L
  rw [Canvas.probe_cost, Canvas.probe_cost]
  have := C.full i
  exact (hi.attach G (fun x z => L z x) (fun _ => map_zero _)).cost_le _

theorem match_eq {T V : Tile I K R}
    (h : ∀ᶠ i in C.U, (T.fmt i).Match (V.fmt i) (T.data i) (V.data i)) :
    p.val T = p.val V :=
  le_antisymm (hp.matchLE_le (h.mono fun _ e => e.le))
    (hp.matchLE_le (h.mono fun _ e => e.symm.le))

theorem like {T : Tile I K R} {V : Tile I K S} (h : Tile.Like C.U T V) :
    p.val T = p.val V := by
  obtain ⟨e,h⟩ := h
  exact (hp.via T e).symm.trans (hp.match_eq h)

theorem via_match {T : Tile I K R} {V : Tile I K S} (e : R.Iso S)
    (h : Tile.Match C.U (T.via e) V) :
    p.val T = p.val V :=
  hp.like ⟨e,h⟩

theorem shift (T : Tile I K R) (s : I → ℝ) :
    p.val (T.shift s) = p.val T + ↑(Cost.mk C.U s) := by
  apply hp.test_eq s
  refine Eventually.of_forall fun i G L => ?_
  have := C.full i
  rw [Canvas.probe_cost, Canvas.probe_cost, ← Format.cost_shift]
  apply Format.Match.cost_eq
  refine Format.Match.of_equiv (Equiv.refl ((T.fmt i) × G)) (fun _ _ _ => Iff.rfl) ?_
    (fun _ => rfl)
  intro x
  exact add_right_comm _ _ _

theorem face (F : I → Format Arena2) (x y : ∀ i, F i → R → K)
    (h : ∀ᶠ i in C.U, ∃ w, (F i).view.Score w ∧
      (∀ z, x i z ≠ 0 → 0 ≤ w z) ∧ (∀ z, y i z = if w z = 0 then x i z else 0)) :
    p.val (R := R) ⟨F,y⟩ ≤ p.val (R := R) ⟨F,x⟩ := by
  apply hp.test_mono
  filter_upwards [h] with i hi
  intro G L
  obtain ⟨w, hw, h0, hy⟩ := hi
  have := C.full i
  have hs : ((F i)*G).view.Score (fun z => w z.1 + 0) := hw.prod (.const 0)
  simp only [add_zero] at hs
  rw [Canvas.probe_cost, Canvas.probe_cost]
  unfold Format.cost
  refine (C.price i).score_face ((F i)*G).sep ((F i)*G).valid hs ?_ ?_
  · intro z hz
    apply h0
    intro h
    exact hz ((congrArg (L z.2) h).trans (map_zero _))
  · intro z
    change L z.2 (y i z.1) = if w z.1 = 0 then L z.2 (x i z.1) else 0
    rw [hy]
    split
    · rfl
    exact map_zero _

theorem one : p.val (Tile.one I K D) = 0 := by
  rw [Tile.one, hp.ordinary]
  rw [← WithBot.coe_zero, ← map_zero (Cost.mk C.U), ← Cost.mkB_coe]
  refine Cost.mkB_congr (Eventually.of_forall fun i => ?_)
  have := C.full i
  exact Format.cost_unit (C.price i)

theorem pi {J : Type} [Fintype J] [DecidableEq J] {r : J → Rack D}
    (T : ∀ j, Tile I K (r j)) :
    p.val (Tile.pi T) = ∑ j, p.val (T j) := by
  rcases isEmpty_or_nonempty J with h | ⟨⟨a⟩⟩
  · rw [hp.like (Tile.like_pi_empty C.U T), hp.one]; simp
  rw [hp.like (Tile.like_pi_split C.U T a), hp.prod, pi (fun j : {j // j ≠ a} => T j),
    Fintype.sum_eq_add_sum_subtype_ne _ a]
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x := a) (· rfl)

theorem fee_via (e : R.Iso S) : p.fee R = p.fee S := by
  rw [← WithBot.coe_eq_coe, ← hp.val_wire, ← hp.val_wire]
  exact hp.like (Tile.like_wire C.U e)

theorem fee_one : p.fee (1 : Rack D) = 0 := by
  rw [← WithBot.coe_eq_coe, ← hp.val_wire, hp.like (Tile.like_wire_one C.U), hp.one,
    WithBot.coe_zero]

theorem fee_mul (R S : Rack D) : p.fee (R*S) = p.fee R + p.fee S := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    ← hp.val_wire, ← hp.val_wire, ← hp.val_wire,
    hp.like (Tile.like_wire_mul C.U ..), hp.prod]

theorem fee_pi {J : Type} [Fintype J] [DecidableEq J] (r : J → Rack D) :
    p.fee (Rack.pi r) = ∑ j, p.fee (r j) := by
  rcases isEmpty_or_nonempty J with h | ⟨⟨a⟩⟩
  · rw [hp.fee_via (.piEmpty r), hp.fee_one]; simp
  rw [hp.fee_via (.piSplitAt r a), hp.fee_mul,
    fee_pi (fun j : {j // j ≠ a} => r j), Fintype.sum_eq_add_sum_subtype_ne _ a]
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x := a) (· rfl)

end Ink.Sound

namespace Tile

@[implicit_reducible] def attach (T : Tile I K R) (F : I → Format Arena2)
    (x : ∀ i, F i → K) : Tile I K R where
  fmt i := F i * T.fmt i
  data i y r := x i y.1 * T.data i y.2 r

@[implicit_reducible] def pad (T : Tile I K R) (F : I → Format Arena2) : Tile I K R where
  fmt i := F i * T.fmt i
  data i y := T.data i y.2

theorem attach_ones (T : Tile I K R) (F : I → Format Arena2) :
    T.attach F (fun _ _ => 1) = T.pad F := by
  unfold attach pad
  simp only [one_mul]

end Tile

namespace Ink.Sound

variable (hp : p.Sound)
include hp

theorem attach (T : Tile I K R) (F : I → Format Arena2) (x : ∀ i, F i → K) :
    p.val (T.attach F x) =
      Cost.mkB C.U (fun i => C.score i (F i) (x i)) + p.val T := by
  rw [← hp.ordinary, ← hp.prod]
  exact hp.via ((Tile.ordinary D F x).prod T) (.leftUnit R)

theorem pad (T : Tile I K R) (F : I → Format Arena2) :
    p.val (T.pad F) =
      Cost.mkB C.U (fun i => C.score i (F i) (fun _ => 1)) + p.val T := by
  rw [← Tile.attach_ones, hp.attach]

theorem pad_tag [Price.ScoreRules] [HeckeWeil.T.WidthRules]
    (T : Tile I K R) {a : ℝ} (ha : 0 ≤ a) (A : Slot) :
    p.val (T.pad (fun _ => Tile.tag a A)) =
      p.val T + ↑(Cost.real C.U (a * Real.log (Fintype.card A))) := by
  rw [hp.pad, add_comm, ← Cost.mk_const, ← Cost.mkB_coe]
  refine congrArg (p.val T + ·) (Cost.mkB_congr (Eventually.of_forall fun i => ?_))
  dsimp only
  rw [Canvas.score_cost, Tile.tag, Format.cost_shared_ones _ (C.na i), HeckeWeil.T.width_pair]
  rw [dist_zero_left, LinearIsometry.norm_map, Real.norm_of_nonneg ha]

end Ink.Sound

namespace Ink.Sharp

variable [Price.ScoreRules] [HeckeWeil.T.WidthRules]

theorem mark {a : ℝ} (hp : p.Sharp a) (T : Tile I K R) :
    p.val (T.mark a) =
      p.val T + ↑(Cost.real C.U (a * Real.log (Fintype.card R.Aut))) := by
  let A := Slot.of R.Aut
  refine Eq.trans ?_ (hp.pad_tag T hp.pos.le A)
  refine hp.control (T.pad (fun _ => Tile.tag a A)) (fun _ y => y.1)
    (Eventually.of_forall fun i x y _ _ h => ?_)
  rcases h with h | h
  · exact h.1 (by simp)
  · exact h.1 (by simp)

theorem d_eq {a : ℝ} (hp : p.Sharp a) (T : Tile I K R) :
    p.d a T = p.val T := by
  rw [d, hp.mark, add_assoc, ← WithBot.coe_add, ← map_add,
    add_neg_cancel, map_zero, WithBot.coe_zero, add_zero]

end Ink.Sharp

namespace Ink.Sound

variable (hp : p.Sound)
include hp

theorem test_mix {T V W : Tile I K R} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T ≤
      Cost.mixB a b (C.probe i G L V) (C.probe i G L W)) :
    p.val T ≤ Cost.mixB a b (p.val V) (p.val W) := by
  simpa using hp.test (T := T) (V := V) (W := W) ha hb hab 0 (by simpa using h)

variable [Price.ScoreRules]

theorem move {E : I → Type} (F : ∀ i, Format (E i))
    (s t : ∀ i, E i → Arena2) (x : ∀ i, F i → R → K) :
    p.val (R := R) ⟨fun i => (F i).map (s i), x⟩ ≤
      p.val (R := R) ⟨fun i => (F i).map (t i), x⟩ +
        ↑(Cost.mk C.U (fun i => (F i).stride (s i) (t i))) := by
  refine hp.test_le _ (Eventually.of_forall fun i G L => ?_)
  have := C.full i
  exact Format.cost_move_mul (C.price i) (F i) (s i) (t i) G
    (fun y => L y.2 (x i y.1))

theorem joint {E : I → Type} (F : ∀ i, Format (E i)) {w v : ∀ i, F i → ℝ}
    (hw : ∀ i, (F i).view.Score (w i)) (hv : ∀ i, (F i).view.Score (v i))
    (s t : ∀ i, E i → Arena2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x : ∀ i, F i → R → K) :
    p.val (R := R) ⟨fun i =>
      ((F i).rescore (a • w i + b • v i) (((hw i).smul a).add ((hv i).smul b))).map
        (a • s i + b • t i), x⟩ ≤
    Cost.mixB a b
      (p.val (R := R) ⟨fun i => ((F i).rescore (w i) (hw i)).map (s i), x⟩)
      (p.val (R := R) ⟨fun i => ((F i).rescore (v i) (hv i)).map (t i), x⟩) := by
  refine hp.test_mix ha hb hab (Eventually.of_forall fun i G L => ?_)
  exact Format.cost_joint_mul (C.price i) (C.na i) (F i) (hw i) (hv i)
    (s i) (t i) ha hb hab G (fun y => L y.2 (x i y.1))

theorem move_atom (s t : I → Arena2) (A : I → Slot) (f : ∀ i, A i → ℝ)
    (F : I → Format Arena2) (x : ∀ i, A i × F i → R → K) :
    p.val (R := R) ⟨fun i => Format.atom (s i) (A i) (f i) * F i, x⟩ ≤
      p.val (R := R) ⟨fun i => Format.atom (t i) (A i) (f i) * F i, x⟩ +
        ↑(Cost.mk C.U (fun i => dist (s i) (t i) * Real.log (Fintype.card (A i)))) := by
  refine hp.test_le _ (Eventually.of_forall fun i G L => ?_)
  have := C.full i
  simp only [Canvas.probe_cost, Format.cost_assoc]
  exact Format.cost_move_atom ..

theorem op (F G H : I → Format Arena2)
    (x : ∀ i, F i × H i → R → K) (y : ∀ i, G i × H i → R → K)
    (b : I → ℝ)
    (h : ∀ᶠ i in C.U, (F i).IsBox ∧ (G i).IsBox ∧
      ∃ M : Matrix (G i) (F i) K,
        (F i).IsLocal (G i) M ∧ (F i).Bounds (G i) (C.tariff i).scalar M (b i) ∧
        ∀ a z, y i (a,z) = ∑ w, M a w • x i (w,z)) :
    p.val (R := R) ⟨fun i => G i * H i, y⟩ ≤
      p.val (R := R) ⟨fun i => F i * H i, x⟩ + ↑(Cost.mk C.U b) := by
  apply hp.test_le b
  filter_upwards [h] with i hi
  obtain ⟨hf,hg,M,hl,hb,hy⟩ := hi
  intro K' L
  have := C.full i
  simp only [Canvas.probe_cost, Format.cost_assoc]
  apply Format.cost_op (C.price i) hf hg (C.na i) hl hb
  intro a z
  simp only [hy, map_sum, map_smul, smul_eq_mul]

end Ink.Sound

namespace Canvas

variable (C) [Price.ScoreRules]

theorem cashAt_bot (T : Tile I K R) (i : I) :
    C.cashAt T i = ⊥ ↔ T.data i = 0 := by
  have := C.full i
  rw [cashAt, score_cost, Format.cost_bot]
  exact ⟨fun h => funext fun x => funext fun r => congrFun h (x,r),
    fun h => funext fun x => congrFun (congrFun h x.1) x.2⟩

theorem cashAt_prod (T : Tile I K R) (V : Tile I K S) (i : I) :
    C.cashAt (T.prod V) i = C.cashAt T i + C.cashAt V i := by
  have := C.full i
  simp only [cashAt, Tile.prod, score_cost]
  rw [← Format.cost_mul]
  apply Format.Match.cost_eq
  refine Format.Match.of_equiv (Equiv.prodProdProdComm (T.fmt i) (V.fmt i) R S)
    ?_ ?_ (fun _ => rfl)
  · intro s x y
    simp only [Format.rel_mul, Rack.mul_format_rel]
    exact and_and_and_comm
  · intro x
    simp only [Format.score_mul, Rack.format_score, add_zero]
    rfl

theorem cashAt_via (T : Tile I K R) (e : R.Iso S) (i : I) :
    C.cashAt (T.via e) i = C.cashAt T i := by
  have := C.full i
  simp only [cashAt, Tile.via, score_cost]
  exact Format.Match.cost_eq _
    (((Format.emb_refl (T.fmt i)).prodCongr e.symm.format_emb).match_equiv (fun _ => rfl))

theorem orig_sound (D : Catalog Arena2) : (C.orig D).Sound where
  eq_bot T := Cost.mkB_bot_iff.trans
    (eventually_congr (Eventually.of_forall fun i => C.cashAt_bot T i))
  ordinary F x := by
    refine Cost.mkB_congr (Eventually.of_forall fun i => ?_)
    have := C.full i
    simp only [cashAt, Tile.ordinary, score_cost]
    apply Format.Match.cost_eq
    refine Format.Match.of_equiv (Equiv.prodPUnit (F i)) ?_ ?_ (fun _ => rfl)
    · intro s x y
      rw [Format.rel_mul, and_iff_left (Rack.one_format_rel s x.2 y.2)]
      rfl
    · exact fun _ => (add_zero _).symm
  dom := fun _ => le_rfl
  prod T V :=
    (Cost.mkB_congr (Eventually.of_forall (C.cashAt_prod T V))).trans
      (Cost.mkB_add C.U _ _)
  via T e :=
    Cost.mkB_congr (Eventually.of_forall (C.cashAt_via T e))
  test {R T V W a b} _ _ _ c h := by
    simp only [orig]
    rw [← Cost.mkB_mixB, ← Cost.mkB_coe, ← Cost.mkB_add]
    exact Cost.mkB_mono (h.mono fun i hi => hi R.format (fun r => LinearMap.proj r))

end Canvas

theorem arena2_width_ball [HeckeWeil.T.WidthAPI] {s : Finset Arena2} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ x ∈ s, ‖x‖ ≤ B) :
    HeckeWeil.T.width s ≤ 10 * B := by
  let f (x : Arena2) : HeckeWeil.T.Site :=
    WithLp.toLp 2 (x.fst, EuclideanSpace.single 0 x.snd)
  have hf : Isometry f := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2 x]
    simp [f]
  rw [← HeckeWeil.T.width_isometry hf]
  apply HeckeWeil.T.width_ball hB
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  refine le_trans ?_ (h x hx)
  simp [WithLp.prod_norm_eq_of_L2, f]

/-! ## Interface for direct-sum pricing -/

@[implicit_reducible] def Tile.pow (T : Tile I K R) (n : ℕ) :
    Tile I K (Rack.pi (fun _ : Fin n => R)) :=
  Tile.pi fun _ => T

namespace Ink

theorem Sound.pow [Price.ScoreRules] (hp : p.Sound) (T : Tile I K R) (n : ℕ) :
    p.val (T.pow n) = n • p.val T := by
  simpa [Tile.pow] using hp.pi (fun _ : Fin n => T)

/-- Starting alternative for adding two marks. -/
def Start (p : Ink C D) (a : ℝ) : Prop :=
  p = C.orig D ∨ ∃ b, a ≤ b ∧ p.Sharp b

theorem Start.sound [Price.ScoreRules] {a : ℝ} (h : p.Start a) : p.Sound := by
  rcases h with rfl | ⟨_,_,hp⟩
  · exact C.orig_sound D
  · exact hp.toSound

/-- Ready for direct sum: all but one field of sharpness. -/
structure Ready (q : Ink C D) (a : ℝ) : Prop extends Sound q where
  pos : 0 < a
  control {R : Rack D} (T : Tile I K R) (e : ∀ i, T.fmt i → R.Aut)
      (h : ∀ᶠ i in C.U, ∀ x y, T.data i x ≠ 0 → T.data i y ≠ 0 →
        ((T.fmt i).rel 0 x y ∨ (T.fmt i).rel (wall a) x y) → e i x = e i y) :
    q.val (T.scramble e) = q.val T

def Witness (q p : Ink C D) (a : ℝ) : Prop :=
  ∀ {R : Rack D} (T : Tile I K R), T.Near C.U →
    ∀ c : Cost C.U, ↑c < q.val T →
      ∃ k : ℕ, 0 < k ∧ ∃ (S : Rack D) (V : Tile I K S),
        V.Near C.U ∧ q.val V ≠ ⊥ ∧
        ∀ m : ℕ, (k*m) • (c : WithBot (Cost C.U)) + m • q.val V ≤
          p.d a ((T.pow (k*m)).prod (V.pow m))

class WitnessAPI : Prop where
  direct [Price.ScoreRules] [HeckeWeil.T.WidthAPI]
      {I : Type 1} {K : Type} [Field K] {D : Catalog Arena2}
      {C : Canvas I K} {p q : Ink C D} {a : ℝ}
      (start : p.Start a) (ready : q.Ready a) (cover : q.Cover p a)
      (wit : q.Witness p a) :
    q.Sharp a

end Ink

end OAI.NumberTheory.BSD.C02

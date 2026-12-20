module

public import OAI.NumberTheory.BSD.C07.Horiz.Folio.API
public import OAI.NumberTheory.BSD.C07.Horiz.Wall
public import OAI.NumberTheory.BSD.AG.Deck.Arithmetic
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefined
public import OAI.NumberTheory.BSD.C07.Horiz.Translation
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
import OAI.NumberTheory.BSD.AG.Jet.Order
import OAI.NumberTheory.BSD.C07.Horiz.WallRow
import OAI.NumberTheory.BSD.C07.Horiz.BookAPI
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.C03.Lit.Cost

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.Horiz
open RankCircuits.EC Lit ShaFiniteness Filter
open scoped ComplexOrder Topology

-- Avoid costly searches via ℂ-scalar restriction
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

namespace Folio

open ShaFiniteness.Stage

variable {A : AC} [A.Tensor] (C : A.Coord ⊤)
variable {E : Geo} {i : Axis} {a b : ℚ}

section

lemma unary (hi : i.div = true) (a : ℚ) : Unary i (a • i.sq) a := ⟨hi, rfl⟩

/-! ## Operators -/

abbrev Op := ℕ+ → MarkVal →ₗ[Kalg] MarkVal

def mat (E : Geo) (i : Axis) (a b : ℚ) (f : Op) :
    (unarySpace a).Mat (unarySpace b) :=
  (Zbook E i a).opMat (Zbook E i b) (fun D => f D)

def Nice (E : Geo) (i : Axis) (a b : ℚ) (f : Op) (d : Budget ⊤) : Prop :=
  Page E {i} (b • i.sq) (fun D j => f D ((Zbook E i a).vec D j)) d

namespace Nice

variable [PageAPI] (hi : i.div = true)
variable {f g : Op} {d e : Budget ⊤}

include hi

lemma cost (hf : Nice E i a b f d) : (mat E i a b f).Cost d :=
  (Zbook_good E (unary hi b)).mat_cost hf

lemma good (hf : Nice E i a b f d) : (mat E i a b f).Good ⊤ :=
  ⟨rfl, d, hf.cost hi⟩

lemma comp (hf : Nice E i a b f d) (g : Op) (c : ℚ) :
    ∀ᶠ D in dlarge, mat E i b c g D * mat E i a b f D =
      mat E i a c (fun D => (g D).comp (f D)) D := by
  filter_upwards [(Zbook_good E (unary hi b)).basis, Page.mem hf] with D hb hv
  exact hb.opMat_mul_mat _ g (fun D j => f D ((Zbook E i a).vec D j)) hv

lemma left_inverse (hf : Nice E i a b f d) (hg : Nice E i b a g e)
    (h : ∀ᶠ D in dlarge, ∀ s ∈ sections E false (K D • (a • i.sq)), g D (f D s) = s) :
    C.map (mat E i b a g) ∘ₒ C.map (mat E i a b f) = (Z C a).fiber.id := by
  refine (C.map_mul (hg.good hi) (hf.good hi)).symm.trans ?_
  refine Eq.trans ?_ (C.map_one _)
  apply C.map_congr_dlarge ((hg.good hi).mul (hf.good hi))
  filter_upwards [hf.comp hi g a, h, (Zbook_good E (unary hi a)).basis] with D hc hh hb
  refine hc.trans (Eq.trans ?_ hb.mat_vec)
  exact Book.mat_congr _ fun j => hh _ (trunc_le (hb.mem j))

lemma iso (hf : Nice E i a a f 0) (hg : Nice E i a a g e)
    (h : ∀ᶠ D in dlarge, ∀ s ∈ sections E false (K D • (a • i.sq)), g D (f D s) = s) :
    ∃ e : Z C a ≅ᵦ Z C a, e.fiber.hom = C.map (mat E i a a f) := by
  have hl : Function.LeftInverse (C.map (mat E i a a g)) (C.map (mat E i a a f)) :=
    fun x => congrArg (· x) (hf.left_inverse C hi hg h)
  let e : (Z C a).fiber ≅ₒ (Z C a).fiber :=
    ⟨_, hl.injective, by
      refine Obj.Hom.range_eq_top.mp (HeckeWeil.AR.eq_of_len_eq le_top ?_)
      rw [← Obj.Hom.map_top, Obj.Hom.len_map_of_injective hl.injective]⟩
  have he : (Z C a).Integral (Z C a) e.hom := C.integral_map rfl (hf.cost hi)
  exact ⟨he.toIso le_rfl, by rw [he.toIso_fiber]⟩

end Nice

/-! ## Torsion shortening -/

lemma ok_short [TorsAPI] (E : Geo) (i : Axis) (hab : a ≤ b) (g : Dyad) :
    OK E ((b-a) • i.sq) (tors E i.color i.row g (b-a))
      (((b-a : ℚ) : ℝ) • logSlack (i.color.geo E)) :=
  ok_tors E i.agRow g.isOfFinAddOrder (sub_nonneg.mpr hab)

def short (E : Geo) (i : Axis) (a b : ℚ) (g : Dyad) : Op :=
  fun D => LinearMap.mul Kalg MarkVal (tors E i.color i.row g (b-a) D)

lemma shorten_eq (g : Dyad) :
    Zshorten C E i a b g = C.map (mat E i a b (short E i a b g)) := by
  rw [Zshorten, Zmul_def, Zmat_def]
  rfl

lemma nice_short [PageAPI] [TorsAPI] (E : Geo) (hi : i.div = true) (hab : a ≤ b) (g : Dyad) :
    Nice E i a b (short E i a b g) (((b-a : ℚ) : ℝ) • logSlack (i.color.geo E)) := by
  rw [← add_zero (((b-a : ℚ) : ℝ) • logSlack (i.color.geo E))]
  exact (Zbook_good E (unary hi a)).page.mul ((unary hi a).step (unary hi b))
    (ok_short E i hab g)

/-- An intertwining family of isomorphisms, for a change of labels. -/
def Intertwine (E : Geo) (i : Axis) (f : Dyad → Dyad) : Prop :=
  ∃ e : ∀ a : ℚ, Z C a ≅ᵦ Z C a, ∀ {a b : ℚ}, a ≤ b → ∀ g,
    (e b).fiber.hom ∘ₒ Zshorten C E i a b (f g) =
      Zshorten C E i a b g ∘ₒ (e a).fiber.hom

lemma intertwine [PageAPI] [TorsAPI] (hi : i.div = true)
    (f : Dyad → Dyad) (s t : ℚ → Op)
    (hs : ∀ a, Nice E i a a (s a) 0)
    (ht : ∀ a, Nice E i a a (t a) 0)
    (hl : ∀ a, ∀ᶠ D in dlarge, ∀ x ∈ sections E false (K D • (a • i.sq)),
      t a D (s a D x) = x)
    (h : ∀ a b, a ≤ b → ∀ g, ∀ᶠ D in dlarge,
      ∀ x ∈ sections E false (K D • (a • i.sq)),
      s b D (short E i a b (f g) D x) = short E i a b g D (s a D x)) :
    Intertwine C E i f := by
  choose e he using fun a => (hs a).iso C hi (ht a) (hl a)
  refine ⟨e, fun {a b} hab g => ?_⟩
  have hh := nice_short E hi hab (f g)
  rw [he a, he b, shorten_eq, shorten_eq]
  refine (C.map_mul ((hs b).good hi) (hh.good hi)).symm.trans ?_
  refine Eq.trans ?_ (C.map_mul ((nice_short E hi hab g).good hi) ((hs a).good hi))
  apply C.map_congr_dlarge (((hs b).good hi).mul (hh.good hi))
  filter_upwards [hh.comp hi (s b) b, (hs a).comp hi (short E i a b g) b,
    h a b hab g, (Zbook_good E (unary hi a)).basis] with D h₁ h₂ h₃ hb
  exact h₁.trans (Eq.trans (Book.mat_congr _ fun j =>
    h₃ _ (trunc_le (hb.mem j))) h₂.symm)

lemma short_apply (g : Dyad) (D : ℕ+) (s : MarkVal) :
    short E i a b g D s = tors E i.color i.row g (b-a) D * s := rfl

/-! ## Sign change -/

lemma intertwine_neg [PageAPI] [TorsAPI] [MarkAPI] (E : Geo) (hi : i.div = true) :
    Intertwine C E i (fun g => -g) := by
  let s (_ : ℚ) : Op := fun _ => (pullM (-projW {i})).toLinearMap
  have hs (a : ℚ) : Nice E i a a (s a) 0 :=
    (Zbook_good E (unary hi a)).page.pull (Changed.proj (unary hi a).valid).neg
  have hn : RatBlock (-projW {i}) := .neg .proj
  have hr : RatRow i.color i.row := (i.agRow (t := false)).toRatRow
  apply intertwine C hi _ s s hs hs
  · intro a
    exact Eventually.of_forall fun D x hx => by
      change pullM (-projW {i}) (pullM (-projW {i}) x) = _
      rw [pullM_pullM hn hn, neg_mul_neg, FMat.proj_mul_self]
      exact pullM_proj_of_mem_sections hx ((unary hi a).valid.good.2.smul _)
  · intro a b hab g
    filter_upwards [tors_neg E hr g.isOfFinAddOrder (sub_nonneg.mpr hab)]
      with D he x _
    rw [short_apply, short_apply]
    simp only [s, AlgHom.toLinearMap_apply]
    rw [map_mul, pullM_tors E _ _ hr hn, FMat.vecMul_neg,
      FMat.vecMul_proj (by rw [Axis.support_row])]
    exact congrArg (· * pullM _ x) he

/-! ## Deck translation -/

def point (i : Axis) (g : Dyad) : Axis → Pt :=
  Function.update 0 i (g : Pt)

lemma point_neg (i : Axis) (g : Dyad) :
    point i (-g) = -point i g := by
  funext j
  by_cases h : j = i <;> simp [point, h]

lemma point_tors (i : Axis) (g : Dyad) :
    ∀ᶠ n : ℕ in atTop, (2^n : ℕ) • point i g = 0 := by
  filter_upwards [g.eventually_mem_grid] with n hn
  funext j
  by_cases h : j = i
  · subst j
    simpa only [Pi.smul_apply, point, Function.update_self, Pi.zero_apply] using mem_grid.mp hn
  · simp [point, h]

def shift (E : Geo) (i : Axis) (P : Dyad) (a : ℚ) : Op :=
  fun D => deck E (K D • (a • i.sq)) (point i P)

lemma width (hi : i.div = true) (a : ℚ) (n : ℕ) :
    ∀ᶠ D in dlarge, DeckWidth (2^n) (K D • (a • i.sq)) := by
  let k := 2^n
  filter_upwards [((unary hi a).valid.smul ((k : ℚ)^2)⁻¹).ag_scaled] with D hw
  refine ⟨by positivity, _, hw.toRawWidth, ?_⟩
  rw [smul_comm ((2^n : ℕ)^2), smul_comm ((2^n : ℕ)^2),
      DeckWidth.recover (by positivity)]

lemma nice_shift [PageAPI] [DefinedOrdAPI] [DeckAPI] [DeckArithmeticAPI]
    (E : Geo) (hi : i.div = true) (P : Dyad) (a : ℚ) :
    Nice E i a a (shift E i P a) 0 := by
  obtain ⟨n, hn⟩ := (point_tors i P).exists
  have hw := width hi a n
  have h := (Zbook_good E (unary hi a)).page
  refine ⟨h.valid, h.grade, ?_, ?_, ?_⟩
  · filter_upwards [hw, h.mem] with D hd hv j
    by_cases hp : (a • i.sq).PD {i}
    · rw [trunc_pd hp]
      exact deck_mem hd hn _ _
    · rw [trunc_not_pd hp] at hv ⊢
      rw [(Submodule.mem_bot _).mp (hv j), map_zero]
      exact Submodule.zero_mem _
  · obtain ⟨F, hF, him, hd⟩ := h.defined
    obtain ⟨G, hG, hg⟩ := exists_defined (P.horiz_algebraic (i.color.geo E))
    refine ⟨F ⊔ G, inferInstance, (show F ≤ F ⊔ G from le_sup_left) him, ?_⟩
    filter_upwards [hw, hd] with D hd hv j
    apply DefinedOrd.deck' hd hn _ ((hv j).mono le_sup_left (le_alg _))
    intro l
    by_cases hl : l = i
    · subst l
      simpa only [point, Function.update_self] using Defined.mono le_sup_right hg
    · simp [point, hl]
  · obtain ⟨u, hu, hu'⟩ := h.bound
    refine ⟨u, hu, ?_⟩
    filter_upwards [hw, hu'] with D hd hv
    exact ⟨hv.1, fun w j => (supOrd_deck E hd hn w _).trans_le (hv.2 w j)⟩

lemma tors_deck [PMarkAPI] (E : Geo) (i : Axis) {r : ℚ} (hr : 0 ≤ r) (g : Dyad) :
    ∀ᶠ D in dlarge, tors E i.color i.row g r D =
      deck E (K D • (r • i.sq)) (point i (-g)) (markZ E i ^ powerNat r D) := by
  filter_upwards [power_width i.sq hr, eventually_pmarkPeriod_dvd g.isOfFinAddOrder hr]
    with D he hd
  rw [he]
  exact pmark_axis E i g.isOfFinAddOrder hd

lemma deck_tors [PMarkAPI] [DeckAPI] (E : Geo) (hi : i.div = true) {r : ℚ}
    (hr : 0 ≤ r) (g P : Dyad) :
    ∀ᶠ D in dlarge, deck E (K D • (r • i.sq)) (point i P)
      (tors E i.color i.row ↑(g + P) r D) = tors E i.color i.row g r D := by
  obtain ⟨n, hn, hm⟩ := ((point_tors i P).and (point_tors i (-(g+P)))).exists
  filter_upwards [tors_deck E i hr (g+P), tors_deck E i hr g, width hi r n]
    with D he hf hw
  have e : point i P + point i (-(g+P)) = point i (-g) := by
    funext j
    by_cases h : j = i <;> simp [point, h]
  rw [he, hf, ← deck_add hw hn hm, e]

lemma intertwine_shift [PageAPI] [DefinedOrdAPI] [DeckAPI] [DeckArithmeticAPI]
    [TorsAPI] [PMarkAPI] (E : Geo) (hi : i.div = true) (P : Dyad) :
    Intertwine C E i (fun g => g + P) := by
  obtain ⟨n, hn⟩ := (point_tors i P).exists
  apply intertwine C hi _ _ _ (nice_shift E hi P) (nice_shift E hi (-P))
  · intro a
    filter_upwards [width hi a n] with D hw x hx
    rw [shift, shift, point_neg]
    exact deck_neg_deck hw hn hx
  · intro a b hab g
    filter_upwards [deck_tors E hi (sub_nonneg.mpr hab) g P, width hi (b-a) n,
      width hi a n, (ok_short E i hab (g+P)).mem] with D he hv hw ht x hx
    have e : K D • (b • i.sq) = K D • ((b-a) • i.sq) + K D • (a • i.sq) := by
      rw [← smul_add, ← add_smul, sub_add_cancel]
    rw [short_apply, short_apply, shift, shift, e, deck_mul hv hw hn ht hx, he]

open AG in
lemma order_tors_shift [PMarkAPI] [DeckArithmeticAPI] (E : Geo) (hi : i.div = true)
    {r : ℚ} (hr : 0 ≤ r) (g : Dyad) :
    ∀ᶠ D in dlarge, unaryOrder (i.color.geo E) (powerNat r D) g
        (toS E i (powerNat r D) (tors E i.color i.row g r D)) =
      unaryOrder (i.color.geo E) (powerNat r D) 0
        (toS E i (powerNat r D) (markZ E i ^ powerNat r D)) := by
  obtain ⟨n, hn⟩ := (point_tors i (-g)).exists
  filter_upwards [tors_deck E i hr g, power_width i.sq hr, width hi r n]
    with D he hw hd
  rw [hw] at hd
  rw [he, hw, unaryOrder_toS_deck E i _ hd hn, point, Function.update_self,
    AddSubgroup.coe_neg, add_neg_cancel]

/-! ## Splitting the shortening at zero -/

def back (E : Geo) (i : Axis) (a b : ℚ) : Op :=
  fun D => AG.splitσ E i (powerNat a D) (powerNat ((b-a : ℚ) : ℝ) D)

lemma add_degree (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᶠ D in dlarge,
      powerNat b D = powerNat a D + powerNat ((b-a : ℚ) : ℝ) D := by
  simpa only [add_sub_cancel] using eventually_powerNat_add ha (sub_nonneg.mpr hab)

lemma allow_back (E : Geo) (hb : 0 ≤ b) :
    Allow (fun D w => E.slack w ^ (10 * powerNat b D))
      ((10 * (b : ℝ)) • logSlack E : Budget ⊤) := by
  apply Allow.of_exact
  filter_upwards [eventually_powerNat_cast hb] with D he w
  have he' : (powerNat b D : ℝ) = (b : ℝ) * K D := by exact_mod_cast he
  rw [Budget.smul_apply, logSlack_apply]
  apply le_of_eq
  rw [← Real.log_injOn_pos.eq_iff (pow_pos (zero_lt_one.trans_le (E.one_le_slack w)) _) (Real.exp_pos _),
    Real.log_exp, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, he']
  ring

variable [PageAPI] [AG.ToSAPI] [AG.ToSSupAPI] [AG.ToSDefinedAPI]

lemma nice_back (E : Geo) (hi : i.div = true) (ha : 0 < a) (hab : a ≤ b) :
    Nice E i b a (back E i a b) ((10 * (b : ℝ)) • logSlack (i.color.geo E)) := by
  have hb := ha.le.trans hab
  have h := (Zbook_good E (unary hi b)).page
  have wa := power_width i.sq ha.le
  have wb := power_width i.sq hb
  have add := add_degree ha.le hab
  refine ⟨(unary hi a).valid, h.grade, ?_, ?_, ?_⟩
  · filter_upwards [wa] with D ea j
    rw [trunc_pd ((unary hi a).pos ha).pd, ea]
    exact AG.splitσ_mem ..
  · obtain ⟨F, hF, him, hd⟩ := h.defined
    refine ⟨F, hF, him, ?_⟩
    filter_upwards [hd, wa, wb, add] with D hv ea eb e j
    rw [ea]
    rw [eb, e] at hv
    exact (hv j).splitσ
  · obtain ⟨u, hu, hu'⟩ := h.bound
    have hb' := (allow_back (i.color.geo E) hb).mul hu (hu'.mono fun _ hv => hv.1)
    rw [show ⇑(0 : Budget ⊤) = 0 from rfl, add_zero] at hb'
    refine ⟨_, hb', ?_⟩
    filter_upwards [hu', wa, wb, add] with D hv ea eb e
    rw [ea, e]
    rw [eb, e] at hv
    have hs (w : World) := zero_le_one.trans ((i.color.geo E).one_le_slack w)
    exact ⟨fun w => mul_nonneg (pow_nonneg (hs w) _) (hv.1 w), fun w j =>
      (AG.supOrd_splitσ ..).trans
        (mul_le_mul_of_nonneg_left (hv.2 w j) (pow_nonneg (hs w) _))⟩

variable [TorsAPI] [MarkAPI] [DefinedOrdAPI] [DeckAPI] [DeckArithmeticAPI] [PMarkAPI]

/-- Split at zero and conjugate. -/
lemma leftInverse (E : Geo) (hi : i.div = true) (ha : 0 < a) (hab : a ≤ b) (g : Dyad) :
    ∃ (k : (Z C b).fiber ⟶ₒ (Z C a).fiber) (d : Budget ⊤),
      (Z C b).Integral (C.tw d (Z C a)) k ∧
      (∀ p, (i.color.geo E).Good p → ∀ w : World, w.base = some p → d w = 0) ∧
      k ∘ₒ Zshorten C E i a b g = (Z C a).fiber.id := by
  let d := (10 * (b : ℝ)) • logSlack (i.color.geo E)
  let k : (Z C b).fiber ⟶ₒ (Z C a).fiber := C.map (mat E i b a (back E i a b))
  have hk := nice_back E hi ha hab
  have hk₀ : (Z C b).Integral (C.tw d (Z C a)) k := C.integral rfl (hk.cost hi)
  have hk₁ : k ∘ₒ Zshorten C E i a b 0 = (Z C a).fiber.id := by
    rw [shorten_eq]
    refine (nice_short E hi hab 0).left_inverse C hi hk ?_
    filter_upwards [power_width i.sq ha.le, tors_axis_origin E i (sub_nonneg.mpr hab)]
      with D ea e x hx
    rw [short_apply, AddSubgroup.coe_zero, e]
    rw [ea] at hx
    exact AG.splitσ_mul _ hx
  obtain ⟨e, he⟩ := intertwine_shift C E hi g
  refine ⟨(e a).fiber.symm.hom ∘ₒ k ∘ₒ (e b).fiber.hom, d, ?_, ?_, ?_⟩
  · have hx := (C.integral_tw_tw d _ _ _).mpr (e a).symm.hom.integral
    exact hx.comp (hk₀.comp (e b).hom.integral)
  · intro p hp w hw
    simp only [d, Budget.smul_apply, logSlack_good hp hw, mul_zero]
  · have hh := he hab 0
    simp only [zero_add] at hh
    change (e a).fiber.symm.hom ∘ₒ k ∘ₒ (e b).fiber.hom ∘ₒ Zshorten C E i a b g = _
    rw [hh]
    change (e a).fiber.symm.hom ∘ₒ (k ∘ₒ Zshorten C E i a b 0) ∘ₒ (e a).fiber.hom = _
    rw [hk₁]
    exact Obj.Hom.ext (e a).fiber.symm_apply_apply

end

open HeckeWeil.AR ShaFiniteness.Stage Obj OrderDual
open scoped HeckeWeil.AR.DualLen

/-! ## Vanishing on jets at the label -/

section

open RankCircuits AG

lemma sigma_order (E : Geo) (n : ℕ) :
    n ≤ unaryOrder E n 0 (sigmaS ^ n) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [pow_succ, unaryOrder_mul (Sects_sigmaS_pow ..) (Sects_sigmaS ..), Nat.cast_succ]
    refine add_le_add ih (Order.one_le_iff_ne_zero.mpr ?_)
    rw [Ne, unaryOrder_eq_zero (Sects_sigmaS ..), not_not]
    exact ite_eq_left rfl

variable [PMarkAPI] [DeckArithmeticAPI] [MarkAPI] [ToSAPI]
variable [JetMatAPI] [UnaryAPI] [TorsAPI]

lemma jet_times_short (hi : i.div = true) (ha : 0 < a) (hab : a ≤ b) {g : Dyad}
    {F : Amb} [NumberField F] (hg : (g : Pt) ∈ Defined (i.color.geo E) F) (p : Nat.Primes) :
    ∀ᶠ D in dlarge,
      jet (i.color.geo E) b F g p ((b : ℝ) - a) D *
        Zmat E i a b (tors E i.color i.row g (b-a)) D = 0 := by
  filter_upwards [add_degree ha.le hab, eventually_powerNat_pos (Rat.cast_pos.mpr ha),
    Zmat_expansion hi ha hab (ok_short E i hab g),
    order_tors_shift E hi (sub_nonneg.mpr hab) g] with D hdeg hp hex ho
  have hk : powerNat ((b-a : ℚ) : ℝ) D < powerNat b D :=
    hdeg.symm ▸ lt_add_of_pos_left _ hp
  have : NeZero (powerNat a D) := ⟨hp.ne'⟩
  have : NeZero (powerNat b D) := ⟨(Nat.zero_le _ |>.trans_lt hk).ne'⟩
  ext l j
  change Fin (powerNat a D) at j
  change Fin (powerNat (min ((b : ℝ) - a) b) D) at l
  have hl : l.val < powerNat ((b-a : ℚ) : ℝ) D := by
    rw [Rat.cast_sub]
    exact l.isLt.trans_le (powerNat_mono (min_le_left ..) D)
  refine ((jetMat_spec hg _ p).flag hk
    (fun k => Zmat E i a b (tors E i.color i.row g (b-a)) D k j)).mpr ?_
      ⟨l, hl.trans hk⟩ hl
  rw [hex, hdeg.trans (add_comm ..),
    unaryOrder_mul (toS_mem ..) (unaryBasis _ _ j).property,
    ho, (match_markZ_pow ..).eq]
  exact (sigma_order ..).trans le_self_add

lemma pkt_le [PktAPI] (E : Geo) (hi : i.div = true) (ha : 0 < a) (hab : a ≤ b) (g : Dyad) :
    pkt C (i.color.geo E) b g ((b : ℝ) - a) ≤ (Zshorten C E i a b g).dker := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hb := ha.trans_le hab
  obtain ⟨F, hF, hg⟩ := exists_defined (g.horiz_algebraic (i.color.geo E))
  have hj := jet_good hb hg p ((b : ℝ) - a)
  have hs : (Zmat E i a b (tors E i.color i.row g (b-a))).Good ⊤ :=
    ⟨rfl, _, Zmat_cost hi (ok_short E i hab g)⟩
  rw [pkt_eq C hb hg p, Zshorten, Zmul_def]
  apply Hom.range_le_ker.mpr
  refine (C.map_mul hj hs).symm.trans ?_
  exact (C.map_congr_dlarge (hj.mul hs) (g := 0) (jet_times_short hi ha hab hg p)).trans
    (C.map_zero rfl)

end

/-! ## Identifying the packet -/

variable [PktAPI]

lemma vol_Z_nonpos (ha : a ≤ 0) : (Z C a).fiber.vol = 0 :=
  (unarySpace_rank C _).trans (max_eq_right (Rat.cast_nonpos.mpr ha))

lemma vol_Z (ha : 0 < a) : (Z C a).fiber.vol = a := rank_Z C ha

lemma top_nonpos (ha : a ≤ 0) (x : (Z C a).fiber.DCut) : x = ⊤ := by
  refine eq_of_len_eq le_top (len_mono le_top |>.antisymm ?_)
  rw [DCut.len_top, vol_Z_nonpos C ha]
  exact x.len_nonneg

section

open AG

variable [PageAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]
variable [TorsAPI] [MarkAPI] [DefinedOrdAPI] [DeckAPI] [DeckArithmeticAPI] [PMarkAPI]

lemma leftInverse_all (E : Geo) (hi : i.div = true) (hab : a ≤ b) (g : Dyad) :
    ∃ (k : (Z C b).fiber ⟶ₒ (Z C a).fiber) (d : Budget ⊤),
      (Z C b).Integral (C.tw d (Z C a)) k ∧
      (∀ p, (i.color.geo E).Good p → ∀ w : World, w.base = some p → d w = 0) ∧
      k ∘ₒ Zshorten C E i a b g = (Z C a).fiber.id := by
  rcases lt_or_ge 0 a with ha | ha
  · exact leftInverse C E hi ha hab g
  · have := vol_eq_zero.mp (vol_Z_nonpos C ha)
    exact ⟨0, 0, .zero _ _, fun _ _ _ _ => rfl, Hom.ext fun _ => Subsingleton.elim ..⟩

variable [JetMatAPI] [UnaryAPI]

lemma dker_eq (E : Geo) (hi : i.div = true) (hab : a ≤ b) (g : Dyad) :
    (Zshorten C E i a b g).dker = pkt C (i.color.geo E) b g ((b : ℝ) - a) := by
  rcases le_or_gt b 0 with hb | hb
  · exact (top_nonpos C hb _).trans (top_nonpos C hb _).symm
  obtain ⟨k, _, _, _, hk⟩ := leftInverse_all C E hi hab g
  have hl : Function.LeftInverse k (Zshorten C E i a b g) := fun x => congrArg (· x) hk
  have he : len (Zshorten C E i a b g).dker = (b : ℝ) - (Z C a).fiber.vol := by
    rw [DCut.len_def, Hom.ofDual_dker, ← Hom.map_top,
      Hom.len_map_of_injective hl.injective, vol_Z C hb]
    rfl
  have hg := g.horiz_algebraic (i.color.geo E)
  rcases le_or_gt a 0 with ha | ha
  · rw [pkt_top C hb hg (le_sub_iff_add_le.mpr
      (add_le_of_nonpos_right (Rat.cast_nonpos.mpr ha)))]
    refine eq_of_len_eq le_top ?_
    rw [DCut.len_top, he, vol_Z_nonpos C ha, sub_zero, vol_Z C hb]
  · symm
    refine eq_of_len_eq (pkt_le C E hi ha hab g) ?_
    rw [pkt_len C hb hg, he, vol_Z C ha,
      min_eq_left (sub_le_self _ (Rat.cast_nonneg.mpr ha.le)),
      max_eq_left (sub_nonneg.mpr (Rat.cast_le.mpr hab))]

public lemma zshortAPI : ZshortAPI where
  dker_Zshorten C E _ hi _ _ hab := dker_eq C E hi hab
  Zshorten_leftInverse C E _ hi _ _ hab := leftInverse_all C E hi hab

end

/-! ## Translation of packets -/

variable [ZshortAPI]

lemma translate (hi : i.div = true) {f : Dyad → Dyad} (h : Intertwine C E i f) (b : ℚ) :
    ∃ e : Z C b ≅ᵦ Z C b, ∀ (g : Dyad) (r : ℝ),
      e.fiber.hom.dmap (pkt C (i.color.geo E) b g r) = pkt C (i.color.geo E) b (f g) r := by
  obtain ⟨e, he⟩ := h
  refine ⟨e b, fun g r => ?_⟩
  rcases le_or_gt b 0 with hb | hb
  · exact (top_nonpos C hb _).trans (top_nonpos C hb _).symm
  have hg := g.horiz_algebraic (i.color.geo E)
  have hf := (f g).horiz_algebraic (i.color.geo E)
  let X (s : ℝ) := (e b).fiber.hom.dmap (pkt C (i.color.geo E) b g s)
  let Y (s : ℝ) := pkt C (i.color.geo E) b (f g) s
  have step (a : ℚ) (hab : a ≤ b) : X ((b : ℝ) - a) ≤ Y ((b : ℝ) - a) := by
    unfold X Y
    rw [← dker_Zshorten C E hi hab, ← dker_Zshorten C E hi hab,
      ← Hom.dmap_eq_bot, ← Hom.comp_dmap, he hab, Hom.comp_dmap]
    rw [(Hom.dmap_eq_bot ..).mpr le_rfl, Hom.dmap_bot]
  have hx (s : ℝ) : len (X s) = max (min s b) 0 :=
    ((e b).fiber.len_dmap _).trans (pkt_len C hb hg s)
  apply eq_of_len_eq _ ((hx r).trans (pkt_len C hb hf r).symm)
  change X r ≤ Y r
  suffices X r ⊓ Y r = X r from inf_eq_left.mp this
  refine eq_of_len_eq inf_le_left ((len_mono inf_le_left).antisymm ?_)
  have hn := DCut.len_nonneg (X r ⊓ Y r)
  rw [hx]
  refine max_le ?_ hn
  by_contra! hs
  obtain ⟨q, hq, hmin⟩ := exists_rat_btwn hs
  obtain ⟨hr, hqb⟩ := le_min_iff.mp hmin.le
  have hp := hn.trans hq.le
  have hstep := step (b-q) (sub_le_self _ (Rat.cast_nonneg.mp hp))
  rw [Rat.cast_sub, sub_sub_cancel] at hstep
  have hle : X q ≤ X r ⊓ Y r := le_inf
    ((e b).fiber.hom.dmap_mono (pkt_mono C hb hg hr))
    (hstep.trans (pkt_mono C hb hf hr))
  exact hq.not_ge (by simpa only [hx, min_eq_left hqb, max_eq_left hp] using len_mono hle)

public lemma translation [PageAPI] [DefinedOrdAPI] [DeckAPI] [DeckArithmeticAPI]
    [TorsAPI] [PMarkAPI] [MarkAPI] : Translation where
  exists_shift C E w P :=
    translate C (i := ⟨.E, true, 0⟩) rfl (intertwine_shift C E rfl P) w
  exists_neg C E w :=
    translate C (i := ⟨.E, true, 0⟩) rfl (intertwine_neg C E rfl) w

end Folio
end OAI.NumberTheory.BSD.Horiz

module

public import OAI.NumberTheory.BSD.C08.Induce.API
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Scale.API
public import OAI.NumberTheory.BSD.C08.Scale.Gamma
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C08.Grade.AC
import OAI.NumberTheory.BSD.C08.Induce.Recovery
import OAI.NumberTheory.BSD.C08.Induce.PP
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Prob.Label.Basic
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C07.Profile.Price
import OAI.NumberTheory.BSD.C07.Profile.Null
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Induce.Ready
open AC
open scoped Gates

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup}
  {M : Masks x G} {R : Rot V G}

variable [Gates] [A.Ambient] [R.Rich]
  {C : A.Bundle} {Y : C.Cut}
  {B : Box} {K : SlotKey G} {P : Profile G}
  (d : Ready M R)
include d

-- Uniform hypotheses.
set_option linter.unusedSectionVars false

/-! ### Transposing Γ -/

omit d

/-- Intersect in two charts. -/
theorem two {I J K : A.G.Obj} (f : I ⟶ₒ K) (g : J ⟶ₒ K)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {a b : I.Cut} {b' : J.Cut} {c : K.Cut}
    (ha : f.map a = c) (hb : f.map b = g.map b') :
    len (a ⊓ b) = len (b' ⊓ g.comap c) := by
  rw [← Obj.Hom.len_map_of_injective hf, ← Obj.Hom.len_map_of_injective hg,
    Obj.Hom.map_inf_comap, ← ha, ← hb, ← Obj.Hom.map_inf_comap,
    Obj.Hom.comap_map_of_injective hf, inf_comm]

theorem swap {I J K : A.G.Obj}
    {a : (I ⊗ₒ J).Cut} {a' : (J ⊗ₒ I).Cut} (h : (I.braid J).hom.map a = a')
    (b : (J ⊗ₒ K).Cut) :
    len ((⊤ ⊗ₛ b) ⊓ (I.assoc J K).hom.map (a ⊗ₛ ⊤)) =
      len ((J.assoc I K).hom.map (a' ⊗ₛ ⊤) ⊓
        (J.id ⊗ₕ (I.braid K).hom).comap ((J.assoc K I).hom.map (b ⊗ₛ ⊤))) := by
  refine two ((J.assoc K I).hom ∘ₒ (I.braid (J ⊗ₒ K)).hom) _
    (fun _ _ e => (I.braid _).injective ((J.assoc _ _).injective e))
    (Obj.Hom.tens_injective (fun _ _ => id) (I.braid K).injective) ?_ ?_
  · rw [Obj.Hom.comp_map, Obj.map_braid_tens]
  · rw [Obj.Hom.comp_map, ← Obj.Hom.comp_map (I.braid _).hom, ← Obj.Hom.comp_map,
      Obj.hexagon, Obj.Hom.comp_map, Obj.Hom.comp_map, Obj.Hom.map_tens,
      Obj.Hom.id_map, h]

section

variable {T : Kernel A G} (g : T.Good R) (hy : R.Core C Y)
include g hy

theorem right_cyl (w : ℝ) {N : A.Bundle} (h : N.Neutral) :
    T.Γ R w (N ⊗ᵦ C) (⊤ ⊗ₛ Y) =
      ((T.tape w).fiber.id ⊗ₕ (N.fiber.braid C.fiber).hom).comap
        ((Obj.assoc _ _ _).hom.map (T.Γ R w C Y ⊗ₛ ⊤)) := by
  have e : (⊤ ⊗ₛ Y) = (N.braid C).hom.fiber.comap (Y ⊗ₛ ⊤) := by
    rw [← Obj.map_braid_tens (⊤ : N.Cut) Y]
    exact (Obj.Hom.comap_map_of_injective (N.fiber.braid C.fiber).injective _).symm
  rw [e, g.Γ_comap w _ (h.tens hy.neutral) (hy.tens (R.core_top h)), g.Γ_cyl w hy h]
  rfl

/-- A transpose identity for the two calls. -/
theorem transpose (hp : P.Lsc) (w v : ℝ) :
    (T.tape w ⊗ᵦ C).D.callOn (T.Γ R w C Y ⊓ (T.K w P ⊗ₛ ⊤)) (-v) =
      (T.tape v ⊗ᵦ C).D.callOn (T.K v (star P) ⊗ₛ Y) (-w) := by
  have i := g.core_K w P
  have j := g.core_K v (star P)
  have t := R.core_top hy.neutral
  have c := g.clear_Γ w hy
  have s := R.core_clear c
  apply mul_left_cancel₀ g.rho_pos.ne'
  rw [← g.len_Γ v (s.inf (i.tens t)), ← g.len_Γ w (j.tens hy),
    g.Γ_inf v s (i.tens t), g.Γ_clear v c, g.Γ_cyl v i hy.neutral,
    ← g.diag_eq_Γ g v w hp,
    Obj.Cut.tens_eq_inf (T.K v (star P)) Y,
    g.Γ_inf w (j.tens t) ((R.core_top (g.neutral v)).tens hy),
    g.Γ_cyl w j hy.neutral, ← g.diag_eq_Γ g w v hp.star,
    right_cyl g hy w (g.neutral v)]
  exact swap (T.diag_braid v T w P) _

end

/-! ### Lower bound on the evaluation price difference -/

variable (hy : R.Code C Y)
include d hy

theorem comparison (hr : 0 < x.rho) (hp : M.kernel.cost.Regular P)
    (w v : ℝ) (hv : 0 ≤ v) :
    (x.tape w ⊗ᵦ C).price (M.tapeLift R w C Y ⊓ (M.tapeKer w P ⊗ₛ ⊤)) -
        -v * (x.rho * (C.price Y - -(w - P.mass) * len Y)) ≤
      (x.tape v ⊗ᵦ C).D.callOn (M.tapeKer v (star P) ⊗ₛ Y) (-w) := by
  have g := d.masks.kernel hr
  have t : R.Code (x.tape w) (M.tapeKer w P) := ⟨g.good_K w hp, g.core_K w P⟩
  have u := (d.tape_clear hy w).good.inf (t.tens (R.code_top hy.neutral)).good
  have e := (x.tape w ⊗ᵦ C).D.le_callOn u le_rfl (-v)
  rw [d.masked hy] at e
  refine (le_trans ?_ e).trans_eq ?_
  · exact sub_le_sub_left (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_left (C.D.le_callOn hy.good le_rfl _) hr.le)
      (neg_nonpos.mpr hv)) _
  · rw [M.tapeLift_def]
    exact transpose g hy.core hp.lsc w v

theorem price_lower (hr : 0 < x.rho) (hp : M.kernel.cost.Regular P)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in atTop, len Y * (x.rho * (M.kernel.cost.price P + w * P.comass)) +
          C.price Y * (x.rho * P.comass) - ε ≤
      -(x.tape w ⊗ᵦ C).price (M.tapeLift R w C Y ⊓ (M.tapeKer w P ⊗ₛ ⊤)) := by
  -- Choose high test v approximating the fixed price.
  have g := d.masks.kernel hr
  have hs := g.cost_good.regular_star hp
  have t := (g.cost_good.tendsto_h_sub hs).const_mul (len Y * x.rho)
  simp only [Profile.comass_star, g.cost_good.price_star hp.lsc] at t
  obtain ⟨v, high, near⟩ := ((eventually_ge_atTop P.comass).and
    (t.eventually (le_mem_nhds (sub_lt_self _ (half_pos he))))).exists
  have hv := P.comass_nonneg.trans high
  -- Thus we know the length and price for reversed kernel Z.
  have hz : R.Code (x.tape v) (M.tapeKer v (star P)) :=
    ⟨g.good_K v hs, g.core_K v (star P)⟩
  have l : len (M.tapeKer v (star P)) = x.rho * (v - P.comass) := by
    rw [d.masks.len_tapeKer, Profile.mass_star, max_eq_left (sub_nonneg.mpr high)]
  have p : (x.tape v).price (M.tapeKer v (star P)) = -(x.rho * M.kernel.cost.h (star P) v) :=
    g.price_K v hs
  -- Widen w; use the call of Z ⊗ Y and the comparison.
  filter_upwards [(d.call_limit₀ (hz.tens hy)).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))] with w hw
  rw [Obj.Cut.len_tens, Bundle.price_tens _ _ hz.good hy.good, l, p] at hw
  cash only [near, hw, d.comparison hy hr hp w v hv]

theorem lower_box (B : Box) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in atTop, len Y * (x.slot B w).mass + C.price Y * (x.rho * B.M) - ε ≤
      (x.tape w ⊗ᵦ C).price (M.tapeLift R w C Y) -
        (x.tape w ⊗ᵦ C).price (M.tapeLift R w C Y ⊓ ((x.rten C).eval B w).fiber.ker) := by
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · refine .of_forall fun w => ?_
    rw [d.full.slot_mass_zero hr.symm, ← hr, zero_mul, mul_zero, mul_zero, add_zero]
    rw [d.tinyTape hr.symm w (M.tapeLift R w C Y ⊓ _) (M.tapeLift R w C Y), sub_self]
    exact sub_nonpos.mpr he.le
  have g := d.masks.price hr
  filter_upwards [d.price_lower hy hr (g.regular_box hr B) ε he] with w h
  rw [← g.slot_mass d.full, Box.comass_profile, ← d.evalKer C w le_rfl,
    d.masks.slot.slotKer_box, Obj.Cut.bot_tens, Obj.Hom.comap_bot] at h
  rwa [(d.tape_clear hy w).price_zero, zero_sub]

theorem recovery :
    Recovery V (x.rten C)
      (fun w => M.tapeLift R w C Y) (fun B => M.played R B C Y)
      (fun B w => M.hat R B w C Y)
      (fun B w => len Y * (x.slot B w).mass + C.price Y * (x.rho * B.M))
      (len Y * x.rho) where
  pre := d.auxPre hy
  nonneg := mul_nonneg (len_nonneg Y) x.rho_nonneg
  tape w := (d.tape_clear hy w).good
  image _ _ := rfl
  growing := d.growing hy
  envelope B := funext (fun w => M.hat_def R B w C Y)
  res h w := (d.res hy h w).le
  length B w := by
    rw [d.length hy, d.full.slot_rank, mul_assoc (len Y), mul_comm (len Y)]
  affine B a b := by
    rw [add_sub_add_right_eq_sub, ← mul_sub, d.full.slot_mass B a b]
    ring
  cost := d.lower_box hy

theorem hat_good (B : Box) (w : ℝ) :
    (x.slot B w ⊗ᵦ C).Good (M.hat R B w C Y) :=
  (d.recovery hy).good B w

theorem hat_lower (B : Box) (w : ℝ) :
    len Y * (x.slot B w).mass + C.price Y * (x.rho * B.M) ≤
      (x.slot B w ⊗ᵦ C).price (M.hat R B w C Y) :=
  (d.recovery hy).bound B w

/-! ### Blending -/

variable {w : ℝ} {U L : (x.slot B w).Cut}

/-- Admissible endpoints. -/
structure Adm (d : Ready M R) (hy : R.Code C Y) (U : (x.slot B w).Cut) : Prop where
  good : (x.slot B w).Good U
  preserves : (M.label B w).Preserves U
  bal : (Obj.rect _ _).Balanced (M.hat R B w C Y) (len Y) U

theorem adm_pin {S} (hl : d.Adm hy L) (hu : d.Adm hy U) (hs : d.Adm hy S) :
    d.Adm hy (pin L U S) := by
  have r : ∀ a, len (M.hat R B w C Y ⊓ (Obj.rect _ _).left a) ≤ len a * len Y :=
    d.rank_le hy B w
  exact ⟨hl.good.sup (hu.good.inf hs.good), hl.preserves.sup (hu.preserves.inf hs.preserves),
    hl.bal.sup r (hu.bal.inf r hs.bal)⟩

theorem admKer (p : P ≤ B.profile G) (g : M.SlotGood B P) (w : ℝ) :
    d.Adm hy (M.slotKer B w P) :=
  ⟨g w, d.masks.slot.preserves_slotKer B w P, d.balanced hy w p⟩

theorem adm_bot (B : Box) (w : ℝ) : d.Adm hy (⊥ : (x.slot B w).Cut) := by
  rw [← d.masks.slot.slotKer_box B w]
  exact d.admKer hy le_rfl (d.masks.cost.slotGood_box _) w

theorem adm_top (B : Box) (w : ℝ) : d.Adm hy (⊤ : (x.slot B w).Cut) := by
  rw [← d.masks.slot.slotKer_zero B w]
  exact d.admKer hy (fun z => (B.profile G).nonneg z) (d.masks.cost.slotGood_zero _) w

theorem blend (m : C.Retie) {ψ : Z G → ℝ} (hc : ContinuousOn ψ (closure (B.band.zone G)))
    (bound : ∀ z ∈ closure (B.band.zone G), m.bundle.deg (R.tr C Y z) ≤ ↑(ψ z))
    (hl : d.Adm hy L) (hu : d.Adm hy U) (le : L ≤ U) :
    let S := x.slot B w
    let T := S ⊗ᵦ m.bundle
    let F := (L ⊗ₛ ⊤) ⊔ (M.hat R B w C Y ⊓ (U ⊗ₛ ⊤))
    T.Good F → T.price F ≤ T.price (L ⊗ₛ ⊤) +
      (len Y * S.price U - len Y * S.price L) +
      (M.signal B w ψ U - M.signal B w ψ L) := by
  intro S T F
  let r := S.fiber.rect C.fiber
  let X := M.hat R B w C Y
  refine r.blend X (len Y) (d.Adm hy) T.Good (fun u => len Y * S.price u) (M.signal B w ψ)
    T.price (fun z => z ∈ closure (B.band.zone G)) (R.tr C Y) ψ (d.rank_le hy B w)
    (fun _ _ _ => d.adm_pin hy)
    (fun _ h => ⟨S.good_tens _ h.good m.bundle.good_top, h.bal⟩)
    (fun _ _ a b => ⟨a.inf b, a.sup b, T.price_super a b⟩)
    ?_ ?_ hl hu le
  · intro ε he
    obtain ⟨n, hn, fee⟩ := Bundle.grade_estimate S m.bundle (X := X) (h := len Y)
      (fun s => (d.rank_le hy B w s).trans_eq (mul_comm ..))
      (B.band.isBounded_zone G).isCompact_closure
      hy.core.continuous.continuousOn hc (fun z _ => hy.core.len_tr z)
      (fun z hz => m.bundle.deg_le_coe.mp (bound z hz)) he
    refine ⟨n, hn, fun z hz a b ha hb hab => ?_⟩
    rw [Rect.blendSlice, sup_comm, ← mul_sub, add_assoc, add_assoc,
      ← add_assoc (_ * (_ - _))]
    intro good
    exact sub_le_iff_le_add'.mp (fee z hz a b ha.good hb.good hab
      (ha.bal.trans (mul_comm ..)) (hb.bal.trans (mul_comm ..)) good)
  · intro ε δ he hd
    obtain ⟨s, hs, sig⟩ := d.masks.signal_pin hc he w
    obtain ⟨t, ht, l⟩ := d.meshLeak hy B w δ hd
    refine d.mesh B (lt_min hs ht) ?_
    intro P Q z step
    exact ⟨d.admKer hy step.hi step.goodQ w, d.admKer hy step.low step.goodP w,
      d.masks.slot.slotKer_anti B w step.le, z, step.zone, l (step.mono (min_le_right ..)),
      fun _ _ ha hb _ => sig (step.mono (min_le_left ..)) ha.preserves hb.preserves⟩

/-- Expected contribution of the induction up to one cut of the slot. -/
def due (_d : Ready M R) (_hy : R.Code C Y) (L : (x.slot B w).Cut) : ℝ :=
  len Y * (x.slot B w).price L + C.price Y * M.moment B w L

theorem due_bot (B : Box) (w : ℝ) : d.due hy (⊥ : (x.slot B w).Cut) = 0 := by
  rw [due, ← M.signal_freq_mul, M.signal_bot, Bundle.price_bot, mul_zero, add_zero]

theorem dueKer (p : P ≤ B.profile G) (w : ℝ) :
    d.due hy (⊤ : (x.slot B w).Cut) - d.due hy (M.slotKer B w P) =
      len Y * M.slotCost B w P + C.price Y * (x.rho * P.comass) := by
  have moment : M.moment B w ⊤ - M.moment B w (M.slotKer B w P) = x.rho * P.comass :=
    (d.masks.signal_slotKer Z.continuous_freq.continuousOn p w).trans (d.masks.rho_mul_comass P)
  rw [due, due, add_sub_add_comm, ← mul_sub, ← mul_sub, moment, Bundle.price_top]
  rfl

theorem due_top (B : Box) (w : ℝ) :
    d.due hy (⊤ : (x.slot B w).Cut) =
      len Y * (x.slot B w).mass + C.price Y * (x.rho * B.M) := by
  rw [← Box.comass_profile B G, ← d.masks.cost.slotCost_box, ← d.dueKer hy le_rfl w,
    d.masks.slot.slotKer_box, d.due_bot hy, sub_zero]

theorem step (hl : d.Adm hy L) (hu : d.Adm hy U) (le : L ≤ U) :
    (x.slot B w ⊗ᵦ C).price ((L ⊗ₛ ⊤) ⊔ (M.hat R B w C Y ⊓ (U ⊗ₛ ⊤))) ≤
      (x.slot B w ⊗ᵦ C).price (L ⊗ₛ ⊤) + (d.due hy U - d.due hy L) := by
  rw [due, due, add_sub_add_comm, ← M.signal_freq_mul, ← M.signal_freq_mul, ← add_assoc]
  exact d.blend hy ⟨C.obj, C.link, C.free⟩
    (Z.continuous_freq.mul continuous_const).continuousOn
    (fun z _ => C.deg_le_coe.mpr fun _ => (hy.core.price_tr z).le)
    hl hu le
    ((Bundle.good_tens _ _ hl.good C.good_top).sup
      ((d.hat_good hy B w).inf (Bundle.good_tens _ _ hu.good C.good_top)))

theorem upper (hu : d.Adm hy U) :
    (x.slot B w ⊗ᵦ C).price (M.hat R B w C Y ⊓ (U ⊗ₛ ⊤)) ≤ d.due hy U := by
  have h := d.step hy (d.adm_bot hy B w) hu bot_le
  rw [Obj.Cut.bot_tens, bot_sup_eq, Bundle.price_bot, d.due_bot, sub_zero, zero_add] at h
  exact h

theorem whole (B : Box) (w : ℝ) :
    (x.slot B w ⊗ᵦ C).price (M.hat R B w C Y) = d.due hy (⊤ : (x.slot B w).Cut) := by
  have h := d.upper hy (d.adm_top hy B w)
  rw [Obj.Cut.top_tens_top, inf_top_eq] at h
  exact h.antisymm ((d.due_top hy B w).trans_le (d.hat_lower hy B w))

/-- Both steps exact, splitting at U. -/
theorem exact_split (hu : d.Adm hy U) :
    (x.slot B w ⊗ᵦ C).price (M.hat R B w C Y ⊓ (U ⊗ₛ ⊤)) = d.due hy U ∧
    (x.slot B w ⊗ᵦ C).price (M.hat R B w C Y ⊔ (U ⊗ₛ ⊤)) =
      (x.slot B w ⊗ᵦ C).price (U ⊗ₛ ⊤) + (d.due hy (⊤ : (x.slot B w).Cut) - d.due hy U) := by
  have h := d.step hy hu (d.adm_top hy B w) le_top
  rw [Obj.Cut.top_tens_top, inf_top_eq, sup_comm] at h
  have i := Bundle.price_super _ (d.hat_good hy B w) (Bundle.good_tens _ _ hu.good C.good_top)
  rw [d.whole hy] at i
  constructor <;> cash only [h, i, d.upper hy hu]

/-! ### Measuring -/

theorem sound :
    Sound M R C (fun B w => M.hat R B w C Y) (len Y) where
  raw := d.masks.toRaw
  neutral := hy.neutral
  le := len_mono le_top
  length := d.length hy
  good := d.hat_good hy
  follows B p _ _ h := d.rad hy B p h
  res := d.res hy
  cross p _ _ _ hc := (d.recovery hy).cross p hc
    (fun B a => ((d.whole hy B a).trans (d.due_top hy B a)).le)
  narrow := d.narrow hy

theorem stable {J} (h : M.Stable B J) (w : ℝ) : d.Adm hy (J w) :=
  ⟨h.good w, h.preserves w, (d.rank_le hy B w (J w)).antisymm ((d.sound hy).lower h w)⟩

/-! ### Prices on bags -/

section

variable (k : M.BagGood B K)
include k

theorem bag_good (w : ℝ) :
    (M.bag B K w ⊗ᵦ C).Good (M.liftBag R B K w C Y) := by
  rw [← M.map_hat]
  exact (d.hat_good hy B w).map _

theorem pull (m : C.Retie)
    (g : (M.bag B K w ⊗ᵦ m.bundle).Good (M.liftBag R B K w C Y)) :
    let T := x.slot B w ⊗ᵦ m.bundle
    let J : T.Cut := M.slotKer B w (K.profile B) ⊗ₛ ⊤
    T.Good (M.hat R B w C Y ⊔ J) ∧
    T.price (M.hat R B w C Y ⊔ J) =
      T.price J + (M.bag B K w ⊗ᵦ m.bundle).price (M.liftBag R B K w C Y) := by
  let f := M.bagProj B K w ⊗ₕᵦ m.bundle.id
  have s : Function.Surjective f.obj := Obj.Hom.tens_surjective
    (M.bagProj_surjective B K w) (fun z => ⟨z, rfl⟩)
  have e : f.fiber.map (M.hat R B w C Y) = M.liftBag R B K w C Y := M.map_hat R B K w C Y
  intro T J
  have a : f.fiber.ker = J := d.bag_ker k m.bundle w
  rw [← a, sup_comm, ← Obj.Hom.comap_map, e]
  exact ⟨g.comap f, f.price_comap s g⟩

theorem due_bag (w : ℝ) :
    (M.bag B K w ⊗ᵦ C).price (M.liftBag R B K w C Y) =
      d.due hy (⊤ : (x.slot B w).Cut) - d.due hy (M.slotKer B w (K.profile B)) :=
  add_left_cancel ((d.pull hy k ⟨C.obj, C.link, C.free⟩ (d.bag_good hy k w)).2.symm.trans
    (d.exact_split hy (d.admKer hy k.le k.slotGood w)).2)

theorem bag_price (w : ℝ) :
    (M.bag B K w ⊗ᵦ C).price (M.liftBag R B K w C Y) =
      len Y * (M.bag B K w).mass + C.price Y * (x.rho * (K.profile B).comass) := by
  rw [d.due_bag hy k, d.dueKer hy k.le, (d.masks.bagLaw k).mass_eq]

theorem proj_sat (w : ℝ) :
    (M.bagProj B K w ⊗ₕᵦ C.id).obj.map ((x.slot B w ⊗ᵦ C).sat (M.hat R B w C Y)) =
      (M.bag B K w ⊗ᵦ C).sat (M.liftBag R B K w C Y) := by
  symm
  rw [← M.map_hat, Bundle.Hom.sat_map_iff _ (d.hat_good hy B w),
    M.map_hat, d.bag_ker k, d.whole hy, (d.exact_split hy (d.admKer hy k.le k.slotGood w)).1,
    d.due_bag hy k, add_sub_cancel]

theorem retie (m : C.Retie) (ψ : Z G → ℝ)
    (hc : ContinuousOn ψ (closure (B.band.zone G)))
    (bound : ∀ z ∈ closure (B.band.zone G), m.bundle.deg (R.tr C Y z) ≤ ↑(ψ z))
    (w : ℝ) :
    (M.bag B K w ⊗ᵦ m.bundle).deg (M.liftBag R B K w C Y) ≤
      ↑(len Y * (M.bag B K w).mass +
        x.rho * ∫ z, ψ z ∂(LayerLaw.haar G).project (K.profile B)) := by
  refine (Bundle.deg_le_coe _).mpr (fun g => ?_)
  have h := d.blend hy m hc bound (d.admKer hy k.le k.slotGood w)
    (d.adm_top hy B w) le_top
  dsimp only at h
  rw [Obj.Cut.top_tens_top, inf_top_eq, sup_comm, add_assoc, ← mul_sub, Bundle.price_top,
    d.masks.signal_slotKer hc k.le] at h
  obtain ⟨g', e⟩ := d.pull hy k m g
  specialize h g'
  rw [e] at h
  rw [(d.masks.bagLaw k).mass_eq]
  refine (le_of_add_le_add_left h).trans_eq ?_
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · rw [← hr, zero_mul, zero_mul]; rfl
  · rw [d.masks.haar hr]; rfl

end

/-! ### Assembly -/

omit hy

theorem bag (k : M.BagGood B K) : M.BagLiftLaw R B K where
  bag_rank := d.bag_rank k
  bag_mass := d.bag_mass k
  good hy := d.bag_good hy k
  length := d.bag_length k
  price hy := d.bag_price hy k
  retie hy := d.retie hy k
  rad := d.bag_rad k
  proj_sat hy := d.proj_sat hy k
  clear := d.bag_clear k
  mono := d.bag_mono k
  inf := d.bag_inf k
  sup := d.bag_sup k
  distance := d.bag_distance k
  map := d.bag_map k
  comap := d.bag_comap k
  prod := d.bag_prod k
  spectator hx _ h := d.bag_spectator k hx h

theorem result : M.InductionLaw R where
  bag k := d.bag k
  full B := d.bag (d.masks.bagGood_full B)
  good hy v := by
    rcases v with ⟨_ | B, w⟩
    · exact (d.tape_clear hy w).good
    · exact d.hat_good hy B w
  mono := d.mono
  natural := d.natural
  morphism hn hn' _ hf _ _ hy := d.morphism ⟨hn, hn'⟩ hf hy
  tape_clear := d.tape_clear
  tape_length := d.tape_length
  eval_length := d.eval_length
  tape_rad := d.tape_rad
  res hy := d.res hy
  cross hy := (d.sound hy).cross
  stable_length hy _ _ h w := (d.stable hy h w).bal
  stable_price hy _ _ h w := (d.exact_split hy (d.stable hy h w)).1

end OAI.NumberTheory.BSD.Induce.Ready

namespace OAI.NumberTheory.BSD.Induce

public theorem induce_proof [CoreAPI] [KernelCrossAPI] [MasksKernel]
    [Masks.GenericAPI] [Masks.InterpolationAPI]
    [GammaTheory] [GammaLaws] [DiagTheory] [ScaleAPI]
    [SharpAPI] [SlotAPI] [StableAPI] [BagAPI] : InduceAPI := by
  let : Gates := by constructor <;> infer_instance
  exact ⟨fun h f => Ready.result ⟨h, f⟩⟩

end OAI.NumberTheory.BSD.Induce

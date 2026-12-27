module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Rim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat Filter
open scoped ENNReal

section

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]

structure Price (X : C) (p : ℝ) : Prop where
  fin : elen X ≠ ∞
  amount : (elen X).toReal = p

attribute [local instance] Abelian.hasFiniteBiproducts

lemma Price.biproduct {I : Type*} [Fintype I] {X : I → C} {p : I → ℝ}
    (h : ∀ i, Price (X i) (p i)) : Price (⨁ X) (∑ i, p i) where
  fin := by rw [elen_biproduct, ENNReal.sum_ne_top]; exact fun i _ => (h i).fin
  amount := by
    rw [elen_biproduct, ENNReal.toReal_sum (fun i _ => (h i).fin)]
    exact Finset.sum_congr rfl (fun i _ => (h i).amount)

lemma Price.of_iso {X Y : C} {p} (h : Price X p) (e : X ≅ Y) :
    Price Y p where
  fin := by rw [← elen_iso e]; exact h.fin
  amount := by rw [← elen_iso e]; exact h.amount

lemma Price.pi {I : Type*} [Fintype I] {X : I → C} {p : I → ℝ}
    (h : ∀ i, Price (X i) (p i)) : Price (∏ᶜ X) (∑ i, p i) :=
  (Price.biproduct h).of_iso (Limits.biproduct.isoProduct _)

lemma Price.ses {X Y Z : C} {p} (h : Price Y p)
    {f : X ⟶ Y} {g : Y ⟶ Z} (ses : IsSES f g) :
    Price Z (p - (elen X).toReal) := by
  have e : elen Y = elen X + elen Z := elen_shortExact ses.shortExact
  obtain ⟨x, z⟩ := ENNReal.add_ne_top.mp (e ▸ h.fin)
  refine ⟨z, ?_⟩
  rw [← h.amount, e, ENNReal.toReal_add x z, add_sub_cancel_left]

lemma Price.cokernel {X Y : C} {p q} (x : Price X p) (y : Price Y q) (f : X ⟶ Y) :
    elen (cokernel f) ≠ ∞ ∧ q - p ≤ (elen (cokernel f)).toReal := by
  have e := erk_add_elen_cokernel f
  obtain ⟨a, b⟩ := ENNReal.add_ne_top.mp (e.symm ▸ y.fin)
  refine ⟨b, ?_⟩
  rw [← x.amount, ← y.amount, ← e, ENNReal.toReal_add a b, sub_le_iff_le_add',
    add_le_add_iff_right]
  exact ENNReal.toReal_mono x.fin (erk_le_elen_source f)

end

open FM in
private lemma cut {C : Type*} [Category* C] [Abelian C]
    {E X Y Z B : C} {g : E ⟶ X} {p : X ⟶ Y} {h : Z ⟶ X} {q : X ⟶ B}
    {s : Z ⟶ Y}
    (e : IsSES g p) (z : IsSES h q) (w : h ≫ p = s) (m : Mono s) :
    ∃ r : B ⟶ cokernel s, IsSES (g ≫ q) r := by
  have c : h ≫ p ≫ cokernel.π s = 0 := by rw [← Category.assoc, w, cokernel.condition]
  let r := z.desc _ c
  have qr : q ≫ r = _ := z.g_desc _ c
  have := e.epi
  have := z.epi
  refine ⟨r, ⟨?_, ?_⟩, ?_, epi_of_epi_fac qr⟩
  · rw [Category.assoc, qr, e.zero_assoc, zero_comp]
  · rw [exact_mk_iff]
    intro b hb
    obtain ⟨x, rfl⟩ := surjective_ap q b
    rw [← ap_comp, qr, ap_comp, cokernel_iff] at hb
    obtain ⟨u, hu⟩ := hb
    obtain ⟨a, ha⟩ := (exact_mk_iff g p e.zero).mp e.exact (x - ap h u)
      (by rw [map_sub, ← ap_comp, w, hu, sub_self])
    exact ⟨a, by rw [ap_comp, ha, map_sub, ← ap_comp, z.zero, ap_zero, sub_zero]⟩
  · apply Preadditive.mono_of_cancel_zero
    intro T a ha
    rw [← Category.assoc] at ha
    have := e.mono
    rw [← cancel_mono g, zero_comp, ← z.lift_f _ ha]
    have : z.lift _ ha = 0 := by
      rw [← cancel_mono s, zero_comp, ← w, z.lift_f_assoc, Category.assoc, e.zero, comp_zero]
    rw [this, zero_comp]

open P4 Wide

variable {C : Context} {S : Finset Nat.Primes}
  (D : Sheet C) (a : Wheel C (.glob S)) (M : FAb)

abbrev WS := D.wide a.val M
abbrev probe (t : SPlace ℚ S → ℝ) :=
  cokernel ((WS D a M).tailsY (Splaces ℚ S) t)
abbrev probeMap (t : SPlace ℚ S → ℝ) : (D.Y a).obj M ⟶ probe D a M t :=
  cokernel.π _

def ratio := harvest a.val / D.area a.val

lemma band_progress (v : Place ℚ) {d t} (h : d ≤ t) :
    Price (((WS D a M).band v).B d t)
      (D.charge M.obj * ratio D a * t - D.charge M.obj * ratio D a * d) where
  fin := D.finite_B _ _ _ _ a.valid
  amount := by
    rw [← mul_left_inj' (D.area_pos a.val).ne', WS, Sheet.rrB _ _ _ _ _ a.valid,
      max_eq_left (sub_nonneg.mpr h), ratio, ← mul_sub, mul_right_comm (_ * _) (t-d),
      mul_assoc (D.charge _), div_mul_cancel₀ _ (D.area_pos a.val).ne']
    unfold Sheet.charge
    ring

private lemma priceProbe_aux [Fintype (SPlace ℚ S)] {o}
    (ho : (WS D a M).High o) (hs : Supported (Splaces ℚ S) o)
    (t : SPlace ℚ S → ℝ) (h : depths (Splaces ℚ S) o ≤ t)
    (m : Mono ((WS D a M).tailsY (Splaces ℚ S) t)) :
    Price (probe D a M t) (D.charge M.obj * ratio D a * ∑ v, t v -
      D.charge M.obj * ratio D a * ∑ v : SPlace ℚ S, depths _ o v -
      (elen ((WS D a M).E o)).toReal) := by
  let X := WS D a M
  let d := depths (Splaces ℚ S) o
  let q : X.tails _ d ⟶ ∏ᶜ fun v => (X.band v.val).B (d v) (t v) :=
    Limits.Pi.map (fun v => (X.band v.val).jetπ (d v) (t v))
  have z : IsSES (X.tailsInc h) q :=
    Parts.isSES_of_π (.pi _) (.pi _) (.pi _) _ _
      _ _ (tailsInc_π _ _) (Limits.Pi.map_π _)
      (fun v => (Band.jet_shortExact (X.band v.val) (h v)).ses)
  obtain ⟨r, cutSes⟩ := cut (X.tails_high ho hs).ses z (X.tailsInc_Y h) m
  have k := (Price.pi (fun v => band_progress D a M v.val (h v))).ses cutSes
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using k

def park : Pole (Place ℚ) :=
  Finsupp.single (SPlace.arch S).val (max 1 (WS D a M).ceil)

lemma high : (WS D a M).High (park D a M) := by
  change _ ≤ deg _
  simp [park]

lemma supported : Supported (Splaces ℚ S) (park D a M) :=
  fun _ hw => Finsupp.single_eq_of_ne (fun e => hw (e.symm ▸ (SPlace.arch S).property))

lemma park_nonneg : 0 ≤ park D a M :=
  Finsupp.single_nonneg.mpr (by positivity)

def focus (v : SPlace ℚ S) (t : ℝ) :=
  depths (Splaces ℚ S) (park D a M - Finsupp.single v.val t)

lemma focus_eq (v) (t) (u) :
    focus D a M v t u =
      depths _ (park D a M) u + Finsupp.single v.val t u.val := by
  rw [focus, depths, depths, Finsupp.sub_apply, neg_sub, neg_add_eq_sub]

lemma focus_of_ne (v) (t) (u) (h : u ≠ v) :
    focus D a M v t u = depths _ (park D a M) u := by
  rw [focus_eq, Finsupp.single_eq_of_ne (Subtype.coe_injective.ne h), add_zero]

lemma focus_le (v) {t} (h : 0 ≤ t) (u) : focus D a M v t u ≤ t := by
  have nn : depths _ (park D a M) u ≤ 0 := neg_nonpos.mpr (park_nonneg D a M _)
  rcases eq_or_ne u v with rfl | n
  · rw [focus_eq, Finsupp.single_eq_same]; exact add_le_of_nonpos_left nn
  · rw [focus_of_ne _ _ _ _ _ _ n]; exact nn.trans h

lemma focus_growth (v) :
    ∃ b, ∀ᶠ t in atTop, Price (probe D a M (focus D a M v t))
      (D.charge M.obj * ratio D a * t - b) := by
  let := Fintype.ofFinite (SPlace ℚ S)
  let X := WS D a M
  let o := park D a M
  refine ⟨(elen (X.E o)).toReal, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (deg o - X.floor)] with t ht hl
  have mon : depths (Splaces ℚ S) o ≤ focus D a M v t := by
    intro u
    rw [focus_eq]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr ht u.val)
  have m : Mono (X.tailsY _ (focus D a M v t)) := X.tails_low
    (by change deg _ ≤ _; rw [deg_sub, deg_single]; exact sub_le_comm.mp hl)
    (fun w hw => by
      rw [Finsupp.sub_apply, supported _ _ _ _ hw,
        Finsupp.single_eq_of_ne (fun e : w = v.val => hw (e.symm ▸ v.property)), sub_self])
  have k := priceProbe_aux D a M (high D a M) (supported _ _ _) _ mon m
  simp_rw [focus_eq] at k
  rw [Finset.sum_add_distrib, Finset.sum_eq_single_of_mem v (Finset.mem_univ _)
    (fun u _ n => Finsupp.single_eq_of_ne (Subtype.coe_injective.ne n)),
    Finsupp.single_eq_same, mul_add, add_sub_cancel_left] at k
  exact k

def turnRate (S : Finset Nat.Primes) : ℝ := 2 * Nat.card (SPlace ℚ S)

lemma flat_growth :
    ∃ b, ∀ᶠ t in atTop, Price (probe D a M (fun _ => 2*t))
      (D.charge M.obj * (turnRate S * ratio D a) * t - b) := by
  let := Fintype.ofFinite (SPlace ℚ S)
  let X := WS D a M
  let o := park D a M
  have ge (d : SPlace ℚ S → ℝ) : ∀ᶠ t in atTop, d ≤ fun _ => 2*t :=
    eventually_all.mpr fun u => (eventually_ge_atTop (d u / 2)).mono fun _ h =>
      (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp h
  obtain ⟨d, hm⟩ := X.exists_mono_tailsY (Splaces ℚ S)
  refine ⟨D.charge M.obj * ratio D a * ∑ v : SPlace ℚ S, depths _ o v +
    (elen (X.E o)).toReal, ?_⟩
  filter_upwards [ge (depths _ o), ge d] with t ht dt
  have k := priceProbe_aux D a M (high D a M) (supported _ _ _) _ ht
    (X.mono_tailsY_of_le dt hm)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at k
  rw [turnRate, Nat.card_eq_fintype_card, sub_add_eq_sub_sub,
    show ∀ x y z : ℝ, x * (2 * y * z) * t = x * z * (y * (2 * t)) by intros; ring]
  exact k

abbrev tale (d : SPlace ℚ S → ℝ) := Parts.pi
  (fun v : SPlace ℚ S => ((WS D a M).band v.val).J (d v))

@[reassoc]
lemma tale_ι (d : SPlace ℚ S → ℝ) (v : SPlace ℚ S) :
    (tale D a M d).ι v ≫ (WS D a M).tailsY _ d =
      ((WS D a M).band v.val).jetι (d v) ≫ (D.quot a v).app M := by
  let X := WS D a M
  have e := (Parts.comm_ι_iff_comm_π (tale D a M d) (D.adelesParts a M) (X.tailsIn _ d)
    (fun u => (X.band u.val).jetι (d u))).mpr (tailsIn_π X _ d) v
  rw [← D.ι_quotient, ← Category.assoc, ← e, Category.assoc]; rfl

/-- Laurent input already covers the whole test from interval starting at depth 0. -/
abbrev Grip (v : SPlace ℚ S) {Q : Curr C} (p : (D.Y a).obj M ⟶ Q) :=
  Epi (((WS D a M).band v.val).jetι 0 ≫ (D.quot a v).app M ≫ p)

lemma probeMap_jet (t) (v : SPlace ℚ S) :
    ((WS D a M).band v.val).jetι (t v) ≫ (D.quot a v).app M ≫ probeMap D a M t = 0 := by
  rw [← tale_ι_assoc, probeMap, cokernel.condition, comp_zero]

lemma grip (v : SPlace ℚ S) (hv : v ≠ SPlace.arch S) (t) :
    Grip D a M v (probeMap D a M (focus D a M v t)) := by
  let d := depths (Splaces ℚ S) (park D a M)
  have : Epi ((WS D a M).tailsY _ d) :=
    ((WS D a M).tails_high (high ..) (supported _ _ _)).ses.epi
  have z : d v = 0 := by
    simp [d, depths, park, Finsupp.single_eq_of_ne (Subtype.coe_injective.ne hv)]
  unfold Grip
  rw [← z]
  apply Preadditive.epi_of_cancel_zero
  intro Z g h
  rw [← cancel_epi ((WS D a M).tailsY _ d ≫ probeMap D a M (focus D a M v t)), comp_zero]
  apply (tale D a M d).ι_ext
  intro u
  rw [Category.assoc, tale_ι_assoc, comp_zero]
  rcases eq_or_ne u v with e | n
  · subst u
    simpa only [Category.assoc] using h
  · have kill := probeMap_jet D a M (focus D a M v t) u
    rw [focus_of_ne _ _ _ _ _ _ n] at kill
    rw [← Category.assoc ((D.quot _ _).app M), ← Category.assoc, kill, zero_comp]

def Near (b : Spokes) : Prop :=
  ∀ i, b.Leaf i → -Real.log 2 < (b.spoke i).lo

private lemma cross_fee (w : Spoke) (h : -Real.log 2 < w.lo) (v) :
    ∀ᶠ t in atTop, t ≤ (w.shiftFee v).edge (2*t) := by
  have pos : 0 < Real.exp w.lo * 2 - 1 := by
    have := Real.exp_lt_exp.mpr h
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)] at this
    linarith
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop (w.overhead v / (Real.exp w.lo * 2 - 1))] with t ht z
  rw [Toll.edge, ← neg_le_neg_iff, neg_neg]
  refine (w.shiftFee_nonpos_le v (neg_nonpos.mpr (by positivity))).trans ?_
  linarith only [(div_le_iff₀ pos).mp z]

lemma probe_cross {a b : Wheel C (.glob S)} (u : SPlace ℚ S) (h : a ≤ b) (near : Near b.val) :
    ∀ᶠ t in atTop, ∃ r,
      (moveY (le_refl D) h).app M ≫ probeMap D b M (focus D b M u t) =
        probeMap D a M (fun _ => 2*t) ≫ r := by
  let m := D.shift D a.val b.val M
  have pass := Pass.ofWheel (le_refl D) h
  have allow : ∀ᶠ t in atTop, m.AllowsTails (fun _ => 2*t) (focus D b M u t) := by
    refine eventually_all.mpr fun v => ?_
    have bound : ∀ᶠ t in atTop, t ≤ (a.val.shiftFee b.val v.val).edge (2*t) := by
      by_cases e : a.val.root = b.val.root
      · filter_upwards [eventually_ge_atTop 0] with t ht
        simpa [Stars.Aster.shiftFee_same e] using (show t ≤ 2*t by linarith)
      rw [Stars.Aster.shiftFee_move e]
      exact cross_fee _ (near _ ⟨h.1 a.val.root_mem, e⟩) _
    filter_upwards [eventually_ge_atTop 0, bound] with t ht bt
    exact (pass.fits M v.val).allows ((focus_le D b M u ht v).trans bt)
  filter_upwards [allow] with t allow
  refine ⟨cokernel.desc _ _ ?_, (cokernel.π_desc ..).symm⟩
  change _ ≫ m.mapY ((pass.integral M).mono (Set.empty_subset (Splaces ℚ S))) ≫ _ = _
  rw [← Category.assoc, Hom.tailsY_mapY _ _ allow, Category.assoc,
    probeMap, cokernel.condition, comp_zero]

private lemma slope_gap {I : Type*} [Fintype I] {x : ℝ} {y : I → ℝ} (gap : ∑ i, y i < x)
    (b : ℝ) (c : I → ℝ) (R : ℝ) :
    ∀ᶠ t in atTop, R < (x * t - b) - ∑ i, (y i * t - c i) := by
  filter_upwards [eventually_gt_atTop ((R + b - ∑ i, c i)/(x - ∑ i, y i))] with t h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith only [(div_lt_iff₀ (sub_pos.mpr gap)).mp h]

/-- Reads only finite-depth Laurent values. -/
def Reads {Q : Curr C} (p : (D.Y a).obj M ⟶ Q) : Prop :=
  ∃ t, ∀ v : SPlace ℚ S,
    ((WS D a M).band v.val).jetι t ≫ (D.quot a v).app M ≫ p = 0


variable {J : Finset ℝ} {m : Canvas J}

attribute [local instance] Abelian.hasFiniteBiproducts
local instance facetFintype : Fintype (Facet J) := Fintype.ofFinite _

structure Windfall (w : Fits m (.glob S) C.model.axes) (v : SPlace ℚ S) : Prop where
  neq : v ≠ SPlace.arch S
  near : Near m.heart
  gap : ∑ s, turnRate S * ratio D (w.moon s) < ratio D w.sun

lemma Windfall.probe {w : Fits m (.glob S) C.model.axes} {v}
    (h : Windfall D w v) [Nontrivial M.obj] (R : ℝ) :
    ∃ (Q : Curr C) (p : (D.Y w.sun).obj M ⟶ Q),
      Epi p ∧ Reads D w.sun M p ∧ Grip D w.sun M v p ∧
      elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
      ∀ s, (moveY (le_refl D) (w.le s)).app M ≫ p = 0 := by
  have gap : ∑ s, D.charge M.obj * (turnRate S * ratio D (w.moon s)) <
      D.charge M.obj * ratio D w.sun := by
    rw [← Finset.mul_sum]; exact mul_lt_mul_of_pos_left h.gap (D.charge_pos _)
  obtain ⟨b, ba⟩ := focus_growth D w.sun M v
  choose c cf using fun s => flat_growth D (w.moon s) M
  obtain ⟨t, ht, hba, hcf, bound, cross⟩ := ((eventually_ge_atTop 0).and
    (ba.and ((eventually_all.mpr cf).and ((slope_gap gap b c R).and
      (eventually_all.mpr fun s => probe_cross D M v (w.le s) h.near))))).exists
  choose f hf using cross
  let g := biproduct.desc f
  obtain ⟨fin, enough⟩ := (Price.biproduct hcf).cokernel hba g
  refine ⟨_, probeMap D w.sun M (focus D w.sun M v t) ≫ cokernel.π g, inferInstance,
    ⟨t, ?_⟩, ?_, fin, bound.trans_le enough, ?_⟩
  · intro u
    rw [← Band.jetInc_ι _ (focus_le D w.sun M v ht u), Category.assoc,
      ← Category.assoc ((D.quot _ _).app M),
      ← Category.assoc (Band.jetι _ _), probeMap_jet, zero_comp, comp_zero]
  · unfold Grip
    have e := grip D w.sun M v h.neq t
    unfold Grip at e
    rw [← Category.assoc ((D.quot _ _).app M), ← Category.assoc]
    infer_instance
  · intro i
    rw [← Category.assoc, hf i, ← biproduct.ι_desc f i, Category.assoc, Category.assoc]
    rw [cokernel.condition, comp_zero, comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

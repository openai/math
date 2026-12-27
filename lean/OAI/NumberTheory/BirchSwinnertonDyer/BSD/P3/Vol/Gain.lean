module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {U V : P.C} {X Y : P.RAb}

/-! ### Some extended real arithmetic -/

/-- A finite extended real. -/
def EFin (x : EReal) : Prop := x ≠ ⊥ ∧ x ≠ ⊤

namespace EFin

variable {x y z : EReal}

theorem real (hx : EFin x) : (x.toReal : EReal) = x := EReal.coe_toReal hx.2 hx.1
@[simp] theorem coe (a : ℝ) : EFin a := by simp [EFin]
@[simp] theorem enn {a : ℝ≥0∞} : EFin a ↔ a ≠ ⊤ := by simp [EFin]

@[simp] theorem plus : EFin (x + y) ↔ EFin x ∧ EFin y := by
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨xl, yl⟩ := EReal.add_ne_bot_iff.mp hl
    obtain ⟨xr, yr⟩ := (EReal.add_ne_top_iff_ne_top₂ xl yl).mp hr
    exact ⟨⟨xl, xr⟩, yl, yr⟩
  · rintro ⟨⟨xl,xr⟩,yl,yr⟩
    exact ⟨EReal.add_ne_bot_iff.mpr ⟨xl,yl⟩, EReal.add_ne_top xr yr⟩

theorem add (hx : EFin x) (hy : EFin y) : EFin (x+y) := plus.mpr ⟨hx,hy⟩

theorem add_real (hx : EFin x) (hy : EFin y) :
    (x+y).toReal = x.toReal + y.toReal :=
  EReal.toReal_add hx.2 hx.1 hy.2 hy.1

theorem cancel (hx : EFin x) : AddLECancellable x := by
  rw [← hx.real]; exact EReal.addLECancellable_coe _

theorem add_le (hx : EFin x) : x + y ≤ x + z ↔ y ≤ z := hx.cancel.add_le_add_iff_left
theorem le_add (hx : EFin x) : y + x ≤ z + x ↔ y ≤ z := hx.cancel.add_le_add_iff_right

theorem add_eq (hx : EFin x) : x + y = x + z ↔ y = z := by simp [le_antisymm_iff, hx.add_le]
theorem eq_add (hx : EFin x) : y + x = z + x ↔ y = z := by simp [le_antisymm_iff, hx.le_add]

@[simp] theorem zero : EFin 0 := by simpa using coe 0

theorem tendsto_add {ι : Type*} {l : Filter ι} {f g : ι → EReal} (hx : EFin x)
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + g i) l (𝓝 (x+y)) :=
  (EReal.continuousAt_add (.inl hx.2) (.inl hx.1)).tendsto.comp (hf.prodMk_nhds hg)

theorem add_iInf {ι : Sort*} (hx : EFin x) (f : ι → EReal) :
    x + (⨅ i, f i) = ⨅ i, x + f i := by
  rw [← hx.real, add_comm, iInf_add_real]; exact iInf_congr fun _ => add_comm ..

end EFin

theorem e_iSup_add {ι : Sort*} (f : ι → EReal) (a : EReal) :
    (⨆ i, f i) + a = ⨆ i, f i + a := by
  refine le_antisymm (EReal.add_le_of_forall_lt ?_)
    (iSup_le fun i => add_le_add (le_iSup f i) le_rfl)
  intro x hx y hy
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hx
  exact le_iSup_of_le i (add_le_add hi.le hy.le)

theorem e_add_iSup {ι : Sort*} (a : EReal) (f : ι → EReal) :
    a + (⨆ i, f i) = ⨆ i, a + f i := by
  rw [add_comm, e_iSup_add]; exact iSup_congr fun _ => add_comm ..

theorem e_le_of_pos {x y : EReal} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε) : x ≤ y := by
  have ht : Tendsto (fun t : ℝ => (t : EReal)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_coe_real_ereal.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ _ from nhdsWithin_le_nhds)
  rw [← zero_add y]
  apply ge_of_tendsto (EFin.zero.tendsto_add ht tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [add_comm]; exact h ε hε

theorem e_ofReal {x : ℝ} (hx : 0 ≤ x) : (ENNReal.ofReal x : EReal) = x :=
  by rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

/-- Passing a finite cost bound from all witnesses. -/
theorem e_le_cost_add {p : ∀ {V}, (V ⟶ U) → Prop} {x y : EReal} (hp : cost p ≠ ⊤)
    (h : ∀ ⦃V⦄ (a : V ⟶ U), p a → P.loss a ≠ ⊤ → x ≤ (P.loss a : EReal) + y) :
    x ≤ (cost p : EReal) + y := by
  refine e_le_of_pos fun ε hε => ?_
  have hu : cost p < cost p + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hp (by positivity)
  obtain ⟨V, a, ha, he⟩ := get_of_cost_lt hu
  rw [add_right_comm, ← e_ofReal hε.le, ← EReal.coe_ennreal_add]
  exact (h a ha (he.trans_le le_top).ne).trans
    (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr he.le) le_rfl)

theorem e_h_add_le {A D : X.Part} {a b : EReal}
    (H : ∀ ⦃U⦄ ⦃x : X U⦄, A x → (D.cost x : EReal) + a ≤ b) :
    (h A D : EReal) + a ≤ b := by
  have : Nonempty (Σ U : P.C, {x : X U // A x}) := ⟨P.k.term, 0, A.zero⟩
  rw [h_eq_iSup, Monotone.map_ciSup_of_continuousAt
    continuous_coe_ennreal_ereal.continuousAt EReal.coe_ennreal_strictMono.monotone, e_iSup_add]
  exact iSup_le fun z => H z.2.property

/-! ### Abstract section gains -/

structure Score (X : P.RAb) where
  val {U : P.C} : X U → EReal
  loss {U V : P.C} (x : X U) (a : V ⟶ U) (ha : P.loss a ≠ ⊤) :
    val x ≤ (P.loss a : EReal) + val (X.res a x)

namespace Score

variable (G : Score X) {A S : X.Part} {x : X U}

def volume (A : X.Part) : EReal :=
  ⨆ U, ⨆ x : X U, ⨆ _ : A x, G.val x

theorem volume_le_iff {a : EReal} :
    G.volume A ≤ a ↔ ∀ ⦃U⦄ ⦃x : X U⦄, A x → G.val x ≤ a := by simp [volume]

theorem val_le (hx : A x) : G.val x ≤ G.volume A :=
  G.volume_le_iff.mp le_rfl hx

theorem volume_ne_bot_iff :
    G.volume A ≠ ⊥ ↔ ∃ U, ∃ x : X U, A x ∧ G.val x ≠ ⊥ := by
  simp [volume, Ne, iSup_eq_bot]

theorem volume_mono : Monotone G.volume :=
  fun _ _ h => G.volume_le_iff.mpr fun _ _ hx => G.val_le (h hx)

theorem restrict (hx : S.cost x ≠ ⊤) :
    G.val x ≤ (S.cost x : EReal) + G.volume S :=
  e_le_cost_add hx fun _ a ha ha' => (G.loss x a ha').trans (add_le_add le_rfl (G.val_le ha))

theorem pad (hS : G.volume S ≠ ⊥ ∨ h A S ≠ ⊤) :
    G.volume A ≤ (h A S : EReal) + G.volume S := by
  by_cases hc : h A S = ⊤
  · rw [hc, EReal.coe_ennreal_top, EReal.top_add_iff_ne_bot.mpr
      (hS.resolve_right (not_not.mpr hc))]
    exact le_top
  refine G.volume_le_iff.mpr fun _ _ hx =>
    (G.restrict (ne_top_of_le_ne_top hc (cost_le_h S hx))).trans ?_
  exact add_le_add (EReal.coe_ennreal_strictMono.monotone (cost_le_h S hx)) le_rfl

theorem volume_iSup {ι : Sort*} [Nonempty ι] (A : ι → X.Part) :
    G.volume (⨆ i, A i) = ⨆ i, G.volume (A i) := by
  refine le_antisymm (G.volume_le_iff.mpr ?_)
    (iSup_le fun i => G.volume_mono (le_iSup A i))
  intro U x hx
  rw [Part.iSup_apply] at hx
  have e := hx.cost_zero
  rw [← zero_add (⨆ i, _), ← EReal.coe_ennreal_zero, ← e]
  refine e_le_cost_add (by simp [e]) ?_
  rintro V a ⟨i, hi⟩ ha
  exact (G.loss x a ha).trans (add_le_add le_rfl (le_iSup_of_le i (G.val_le hi)))

theorem add_volume_le {a b : EReal}
    (h : ∀ ⦃U⦄ ⦃x : X U⦄, A x → a + G.val x ≤ b) : a + G.volume A ≤ b := by
  simp only [volume, e_add_iSup, iSup_le_iff]
  exact h

def infScore (B : Gauge X) (w : ℝ → EReal) (D : Set ℝ) : Score X where
  val x := ⨅ s, ⨅ _ : 0 < s, ⨅ _ : s ∉ D, ((B.ball s).cost x : EReal) + w s
  loss x a ha := by
    simp only [(EFin.enn.mpr ha).add_iInf]
    refine iInf_mono fun s => iInf_mono fun _ => iInf_mono fun _ => ?_
    rw [← add_assoc, ← EReal.coe_ennreal_add]
    exact add_le_add (EReal.coe_ennreal_strictMono.monotone (Part.cost_le_res ..)) le_rfl

theorem val_infScore (B : Gauge X) (w : ℝ → EReal) (D : Set ℝ) (x : X U) :
    (infScore B w D).val x =
      ⨅ s, ⨅ _ : 0 < s, ⨅ _ : s ∉ D, ((B.ball s).cost x : EReal) + w s := rfl

theorem infScore_neg (B : Gauge X) (w : ℝ → EReal) (D : Set ℝ) (x : X U) :
    (infScore B w D).val (-x) = (infScore B w D).val x := by
  simp only [val_infScore]
  refine iInf_congr fun s => iInf_congr fun _ => iInf_congr fun _ => ?_
  rw [show (B.ball s).cost (-x) = _ from ?_]
  simpa using (B.ball s).cost_neg x

end Score

/-! ### Positivity -/

/-- Intrinsic cost criterion for positivity. -/
def CostPositive (S : X.Part) : Prop := ∀ ⦃U⦄ (x : X U), S.cost x ≠ ⊤

namespace CostPositive

variable {A S : X.Part}

theorem top : CostPositive (⊤ : X.Part) := fun _ _ => by
  rw [Part.cost_eq_zero trivial]
  simp

theorem via_h (hA : CostPositive A) (hS : h A S ≠ ⊤) : CostPositive S :=
  fun _ x => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA x, hS⟩) (Part.cost_triangle ..)

theorem mono (hA : CostPositive A) (hS : A ≤ S) : CostPositive S :=
  hA.via_h (by simp [h_eq_zero.mpr hS])

theorem inf (hA : CostPositive A) (hS : CostPositive S) : CostPositive (A ⊓ S) := by
  intro U x
  obtain ⟨V, a, ha, ha'⟩ := get_of_cost_lt (hA x).lt_top
  refine ne_top_of_le_ne_top ?_ (Part.cost_le_res _ _ a)
  rw [Part.cost_inf ha]
  exact ENNReal.add_ne_top.mpr ⟨ha'.ne, hS _⟩

theorem neg (hA : CostPositive A) : CostPositive (-A) := by
  intro U x
  rw [← neg_neg x, Part.cost_neg]
  exact hA _

theorem preimage (hA : CostPositive A) (f : Y ⟶ X) : CostPositive (A.preimage f) := by
  intro U x
  rw [Part.cost_preimage]
  exact hA _

end CostPositive

namespace Gauge.IsLC

variable {B : Gauge X}

theorem h_ball (hB : B.IsLC) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    h (B.ball t) (B.ball s) ≠ ⊤ := by
  obtain ⟨r, hr, h⟩ := ((eventually_ge_atTop t).and (hB _ hs _ zero_lt_one)).exists
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((h_mono_left (B.ball_mono hr) _).trans h)

theorem positive (hB : B.IsLC) {s : ℝ} (hs : 0 < s) : CostPositive (B.ball s) := by
  intro U x
  obtain ⟨V, a, ⟨t, _, h⟩, ha⟩ := (B.loc x).small (show 0 < (⊤ : ℝ≥0∞) by simp)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha.ne,
    ne_top_of_le_ne_top (hB.h_ball t hs) (cost_le_h _ h)⟩) (Part.cost_le_res ..)

end Gauge.IsLC

/-! ### Haar properties -/

namespace IsHaar

variable {B : Gauge X} {v : X.Part → EReal} {D : Set ℝ}

def score (B : Gauge X) (v : X.Part → EReal) (D : Set ℝ) : Score X :=
  Score.infScore B (v ∘ B.ball) D

theorem score_val (x : X U) : (score B v D).val x = gainOff B v x D := rfl

theorem volume_eq (hv : IsHaar B v) (hD : D.Countable) : (score B v D).volume = v :=
  funext fun _ => (hv.gain _ _ hD).symm

theorem gain_restrict (hv : IsHaar B v) (hD : D.Countable)
    {x : X U} {S : X.Part} (h : S.cost x ≠ ⊤) :
    gainOff B v x D ≤ (S.cost x : EReal) + v S := by
  simpa only [hv.volume_eq hD] using! (score B v D).restrict h

theorem gain_le (hv : IsHaar B v) (hD : D.Countable)
    {x : X U} {S : X.Part} (h : S x) : gainOff B v x D ≤ v S := by
  simpa only [hv.volume_eq hD] using! (score B v D).val_le h

theorem gain_compare (hv : IsHaar B v) (hD : D.Countable)
    (x : X U) {C : Gauge X} (hC : C.IsLC) (D' : Set ℝ) :
    gainOff B v x D ≤ gainOff C v x D' :=
  le_iInf fun _ => le_iInf fun hs => le_iInf fun _ => hv.gain_restrict hD (hC.positive hs x)

theorem pad (hv : IsHaar B v) {A S : X.Part} (hS : v S ≠ ⊥ ∨ h A S ≠ ⊤) :
    v A ≤ (h A S : EReal) + v S := by
  rw [← hv.volume_eq Set.countable_empty] at hS ⊢
  exact Score.pad _ hS

theorem iSup (hv : IsHaar B v) {ι : Sort*} [Nonempty ι] (A : ι → X.Part) :
    v (⨆ i, A i) = ⨆ i, v (A i) := by
  rw [← hv.volume_eq Set.countable_empty]
  exact Score.volume_iSup _ _

theorem neg (hv : IsHaar B v) (A : X.Part) : v (-A) = v A := by
  rw [← hv.volume_eq Set.countable_empty]
  let G := score B v ∅
  have h (A : X.Part) : G.volume (-A) ≤ G.volume A := by
    refine G.volume_le_iff.mpr fun _ x hx => ?_
    rw [← show G.val (-x) = G.val x from Score.infScore_neg ..]
    exact G.val_le hx
  exact le_antisymm (h A) (by simpa using h (-A))

theorem ne_bot_of_positive (hv : IsHaar B v) {S : X.Part} (hS : CostPositive S) :
    v S ≠ ⊥ := by
  have hb := (hv.ball _ zero_lt_one).1
  rw [← hv.volume_eq Set.countable_empty] at hb
  obtain ⟨U,x,-,hx⟩ := (Score.volume_ne_bot_iff _).mp hb
  exact (EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot hx
    (hv.gain_restrict Set.countable_empty (hS x)))).2

end IsHaar

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer

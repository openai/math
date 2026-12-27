module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Reading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat Filter Topology

universe v u v' u'
attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [Length C'] [Length.Complete C']

variable {W : PairSheet C} {U : PairSheet C'} {c r : ℝ}
variable {D : Pole × Pole} {P Q : Rx} {t : ℝ} {e f : Reading}


-- First the cap connective. We only need positive splits.

private abbrev value (W : PairSheet C) (D : Pole × Pole) (t : ℝ) (e : Reading) :=
  (W.scoreRead D e).level t

lemma value_inf :
    value W D t (.inf e f) = value W D t e ⊓ value W D t f := rfl

lemma value_top (e) (ht : t ≤ 0) : value W D t e = ⊤ := by
  induction e generalizing t with
  | atom g =>
    have h := W.ramp_nonneg D g
    rw [Score.zero_eq] at h
    have h' := h t
    rw [Score.level_const, _root_.ite_eq_left ht] at h'
    exact top_unique h'
  | inf e f he hf =>
    rw [value_inf, he ht, hf ht, inf_idem]
  | cap e f he hf =>
    rw [value, scoreRead_cap, Score.level_inf, Score.level_const, _root_.ite_eq_left (ht.trans zero_le_one),
      inf_top_eq]
    apply top_unique
    rw [Score.le_level_add_iff]
    intro a b hab
    by_cases ha : a ≤ 0
    · exact le_sup_of_le_left (he ha).ge
    · exact le_sup_of_le_right (hf (by linarith only [ht,hab,ha])).ge

lemma le_value_cap {A : Subobject (W.obj D)} (ht : t ≤ 1) :
    A ≤ value W D t (.cap e f) ↔
    ∀ a b : ℝ, 0 < a → 0 < b → a+b = t → A ≤ value W D a e ⊔ value W D b f := by
  rw [value, scoreRead_cap, Score.level_inf, Score.level_const, _root_.ite_eq_left ht, inf_top_eq]
  refine ⟨fun h a b _ _ hab => h.trans (Score.level_add_le_sup hab.le), fun h => ?_⟩
  rw [Score.le_level_add_iff]
  intro a b hab
  rcases le_or_gt a 0 with ha|ha
  · exact le_sup_of_le_left (le_top.trans (value_top e ha).ge)
  rcases le_or_gt b 0 with hb|hb
  · exact le_sup_of_le_right (le_top.trans (value_top f hb).ge)
  have hb' : b ≤ t-a := by linarith only [hab]
  exact (h a (t-a) ha (hb.trans_le hb') (add_sub_cancel _ _)).trans
    (sup_le_sup le_rfl ((W.scoreRead D f).antitone hb'))

private def unit : Reading := .atom (.left (.time ⟨Classical.ofNonempty,1,0,1,zero_lt_one⟩) 0)

lemma value_unit : value W D 1 unit = ⊤ := by
  apply top_unique
  rw [unit,value,scoreRead_atom]
  unfold ramp
  refine le_iInf₂ fun b hb => ?_
  simp [rampFamily,hb.le]; exact W.lower_zero D

lemma lengths (h : W.Matches U c) (hl : W.HasLengths r) : U.HasLengths (c*r) := by
  intro D
  have he : size (value U D 1 unit) = c * size (value W D 1 unit) :=
    h D unit (by simp [unit])
  rwa [value_unit, value_unit, size_top, size_top, hl, ← mul_assoc] at he

/-! ## Represent prescription kernels by families of ramp readings -/

private def diagonal (x y : Tick) : Reading :=
  .cap (.atom (.left (.time x.cell) x.depth)) (.atom (.right (.time y.cell) y.depth))

lemma diagonal_iff (hl : W.HasLengths r) {x y : Tick} {A : Subobject (W.obj D)} (ht : t ≤ 1) :
    A ≤ value W D t (diagonal x y) ↔
    ∀ a b : ℝ, 0 < a → 0 < b → a+b = t → A ≤ W.testOn D (a • x.pole) (b • y.pole) := by
  rw [diagonal, le_value_cap ht]
  refine forall₅_congr fun a b ha hb hab => ?_
  rw [value,value,scoreRead_atom,scoreRead_atom,
    W.ramp_level _ (hl.below D) _ ⟨ha.le,by linarith only [hab,ht,hb]⟩,
    W.ramp_level _ (hl.below D) _ ⟨hb.le,by linarith only [hab,ht,ha]⟩]
  simp only [Generator.drop, posPart_eq_self.mpr x.pos.le, posPart_eq_self.mpr y.pos.le,
    Prod.smul_mk, smul_zero]
  rfl

private inductive Safe (P : Rx) : Reading → Prop
| atom (g : Generator) : g.drop ≤ P.pins → Safe P (.atom g)
| seam (x y : Tick) : P.seam.Ramp x y → Safe P (diagonal x y)
| inf {e f : Reading} : Safe P e → Safe P f → Safe P (.inf e f)

lemma Safe.depth (he : Safe P e) : e.depth ≤ 1 := by
  induction he <;> simp [*,diagonal]

lemma Safe.le (hl : W.HasLengths r) (he : Safe P e) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    W.kernel D (t • P) ≤ value W D t e := by
  induction he with
  | atom g hg =>
    rw [value, scoreRead_atom, W.ramp_level _ (hl.below D) _ ht]
    refine (W.kernel_le_lower ..).trans (W.lower_antitone D ?_)
    exact smul_le_smul_of_nonneg_left hg ht.1
  | seam x y h =>
    rw [diagonal_iff hl ht.2]
    rintro a b ha hb rfl
    rw [← x.scale_pole a ha, ← y.scale_pole b hb]
    refine (W.kernel_le_vanish ..).trans ?_
    exact W.vanish_le_test D (h a b ha hb)
  | inf _ _ he hf =>
    rw [value_inf]
    exact le_inf he hf

-- Pins: a nonnegative pole is a finite sup of cell decrements.

lemma pole_ind {p : Pole} (hp : 0 ≤ p) (M : Pole → Prop)
    (hs : ∀ {a b}, M a → M b → M (a ⊔ b)) (hz : M 0)
    (hg : ∀ (c : Cell) (a : ℝ), a⁺ • c.pole ≤ p → M (a⁺ • c.pole)) : M p := by
  obtain ⟨F,s,_,h⟩ := p.exists_adapted
  let g (c : Cell) := (p c.center)⁺ • c.pole
  have hlo (c) (hc : c ∈ s) : g c ≤ p := by
    intro x
    have hc0 : 0 ≤ p c.center := hp _
    by_cases hx : x ∈ c.set
    · simp [g,hx,h.constant c hc x hx,posPart_eq_self.mpr hc0]
    · simpa [g,hx] using hp x
  have ex (u : Finset Cell) (hu : u ⊆ s) :
      ∃ q, 0 ≤ q ∧ q ≤ p ∧ M q ∧ ∀ c ∈ u, g c ≤ q := by
    classical
    induction u using Finset.induction_on with
    | empty => exact ⟨0,le_rfl,hp,hz,by simp⟩
    | @insert c u _ ih =>
      obtain ⟨q,hq0,hq,hm,hgq⟩ := ih (fun _ hd => hu (Finset.mem_insert_of_mem hd))
      have hc := hlo c (hu (Finset.mem_insert_self ..))
      refine ⟨g c ⊔ q, hq0.trans le_sup_right, sup_le hc hq, hs (hg _ _ hc) hm, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · exact le_sup_left
      · exact (hgq _ hd).trans le_sup_right
  obtain ⟨q,hq0,hq,hm,hgq⟩ := ex s le_rfl
  have hle : p ≤ q := by
    intro x
    by_cases hx : p x = 0
    · exact hx.le.trans (hq0 x)
    obtain ⟨c,hc,hx⟩ := h.cover hx
    refine le_trans ?_ (hgq c hc x)
    simp [g,h.constant c hc x hx,hx,le_posPart]
  exact hq.antisymm hle ▸ hm

lemma pins_ind {p : Pole × Pole} (hp : 0 ≤ p) (M : Pole × Pole → Prop)
    (hs : ∀ {a b}, M a → M b → M (a ⊔ b)) (hz : M 0)
    (hg : ∀ g : Generator, g.drop ≤ p → M g.drop) : M p := by
  rw [show p = (p.1,0) ⊔ (0,p.2) by
    rw [Prod.mk_sup_mk, sup_eq_left.mpr (show 0 ≤ p.1 from hp.1),
      sup_eq_right.mpr (show 0 ≤ p.2 from hp.2)]]
  apply hs
  · refine pole_ind hp.1 (fun a => M (a,0)) ?_ hz (fun c a h => hg (.left c a) ⟨h,hp.2⟩)
    intro a b ha hb
    simpa only [Prod.mk_sup_mk, sup_idem] using hs ha hb
  · refine pole_ind hp.2 (fun a => M (0,a)) ?_ hz (fun c a h => hg (.right c a) ⟨hp.1,h⟩)
    intro a b ha hb
    simpa only [Prod.mk_sup_mk, sup_idem] using hs ha hb

lemma unsweep (hl : W.HasLengths r) (hp : 0 ≤ P) (ht : 0 < t) (ht' : t ≤ 1)
    {A : Subobject (W.obj D)} (ha : ∀ e : {e // Safe P e}, A ≤ value W D t e.1) :
    A ≤ W.kernel D (t • P) := by
  rw [W.kernel_eq, le_inf_iff, le_vanish]
  constructor
  · intro x y hxy
    change (t • P.seam).Qual x y at hxy
    refine (hl.law D).le_test_subdivides (by rw [model_self]; exact le_top)
      ((hxy.subdivide_ramp ht).imp ?_)
    rintro x' y' ⟨X,Y,h,s,v,hs,hv,hsv,hx,hy⟩
    have hh : A ≤ value W D t (diagonal X Y) := ha ⟨_,.seam _ _ h⟩
    change A ≤ W.testOn D x'.pole y'.pole
    rw [← hx, ← hy]
    exact (diagonal_iff hl ht').mp hh s v hs hv hsv
  · refine pins_ind (show 0 ≤ P.pins from hp.2) (fun p => A ≤ W.lower D (t • p)) ?_ ?_ ?_
    · intro a b ha hb
      rw [show t • (a ⊔ b) = t • a ⊔ t • b from map_sup (OrderIso.smulRight ht) _ _,
        W.lower_sup]
      exact le_inf ha hb
    · simp
    · intro g hg
      rw [← W.ramp_level _ (hl.below D) _ ⟨ht.le,ht'⟩]
      exact ha ⟨_,.atom g hg⟩

lemma representation (hl : W.HasLengths r) (hp : 0 ≤ P) (ht : 0 < t) (ht' : t ≤ 1) :
    W.kernel D (t • P) = ⨅ e : {e // Safe P e}, value W D t e.1 :=
  le_antisymm (le_iInf fun e => e.2.le hl ⟨ht.le,ht'⟩)
    (unsweep hl hp ht ht' (fun e => iInf_le _ e))

lemma directed_val :
    Directed (· ≥ ·) (fun e : {e // Safe P e} => value W D t e.1) :=
  fun e f => ⟨⟨_, e.2.inf f.2⟩,inf_le_left,inf_le_right⟩

/-! ## Transfer of lengths -/

private def mixed (W : PairSheet C) (D : Pole × Pole) (e : Reading)
    (s : Finset {e // Safe P e}) : ℝ :=
  size ((s.inf fun f => value W D 1 f.1) ⊓ value W D 1 e)

lemma mixed_scale (h : W.Matches U c) (he : e.depth ≤ 2)
    (s : Finset {e // Safe P e}) :
    mixed U D e s = c * mixed W D e s := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    simp only [mixed, Finset.inf_empty, top_inf_eq]
    exact h D e he
  | @insert f s _ ih =>
    simp only [mixed, Finset.inf_insert, inf_assoc]
    rw [inf_left_comm (value U D 1 f.1), inf_left_comm (value W D 1 f.1), ← value_inf,
      ← value_inf]
    exact ih (e := .inf f.1 e) (by simp [he,f.2.depth.trans (by decide : 1 ≤ 2)])

lemma mixed_tendsto (hl : W.HasLengths r) (hp : 0 ≤ P) :
    Tendsto (mixed (P := P) W D e) atTop
      (𝓝 (size (W.kernel D P ⊓ value W D 1 e))) := by
  have eq := representation (D := D) hl hp zero_lt_one le_rfl
  rw [one_smul] at eq
  rw [eq]
  exact (continuous_size.tendsto _).comp
    ((tendsto_finset_inf _).inf_nhds tendsto_const_nhds)

lemma scale_intersection (h : W.Matches U c) (hl : W.HasLengths r)
    (hp : 0 ≤ P) (he : e.depth ≤ 2) :
    size (U.kernel D P ⊓ value U D 1 e) = c * size (W.kernel D P ⊓ value W D 1 e) :=
  tendsto_nhds_unique (mixed_tendsto (lengths h hl) hp)
    (((mixed_tendsto hl hp).const_mul c).congr
      (fun s => (mixed_scale (D := D) h he s).symm))

public theorem scale_kernel (h : W.Matches U c) (hl : W.HasLengths r) (D) (hp : 0 ≤ P) :
    size (U.kernel D P) = c * size (W.kernel D P) := by
  simpa only [value_unit, inf_top_eq] using
    scale_intersection (e := unit) (D := D) h hl hp (by simp [unit])

lemma scale_vanish (h : W.Matches U c) (hl : W.HasLengths r) (D)
    {p : Profile} (hp : 0 ≤ p) :
    size (U.vanish D p) = c * size (W.vanish D p) := by
  simpa only [kernel_ofSeam] using scale_kernel (P := Rx.ofSeam p) h hl D ⟨hp,le_rfl⟩

lemma size_pull_vanish (W : PairSheet C) {E} (le : E ≤ D) (p : Profile) :
    size ((W.vanish D p).pull (W.incl le)) =
    size (W.kernel D ⟨p,(D-E).1,(D-E).2⟩) := by
  rw [← size_push_of_mono (W.incl le), Subobject.push_pull, inf_comm, kernel_eq]
  have heq : W.lower D (D-E) = Limits.imageSubobject (W.incl le) := by
    rw [lower, sub_sub_cancel, W.model_eq_cut le]
    rfl
  rw [← heq]
  rfl

lemma tight (h : W.Matches U c) (ht : W.IsTight r) : U.IsTight (c*r) where
  lengths := lengths h ht.lengths
  nullLength hp0 hp hn D := by
    rw [scale_vanish h ht.lengths _ hp0, ht.nullLength hp0 hp hn, mul_assoc]
  eventualLength hp0 hp hc := by
    filter_upwards [ht.eventualLength hp0 hp hc] with D hD
    rw [scale_vanish h ht.lengths _ hp0, hD, mul_assoc]
  pullback {p} hp0 hp {D E} le := by
    symm
    refine eq_of_le_of_size_le ?_ ?_
    · exact Subobject.push_le_iff_le_pull.mp (U.vanish_push_le le p)
    · have hp' : (0 : Rx) ≤ ⟨p,(D-E).1,(D-E).2⟩ := ⟨hp0, sub_nonneg.mpr le⟩
      rw [size_pull_vanish, scale_kernel h ht.lengths _ hp', ← size_pull_vanish W le,
        ht.pullback hp0 hp, scale_vanish h ht.lengths E hp0]

/-! ## Transfer of the guard rule with all splittings -/

lemma transfer_cover (h : W.Matches U c) (hl : W.HasLengths r)
    (hp : 0 ≤ P) (he : e.depth ≤ 2) (hle : W.kernel D P ≤ value W D 1 e) :
    U.kernel D P ≤ value U D 1 e := by
  apply inf_eq_left.mp
  refine eq_of_le_of_size_le inf_le_left ?_
  rw [scale_kernel h hl D hp, scale_intersection h hl hp he, inf_eq_left.mpr hle]

variable {V : Pole}

lemma transfer_cap (h : W.Matches U c) (hl : W.HasLengths r)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hv : 0 ≤ V)
    (hguard : ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      W.lower D (0,V) ≤ W.kernel D (a • P) ⊔ W.kernel D (b • Q))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    U.lower D (0,V) ≤ U.kernel D (a • P) ⊔ U.kernel D (b • Q) := by
  have lu := lengths h hl
  rw [representation lu hp ha (by linarith only [hb,hab]),
    representation lu hq hb (by linarith only [ha,hab]),
    LengthLattice.sup_iInf _ directed_val]
  refine le_iInf ?_
  rintro ⟨f,hf⟩
  rw [sup_comm, LengthLattice.sup_iInf _ directed_val]
  refine le_iInf ?_
  rintro ⟨e,he⟩
  rw [sup_comm]
  have hu : U.lower D (0,V) ≤ value U D 1 (.cap e f) := by
    rw [← kernel_ofY]
    apply transfer_cover h hl ((Rx.ofY_nonneg _).mpr hv)
    · rw [Reading.depth]
      exact Nat.succ_le_succ (max_le he.depth hf.depth)
    · rw [kernel_ofY, le_value_cap le_rfl]
      intro x y hx hy hxy
      exact (hguard x y hx hy hxy).trans (sup_le_sup
        (he.le hl ⟨hx.le, by linarith only [hy,hxy]⟩)
        (hf.le hl ⟨hy.le, by linarith only [hx,hxy]⟩))
  exact (le_value_cap le_rfl).mp hu a b ha hb hab

lemma smul_disj (hp : 0 ≤ P) (hq : 0 ≤ Q) (hd : P ⊓ Q = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a • P ⊓ b • Q = 0 := by
  apply le_antisymm
  · calc
      _ ≤ max a b • P ⊓ max a b • Q := inf_le_inf
        (smul_le_smul_of_nonneg_right (le_max_left ..) hp)
        (smul_le_smul_of_nonneg_right (le_max_right ..) hq)
      _ = max a b • (P ⊓ Q) := (map_inf
        (OrderIso.smulRight (ha.trans_le (le_max_left a b))) P Q).symm
      _ = 0 := by rw [hd, smul_zero]
  · exact le_inf (smul_nonneg ha.le hp) (smul_nonneg hb.le hq)

lemma clear_pair (hp : P.Good) (hq : Q.Good) :
    ∀ᶠ D in wideRects, ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 → (a • P + b • Q).Clear D := by
  let p (i : Bool) := if i then P.seam else Q.seam
  have hm (i) : (p i).Smooth := by cases i; exact hq.smooth; exact hp.smooth
  filter_upwards [Rx.clear_list p hm (max 1 (max (P+Q).x.width (P+Q).y.width))]
    with D hD a b ha hb hab
  have ha' : a ≤ 1 := by linarith only [hb,hab]
  have hb' : b ≤ 1 := by linarith only [ha,hab]
  have hle : a • P + b • Q ≤ P + Q :=
    add_le_add (smul_le_of_le_one_left hp.nonneg ha') (smul_le_of_le_one_left hq.nonneg hb')
  apply hD _ (fun i => if i then a else b)
  · rintro (_|_) <;> apply le_max_of_le_left
    · exact (abs_of_pos hb).le.trans hb'
    · exact (abs_of_pos ha).le.trans ha'
  · rw [Fintype.sum_bool]; rfl
  · exact le_max_of_le_right (le_max_of_le_left (Pole.width_le_width hle.2.1))
  · exact le_max_of_le_right (le_max_of_le_right (Pole.width_le_width hle.2.2))

variable {F : Level}

lemma good (hp : Guard.Input F P) : P.Good :=
  ⟨hp.nonneg, ⟨hp.pin, by simp [hp.y]⟩, hp.smooth, hp.compact⟩

lemma allSplits (h : W.Matches U c) (hs : W.IsSharp r)
    (hp : Guard.Input F P) (hq : Guard.Input F Q) (hd : P ⊓ Q = 0)
    (ha : Guard.AllSplits F P Q V) :
    ∀ᶠ D in wideRects, U.lower D (0,V) ≤ U.kernel D P ⊔ U.kernel D Q := by
  obtain ⟨a,b,ha,hb,hab,hg⟩ := ha
  have hpg := good hp
  have hqg := good hq
  have hp' := hpg.smul (inv_pos.mpr ha).le
  have hq' := hqg.smul (inv_pos.mpr hb).le
  have hv := (hg a b ha.le hb.le hab).nonneg
  filter_upwards [clear_pair hp' hq'] with D hD
  rw [← smul_inv_smul₀ ha.ne' P, ← smul_inv_smul₀ hb.ne' Q]
  refine transfer_cap h hs.lengths hp'.nonneg hq'.nonneg hv ?_ ha hb hab
  intro x y hx hy hxy
  refine hs.guard_of_clear ?_ (hD x y hx hy hxy)
  rw [smul_smul, smul_smul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact ⟨hpg.smul (div_pos hx ha).le, hqg.smul (div_pos hy hb).le,
    by simp [hp.y], by simp [hq.y],
    smul_disj hp.nonneg hq.nonneg hd (div_pos hx ha) (div_pos hy hb),
    (hg x y hx.le hy.le hxy).guards⟩

/-! ## Transfer for general guards via masks -/

lemma marked (h : W.Matches U c) (hs : W.IsSharp r)
    (hg : Guard.Marked F (fun X Y => Guard.AllSplits F X Y V) P Q) :
    ∀ᶠ D in wideRects, U.lower D (0,V) ≤ U.kernel D P ⊔ U.kernel D Q := by
  obtain ⟨ι,hfin,ink,a,m,rfl,rfl,spans⟩ := hg
  let S := {b | Guard.AllSplits F (ink b) (ink bᶜ) V}
  have hh : ∀ᶠ D in wideRects, ∀ b ∈ S,
      U.lower D (0,V) ≤ U.kernel D (ink b) ⊔ U.kernel D (ink bᶜ) := by
    refine (eventually_all_finite (Set.toFinite S)).mpr fun b hb => ?_
    exact allSplits h hs (m.input _) (m.input _) (m.apart _ _ disjoint_compl_right) hb
  filter_upwards [hh] with D hD
  refine spans.project (fun b => U.kernel D (ink b)) ?_ (by simp [m.empty]) hD
  intro b b' hd
  rw [m.union b b' hd]
  exact (lengths h hs.lengths).kernel_add D (m.input _).smooth.continuous
    (m.input _).smooth.continuous (m.apart _ _ hd)

lemma join_size (ht : W.IsTight r)
    (hp : P.Good) (hq : Q.Good) (hd : P ⊓ Q = 0) :
    ∀ᶠ D in wideRects, size (W.kernel D P ⊔ W.kernel D Q) =
      r * (Rx.B 0 D - P.contact Q) := by
  have event {A : Rx} (ha : A.Good) :=
    ht.kernel_length_eventually ha.nonneg ha.pinned ha.smooth
  filter_upwards [event hp,event hq,event (hp.add hq)] with D hP hQ hsum
  have he := size_inf_add_size_sup (W.kernel D P) (W.kernel D Q)
  rw [← ht.lengths.kernel_add D hp.smooth.continuous hq.smooth.continuous hd, hsum,
    Rx.B_add, hP, hQ] at he
  linarith only [he]

private def loss (W : PairSheet C) (P Q : Rx) (D : Pole × Pole) (V : Pole) : ℝ :=
  dirDist (W.lower D (0,V)) (W.kernel D P ⊔ W.kernel D Q)

lemma loss_bound (ht : W.IsTight r) (hp : P.Good) (hq : Q.Good) (hd : P ⊓ Q = 0)
    {A B : Rx} (ha : A.Good) (hb : B.Good) (hap : A ≤ P) (hbq : B ≤ Q)
    (hi : ∀ᶠ D in wideRects, W.lower D (0,V) ≤ W.kernel D A ⊔ W.kernel D B) :
    ∀ᶠ D in wideRects, loss W P Q D V ≤ r * (P.contact Q - A.contact B) := by
  have hd' : A ⊓ B = 0 :=
    le_antisymm ((inf_le_inf hap hbq).trans hd.le) (le_inf ha.nonneg hb.nonneg)
  filter_upwards [hi,join_size ht hp hq hd, join_size ht ha hb hd'] with D hi h₁ h₂
  rw [loss]
  refine (dirDist_mono hi le_rfl).trans ?_
  have hj := sup_le_sup (W.kernel_antitone D hap) (W.kernel_antitone D hbq)
  rw [dirDist_eq_size_sup_sub, sup_eq_left.mpr hj, h₂, h₁]
  exact le_of_eq (by ring)

omit [Length.Complete C] in
lemma lower_size (hl : W.HasLengths r) (hv : 0 ≤ V) :
    ∀ᶠ D in wideRects, size (W.lower D (0,V)) =
      r * (D.1.width * (D.2.width - V.width)) := by
  filter_upwards [eventually_widths_ge 0 V.width] with D hD
  rw [W.size_lower D (0,V) ⟨le_rfl,hv⟩, hl]
  simp [posPart_eq_self.mpr hD.1,posPart_eq_self.mpr (sub_nonneg.mpr hD.2)]

omit [Length.Complete C] in
lemma lower_inf (hl : W.HasLengths r) {T} (hv : 0 ≤ V) (ht : 0 ≤ T) :
    ∀ᶠ D in wideRects, W.lower D (0,V ⊓ T) = W.lower D (0,V) ⊔ W.lower D (0,T) := by
  filter_upwards [lower_size hl hv, lower_size hl ht, lower_size hl (le_inf hv ht),
    lower_size hl (hv.trans (le_sup_left (b := T)))] with D hv ht hi hs
  symm
  apply eq_of_le_of_size_le
  · exact sup_le (W.lower_antitone D ⟨le_rfl,inf_le_left⟩)
      (W.lower_antitone D ⟨le_rfl,inf_le_right⟩)
  have he := size_inf_add_size_sup (W.lower D (0,V)) (W.lower D (0,T))
  rw [← W.lower_sup, Prod.mk_sup_mk, sup_idem, hs, hv, ht] at he
  have hw := congrArg Pole.width (inf_add_sup V T)
  rw [Pole.width_add, Pole.width_add] at hw
  rw [hi]
  linarith only [he,congrArg (fun x => r * D.1.width * x) hw]

lemma marked_inf (h : W.Matches U c) (hs : W.IsSharp r)
    {S : Finset Pole} (hne : S.Nonempty) (hs' : ∀ T ∈ S, 0 ≤ T)
    (hm : ∀ T ∈ S, Guard.Marked F (fun X Y => Guard.AllSplits F X Y T) P Q) :
    ∀ᶠ D in wideRects, U.lower D (0,S.inf' hne id) ≤ U.kernel D P ⊔ U.kernel D Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert T S hT ih =>
    have t := marked h hs (hm T (Finset.mem_insert_self ..))
    rcases S.eq_empty_or_nonempty with rfl|hS
    · simpa using t
    have ht := hs' T (Finset.mem_insert_self ..)
    have nn : ∀ V ∈ S, 0 ≤ V := fun V h => hs' V (Finset.mem_insert_of_mem h)
    have hv : 0 ≤ S.inf' hS id := Finset.le_inf' hS id nn
    filter_upwards [lower_inf (lengths h hs.lengths) ht hv, t,
      ih hS nn (fun V h => hm V (Finset.mem_insert_of_mem h))] with D he tD vD
    rw [Finset.inf'_insert hS,id_eq,he]
    exact sup_le tD vD

lemma loss_small (h : W.Matches U c) (hs : W.IsSharp r) (sp : P.Split Q V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D in wideRects, loss U P Q D V ≤ (c*r)*ε := by
  have hp := sp.left
  have hq := sp.right
  obtain ⟨F,hg⟩ := sp.guards
  have ip : Guard.Input F P := ⟨hp.nonneg,hp.pinned.x,sp.y_left,hp.smooth,hp.compact,hg.left⟩
  have iq : Guard.Input F Q := ⟨hq.nonneg,hq.pinned.x,sp.y_right,hq.smooth,hq.compact,hg.right⟩
  obtain ⟨A,B,ia,ib,hap,hbq,hdef,S,hne,hV,hS⟩ := Guard.mask_trim ip iq sp.disj hg he
  have ht := tight h hs.toIsTight
  have nn : ∀ T ∈ S, 0 ≤ T := fun T hT =>
    hg.nonneg.trans (hV.ge.trans (Finset.inf'_le id hT))
  have covered := marked_inf h hs hne nn hS
  rw [hV] at covered
  have bound := mul_le_mul_of_nonneg_left hdef.le ht.lengths.nonneg
  exact (loss_bound ht hp hq sp.disj (good ia) (good ib) hap hbq covered).mono
    fun _ hD => hD.trans bound

lemma loss_mono (ht : W.IsTight r) (sp : P.Split Q V)
    (hw : (P+Q).Clear D) {E} (hr : AnchorRise D E) :
    loss W P Q D V ≤ loss W P Q E V := by
  have hpull := ht.pull_kernel_sup sp.left sp.right sp.disj hw.wide
    (ht.kernel_length_good sp.sum hw) hr
  rw [loss, ← hpull, ← dirDist_push, loss]
  exact dirDist_mono (W.lower_push_le ..) le_rfl

lemma hasGuard (h : W.Matches U c) (hs : W.IsSharp r) : U.HasGuard := by
  have ht := tight h hs.toIsTight
  intro P Q V sp
  filter_upwards [Rx.eventually_clear _ sp.sum.smooth] with D hw
  have hle (ε : ℝ) (he : 0 < ε) : loss U P Q D V ≤ c*r*ε :=
    let ⟨_,hr,hE⟩ := exists_anchorRise D (loss_small h hs sp he)
    (loss_mono ht sp hw hr).trans hE
  have htend : Tendsto (fun ε => c*r*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))
      (a := (0:ℝ)))).const_mul (c*r))
  have hzero : loss U P Q D V ≤ 0 :=
    ge_of_tendsto htend (mem_of_superset self_mem_nhdsWithin (fun ε he => hle ε he))
  exact dirDist_eq_zero.mp (le_antisymm hzero (dirDist_nonneg ..))

public theorem isSharp_proof (h : W.Matches U c) (hs : W.IsSharp r) : U.IsSharp (c*r) :=
  ⟨tight h hs.toIsTight, hasGuard h hs, hasGuard h.swap hs.swap⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches

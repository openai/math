module

public import OAI.NumberTheory.Langlands.EN.UltraAPI
import OAI.NumberTheory.Langlands.LabLens.Cursor
import OAI.NumberTheory.Langlands.EN.Emit
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete
import OAI.NumberTheory.Langlands.UltraCAT0

/-!
# Existence of geometric ultralimits

The concrete metric ultralimit supports all the operations; the `Cursor` abstraction
avoids transports when tensoring. For actions of gates we allow representatives
that only eventually are gates. All axioms then pass directly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.ULScale

open _root_.Filter
open scoped Topology

variable {I : Type} (s : ULScale I) (i : I)

public lemma distFactor_pos : 0 < (s.distFactor i : ℝ) := inv_pos.mpr (s.D_pos i)

public lemma distFactor_sq_mul (x : ℝ) :
    (s.distFactor i : ℝ) ^ 2 * x = x / s.H i := by
  change (s.D i)⁻¹ ^ 2 * x = _
  rw [inv_pow, s.D_sq, div_eq_inv_mul]

public lemma sq_div_D (x : ℝ) : (x / s.D i) ^ 2 = x ^ 2 / s.H i := by
  rw [div_pow, s.D_sq]

public lemma mul_T_L (x y : ℝ) :
    x / s.T i * (y / s.L i) = x * y / s.H i := by
  rw [div_mul_div_comm, s.T_mul_L]

end OAI.NumberTheory.Langlands.EN.ULScale

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
  {Gs : (i : I) → Geo (F.K i)} {A B C : Lab K}

namespace RateBound

variable (h : RateBound E s Gs) {a : E.Cursor A} {b : E.Cursor B}

def Carrier (_h : RateBound E s Gs) (A : Lab K) :=
  UltraLimit F.U.ultra s.distFactor (0 : (i : I) → State (Gs i) (E.seq A i))

instance : MetricSpace (h.Carrier A) := by unfold Carrier; infer_instance
instance : Zero (h.Carrier A) := by unfold Carrier; infer_instance
instance : CompleteSpace (h.Carrier A) :=
  inferInstanceAs (CompleteSpace (UltraLimit F.U.ultra s.distFactor
    (0 : (i : I) → State (Gs i) (E.seq A i))))
instance : CAT0 (h.Carrier A) :=
  inferInstanceAs (CAT0 (UltraLimit F.U.ultra s.distFactor
    (0 : (i : I) → State (Gs i) (E.seq A i))))

def space (a : E.Cursor A) :
    XUL F.U.ultra s.distFactor (fun i => State (Gs i) (a.seq i)) (h.Carrier A) :=
  a.eq_base.symm ▸
    (XUL.ultraLimit _ _ _ :
      XUL F.U.ultra s.distFactor (fun i => State (Gs i) ((E.base A).seq i)) (h.Carrier A))

abbrev Rep (a : E.Cursor A) := (h.space a).Rep

lemma exists_rep (x : h.Carrier A) : ∃ xs, h.Rep (E.base _) xs x :=
  (h.space _).exists_rep _

lemma zero (a : E.Cursor A) : h.Rep a (fun _ => 0) 0 := (h.space a).zero

include h in
lemma exists_rate (A : Lab K) :
    ∃ r, Tendsto (fun i => rate (Gs i) (E.seq A i) / s.R i) F.U.f (𝓝 r) := by
  obtain ⟨c, hc⟩ := h A
  let rs := fun i => rate (Gs i) (E.seq A i) / s.R i
  have hm : ∀ᶠ i in F.U.f, rs i ∈ Set.Icc 0 c :=
    hc.mono fun i hi => ⟨div_nonneg (rate_nonneg _ _) (s.R_pos i).le, hi⟩
  obtain ⟨_, _, ht⟩ := (isCompact_Icc (a := 0) (b := c)).ultrafilter_le_nhds
    (F.U.ultra.map rs) (le_principal_iff.mpr hm)
  exact ⟨_, ht⟩

def size (A : Lab K) := (h.exists_rate A).choose

lemma tendsto_size (a : E.Cursor A) :
    Tendsto (fun i => rate (Gs i) (a.seq i) / s.R i) F.U.f (𝓝 (h.size A)) := by
  rw [a.eq]
  exact (h.exists_rate A).choose_spec

lemma seq (a : E.Cursor A) (x) : h.Rep a ((h.space a).seq x) x :=
  (h.space a).rep_seq x


variable {h} {xs xs' : (i : I) → State (Gs i) (a.seq i)}
  {x x' : h.Carrier A}

lemma Rep.metric (hx : h.Rep a xs x) (hx' : h.Rep a xs' x') :
    Tendsto (fun i => dist (xs i) (xs' i) / s.D i) F.U.f (𝓝 (dist x x')) := by
  simpa only [s.distFactor_mul] using hx.dist hx'

lemma Rep.near (hx : h.Rep a xs x) (hx' : h.Rep a xs' x) :
    Tendsto (fun i => dist (xs i) (xs' i) / s.D i) F.U.f (𝓝 0) := by
  simpa only [dist_self] using hx.metric hx'

/-- Any bounded sequence asymptotically equal to a given one represents
the limit point computed with the latter sequence. -/
lemma rep_lim {g : I → ℝ} {c : ℝ} (hg : Tendsto g F.U.f (𝓝 c))
    (hb : ∀ᶠ i in F.U.f, dist (xs i) 0 / s.D i ≤ g i)
    (he : Tendsto (fun i => dist (xs i) (xs' i) / s.D i) F.U.f (𝓝 0)) :
    h.Rep a xs ((h.space a).lim xs') := by
  obtain ⟨x, hx⟩ := (h.space a).exists_lim (x := xs) (by
    obtain ⟨r, hr⟩ := exists_gt c
    refine ⟨r, (hb.and (hg.eventually (ge_mem_nhds hr))).mono fun i hi => ?_⟩
    rw [s.distFactor_mul]
    exact hi.1.trans hi.2)
  have hx' : h.Rep a xs' x :=
    hx.rep_iff.mpr (he.congr fun i => by rw [s.distFactor_mul, dist_comm])
  rw [hx'.lim_eq]
  exact hx


def mul (x : h.Carrier A) (y : h.Carrier B) : h.Carrier (A.prod B) :=
  (h.space ((E.base A).prod (E.base B))).lim
    (fun i => (h.space (E.base A)).seq x i ⊗ₑ (h.space (E.base B)).seq y i)

lemma Rep.prod (hx : h.Rep a xs x) {ys y} (hy : h.Rep b ys y) :
    h.Rep (a.prod b) (fun i => xs i ⊗ₑ ys i) (mul x y) := by
  rcases a with ⟨_, rfl⟩
  rcases b with ⟨_, rfl⟩
  apply rep_lim ((hx.metric (h.zero _)).add (hy.metric (h.zero _)))
  · refine Eventually.of_forall fun i => ?_
    rw [← add_div, ← zero_tens_zero]
    exact div_le_div_of_nonneg_right (dist_tens_le ..) (s.D_pos i).le
  · have ht := (hx.near (h.seq _ _)).add (hy.near (h.seq _ _))
    rw [add_zero] at ht
    refine squeeze_zero (fun i => div_nonneg dist_nonneg (s.D_pos i).le) (fun i => ?_) ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_tens_le ..) (s.D_pos i).le

def heatBy (x : h.Carrier A) (t : ℝ) : h.Carrier A :=
  (h.space (E.base A)).lim (fun i => warm ((h.space (E.base A)).seq x i) (t * s.T i))


private lemma scaled_warm (i : I) {A : Lab (F.K i)} (x y : State (Gs i) A) (t t' : ℝ) :
    dist (warm x t) (warm y t') / s.D i ≤ dist x y / s.D i +
      |t / s.T i - t' / s.T i| * √(rate (Gs i) A / s.R i) := by
  rw [Real.sqrt_div' _ (s.R_pos i).le, ← sub_div, abs_div, abs_of_pos (s.T_pos i),
    div_mul_div_comm, ← ULScale.D, ← add_div]
  exact div_le_div_of_nonneg_right (dist_warm_le ..) (s.D_pos i).le

lemma Rep.heatBy (hx : h.Rep a xs x)
    {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    h.Rep a (fun i => warm (xs i) (ts i)) (heatBy x t) := by
  rcases a with ⟨_, rfl⟩
  have hr := (h.tendsto_size (E.base A)).sqrt
  apply rep_lim ((hx.metric (h.zero _)).add (ht.abs.mul hr))
  · refine Eventually.of_forall fun i => ?_
    simpa only [warm_zero, zero_div, sub_zero] using scaled_warm (s := s) i (xs i) 0 (ts i) 0
  · have hh := (hx.near (h.seq _ _)).add ((ht.sub (s.tendsto_T t)).abs.mul hr)
    rw [sub_self, abs_zero, zero_mul, add_zero] at hh
    exact squeeze_zero (fun i => div_nonneg dist_nonneg (s.D_pos i).le)
      (fun _ => scaled_warm ..) hh


def longitude (x : h.Carrier A) := pairing x (heatBy 0 1)

lemma Rep.longitude (hx : h.Rep a xs x) :
    Tendsto (fun i => lon (xs i) / s.L i) F.U.f (𝓝 (longitude x)) := by
  refine (hx.pairing ((h.zero a).heatBy (s.tendsto_T 1))).congr fun i => ?_
  rw [s.distFactor_sq_mul, one_mul, ← anchor, pairing_anchor, ← s.T_mul_L,
    mul_div_mul_left _ _ (s.T_pos i).ne']

def action (g : Gate A B) (x : h.Carrier A) : h.Carrier B :=
  let a := E.base A
  let b := E.base B
  let fs := (a.exists_map b g.toMap).choose
  (h.space b).lim (fun i => pushIf (fs i) ((h.space a).seq x i))

lemma Rep.action (hx : h.Rep a xs x) (b : E.Cursor B) (g : Gate A B)
    (fs : (i : I) → Map (a.seq i) (b.seq i)) (hf : a.Reps b g (fun i => fs i)) :
    h.Rep b (fun i => pushIf (fs i) (xs i)) (action g x) := by
  rcases a with ⟨_, rfl⟩
  rcases b with ⟨_, rfl⟩
  apply rep_lim (hx.metric (h.zero _))
  · filter_upwards [hf.eventually_gate] with i hi
    obtain ⟨_, hi⟩ := hi
    rw [hi, pushIf_gate, dist_push_zero]
  · refine (hx.near (h.seq _ _)).congr' ?_
    have hf' := ((E.base A).exists_map (E.base B) g.toMap).choose_spec
    filter_upwards [hf.eventually_map_eq hf', hf.eventually_gate] with i he hi
    obtain ⟨_, hi⟩ := hi
    rw [← he, hi, pushIf_gate, pushIf_gate, dist_push]


lemma Rep.gate (hx : h.Rep a xs x) (b : E.Cursor B) (g : Gate A B)
    (fs : (i : I) → Gate (a.seq i) (b.seq i)) (hf : a.Reps b g (fun i => fs i)) :
    h.Rep b (fun i => push (fs i) (xs i)) (RateBound.action g x) := by
  simpa only [pushIf_gate] using hx.action b g (fun i => (fs i).toMap) hf

lemma Rep.eq (hx : h.Rep a xs x) (hy : h.Rep a xs' x')
    (e : ∀ᶠ i in F.U.f, xs i = xs' i) : x = x' :=
  (hx.congr e).unique hy

lemma act_trans (e : Gate A B) (f : Gate B C) (x : h.Carrier A) :
    action (e.trans f) x = action f (action e x) := by
  obtain ⟨xs, hx⟩ := h.exists_rep x
  obtain ⟨es, he⟩ := (E.base A).exists_map (E.base B) e.toMap
  obtain ⟨fs, hf⟩ := (E.base B).exists_map (E.base C) f.toMap
  refine (hx.action _ (e.trans f) (fun i => (fs i).comp (es i)) (hf.comp he)).eq
    ((hx.action _ e es he).action _ f fs hf) ?_
  filter_upwards [he.eventually_gate, hf.eventually_gate] with i he' hf'
  obtain ⟨ei, hei⟩ := he'
  obtain ⟨fi, hfi⟩ := hf'
  rw [hei, hfi, show fi.toMap.comp ei.toMap = (ei.trans fi).toMap from rfl]
  simp only [pushIf_gate, push_trans]

lemma act_prod {D} (e : Gate A C) (f : Gate B D) (x : h.Carrier A) (y : h.Carrier B) :
    action (e.prod f) (mul x y) = mul (action e x) (action f y) := by
  obtain ⟨_, hx⟩ := h.exists_rep x
  obtain ⟨_, hy⟩ := h.exists_rep y
  obtain ⟨es, he⟩ := (E.base A).exists_map (E.base C) e.toMap
  obtain ⟨fs, hf⟩ := (E.base B).exists_map (E.base D) f.toMap
  refine ((hx.prod hy).action _ (e.prod f) (fun i => (es i).prod (fs i)) (he.prod hf)).eq
    ((hx.action _ e es he).prod (hy.action _ f fs hf)) ?_
  filter_upwards [he.eventually_gate, hf.eventually_gate] with i he' hf'
  obtain ⟨ei, hei⟩ := he'
  obtain ⟨fi, hfi⟩ := hf'
  rw [hei, hfi, show ei.toMap.prod fi.toMap = (ei.prod fi).toMap from rfl]
  simp only [pushIf_gate, push_prod]

lemma warm_square (x y : h.Carrier A) (t : ℝ) :
    dist (heatBy x t) y ^ 2 =
      dist x y ^ 2 + 2 * t * (longitude x - longitude y) + t ^ 2 * h.size A := by
  obtain ⟨_, hx⟩ := h.exists_rep x
  obtain ⟨_, hy⟩ := h.exists_rep y
  have ht := s.tendsto_T (f := F.U.f) t
  refine tendsto_nhds_unique (((hx.heatBy ht).metric hy).pow 2) ?_
  have first := ((hx.metric hy).pow 2).add ((ht.const_mul 2).mul (hx.longitude.sub hy.longitude))
  refine (first.add ((ht.pow 2).mul (h.tendsto_size (E.base A)))).congr fun i => ?_
  dsimp only
  rw [s.sq_div_D, s.sq_div_D, ← sub_div, ← mul_div_assoc 2, s.mul_T_L,
    div_pow, div_mul_div_comm, ← ULScale.H, ← add_div, ← add_div, dist_warm_sq]

lemma anchor_control (e : Gate (A.prod B) (A.prod B))
    (he : ∀ a b, (e (a, b)).1 = a) (t u : ℝ) (htu : u ≤ t) :
    action e (mul (heatBy (h := h) 0 t) (heatBy 0 u)) =
      mul (heatBy 0 t) (heatBy 0 u) := by
  have hx := ((h.zero (E.base A)).heatBy (s.tendsto_T t)).prod
    ((h.zero (E.base B)).heatBy (s.tendsto_T u))
  obtain ⟨es, he'⟩ := ((E.base A).prod (E.base B)).exists_endo e
  refine (hx.gate _ e es he').eq hx ?_
  filter_upwards [he'.eventually_fst (fun x => he x.1 x.2)] with i hi
  exact (Gs i).anchor_control (es i) (fun a b => hi (a, b)) _ _
    (mul_le_mul_of_nonneg_right htu (s.T_pos i).le)


variable (h)

def build : Geo K where
  carrier := h.Carrier
  complete _ := inferInstance
  cat _ := inferInstance
  unit := by
    constructor
    intro x y
    exact (h.seq (.unit E) x).eq (h.seq _ y) (Eventually.of_forall fun _ => Subsingleton.elim ..)
  act := action
  prod := mul
  rate := h.size
  translate := heatBy
  longitude := longitude
  act_refl x := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    exact (hx.gate (E.base _) _ (fun i => .refl _) (fun _ => rfl)).eq hx
      (Eventually.of_forall fun _ => push_refl _)
  act_trans := act_trans
  act_zero e := by
    obtain ⟨es, he⟩ := (E.base _).exists_map (E.base _) e.toMap
    refine ((h.zero _).action _ e es he).eq (h.zero _) ?_
    filter_upwards [he.eventually_gate] with i hi
    obtain ⟨_, hi⟩ := hi
    rw [hi, pushIf_gate, push_zero]
  dist_act e x y := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    obtain ⟨_, hy⟩ := h.exists_rep y
    obtain ⟨es, he⟩ := (E.base _).exists_map (E.base _) e.toMap
    refine tendsto_nhds_unique ((hx.action _ e es he).metric (hy.action _ e es he))
      ((hx.metric hy).congr' ?_)
    filter_upwards [he.eventually_gate] with i hi
    obtain ⟨_, hi⟩ := hi
    rw [hi, pushIf_gate, pushIf_gate, dist_push]
  act_prod := act_prod
  act_assoc x y z := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    obtain ⟨_, hy⟩ := h.exists_rep y
    obtain ⟨_, hz⟩ := h.exists_rep z
    exact (((hx.prod hy).prod hz).gate _ _ _ ((E.base _).reps_assoc _ _)).eq
      (hx.prod (hy.prod hz)) (Eventually.of_forall fun _ => push_assoc ..)
  act_swap x y := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    obtain ⟨_, hy⟩ := h.exists_rep y
    exact ((hx.prod hy).gate _ _ _ ((E.base _).reps_swap _)).eq
      (hy.prod hx) (Eventually.of_forall fun _ => push_swap ..)
  act_unit x := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    exact ((hx.prod (h.zero (.unit E))).gate _ _ (fun _ => .prodUnit _)
      ((E.base _).reps_fst _)).eq hx (Eventually.of_forall fun _ => push_prodUnit _)
  prod_zero A B :=
    ((h.zero (E.base A)).prod (h.zero (E.base B))).eq (h.zero _)
      (Eventually.of_forall fun _ => zero_tens_zero ..)
  dist_prod x x' y y' := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    obtain ⟨_, hx'⟩ := h.exists_rep x'
    obtain ⟨_, hy⟩ := h.exists_rep y
    obtain ⟨_, hy'⟩ := h.exists_rep y'
    refine tendsto_nhds_unique (((hx.prod hy).metric (hx'.prod hy')).pow 2)
      ((((hx.metric hx').pow 2).add ((hy.metric hy').pow 2)).congr fun _ => ?_)
    dsimp only
    rw [s.sq_div_D, s.sq_div_D, s.sq_div_D, dist_tens_sq, add_div]
  longitude_zero A :=
    tendsto_nhds_unique (h.zero (E.base A)).longitude
      (tendsto_const_nhds.congr fun _ => by rw [lon_zero, zero_div])
  translate_add x t u := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    exact ((hx.heatBy (s.tendsto_T t)).heatBy (s.tendsto_T u)).eq (hx.heatBy (s.tendsto_T _))
      (Eventually.of_forall fun _ => by rw [warm_warm, add_mul])
  dist_translate := warm_square
  act_translate e x t := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    obtain ⟨es, he⟩ := (E.base _).exists_map (E.base _) e.toMap
    refine ((hx.heatBy (s.tendsto_T t)).action _ e es he).eq
      ((hx.action _ e es he).heatBy (s.tendsto_T t)) ?_
    filter_upwards [he.eventually_gate] with i hi
    obtain ⟨_, hi⟩ := hi
    rw [hi, pushIf_gate, pushIf_gate, push_warm]
  translate_prod x y t := by
    obtain ⟨_, hx⟩ := h.exists_rep x
    obtain ⟨_, hy⟩ := h.exists_rep y
    exact ((hx.prod hy).heatBy (s.tendsto_T t)).eq
      ((hx.heatBy (s.tendsto_T t)).prod (hy.heatBy (s.tendsto_T t)))
      (Eventually.of_forall fun _ => warm_tens ..)
  anchor_control := anchor_control

def buildUL : GeoUL E s Gs h.build where
  space := h.space
  rateAt := h.tendsto_size
  lon_lim := Rep.longitude
  tens_rep hx hy := Rep.prod hx hy
  warm_rep hx ht := Rep.heatBy hx ht
  pushIf_rep hx := Rep.action hx _

public theorem exists_geo (h : RateBound E s Gs) : ∃ G, Nonempty (GeoUL E s Gs G) :=
  ⟨_, ⟨h.buildUL⟩⟩

end RateBound

end OAI.NumberTheory.Langlands.EN

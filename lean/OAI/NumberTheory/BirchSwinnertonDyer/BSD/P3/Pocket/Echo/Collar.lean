module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Grade

/-!
Detection and reconstruction via two collars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {s : Faces Y.V} {x y : a.E s.val}
variable {T R : Shape} {t : ℝ → ℝ} {n j : ℕ}

open CategoryTheory.Limits
variable [limits : HasLimitsOfSize.{0,0} C] [exactLim : AB5StarOfSize.{0,0} C]
  [pres : PreservesLimitsOfSize.{0,0} (FM.embedding C)]
omit limits exactLim pres

/-!
### Collar geometry
-/

def Positive (s : Faces Y.V) (A : Pack Y) (t : ℝ → ℝ) :=
  A.U ⊆ s.val ∧ 0 < A.score s.val t

/-- Local thickness: some principal test, in the cell or overlap, can
transmit to T (at the same face). -/
def Thick (s : Faces Y.V) (k : Dial Y) (A : Pack Y) (o : Bool) (T : Shape) (t : ℝ → ℝ) :=
  ∃ z, On k s.val o A z ∧
    ∀ᶠ u in lagFilter s.val t, (z.slot A s.val).Route (T.on s.val) u

lemma positive_open : Open s.val (Positive s A) :=
  open_of_lagFilter fun _ h =>
    (Pack.score_eventually Finset.Subset.rfl (h.1 A.mem) h.2).mono fun _ e => ⟨h.1, e⟩

lemma wide_low : ((Y.kit f).wide n A).h + Y.η < 0 := by
  have ⟨lo, hi⟩ := Sweep.Knot.sizes A
  change Sweep.Knot.step A + -Y.ρ / 3 + Y.η < 0
  linarith only [lo, hi, Y.ρ_pos]

lemma trigger_wide (lt : B < A) (hb : Positive s B t) :
    Trigger ((Y.kit f).wide n) s.val A B t :=
  ⟨hb.1, lt, (lt_add_of_pos_right _ Y.η_pos).trans (wide_low.trans hb.2)⟩

lemma thick_at_height (r : T.root ∈ s.val) (h : On k s.val o A z)
    (dom : ∀ i ∈ s.val.erase A.r, T.high t A.r + T.high t i < (z.slot A s.val).height t i) :
    Thick s k A o T t := by
  have cont (U : Shape) (ru : U.root ∈ s.val) (i) (hi : i ∈ s.val) :
      Tendsto (fun u => U.height u i / exp (u A.r)) (lagFilter s.val t)
        (𝓝 (U.height t i / exp (t A.r))) := by
    simp only [Shape.height, mul_div_right_comm _ _ (exp _), ← exp_sub]
    exact (tendsto_lag hi h.root).rexp.mul
      ((U.w i).continuous.continuousAt.tendsto.comp (tendsto_lag hi ru))
  have left (i) (hi : i ∈ s.val) :
      Tendsto (fun u => T.high u i / exp (u A.r)) (lagFilter s.val t)
        (𝓝 (T.high t i / exp (t A.r))) := by
    obtain rfl | ne := eq_or_ne i T.root
    · simpa only [Shape.high_root, zero_div] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := lagFilter s.val t))
    · simpa only [Shape.high, ne, ↓reduceIte] using cont T r i hi
  have pay : ∀ᶠ u in lagFilter s.val t, ∀ i ∈ s.val.erase A.r,
      T.high u A.r + T.high u i < (z.slot A s.val).height u i := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi' := (Finset.mem_erase.mp hi).2
    have close := ((left A.r h.root).add (left i hi')).eventually_lt
      (cont (z.slot A s.val) h.root i hi') (by
        rw [← add_div]
        exact (div_lt_div_iff_of_pos_right (exp_pos _)).mpr (dom i hi))
    simpa only [← add_div, div_lt_div_iff_of_pos_right (exp_pos _)] using close
  exact ⟨z, h, pay.mono fun _ p _ i hi => (p i hi).le⟩

lemma Thick.mono (le : k ≤ k') (h : Thick s k A o T t) : Thick s k' A o T t :=
  let ⟨z, q, p⟩ := h
  ⟨z, q.mono le, p⟩

section
open Sweep.Knot
variable (hf : 1 ≤ f)
include hf

lemma cover_narrow (r : T.root ∈ s.val) :
    ∃ A, Positive s A t ∧ ∃ n, Thick s ((Y.kit f).narrow n) A false T t := by
  obtain ⟨A, a⟩ := Pack.exists_greedy s.property.1 s.property.2 t
  obtain ⟨b, H, col⟩ := Dial.collar T t a.onFace
  obtain ⟨n, p⟩ := room_grows Y b H
  have ok : Dial.OK _ f _ := (Y.legal hf).narrow_ok n
  obtain ⟨z, off, play, _, dom⟩ := col ok.toGood
    (ok.onFace (Finset.empty_subset _) s.property.1 s.property.2)
    (p 0 0 A).1 (fun i _ => (p 0 0 A).2 i) (by
      rw [a.score_eq]
      change -0 + Y.η < Y.ρ
      linarith only [(sizes A).1, (sizes A).2, Y.ρ_pos])
  exact ⟨A, ⟨a.onFace, by rw [a.score_eq]; exact Y.ρ_pos⟩, n,
    thick_at_height r ⟨⟨play, by simp⟩, s.property.1, a.onFace, off⟩ dom⟩

lemma cover_wide (r : T.root ∈ s.val) (pa : Positive s A t)
    (prior : o = true → ∃ B, B < A ∧ Positive s B t) :
    ∀ᶠ n in atTop, Thick s ((Y.kit f).wide n) A o T t := by
  obtain ⟨b, H, col⟩ := Dial.collar T t pa.1
  obtain ⟨n, p⟩ := room_grows Y b H
  obtain ⟨pb, pH⟩ := p (Y.ρ/2) (-Y.ρ/3) A
  have ok : Dial.OK _ f _ := (Y.legal hf).wide_ok n
  obtain ⟨z, off, play, bk, dom⟩ := col ok.toGood
    (ok.onFace (Finset.empty_subset _) s.property.1 s.property.2)
    pb (fun i _ => pH i) (by
      change -(Y.ρ/2) + Y.η < _
      linarith only [pa.2, (sizes A).1, (sizes A).2, Y.ρ_pos])
  filter_upwards [eventually_ge_atTop n] with j hj
  refine Thick.mono ((Y.legal hf).wide_mono hj)
    (thick_at_height r ⟨⟨play, ?_⟩, s.property.1, pa.1, off⟩ dom)
  intro e
  obtain ⟨B, lt, pos⟩ := prior e
  exact bk ⟨B, lt, pos.1, wide_low.trans pos.2⟩

lemma On.positive (h : On ((Y.kit f).narrow n) s.val o A z)
    (p : (z.slot A s.val).Foot t) : Positive s A t := by
  have ok : Dial.OK _ f _ := (Y.legal hf).narrow_ok n
  have d : -0 < A.score s.val t := (h.eligible ok.toGood p).2
  exact ⟨h.packed, by simpa using d⟩

end

lemma narrow_depth : z.depth A ((Y.kit f).narrow n A) f = ⊤ :=
  Tile.depth_top rfl

lemma wide_depth : z.depth A ((Y.kit f).wide n A) f = ⊤ :=
  Tile.depth_top rfl

/-!
### Reading thick tests
-/

lemma Thick.eventually (h : Thick s k A o T t) :
    ∀ᶠ u in lagFilter s.val t, Thick s k A o T u :=
  let ⟨_, hz, p⟩ := h
  (eventually_lagFilter p).mono fun _ q => ⟨_, hz, q⟩

lemma Thick.path (r : T.root ∈ s.val)
    (p : (T.on s.val).Path (R.on s.val)) (h : Thick s k A o T t) :
    Thick s k A o R t :=
  let ⟨_, hz, sends⟩ := h
  ⟨_, hz, sends.mono fun _ q =>
    q.trans (hz.packed A.mem) r (by rfl) (by rfl) (p.pays _)⟩

lemma Thick.loosen (h : Thick s k A o T t) : Thick s k A false T t :=
  let ⟨_, hz, p⟩ := h
  ⟨_, hz.loosen, p⟩

lemma Thick.hear (r : T.root ∈ s.val) (h : Thick s k A o T t)
    (p : Heard a k s.val o A t x y) :
    a.Mute (T.on s.val) t x y := by
  obtain ⟨z, hz, sends⟩ := h
  have v := (p z hz).via hz.live ⟨s.property.1, r⟩ (by rfl) sends
  erw [Vox.via_refl, Vox.via_refl] at v
  exact v

lemma heard_full (full : ∀ z : Tile Y, z.depth A (k A) f = ⊤)
    (hx : x-y ∈ blank a k s.val o A) :
    Heard a k s.val o A t x y := by
  intro z hz
  apply Arena.Mute.of_read hz.live
  apply sub_mem_whole.mp
  have h := mem_blank.mp hx z hz
  rw [cut, full] at h
  exact h

/-- Narrow collar: readings detect ambient elements. -/
lemma detect (hx : ∀ n A, x ∈ blank a ((Y.kit f).narrow n) s.val false A) : x = 0 := by
  obtain ⟨r, hr⟩ := s.property.2
  apply a.full.detect s.property.1 hr
  intro w
  rw [← map_zero (a.read ..)]
  apply Arena.Mute.detect ⟨s.property.1, hr⟩
  intro t _
  obtain ⟨A, _, n, h⟩ := cover_narrow (f := f)
    (s := s) (t := t) (T := ⟨s.val, r, w⟩) a.basic.one_fee hr
  refine h.hear hr (heard_full (fun _ => narrow_depth) ?_)
  simpa using hx n A

/-!
### Wide collar
-/

/-- Representatives of a compatible family through the wide stages. -/
structure Family (a : Arena C (Y.fielding f)) (s : Faces Y.V) (u : ℕ → Tuple a s.val) :
    Prop where
  compat n : Compatible a ((Y.kit f).wide n) s.val (u n)
  limit n j : n ≤ j → ∀ A, u j A - u n A ∈ blank a ((Y.kit f).wide n) s.val false A

/-- Offer the representative at (A, n) over the open set where A has positive
score and is already thick enough at stage n for reading T locally. -/
def Speaks (s : Faces Y.V) (f : ℝ) (T : Shape) (d : Pack Y × ℕ) (t : ℝ → ℝ) :=
  Positive s d.1 t ∧ Thick s ((Y.kit f).wide d.2) d.1 false T t

lemma speaks_open (d : Pack Y × ℕ) : Open s.val (Speaks s f T d) :=
  positive_open.and (open_of_lagFilter fun _ h => h.eventually)

lemma speaks_cover (hf : 1 ≤ f) (r : T.root ∈ s.val) :
    ∃ d, Speaks s f T d t := by
  obtain ⟨A, pa, _⟩ := cover_narrow (s := s) (t := t) hf r
  obtain ⟨n, h⟩ := (cover_wide (o := false) hf r pa (by simp)).exists
  exact ⟨(A, n), pa, h⟩

namespace Family

variable {u : ℕ → Tuple a s.val} (h : Family a s u)
include h

lemma later (r : T.root ∈ s.val) (d : Speaks s f T (A, n) t) (le : n ≤ j) :
    a.Mute (T.on s.val) t (u j A) (u n A) :=
  d.2.hear r (heard_full (fun _ => wide_depth) (h.limit n j le A))

lemma agree_prior (r : T.root ∈ s.val) (d : Speaks s f T (A, n) t)
    (d' : Speaks s f T (B, j) t) (lt : B < A) :
    a.Mute (T.on s.val) t (u n A) (u j B) := by
  obtain ⟨l, th, le, le'⟩ := ((cover_wide (o := true) (show 1 ≤ f from a.basic.one_fee)
    r d.1 (fun _ => ⟨B, lt, d'.1⟩)).and
    ((eventually_ge_atTop n).and (eventually_ge_atTop j))).exists
  have mid := h.compat l A B _ (trigger_wide lt d'.1)
  exact (h.later r d le).symm.trans ((th.hear r mid).trans (h.later r d' le'))

/-- Offers agree at every germ of T, by using a common later stage. -/
lemma agree (r : T.root ∈ s.val) (d : Speaks s f T (A, n) t)
    (d' : Speaks s f T (B, j) t) :
    a.Mute (T.on s.val) t (u n A) (u j B) := by
  rcases lt_trichotomy B A with lt | rfl | lt
  · exact h.agree_prior r d d' lt
  · exact (h.later r d (le_max_left n j)).symm.trans (h.later r d' (le_max_right ..))
  · exact (h.agree_prior r d' d lt).symm

/-- This representative realizes the proposed section for shape T. -/
def Realizes (s : Faces Y.V) (u : ℕ → Tuple a s.val) (T : Shape) (x : a.E s.val) :=
  ∀ A n t, Speaks s f T (A, n) t → a.Mute (T.on s.val) t x (u n A)

include limits exactLim pres in
/-- Glue offers for each shape. -/
lemma slot (r : T.root ∈ s.val) : ∃ x, Realizes s u T x := by
  obtain ⟨x, hx⟩ := Arena.Panel.drivers (T := T.on s.val) ⟨s.property.1, r⟩ (Speaks s f T)
    Arena.Panel.slot_full (fun d => u d.2 d.1)
    speaks_open (fun _ _ _ => speaks_cover a.basic.one_fee r)
    (fun _ _ _ _ _ d d' => h.agree r d d')
  exact ⟨x, fun A n t d => (hx (A, n) t d).top ()⟩

/-- The proposed sections respect restrictions, even root-changing.
Compare locally using an offer already speaking for the source. -/
lemma path (rt : T.root ∈ s.val) (rr : R.root ∈ s.val)
    (p : (T.on s.val).Path (R.on s.val)) (hx : Realizes s u T x) :
    Realizes s u R x := by
  intro A n t d
  obtain ⟨⟨B, j⟩, d'⟩ := speaks_cover (s := s) (f := f) (t := t) a.basic.one_fee rt
  have goal := (hx _ _ _ d').path ⟨s.property.1, rt⟩ ⟨s.property.1, rr⟩ p
  erw [Vox.via_refl, Vox.via_refl] at goal
  exact goal.trans (h.agree rr ⟨d'.1, d'.2.path rt p⟩ d)

omit h in
lemma equal (r : T.root ∈ s.val) (hx : Realizes s u T x) (hy : Realizes s u T y) :
    a.read (T.on s.val) ⊤ x = a.read (T.on s.val) ⊤ y := by
  refine Arena.Mute.detect ⟨s.property.1, r⟩ (fun t _ => ?_)
  obtain ⟨⟨B, j⟩, d⟩ := speaks_cover (s := s) (f := f) (t := t) a.basic.one_fee r
  exact (hx B j t d).trans (hy B j t d).symm

include limits exactLim pres

/-- Global section at any one root, thus all. -/
lemma global : ∃ x, ∀ T, T.root ∈ s.val → Realizes s u T x := by
  obtain ⟨r, hr⟩ := s.property.2
  let T : Shape := ⟨s.val, r, 0⟩
  choose z hz using (fun w => h.slot (T := T.atW w) hr)
  let data : (Arena.Panel.ambient T).Data a := fun _ => z
  have values : Arena.Panel.Values (fun _ => True) data :=
    fun _ _ _ v _ w _ le => equal hr (hz v) (h.path hr hr le.path (hz w))
  have live : (Y.fielding f).Live T := ⟨s.property.1, hr⟩
  obtain ⟨x, hx⟩ := values.global live Arena.Panel.ambient_full
  refine ⟨x, fun R rr => ?_⟩
  obtain ⟨w, p⟩ := Shape.exists_source_one T (R.on s.val) hr (by rfl)
  apply h.path (T := T.atW w) hr rr p
  intro A n t d
  exact (Arena.Mute.of_read (live.atW w)
    (hx w w ⟨(T.atW w).over_self, fun _ _ => trivial⟩).symm).trans (hz w A n t d)

end Family

include limits exactLim pres in
/-- Read back the narrow data: on its footprint each narrow cell test
supplies its own offer. -/
lemma collar (v : ℕ → Band a) (mem : ∀ n, v n ∈ solution a ((Y.kit f).wide n) s.val)
    (lim : ∀ n j, n ≤ j → ∀ A,
      v j s.val A - v n s.val A ∈ blank a ((Y.kit f).wide n) s.val false A) :
    ∃ y, ∀ n A, v n s.val A - y ∈ blank a ((Y.kit f).narrow n) s.val false A := by
  have h : Family a s (fun n => v n s.val) :=
    ⟨fun n => (mem_solution.mp (mem n)).good _ (by rfl) s.property.1, lim⟩
  obtain ⟨y, hy⟩ := h.global
  have hf : 1 ≤ f := a.basic.one_fee
  refine ⟨y, fun n A => mem_blank.mpr fun z hz => ?_⟩
  rw [cut, narrow_depth]
  apply sub_mem_whole.mpr
  refine Arena.Mute.detect hz.live (fun t ht => ?_)
  exact (hy (z.slot A s.val) (hz.packed A.mem) A n t
    ⟨hz.positive hf ht, z, hz.mono ((Y.legal hf).widen n),
      .of_forall (Shape.Path.refl _).pays⟩).symm

/-!
### Final properties
-/

/-- Measurements detect cell readings. -/
lemma deep (h : ∀ n : ℕ, x ∈ blank a ((Y.kit f).depth n) s.val o A) :
    x ∈ blank a ((Y.kit f).depth ⊤) s.val o A := by
  apply mem_blank.mpr
  intro z hz
  have active (n : ℕ) : On ((Y.kit f).depth n) s.val o A z :=
    (on_same (Sweep.Knot.depth_same Y f n A) (fun _ => rfl)).mpr hz
  have hf : 1 ≤ f := a.basic.one_fee
  have g : Dial.OK _ f _ := (Y.legal hf).depth_ok (↑(0:ℕ))
  obtain ⟨d, q, _⟩ := (active 0).paid_depth g (Y.base_paid f)
  have ok := (active 0).ok g.toGood
  rw [q] at ok
  refine LinearMap.mem_ker.mpr ?_
  rw [Tile.depth_top rfl]
  apply a.basic.separate ok x
  intro e le
  obtain ⟨n, b⟩ := Sweep.Knot.depth_grows Y f A z.charge e
  exact a.cut_zero (ok.grow (WithTop.coe_le_coe.mpr le)) b
    (LinearMap.mem_ker.mp (mem_blank.mp (h n) z (active n)))

include limits exactLim pres

theorem ready (a : Arena C (Y.fielding f)) : (furnace a).Ready where
  grade _ _ g _ := grade g
  solves _ _ g _ := solves g
  move _ _ _ g g' le _ _ := move g g' le
  asleep _ _ g h _ _ _ := asleep g h
  diag_at A s t e x :=
    congrFun (broadcast_apply (a := a) (s := s.val) (s' := t.val) x (leOfHom e)) A
  deep _ _ _ _ := deep
  detect _ _ := detect
  collar _ v mem lim := collar v mem lim

end Echo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

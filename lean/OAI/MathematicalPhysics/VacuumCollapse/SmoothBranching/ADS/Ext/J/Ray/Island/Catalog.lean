module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island.Birth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island.Marker

/-!
# The shelf of fields for an island

First: packing single-station stamp constructions over disjoint pitch (`q 2`)
regions. In particular the core encoder and decoder can work on a **single**
station at a time. No dependence here on the method of making single stamps.

Then: filtering the input fields of our recipe.

We arrange exact periods in the archive, recovering K periods at all zooms.
This also lets us restrict our receipt tests to fundamental boxes (with
readable endpoints; in particular the frame frequency is positive in K).

For navigating station islands (incl. manuscript locators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Pack
open ZoomCalc Plate Ultra

def val {R : Type} (g : Graft R) (x : Pt R) := (g.cover x, g.H x, g.Y x)

def empty {R : Type} [Zero R] : Graft R := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

def null (f : Plate.Frame ℝ) : Stamp := ⟨f, fun _ => empty⟩

def pitch {R : Type} (x : Pt R) := x.1 2

variable [Zoom]
variable {w : ℝ} {p : Plate.Frame K} {a : T.Glide.Ann K} {g : Graft K} {r : Hy Stamp}

theorem repsVal {v : Hy (Graft ℝ)} (h : g.Reps v)
    {x : Point} {y : Hy (Pt ℝ)} (hx : x ∈ slit) (hy : Reads x y) :
    Reads (val g x) (val v y) :=
  (h.cover hx hy).pair ((h.H hx hy).pair (h.Y hx hy))

def standard (w : ℝ) : Hy ℝ := rep (mon (w+1))

theorem repsStandard (h : Inscribed r w g) : g.Reps (r.render (standard w)) :=
  h _ (lt_add_one _) _ _ (.mon _) (.rep _)

theorem null_inscribed (hr : Ev (r = null r.frame)) : Inscribed r w empty :=
  fun _ _ _ _ _ _ => ⟨
    fun _ _ _ _ => Reads.zero.congr (hr.mono fun e => by simp only; rw [e]; rfl),
    fun _ _ _ _ => Reads.zero.congr (hr.mono fun e => by simp only; rw [e]; rfl),
    fun _ _ _ _ => Reads.zero.congr (hr.mono fun e => by simp only; rw [e]; rfl)⟩

theorem empty_fit (hw : 0 ≤ w) : empty.AnnFit w p a := by
  have reg : Regular w (fun _ => 0) :=
    ⟨hw, fun {_} _ {_} _ => (mul_zero _).symm,
      fun _ _ => Hol.const 0, LiftsOn.const 0, Paid.zero⟩
  exact {
    regular_cover := ⟨hw, fun {_} _ {_} _ => rfl, reg.hol, reg.lifts, reg.paid⟩
    regular_H := reg
    regular_Y := reg
    time_cover := fun _ _ _ _ => rfl
    time_H := fun _ _ _ _ => rfl
    time_Y := fun _ _ _ _ => rfl
    full := fun _ _ _ => rfl
    axial := fun _ _ _ => rfl
    spin_H := fun _ _ _ _ => rfl
    spin_Y := fun _ _ _ _ => rfl
    longitude_H := fun _ _ _ _ => rfl
    longitude_Y := fun _ _ _ _ => rfl
    loop_cover := fun _ _ _ _ => rfl
    loop_H := fun _ _ _ _ => rfl
    loop_Y := fun _ _ _ _ => rfl
    support := fun _ _ h => (h ⟨rfl, rfl, rfl⟩).elim
    integral := fun x _ => by
      rw [drift, ←difZ_const (Graft.pen x) x (charVec empty.H x)]
      apply difZ_congr_line (Filter.Eventually.of_forall fun _ => ?_)
      simp [Graft.pen, charVec, dx, empty]
    small := fun _ _ => by simp only [empty, abs_zero]; positivity }

section glue
variable (w) (G : Set K → Graft K)

def glue : Graft K :=
  ⟨fun x => (G (disc w (pitch x))).cover x,
   fun x => (G (disc w (pitch x))).H x,
   fun x => (G (disc w (pitch x))).Y x⟩

private theorem glue_fit (h : ∀ x : K, (G (disc w x)).AnnFit w p a)
    (hr : Inscribed r w (glue w G)) : (glue w G).AnnFit w p a := by
  have e {x y : Point} (hy : y ∈ disc w x) : disc w (pitch y) = disc w (pitch x) :=
    disc_eq (mem_disc.mpr ((mem_disc.mp hy).fst.apply 2))
  have sh (x : Point) (t : K) : pitch (shift t x) = pitch x := by simp [pitch, shift]
  have sl1 (x : Point) (t : K) : pitch (Graft.slide 1 t x) = pitch x := by simp [pitch, Graft.slide]
  have sl3 (x : Point) (t : K) : pitch (Graft.slide 3 t x) = pitch x := by simp [pitch, Graft.slide]
  refine {
    regular_cover := {
      nonneg := (h 0).regular_cover.nonneg
      conic := fun {x} hx {_} hs => (h (pitch x)).regular_cover.conic hx hs
      hol := fun x hx => ((h (pitch x)).regular_cover.hol x hx).congr fun y hy => by
        simp only [glue, e hy]
      lifts := LiftsOn.mono ⟨_, (repsStandard hr).cover⟩ band_subset_slit
      paid := fun x hx => (h (pitch x)).regular_cover.paid x hx }
    regular_H := {
      nonneg := (h 0).regular_cover.nonneg
      conic := fun {x} hx {_} hs => (h (pitch x)).regular_H.conic hx hs
      hol := fun x hx => ((h (pitch x)).regular_H.hol x hx).congr fun y hy => by
        simp only [glue, e hy]
      lifts := LiftsOn.mono ⟨_, (repsStandard hr).H⟩ band_subset_slit
      paid := fun x hx => (h (pitch x)).regular_H.paid x hx }
    regular_Y := {
      nonneg := (h 0).regular_cover.nonneg
      conic := fun {x} hx {_} hs => (h (pitch x)).regular_Y.conic hx hs
      hol := fun x hx => ((h (pitch x)).regular_Y.hol x hx).congr fun y hy => by
        simp only [glue, e hy]
      lifts := LiftsOn.mono ⟨_, (repsStandard hr).Y⟩ band_subset_slit
      paid := fun x hx => (h (pitch x)).regular_Y.paid x hx }
    full := fun x => (h (pitch x)).full x
    support := fun x => (h (pitch x)).support x
    small := fun x => (h (pitch x)).small x
    axial := fun x hx t => by simp only [glue, sl1]; exact (h _).axial _ hx _
    time_cover := fun _ ht _ hx => by simp only [glue, sh]; exact (h _).time_cover _ ht _ hx
    time_H := fun _ ht _ hx => by simp only [glue, sh]; exact (h _).time_H _ ht _ hx
    time_Y := fun _ ht _ hx => by simp only [glue, sh]; exact (h _).time_Y _ ht _ hx
    spin_H := fun _ ht _ hx => by simp only [glue, sl1]; exact (h _).spin_H _ ht _ hx
    spin_Y := fun _ ht _ hx => by simp only [glue, sl1]; exact (h _).spin_Y _ ht _ hx
    longitude_H := fun _ ht _ hx => by simp only [glue, sl1]; exact (h _).longitude_H _ ht _ hx
    longitude_Y := fun _ ht _ hx => by simp only [glue, sl1]; exact (h _).longitude_Y _ ht _ hx
    loop_cover := fun _ ht _ hx => by simp only [glue, sl3]; exact (h _).loop_cover _ ht _ hx
    loop_H := fun _ ht _ hx => by simp only [glue, sl3]; exact (h _).loop_H _ ht _ hx
    loop_Y := fun _ ht _ hx => by simp only [glue, sl3]; exact (h _).loop_Y _ ht _ hx
    integral := ?_ }
  intro x hx
  have eH (v) : difZ (glue w G).H x v = difZ (G (disc w (pitch x))).H x v := by
    refine difZ_congr ?_ _
    filter_upwards [disc_mem_nhdsZ w] with y hy
    simp only [glue, e hy]
  rw [←(h (pitch x)).integral x hx]
  unfold drift charVec dp dx
  simp only [eH]
  refine difZ_congr ?_ _
  filter_upwards [disc_mem_nhdsZ w] with y hy
  simp only [Pi.add_apply, glue, e hy]

end glue

def Matches (q b : ℝ) (r s : Stamp) : Prop :=
  ∀ u y, |pitch y - b| ≤ q⁻¹ → val (r.render u) y = val (s.render u) y

/-- Extend a rule (for a single station) to allow clearance-separated unions. -/
abbrev extend (R : Rule) : Rule where
  lic A P stamp := ∀ b, ∃ s, s.frame = stamp.frame ∧
    (R.lic A P s ∨ s = null s.frame) ∧ Matches stamp.frame.q b stamp s

structure Basis (w : ℝ) (a : T.Glide.Ann K) (A P : Hy ℝ)
    (p : Plate.Frame K) (f : Hy (Plate.Frame ℝ)) : Prop where
  hw : 0 ≤ w
  ha : Reads a.a A
  hp : Reads a.pdag P
  sane : Ev f.Sane
  link : p.Link f
  price : Price (-w) p.q
  freq : 0 < p.freq
  m : 0 < p.m
  int : IntK p.m

variable {A P : Hy ℝ} {f : Hy (Plate.Frame ℝ)} {R : Rule}

/-- Zonal inscription. -/
def Echo (w : ℝ) (r : Hy Stamp) (S : Set K) (g : Graft K) : Prop :=
  ∀ d, w < d → ∀ (t : K) (u : Hy ℝ), ExactPrice d t → Reads t u →
    ∀ (x : Point) (y : Hy (Pt ℝ)), x ∈ slit → Reads x y → pitch x ∈ S →
      Reads (val g x) (val (r.render u) y)

theorem Basis.q (h : Basis w a A P p f) : 1 ≤ p.q :=
  Reads.one.le h.link.q (h.sane.mono (·.q))

theorem Basis.qpos (h : Basis w a A P p f) : 0 < p.q := zero_lt_one.trans_le h.q

theorem Basis.change (h : Basis w a A P p f)
    {f' : Hy (Plate.Frame ℝ)} (he : Ev (f = f')) : Basis w a A P p f' :=
  { h with
    sane := (h.sane.and he).mono fun i => i.2 ▸ i.1
    link := ⟨h.link.lo.congr (he.mono (congrArg _)),
      h.link.hi.congr (he.mono (congrArg _)),
      h.link.q.congr (he.mono (congrArg _)),
      h.link.freq.congr (he.mono (congrArg _)),
      h.link.m.congr (he.mono (congrArg _))⟩ }

theorem Basis.sound (h : Basis w a A P p r.frame)
    (hs : @IslandTheory R) (hr : Ev (R.lic A P r)) :
    ∃ g : Graft K, g.AnnFit w p a ∧ Inscribed r w g :=
  @IslandTheory.sound R hs _ _ h.hw _ _ _ h.ha h.hp _ h.sane hr
    _ h.link h.price h.freq h.m h.int

theorem Basis.echo (h : Basis w a A P p r.frame)
    (hs : @IslandTheory R) (hr : Ev ((extend R).lic A P r)) (b : K) :
    ∃ g : Graft K, g.AnnFit w p a ∧ Echo w r (disc w b) g := by
  obtain ⟨s, h'⟩ := ev_exists.mp (hr.mono fun hi => hi (rep b))
  have : ∃ g : Graft K, g.AnnFit w p a ∧ Inscribed s w g := by
    rcases ev_or.mp h'.right.left with hL|hN
    · exact (h.change (h'.left.mono Eq.symm)).sound hs hL
    · exact ⟨empty, empty_fit h.hw, null_inscribed hN⟩
  obtain ⟨g, hg, hins⟩ := this
  refine ⟨g, hg, fun d hd t u ht hu x y hx hy hm => ?_⟩
  have low : Low w p.q⁻¹ := neg_neg w ▸ h.price.inv h.qpos.ne'
  have lt : |pitch x - b| < p.q⁻¹ := by
    simpa only [abs_of_pos (inv_pos.mpr h.qpos)] using (mem_disc.mp hm).abs_lt low
  have elt : Ev (|pitch y - rep b| < r.frame.q⁻¹) :=
    ((hy.fst.apply 2).sub (.rep b)).abs.ev_lt (h.link.q.inv h.qpos.ne') lt
  exact (repsVal (hins d hd t u ht hu) hx hy).congr
    ((h'.right.right.and elt).mono fun i => (i.1 u y i.2.le).symm)

omit [Zoom] in
theorem extend_sound (hs : @IslandTheory R) : @IslandTheory (extend R) := by
  refine @IslandTheory.mk (extend R) ?_
  intro inst w hw A P a ha hp r hsane hr p hlink hprice hfreq hm hint
  have h : Basis w a A P p r.frame := ⟨hw, ha, hp, hsane, hlink, hprice, hfreq, hm, hint⟩
  have (S : Set K) :
      ∃ g : Graft K, ∀ x, S = disc w x → g.AnnFit w p a ∧ Echo w r S g := by
    by_cases hS : ∃ x, S = disc w x
    · obtain ⟨x, rfl⟩ := hS
      obtain ⟨g, hg⟩ := h.echo hs hr x
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨empty, fun x e => (hS ⟨x, e⟩).elim⟩
  choose G hG using this
  have hi : Inscribed r w (glue w G) := by
    intro d hd t u ht hu
    have hv {x : Point} {y : Hy (Pt ℝ)} (hx : x ∈ slit) (hy : Reads x y) :
        Reads (val (glue w G) x) (val (r.render u) y) :=
      (hG _ (pitch x) rfl).2 d hd t u ht hu x y hx hy mem_disc_self
    exact ⟨fun _ hx _ hy => (hv hx hy).fst,
      fun _ hx _ hy => (hv hx hy).snd.fst, fun _ hx _ hy => (hv hx hy).snd.snd⟩
  exact ⟨_, glue_fit w G (fun x => (hG _ x rfl).1) hi, hi⟩

/-! ## Birth

Take single-station stamps with pitch footprint separated from each other.
No geometry of the footprints needed. Select nonzero outputs when rendering.
-/

section combine
omit [Zoom]
variable {I : Type} (T : Finset I) (S : I → Stamp)

open Classical in
def pick (u : ℝ) (y : Pt ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ i ∈ T, val ((S i).render u) y ≠ 0 then
    val ((S h.choose).render u) y else 0

def combine (f : Plate.Frame ℝ) : Stamp :=
  ⟨f, fun u => ⟨fun y => (pick T S u y).1,
    fun y => (pick T S u y).2.1, fun y => (pick T S u y).2.2⟩⟩

def Active (s : Stamp) (y : Pt ℝ) : Prop :=
  ∃ u, val (s.render u) y ≠ 0

def Clear (q : ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ x y, Active (S i) x → Active (S j) y →
    |pitch x - pitch y| ≤ 2*q⁻¹ → i = j

variable {T S} {u q : ℝ} {x y : Pt ℝ} {i : I}

theorem Clear.pick_eq (h : Clear T S q)
    (hi : i ∈ T) (hx : Active (S i) x) (hxy : |pitch x - pitch y| ≤ 2*q⁻¹) :
    pick T S u y = val ((S i).render u) y := by
  unfold pick; split
  · rename_i e
    rw [← h _ hi _ e.choose_spec.1 x y hx ⟨u, e.choose_spec.2⟩ hxy]
  · rename_i e
    symm
    by_contra hn
    exact e ⟨i, hi, hn⟩

theorem Clear.license {A P : ℝ} {f : Plate.Frame ℝ} (h : Clear T S f.q)
    (hs : ∀ i ∈ T, (S i).frame = f ∧ R.lic A P (S i)) :
    (extend R).lic A P (combine T S f) := by
  intro b
  by_cases hc : ∃ i ∈ T, ∃ x, Active (S i) x ∧ |pitch x - b| ≤ f.q⁻¹
  · obtain ⟨i, hi, x, hx, d⟩ := hc
    refine ⟨S i, (hs i hi).1, .inl (hs i hi).2, fun u y d' => h.pick_eq hi hx ?_⟩
    change _ ≤ f.q⁻¹ at d'
    rw [abs_le] at d d' ⊢
    constructor <;> linarith
  · refine ⟨null f, rfl, .inr rfl, fun u y d => ?_⟩
    change pick T S u y = 0
    unfold pick; split
    · rename_i e
      obtain ⟨i, hi, hy⟩ := e
      exact (hc ⟨i, hi, y, ⟨u, hy⟩, d⟩).elim
    · rfl

theorem picked (T : Finset I) (S : I → Stamp) (u : ℝ) (y : Pt ℝ) :
    pick T S u y = 0 ∨ ∃ i ∈ T, pick T S u y = val ((S i).render u) y := by
  unfold pick; split
  · rename_i e
    exact .inr ⟨_, e.choose_spec.1, rfl⟩
  · exact .inl rfl

end combine
structure Parcel (R : Rule) (w : ℝ) (A P : Hy ℝ) (f : Hy (Plate.Frame ℝ)) (H : Graph)
    (F : Set K) (D : Set Point) (r : Hy Stamp) : Prop where
  valid : Ev (r.frame = f ∧ R.lic A P r)
  footprint (y : Hy (Pt ℝ)) : Ev (Active r y) → ∃ b ∈ F, Reads b (pitch y)
  decodes : ∃ g : Graft K, Inscribed r w g ∧
    (∀ x ∈ slit, g.H x = g.cover x * H x) ∧
    ∀ x ∈ slit, x ∈ D → g.cover x = 1

/-- An encodable collection of single-station parcels. -/
structure Parcels (R : Rule) (w : ℝ) (a : T.Glide.Ann K) (A P : Hy ℝ)
    (p : Plate.Frame K) (f : Hy (Plate.Frame ℝ)) (H : Graph) (I : Tablet)
    (F : I → Set K) (D : I → Set Point) (S : Hy (I.R → Stamp)) : Prop
    extends Basis w a A P p f where
  parcel {i : I} {j : Hy I.R} : Reads i j → Parcel R w A P f H (F i) (D i) (S j)
  clear (i j : I) : ∀ x ∈ F i, ∀ y ∈ F j, |x - y| ≤ 2*p.q⁻¹ → i = j

variable {H : Graph} {I : Tablet} {F : I → Set K} {D : I → Set Point}
  {S : Hy (I.R → Stamp)}

namespace Parcels
variable (h : Parcels R w a A P p f H I F D S)
include h
theorem ev_clear : Ev (Clear (tableZ I) S f.q) := by
  simp only [Clear, ev_forall, ev_imp]
  intro i' hi j' hj x y hx hy hxy
  obtain ⟨i, hi⟩ := (tabulates I).sound hi
  obtain ⟨j, hj⟩ := (tabulates I).sound hj
  obtain ⟨_, hm, hr⟩ := (h.parcel hi).footprint x hx
  obtain ⟨_, hm', hr'⟩ := (h.parcel hj).footprint y hy
  exact (hi.eq_iff hj).mp (h.clear i j _ hm _ hm'
    ((hr.sub hr').abs.le ((Reads.ofNat 2).mul (h.link.q.inv h.qpos.ne')) hxy))

theorem ev_license : Ev ((extend R).lic A P (combine (tableZ I) S f)) := by
  have hL : Ev (∀ j ∈ tableZ I, (S j).frame = f ∧ R.lic A P (S j)) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
    obtain ⟨_, hj⟩ := (tabulates I).sound hj
    exact (h.parcel hj).valid
  exact (h.ev_clear.and hL).mono fun i => i.1.license i.2

theorem decodes (hg : Inscribed (combine (tableZ I) S f) w g)
    (x : Point) (hx : x ∈ slit) : g.H x = g.cover x * H x ∧
      ∀ i, x ∈ D i → g.cover x = 1 := by
  have hr : Reads (val g x) (pick (tableZ I) S (standard w) (rep x)) :=
    repsVal (repsStandard hg) hx (.rep x)
  constructor
  · rcases ev_or.mp (.of_forall (picked (tableZ I) S (standard w) (rep x))) with h0|he
    · obtain ⟨hc, hH, _⟩ := (show g.cover x = 0 ∧ g.H x = 0 ∧ g.Y x = 0 from by
        simpa only [val, Prod.mk_eq_zero] using hr.eq Reads.zero h0)
      rw [hc, hH, zero_mul]
    obtain ⟨j, hj⟩ := ev_exists.mp he
    obtain ⟨_, hi⟩ := (tabulates I).sound hj.left
    obtain ⟨g', hg', hd, _⟩ := (h.parcel hi).decodes
    have e := hr.eq (repsVal (repsStandard hg') hx (.rep x)) hj.right
    simp only [val, Prod.mk.injEq] at e
    rw [e.1, e.2.1]
    exact hd _ hx
  · intro i hi
    obtain ⟨g', hg', _, hd⟩ := (h.parcel (.rep i)).decodes
    have hr' := repsVal (repsStandard hg') hx (.rep x)
    have act : Ev (Active (S (rep i)) (rep x)) := by
      have hp : 0 < (val g' x).1 := show 0 < g'.cover x by rw [hd x hx hi]; exact zero_lt_one
      exact (Reads.zero.ev_lt hr'.fst hp).mono fun hpos =>
        ⟨standard w, fun e => hpos.ne' (congrArg Prod.fst e)⟩
    suffices e : val g x = val g' x from (congrArg Prod.fst e).trans (hd x hx hi)
    apply hr.eq hr'
    filter_upwards [h.ev_clear, (Reads.rep i).mem_tableZ, act, h.sane] with _ hc hm ha hs
    refine hc.pick_eq hm ha ?_
    have := hs.q
    rw [sub_self, abs_zero]
    positivity

theorem send (hs : @IslandTheory R) :
    ∃ (stamp : Hy Stamp) (g : Graft K),
      Ev (stamp.frame = f) ∧ Ev (stamp.frame.Sane) ∧
      Ev ((extend R).lic A P stamp) ∧ g.AnnFit w p a ∧ Inscribed stamp w g ∧
      ∀ x ∈ slit, g.H x = g.cover x * H x ∧ ∀ i, x ∈ D i → g.cover x = 1 := by
  obtain ⟨g, hg, hi⟩ := Basis.sound h.toBasis (extend_sound hs) h.ev_license
  exact ⟨_, g, .of_forall rfl, h.sane, h.ev_license, hg, hi, h.decodes hi⟩

end Parcels
end Pack
end

open ZoomCalc Ultra T.Glide

abbrev Quad (R : Type) := Fin 4 → R
abbrev Pair (R : Type) := R × R
abbrev Triple (R : Type) := Fin 3 → R

variable [Zoom]

def tempo (p : Plate.Frame K) : Tempo := ⟨p.freq, p.m⟩

namespace Cell

def index : Fin 3 → Fin 4 := ![0, 1, 3]
omit [Zoom] in
theorem inj : Function.Injective index := by decide

def step {R : Type} [Field R] (τ : R) (p : Plate.Frame R) : Triple R :=
  ![τ / p.freq, τ / p.m, τ]

def steps (p : Plate.Frame K) := step (2*K.pi) p

def lengths (p : Plate.Frame ℝ) := step (2*Real.pi) p

def jump {R : Type} [Zero R] (s : Triple R) (i : Fin 3) : Quad R := Pi.single (index i) (s i)

theorem tau_pos : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos
theorem tau : Reads (2*K.pi) (2*Real.pi) := (Reads.ofNat 2).mul (.real Real.pi)

def Zone {R : Type} [LinearOrder R] [AddGroup R] (s : Triple R) (q : Quad R) : Prop :=
  ∀ i, |q (index i)| < s i

variable {w : ℝ} {a : Ann K} {A P : Hy ℝ} {p : Plate.Frame K} {f : Hy (Plate.Frame ℝ)}
    (h : Pack.Basis w a A P p f)

section
include h

theorem pos (i) : 0 < steps p i := by
  fin_cases i
  · exact div_pos tau_pos h.freq
  · exact div_pos tau_pos h.m
  · exact tau_pos

theorem reads : Reads (steps p) (lengths f) := by
  refine reads_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact tau.div h.link.freq h.freq.ne'
  · exact tau.div h.link.m h.m.ne'
  · exact tau

omit h in
theorem deck_iff (v : X4) : (tempo p).Deck v ↔
    v 2 = 0 ∧ ∀ i, IntK (v (index i) / steps p i) := by
  have e0 : Turn ((tempo p).freq * v 0) ↔ IntK (v (index 0) / steps p 0) := by
    change IntK (p.freq * v 0 / _) ↔ IntK (v 0 / (_ / p.freq))
    rw [div_div_eq_mul_div, mul_comm _ (v 0)]
  have e1 : Turn ((tempo p).m * v 1) ↔ IntK (v (index 1) / steps p 1) := by
    change IntK (p.m * v 1 / _) ↔ IntK (v 1 / (_ / p.m))
    rw [div_div_eq_mul_div, mul_comm _ (v 1)]
  constructor
  · intro hv
    refine ⟨hv.pitch, fun i => ?_⟩
    fin_cases i
    · exact e0.mp hv.time
    · exact e1.mp hv.axial
    · exact hv.circuit
  · rintro ⟨hv, hv'⟩
    exact ⟨e0.mpr (hv' _), e1.mpr (hv' _), hv, hv' 2⟩

theorem deck_jump (i) {t} (j : IntK t) :
    (tempo p).Deck (t • jump (steps p) i) := by
  have ne : 2 ≠ index i := by fin_cases i <;> decide
  simp only [deck_iff, jump, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne ne, mul_zero, true_and]
  intro k
  by_cases e : k = i
  · subst k
    rwa [Pi.single_eq_same, mul_div_cancel_right₀ _ (pos h i).ne']
  · rw [Pi.single_eq_of_ne (inj.ne e), mul_zero, zero_div]
    exact .zero

def combine (s : Triple K) (c : Triple K) :=
  c 0 • jump s 0 + c 1 • jump s 1 + c 2 • jump s 2

omit h in
theorem index_combine (s c i) : combine s c (index i) = c i * s i := by
  fin_cases i <;> simp [combine, jump, index]

omit h in
theorem pitch_combine (s c) : combine s c 2 = 0 := by simp [combine, jump, index]

omit h [Zoom] in
theorem cover (j : Fin 4) : j = 2 ∨ ∃ i, j = index i := by fin_cases j <;> decide

theorem unwind {v : X4} (hv : (tempo p).Deck v) :
    ∃ c : Triple K, (∀ i, IntK (c i)) ∧ v = combine (steps p) c := by
  refine ⟨_, ((deck_iff v).mp hv).2, funext fun j => ?_⟩
  rcases cover j with rfl|⟨i, rfl⟩
  · rw [pitch_combine, hv.pitch]
  · rw [index_combine, div_mul_cancel₀ _ (pos h i).ne']

theorem reduce (q : X4) :
    ∃ v, (tempo p).Deck v ∧ Zone (steps p) (q+v) := by
  choose n j l u using fun i => IntK.exists_floor (q (index i) / steps p i)
  refine ⟨combine (steps p) (fun i => -n i),
    (deck_iff _).mpr ⟨pitch_combine .., fun i => ?_⟩, fun i => ?_⟩
  · rw [index_combine, mul_div_cancel_right₀ _ (pos h i).ne']
    exact (j i).neg
  · have L := (le_div_iff₀ (pos h i)).mp (l i)
    have U := (div_lt_iff₀ (pos h i)).mp (u i)
    rw [Pi.add_apply, index_combine, neg_mul]
    exact abs_lt.mpr ⟨by linarith [pos h i], by linarith⟩

theorem ev_zone {q : X4} {x : Hy (Quad ℝ)} (hx : Reads q x) (z : Zone (steps p) q) :
    Ev (Zone (lengths f) x) :=
  Filter.eventually_all.mpr fun i => (hx.apply _).abs.ev_lt ((reads h).apply i) (z i)

theorem capture {x : Hy (Quad ℝ)} (z : Ev (Zone (lengths f) x))
    (m : Moderate (x 2)) : ∃ q : X4, Reads q x := by
  have (j : Fin 4) : ∃ t : K, Reads t (x j) := by
    rcases cover j with rfl|⟨i, rfl⟩
    · exact m.exists_value
    · refine readable K ((reads h).apply i) (z.mono fun h => ?_)
      exact Real.norm_eq_abs _ ▸ (h i).le
  choose q hq using this
  exact ⟨q, reads_pi_iff.mpr hq⟩

end

/-! Wrapping axes for `Shelf`. Three arrangements: full-period,
one-period (ingredients depending only on the transverse position
coordinates), and no periods (the resonance marker). -/

open Shelf

variable (R : Type) [NormedAddCommGroup R]

def fullAxes (f : Plate.Frame ℝ) : Axes (Fin 3) (Quad ℝ × R) :=
  ⟨fun i => (jump (lengths f) i, 0), fun i x => x.1 (index i) / lengths f i⟩

def ringAxes : Axes Unit (Pair ℝ × R) :=
  ⟨fun _ => ((0, 2*Real.pi), 0), fun _ x => x.1.2 / (2*Real.pi)⟩

def blankAxes : Axes Empty R := ⟨Empty.elim, Empty.elim⟩

variable (X : Type) [AddCommGroup X] [Reps X R] [RepsGroup X R]

def fu (p : Plate.Frame K) (i : Fin 3) : Quad K × X := (jump (steps p) i, 0)
def ru (_ : Unit) : Pair K × X := ((0, 2*K.pi), 0)

include h in
theorem full_tied : Axes.Tied (fu X p) (fullAxes R f) where
  good := by
    have ev : Ev (∀ i, 0 < lengths f i) :=
      Filter.eventually_all.mpr fun i => ((reads h).apply i).ev_pos (pos h i)
    filter_upwards [ev] with _ hm
    refine ⟨fun _ => ((continuous_apply _).comp continuous_fst).div_const _,
      fun i x => ?_, fun i j ne x => ?_⟩
    · simp [fullAxes, jump, add_div, (hm i).ne']
    · simp [fullAxes, jump, inj.ne ne]
  reads i := by
    refine (reads_pi_iff.mpr ?_).pair Reads.zero
    intro j
    by_cases e : j = index i
    · subst j
      simpa [jump] using (reads h).apply i
    · simp only [jump, Pi.single_eq_of_ne e]
      exact .zero
  moderate i _ _ hx :=
    ((hx.fst.apply _).div ((reads h).apply i) (pos h i).ne').moderate

theorem ring_tied : Axes.Tied (ru X) (ringAxes R) where
  good := .of_forall ⟨fun _ => (continuous_snd.comp continuous_fst).div_const _,
    fun _ x => by simp [ringAxes, add_div, Real.pi_ne_zero],
    fun _ _ ne => (ne (Subsingleton.elim ..)).elim⟩
  reads _ := (Reads.zero.pair tau).pair Reads.zero
  moderate _ _ _ hx := (hx.fst.snd.div tau tau_pos.ne').moderate

omit [AddCommGroup X] [RepsGroup X R] in
theorem blank_tied : Axes.Tied (A:=X) Empty.elim (blankAxes R) :=
  ⟨.of_forall ⟨nofun, nofun, nofun⟩, fun i => i.elim, fun i => i.elim⟩

end Cell

abbrev MaskArg (R : Type) := Pair R × Triple R
abbrev MixArg (R : Type) := Pair R × Quad R
abbrev Phase (R : Type) := Quad R × Quad R

/-- Ingredients shared by the decoder and real archive.
`M` is filter scale and pitch/momentum guard size. `L` (at least `M`)
funds implicit solution: probe radius `L⁻¹`, inverse allowance `L`. -/
structure Catalog (R : Type) where
  M : R
  L : R
  η : R
  mask : MaskArg R → R
  seed : Plate.Pt R → Quad R
  S : MixArg R → R
  Rosc : Phase R → R
  code : Pair R → Triple R

namespace Shelf

/-- Stored, including periodicity on the given axes. -/
structure Keeps {ι R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [Chart R]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (M : ℝ) (a : Axes ι R) (g : R → S) : Prop where
  stored : Stored M g
  per (i) : Function.Periodic g (a.u i)

/-- In K, periodic for frame deck shifts. -/
def Deck {X B : Type} (p : Plate.Frame K) (g : X4 × X → B) :=
  ∀ q x v, (tempo p).Deck v → g (q + v, x) = g (q, x)

def Ring {X B : Type} (g : Pair K × X → B) :=
  ∀ p s x t, Turn t → g ((p, s+t), x) = g ((p, s), x)

open Cell

variable {R S X B : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Chart R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [RepsCart X R]
  [Prices B] [Arcs B] [Reps B S]
  {w d : ℝ} {a : Ann K} {A P : Hy ℝ} {p : Plate.Frame K} {f : Hy (Plate.Frame ℝ)}
  {M : Hy ℝ}

theorem Ink.deck (h : Pack.Basis w a A P p f) {g : X4 × X → B}
    {r : Hy (Quad ℝ × R → S)} (ink : Ink d g r) (k : Ev (Keeps M (fullAxes R f) r)) :
    Deck p g := by
  intro q x v hv
  obtain ⟨c, j, rfl⟩ := unwind h hv
  have e (i) (Q) : g (Q + c i • jump (steps p) i, x) = g (Q, x) := by
    simpa [fu] using ink.periodic ((full_tied h R X).reads i) (k.mono (·.per i)) _ (j i) (Q, x)
  rw [combine, ← add_assoc, e, ← add_assoc, e, e]

theorem Ink.ring {g : Pair K × X → B} {r : Hy (Pair ℝ × R → S)} (ink : Ink d g r)
    (k : Ev (Keeps M (ringAxes R) r)) : Ring g := by
  intro p s x t j
  simpa [ru, div_mul_cancel₀ _ tau_pos.ne'] using
    ink.periodic ((ring_tied R X).reads ()) (k.mono (·.per ())) _ j ((p, s), x)

end Shelf

/-- We have plenty of room for the fixed losses in the decoder. -/
def decades : ℕ := 10 ^ 12

open Cell Shelf

namespace Catalog

structure Stored (f : Plate.Frame ℝ) (r : Catalog ℝ) : Prop where
  size : 100 ≤ r.M
  le : r.M ≤ r.L
  paid : r.L ^ decades ≤ f.q
  η₀ : 0 ≤ r.η
  η₁ : r.η ≤ 1/10000000
  mask : Keeps r.M (ringAxes _) r.mask
  seed : Keeps r.M (fullAxes _ f) r.seed
  S : Keeps r.M (ringAxes _) r.S
  Rosc : Keeps r.M (fullAxes _ f) r.Rosc
  code : Keeps r.M (blankAxes _) r.code

def read (r : Hy (Catalog ℝ)) : Catalog K where
  M := K.of r.M
  L := K.of r.L
  η := K.of r.η
  mask := shadowZ _ _ r.mask
  seed := shadowZ _ _ r.seed
  S := shadowZ _ _ r.S
  Rosc := shadowZ _ _ r.Rosc
  code := shadowZ _ _ r.code

structure Scales (c : Catalog K) (r : Hy (Catalog ℝ)) : Prop where
  readsM : Reads c.M r.M
  readsL : Reads c.L r.L
  readsη : Reads c.η r.η

/-- Controls the cost of the filtered fields. -/
structure Basic (d : ℝ) (c : Catalog K) (r : Hy (Catalog ℝ)) : Prop extends Scales c r where
  nonneg : 0 ≤ d
  size : 100 ≤ c.M
  le : c.M ≤ c.L
  η₀ : 0 ≤ c.η
  η₁ : c.η ≤ 1/10000000
  price : Price (-d) c.M
  mask : Ink d c.mask r.mask
  seed : Ink d c.seed r.seed
  S : Ink d c.S r.S
  Rosc : Ink d c.Rosc r.Rosc
  code : Ink d c.code r.code

structure Deck (p : Plate.Frame K) (c : Catalog K) : Prop where
  mask_per : Ring c.mask
  seed_per : Shelf.Deck p c.seed
  S_per : Ring c.S
  Rosc_per : Shelf.Deck p c.Rosc

/-- Including the price for implicit solution. -/
structure Ready (d : ℝ) (p : Plate.Frame K) (c : Catalog K) (r : Hy (Catalog ℝ)) : Prop
    extends Basic d c r, Deck p c where
  priceL : Price (-d) c.L

variable {w d : ℝ} {c : Catalog K} {r : Hy (Catalog ℝ)}
  {a : Ann K} {A P : Hy ℝ} {p : Plate.Frame K} {f : Hy (Plate.Frame ℝ)}

theorem Basic.marker (b : Basic d c r) : Marker.Good d c.code r.code c.η :=
  ⟨b.code, b.nonneg, b.η₀, b.η₁.trans (by norm_num)⟩

theorem Basic.pos (b : Basic d c r) : 0 < c.M := lt_of_lt_of_le (by norm_num) b.size
theorem Basic.Lpos (b : Basic d c r) : 0 < c.L := b.pos.trans_le b.le

theorem Basic.deck (b : Basic d c r) (h : Pack.Basis w a A P p f) (k : Ev (Stored f r)) :
    Deck p c :=
  ⟨b.mask.ring (k.mono (·.mask)), b.seed.deck h (k.mono (·.seed)),
    b.S.ring (k.mono (·.S)), b.Rosc.deck h (k.mono (·.Rosc))⟩

theorem scales (h : Pack.Basis w a A P p f) (k : Ev (Stored f r)) : Scales (read r) r := by
  have m : Ev (0 ≤ r.M) := k.mono fun i => (by norm_num : (0:ℝ) ≤ 100).trans i.size
  have hm : Moderate r.L :=
    h.link.q.moderate.of_bound (.of_le ((m.and k).mono fun i => i.1.trans i.2.le)
      (k.mono fun i => (le_self_pow₀
        (((by norm_num : (1:ℝ) ≤ 100).trans i.size).trans i.le)
        (by decide : decades ≠ 0)).trans i.paid))
  exact ⟨(hm.of_bound (.of_le m (k.mono (·.le)))).reads, hm.reads,
    ((Moderate.const _).of_bound (.of_le (k.mono (·.η₀)) (k.mono (·.η₁)))).reads⟩

variable [TransferTheory] [FilterTheory]

theorem basic (hd : 0 ≤ d) (h : Pack.Basis w a A P p f) (k : Ev (Stored f r))
    (pr : Price (-d) (read r).M) : Basic d (read r) r := by
  have s := scales h k
  have m := (Reads.ofNat 100).le s.readsM (k.mono (·.size))
  have pos : 0 < (read r).M := lt_of_lt_of_le (by norm_num) m
  exact ⟨s, hd, m, s.readsM.le s.readsL (k.mono (·.le)),
    Reads.zero.le s.readsη (k.mono (·.η₀)),
    s.readsη.le (Reads.one.div (.ofNat 10000000) (by norm_num)) (k.mono (·.η₁)),
    pr,
    ink rfl s.readsM pos pr (k.mono (·.mask.stored)),
    ink rfl s.readsM pos pr (k.mono (·.seed.stored)),
    ink rfl s.readsM pos pr (k.mono (·.S.stored)),
    ink rfl s.readsM pos pr (k.mono (·.Rosc.stored)),
    ink rfl s.readsM pos pr (k.mono (·.code.stored))⟩

def fee (w : ℝ) := w / decades

theorem ready (h : Pack.Basis w a A P p f) (k : Ev (Stored f r)) :
    Ready (fee w) p (read r) r := by
  have s := scales h k
  have m : 0 < (read r).M := lt_of_lt_of_le (by norm_num)
    ((Reads.ofNat 100).le s.readsM (k.mono (·.size)))
  have ml := s.readsM.le s.readsL (k.mono (·.le))
  have l := m.trans_le ml
  have pr : Price (-(fee w)) (read r).L := by
    have e := h.price.of_le (pow_nonneg l.le decades)
      ((s.readsL.pow _).le h.link.q (k.mono (·.paid)))
    obtain ⟨u, hu⟩ := exists_exact l.ne'
    refine hu.price.mono ?_
    rw [fee, ←neg_div, div_le_iff₀ (by norm_num [decades]), mul_comm]
    exact e.le (hu.low.pow _)
  have b := basic (div_nonneg h.hw (by positivity)) h k (pr.of_le m.le ml)
  exact ⟨b, b.deck h k, pr⟩

end Catalog

namespace Catalog
/-! The activation on normalized data. In the mask we impose a guard on pitch
and normalized momenta, giving compact support modulo periods even in ℝ.
The guard is identically one on the support of the mask at birth. -/

section
variable {R : Type}

def testArg (x : Plate.Pt R) : MaskArg R := ((x.1 2, x.1 3), x.2)

variable [Field R] [Gate R]

def latch (M x : R) := ramp (M+x) * ramp (M-x)

def mark (c : Catalog R) (x : Plate.Pt R) :=
  c.mask (testArg x) *
    (latch c.M (x.1 2) * latch c.M (x.2 0) * latch c.M (x.2 1) * latch c.M (x.2 2))

def tint (x : R) := ramp (4*x - 1)

variable [LinearOrder R] [IsStrictOrderedRing R]

omit [Zoom] in
private theorem latch_guard (z : ∀ x : R, x ≤ 0 → ramp x = 0)
    {M x : R} (hx : latch M x ≠ 0) : |x| < M :=
  abs_lt.mpr ⟨by
    by_contra! e
    exact hx (by rw [latch, z _ (by linarith), zero_mul]), by
    by_contra! e
    exact hx (by rw [latch, z (M-x) (by linarith), mul_zero])⟩

omit [Zoom] in
private theorem guard_gen (z : ∀ x : R, x ≤ 0 → ramp x = 0)
    {c : Catalog R} {x} (hx : c.mark x ≠ 0) : |x.1 2| < c.M ∧ ∀ i, |x.2 i| < c.M := by
  simp only [mark, mul_ne_zero_iff] at hx
  refine ⟨latch_guard z hx.2.1.1.1, fun i => latch_guard z ?_⟩
  fin_cases i
  all_goals tauto

end

variable {d : ℝ} {c : Catalog K} {r : Hy (Catalog ℝ)} {x : Point}

omit [Zoom] in
theorem guard_raw {r : Catalog ℝ} {x} (hx : r.mark x ≠ 0) :
    |x.1 2| < r.M ∧ ‖x.2‖ ≤ r.M := by
  obtain ⟨h, g⟩ := guard_gen (fun _ => Real.smoothTransition.zero_of_nonpos) hx
  refine ⟨h, (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h.le)).mpr fun i => ?_⟩
  exact (g i).le

theorem Basic.guard_price (b : Basic d c r) (hx : c.mark x ≠ 0) :
    Price (-d) (x.1 2) ∧ Price (-d) x.2 := by
  obtain ⟨h, g⟩ := guard_gen (fun _ => K.smoothTransition.zero_of_nonpos) hx
  rw [←abs_of_pos b.pos] at h g
  exact ⟨b.price.of_abs_le h.le, fun i => b.price.of_abs_le (g i).le⟩

theorem tint_off {x : K} (hx : x ≤ 1/4) : tint x = 0 :=
  K.smoothTransition.zero_of_nonpos (by linarith)

theorem tint_on {x : K} (hx : 1/2 ≤ x) : tint x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

theorem tint_read {x : K} {y : Hy ℝ} (hx : Reads x y) : Reads (tint x) (tint y) :=
  (((Reads.ofNat 4).mul hx).sub Reads.one).smoothTransition

theorem Basic.mark (b : Basic d c r) {y : Hy (Plate.Pt ℝ)} (hx : Reads x y) :
    Reads (c.mark x) (r.mark y) := by
  have ha : Reads (testArg x) (testArg y) :=
    ((hx.fst.apply 2).pair (hx.fst.apply 3)).pair hx.snd
  have l {x : K} {y : Hy ℝ} (hx : Reads x y) : Reads (latch c.M x) (latch r.M y) :=
    (b.readsM.add hx).smoothTransition.mul (b.readsM.sub hx).smoothTransition
  exact ((b.mask.draws _).reads ha).mul
    ((((l (hx.fst.apply _)).mul (l (hx.snd.apply _))).mul
      (l (hx.snd.apply _))).mul (l (hx.snd.apply _)))

theorem Deck.mark {p : Plate.Frame K} (g : Deck p c)
    {q q' : X4} (hq : q' 2 = q 2) (hs : Turn (q' 3 - q 3)) (n) :
    c.mark (q', n) = c.mark (q, n) := by
  simp only [Catalog.mark, testArg, hq]
  have e := g.mask_per (q 2) (q 3) n _ hs
  rw [add_sub_cancel] at e
  rw [e]

theorem latch_on {M x : K} (hx : |x| ≤ M-1) : latch M x = 1 := by
  rw [abs_le] at hx
  change K.smoothTransition _ * K.smoothTransition _ = _
  rw [K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith), mul_one]

variable [ArcTheory] [ElemTheory] {W u : ℝ}

theorem latch_wave {x : K → K} (hx : Flutter W x) (hw : 0 ≤ W) (M) :
    Wave W 0 (fun t => latch M (x t)) := by
  have tr {x : K → K} (hx : Flutter W x) : Wave W 0 (fun t => ramp (x t)) :=
    hx.post (hol_smoothTransition _) (fun _ _ => .smoothTransition _) hw
      (by rw [neg_zero]) (by rw [zero_add])
  exact zero_add (0:ℝ) ▸ (tr ((Flutter.const M).add hx)).mul (tr ((Flutter.const M).sub hx))

theorem Basic.mark_wave (b : Basic d c r) {x : K → Point} (hx : Flutter W x) (hw : d ≤ W) :
    Wave W (2*d) (fun t => c.mark (x t)) := by
  have h0 := b.nonneg
  have g {z : K → K} (hz : Flutter W z) := latch_wave hz (h0.trans hw) c.M
  have ha : Flutter W (fun t => testArg (x t)) :=
    ((hx.fst.apply _).pair (hx.fst.apply _)).pair hx.snd
  exact ((b.mask.val (b:=2*d) ha hw (by linarith) (by linarith)).mul
    ((((g (hx.fst.apply _)).mul (g (hx.snd.apply _))).mul
      (g (hx.snd.apply _))).mul (g (hx.snd.apply _)))).mono (by linarith)

theorem tint_wave {x : K → K} (hx : Wave W u x) (hu : 0 ≤ u) (hw : u ≤ W) :
    Wave W u (fun t => tint (x t)) :=
  ((hx.cmul (.ofNat 4)).sub (Wave.one.mono hu)).smoothTransition hu hw

end Catalog

namespace Catalog

omit [Zoom] in
private theorem Stored.zone {r : Catalog ℝ} {f : Plate.Frame ℝ}
    (k : Stored f r) (hl : ∀ i, 0 < lengths f i)
    (x : Plate.Pt ℝ) :
    ∃ q : Quad ℝ, q 2 = x.1 2 ∧ Zone (lengths f) q ∧ r.mark (q, x.2) = r.mark x := by
  let T := 2*Real.pi
  let n := ⌊x.1 3 / T⌋
  let s := x.1 3 + ((-n:ℤ):ℝ)*T
  refine ⟨![0, 0, x.1 2, s], rfl, fun i => ?_, ?_⟩
  · fin_cases i
    · exact (abs_zero (α:=ℝ)).trans_lt (hl _)
    · exact (abs_zero (α:=ℝ)).trans_lt (hl _)
    · change |s| < T
      have ht : 0 < T := hl 2
      have L : (n:ℝ)*T ≤ x.1 3 := (le_div_iff₀ ht).mp (Int.floor_le _)
      have U : x.1 3 < ((n:ℝ)+1)*T := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
      dsimp only [s]
      rw [Int.cast_neg, abs_lt]
      constructor <;> linarith
  · have e : r.mask ((x.1 2, s), x.2) = r.mask (testArg x) := by
      simpa [ringAxes, testArg, s, T] using (k.mask.per ()).zsmul (-n) (testArg x)
    rw [mark, mark, ←e]
    rfl

variable {w d : ℝ} {c : Catalog K} {r : Hy (Catalog ℝ)}
  {a : Ann K} {A P : Hy ℝ} {p : Plate.Frame K} {f : Hy (Plate.Frame ℝ)}
  {y : Hy (Plate.Pt ℝ)}

theorem Basic.capture (b : Basic d c r) (h : Pack.Basis w a A P p f)
    (z : Ev (Zone (lengths f) y.1)) (t : Ev (r.mark y ≠ 0)) :
    ∃ x : Point, Reads x y := by
  obtain ⟨_, hp⟩ := readable K (x:=y.1 2) b.readsM (t.mono fun i => (guard_raw i).1.le)
  obtain ⟨_, hn⟩ := readable (Triple K) (x:=y.2) b.readsM (t.mono fun i => (guard_raw i).2)
  obtain ⟨_, hq⟩ := Cell.capture h z hp.moderate
  exact ⟨_, hq.pair hn⟩

theorem Basic.reduce (b : Basic d c r) (h : Pack.Basis w a A P p f)
    (k : Ev (Stored f r)) (t : Ev (r.mark y ≠ 0)) :
    ∃ x : Point, Reads (x.1 2) (y.1 2) ∧ Reads x.2 y.2 ∧ Reads (c.mark x) (r.mark y) := by
  have ev : Ev (∀ i, 0 < lengths f i) :=
    Filter.eventually_all.mpr fun i => ((reads h).apply i).ev_pos (Cell.pos h i)
  obtain ⟨q, hq⟩ := ev_exists.mp ((k.and ev).mono fun i => i.1.zone i.2 y)
  obtain ⟨x, hx⟩ := b.capture h (y:=(q, y.2)) hq.right.left
    ((hq.right.right.and t).mono fun i => by rw [i.1]; exact i.2)
  exact ⟨x, (hx.fst.apply _).congr hq.left, hx.snd, (b.mark hx).congr hq.right.right⟩

end Catalog

/-! ## Birth: Encode stations as catalogs, with agreement on their input domains -/

def Station.footprint (i : Station) := {p : K | ∃ x, i.Active x ∧ p = x.1 2}

/-- The relevant material in one station. Raw transfer for the radial coordinate
will use strict clearance in the slot. -/
structure Star (b : ℝ) (η : K) (a : Ann K) (p : Plate.Frame K) (H : Graph)
    (i : Station) : Prop
    extends i.Valid b η (tempo p) H where
  pos : 0 < b
  conicH : Plate.Conic H
  inside {x} : i.Active x →
    p.lo + p.q⁻¹ < a.x (x.1 2) ∧ a.x (x.1 2) < p.hi - p.q⁻¹

structure Deposit (b : ℝ) (η : K) (i : Station)
    (c : Catalog K) (r : Hy (Catalog ℝ)) : Prop
    extends Catalog.Basic (2*b) c r where
  lowM : Low (-(2*b)) c.M
  exactL : ExactPrice (-(10^12*b)) c.L
  length : c.η = η
  coat : c.mask = i.mask
  tag : c.code = i.code
  seed_eq : Set.EqOn c.seed i.seed i.onSeed
  S_eq : Set.EqOn c.S i.S i.onS
  R_eq : Set.EqOn c.Rosc i.R i.onR

theorem Deposit.mark_eq {b η a p H i c r} (d : Deposit b η i c r)
    (h : Star b η a p H i) {x : Point} (hx : x.2 0 = 1) :
    c.mark x = i.test x := by
  rw [Catalog.mark, d.coat]
  change i.test x * _ = _
  by_cases e : i.test x = 0
  · rw [e, zero_mul]
  have px := (h.solves ⟨hx, e⟩).price
  have g {t : K} (p : Price (-b) t) : Catalog.latch c.M t = 1 := by
    have h0 := h.pos
    have k : Price (-b) (|t|+1) := p.abs.add (Price.one.mono (by linarith))
    have l := (k.high (by linarith)).abs_lt d.lowM
    rw [abs_of_pos d.toBasic.pos, abs_of_pos (by positivity)] at l
    exact Catalog.latch_on (by linarith)
  rw [g px.fst, g (px.snd.apply 0), g (px.snd.apply 1), g (px.snd.apply 2)]
  simp

namespace Ready

variable [Request] [Design] [Forecast] {s : Scene} {t : Tempo} {H : Graph} {I : Tablet}
    {g : I → Station} {b : ℝ} {η : K} (h : Ready s t H b η I g)

include h

theorem gap : b < s.bill := by linarith [h.margin, h.cost]

theorem bill : 0 < s.bill := h.cost.trans h.gap

theorem star (j : I) : Star b η s.ann (frame s t) H (g j) := by
  refine ⟨h.valid j, h.cost, h.conic, fun {x} hx => ?_⟩
  have sm : (frame s t).q⁻¹ < s.center / 1000 := by
    have low := h.center_low.div (Price.ofNat 1000) (by norm_num)
    have l := ((ExactPrice.mon (-s.bill)).low.inv.high (by simpa using h.gap)).abs_lt low
    rw [abs_of_pos (div_pos h.center_pos (by norm_num))] at l
    exact (le_abs_self _).trans_lt l
  have l := abs_le.mp (h.location j x hx)
  dsimp only [frame] at sm ⊢
  constructor <;> linarith

theorem separated (j k : I) : ∀ x ∈ (g j).footprint, ∀ y ∈ (g k).footprint,
    |x-y| ≤ 2*(frame s t).q⁻¹ → j = k := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ l
  by_contra ne
  have low := h.spaced j k x y ne hx hy
  have pr := (Price.ofNat 2).mul (ExactPrice.mon (-s.bill)).low.inv
  exact ((pr.high (by simpa using h.gap)).abs_lt low).not_ge (l.trans (le_abs_self _))

variable {f : Hy (Plate.Frame ℝ)}

theorem basis {A P : Hy ℝ} (ha : Reads s.ann.a A) (hp : Reads s.ann.pdag P)
    (l : (frame s t).Link f) :
    Pack.Basis s.bill s.ann A P (frame s t) f := by
  refine ⟨h.bill.le, ha, hp, ?_, l, .mon _, h.freq_pos, h.m_pos, h.m_int⟩
  have big {x : K} {y : Hy ℝ} (r : Reads x y) (p : Price (-b) x) : Ev (|y| ≤ f.q) := by
    have e := (p.high (neg_lt_neg h.gap)).abs_lt (ExactPrice.mon (-s.bill)).low
    rw [abs_of_pos (mon_pos _)] at e
    exact (r.abs.ev_lt l.q e).mono le_of_lt
  have o := big Reads.one (Price.one.mono (neg_nonpos.mpr h.cost.le))
  have hl : Price (-b) (frame s t).lo :=
    h.center_price.of_le (mul_nonneg h.center_pos.le (by norm_num))
      (by dsimp only [frame]; linarith only [h.center_pos])
  have hh : Price (-b) (frame s t).hi :=
    (h.center_price.add h.center_price).of_le (mul_nonneg h.center_pos.le (by norm_num))
      (by dsimp only [frame]; linarith only [h.center_pos])
  have ord := l.lo.ev_lt l.hi
    (mul_lt_mul_of_pos_left (by norm_num : (1:K) - 0.002 < 1 + 0.002) h.center_pos)
  filter_upwards [o, big l.lo hl, big l.hi hh, big l.freq h.freq_price, big l.m h.m_price, ord]
    with _ o lo hi ν m ord using ⟨(le_abs_self _).trans o, lo, hi, ord.le, ν, m⟩

end Ready

/-! Encode a station. -/

namespace Shelf

variable {X : Type} [AddCommGroup X] [Module K X]

theorem ring_period {B : Type} {g : Pair K × X → B} {U}
    (h : ∀ x ∈ U, ∀ u, Turn u →
      ((x.1.1, x.1.2+u), x.2) ∈ U ∧ g ((x.1.1, x.1.2+u), x.2) = g x) (j) :
    Period g U (ru X j) := by
  intro x hx t i
  have ht : Turn (t * (2*K.pi)) := by
    rwa [Turn, mul_div_cancel_right₀ _ tau_pos.ne']
  rcases x with ⟨⟨x, s⟩, z⟩
  simpa [ru] using h _ hx _ ht

theorem deck_period {w a A P p f} (h : Pack.Basis w a A P p f)
    {B : Type} {g : X4 × X → B} {U}
    (per : ∀ x ∈ U, ∀ v, (tempo p).Deck v → (x.1+v, x.2) ∈ U ∧ g (x.1+v, x.2) = g x) (j) :
    Period g U (fu X p j) := by
  rintro ⟨x, z⟩ hx t i
  simpa [fu] using per _ hx _ (deck_jump h j i)

end Shelf
variable [GenericTheory] [FilterTheory]

theorem keep_joint {X Y R S ι : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [Reps X R] [RepsCart X R] [Reps Y S] [RepsCart Y S]
    [HasSupNorm Y S] [c : Shelf.Chart R] [Fintype ι] {I : Tablet}
    (hc : c = chosen X) {b : ℝ} (hb : 0 < b)
    {u : ι → X} {a : Hy (Axes ι R)} (tie : Axes.Tied u a)
    (f : I → X → Y) {U : I → Set X} (bounds : ∀ i, Station.Bounds b (f i) (U i))
    (lift : LiftsOn (Function.uncurry f) {x | x.2 ∈ U x.1})
    (per : ∀ i j, Period (f i) (U i) (u j)) :
    ∃ g : Hy (I.R → R → S), ∀ {i} {j : Hy I.R}, Reads i j →
      Ev (Keeps (rep (mon (-(2*b)))) a (g j)) ∧ Set.EqOn (shadowZ X Y (g j)) (f i) (U i) := by
  obtain ⟨r, hr⟩ := lift
  obtain ⟨e, he, hf⟩ := Render.exists_pos_flat
  let M := mon (-(2*b))
  refine ⟨fun j => encode (rep M) e a.u a.a (fun x => r (j, x)), fun {i j} hij => ?_⟩
  constructor
  · have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=X)
    have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=Y)
    filter_upwards [tie.good, (Reads.rep M).ev_pos (mon_pos _), he] with _ h hm hp
    obtain ⟨k, p⟩ := h.stored hm hp (fun x => r (j, x))
    exact ⟨k, p⟩
  · exact Fresh.encode hc
      ⟨(bounds i).hol, (bounds i).wide, (bounds i).price, fun x hx _ hy => hr hx (hij.pair hy)⟩
      (per i) tie (.rep M) (mon_pos _)
      (by rw [max_eq_right hb.le]; show b < 2*b; linarith) (ExactPrice.mon _).low he hf

namespace Ready

variable [Request] [Design] [Forecast] {s : Scene} {t : Tempo} {H : Graph} {I : Tablet}
  {g : I → Station} {b : ℝ} {η : K} (h : Ready s t H b η I g)
  {A P : Hy ℝ} {f : Hy (Plate.Frame ℝ)}

include h

omit [GenericTheory] [FilterTheory] in
private theorem lengths (l : (frame s t).Link f) :
    Ev (100 ≤ rep (mon (-(2*b))) ∧
      rep (mon (-(2*b))) ≤ rep (mon (-(10^12*b))) ∧
      rep (mon (-(10^12*b))) ^ decades ≤ f.q ∧
      0 ≤ rep η ∧ rep η ≤ 1/10000000) := by
  have e {z : K} {r r' : Hy ℝ} {a c : ℝ} (rz : Reads z r)
      (rm : Reads (mon c) r') (p : Price a z) (gap : c < a) : Ev (r ≤ r') :=
    (rz.ev_lt rm ((le_abs_self _).trans_lt ((p.high gap).abs_lt_mon))).mono le_of_lt
  have hc := h.cost
  simp only [ev_and]
  exact ⟨e (.ofNat _) (.rep _) (.ofNat _) (by linarith),
    e (.rep _) (.rep _) (.mon _) (by linarith),
    e ((Reads.rep _).pow _) (show Reads (mon (-s.bill)) _ from l.q)
      ((Price.mon _).pow _) (by norm_num [decades]; linarith only [hc, h.margin]),
    ((Reads.rep _).ev_pos h.short.1).mono le_of_lt,
    ((Reads.rep _).ev_lt (Reads.one.div (.ofNat 10000000) (by norm_num))
      h.short.2).mono le_of_lt⟩

theorem archive [TransferTheory] (e : Pack.Basis s.bill s.ann A P (frame s t) f) :
    ∃ r : Hy (I.R → Catalog ℝ), ∀ {i} {j : Hy I.R}, Reads i j →
      Ev (Catalog.Stored f (r j)) ∧ Deposit b η (g i) (Catalog.read (r j)) (r j) := by
  obtain ⟨m, hm⟩ := keep_joint rfl h.cost (ring_tied _ _)
    (fun i => (g i).mask) (fun i => (h.valid i).mask)
    (h.joint.mask.mono (Set.subset_univ _)) (fun i =>
      ring_period (fun x _ u hu => ⟨Set.mem_univ _, (h.valid i).period_mask x u hu⟩))
  obtain ⟨seed, hs⟩ := keep_joint rfl h.cost (full_tied e _ _)
    (fun i => (g i).seed) (fun i => (h.valid i).seed)
    h.joint.seed (fun i => deck_period e (fun _ => (h.valid i).period_seed))
  obtain ⟨S, hS⟩ := keep_joint rfl h.cost (ring_tied _ _)
    (fun i => (g i).S) (fun i => (h.valid i).S)
    h.joint.S (fun i => ring_period (fun _ => (h.valid i).period_S))
  obtain ⟨r, hr⟩ := keep_joint rfl h.cost (full_tied e _ _)
    (fun i => (g i).R) (fun i => (h.valid i).R)
    h.joint.R (fun i => deck_period e (fun _ => (h.valid i).period_R))
  obtain ⟨tag, ht⟩ := keep_joint rfl h.cost (blank_tied _ _)
    (fun i => (g i).code) (fun i => (h.valid i).code)
    (h.joint.code.mono (Set.subset_univ _)) (fun _ j => j.elim)
  let M := mon (-(2*b))
  let L := mon (-(10^12*b))
  let z : Hy (I.R → Catalog ℝ) := fun j => ⟨rep M, rep L, rep η, m j, seed j, S j, r j, tag j⟩
  refine ⟨z, fun {i j} h' => ?_⟩
  have k : Ev (Catalog.Stored f (z j)) := by
    filter_upwards [h.lengths e.link, (hm h').1, (hs h').1, (hS h').1, (hr h').1, (ht h').1]
      with _ l m s x r t
    obtain ⟨a, b, c, d, e⟩ := l
    exact ⟨a, b, c, d, e, m, s, x, r, t⟩
  have v := Catalog.scales e k
  have em := v.readsM.uniq (.rep M)
  have el := v.readsL.uniq (.rep L)
  exact ⟨k, Catalog.basic (mul_nonneg (by norm_num) h.cost.le) e k
    (by rw [em]; exact .mon _),
    by rw [em]; exact (ExactPrice.mon _).low,
    by rw [el]; exact .mon _,
    v.readsη.uniq (.rep η),
    funext (fun _ => (hm h').2 (Set.mem_univ _)), funext (fun _ => (ht h').2 (Set.mem_univ _)),
    (hs h').2, (hS h').2, (hr h').2⟩

end Ready

/-! It remains to work on just one station. -/

theorem assemble [TransferTheory] {R : Rule} (hs : @IslandTheory R)
    (send : Plate.Frame ℝ → Catalog ℝ → Plate.Stamp)
    (single : ∀ {b η i} {r : Hy (Catalog ℝ)} {a p H w} {A P : Hy ℝ} {f : Hy (Plate.Frame ℝ)},
      Pack.Basis w a A P p f → Star b η a p H i →
      Ev (Catalog.Stored f r) → Deposit b η i (Catalog.read r) r →
      Pack.Parcel R w A P f H i.footprint {x | i.Hot x} (send f r))
    [Request] [Design] [Forecast]
    {s : Scene} {t : Tempo} {H : Graph} {I : Tablet}
    {g : I → Station} {b : ℝ} {η : K} (h : Ready s t H b η I g) :
    letI := Pack.extend R
    Gift s t H := by
  intro A P hA hP f hf
  have e := h.basis hA hP hf
  obtain ⟨r, hr⟩ := h.archive e
  have ph : Pack.Parcels R s.bill s.ann A P (frame s t) f H I
      (fun i => (g i).footprint) (fun i => {x | (g i).Hot x}) (fun j => send f (r j)) :=
    ⟨e, fun hz => single e (h.star _) (hr hz).1 (hr hz).2, h.separated⟩
  obtain ⟨z, g, e', s', l, fit, ins, hg⟩ := ph.send hs
  refine ⟨z, g, e', s', l, fit, ins, fun x _ hx => (hg x hx).1, ?_⟩
  intro x hx hn hh
  obtain ⟨i, hi⟩ := h.cover x hx hn hh
  exact (hg x hn).2 i hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island

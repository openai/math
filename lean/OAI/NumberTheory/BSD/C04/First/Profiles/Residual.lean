module
public import OAI.NumberTheory.BSD.C04.First.Profiles.Tools
public import OAI.NumberTheory.BSD.C04.First.Indexed
public import OAI.NumberTheory.BSD.C04.Additivity.Guarantee

import OAI.NumberTheory.BSD.C04.First.Profiles.Avoid
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.AG.Metric.ArithFrobField
import OAI.NumberTheory.BSD.C02.Tape.HubRad
import OAI.NumberTheory.BSD.C04.Down.Flag

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.Profiles

open RankCircuits RankCircuits.EC ShaFiniteness HeckeWeil.AR Filter
open BSD.C02

/-! ## Color labels -/

section

variable {E : Geo} {ι : Type}

def VL (E : Geo) (F : NF) (p : ι → Pt) (g : F.Gal) : ι → Pt :=
  (Tint.mk F g).vert E ∘ p

/-- Labels defined over the field. -/
def Based (E : Geo) (F : NF) (p : ι → Pt) : Prop :=
  ∀ i, p i ∈ Defined E F.field

variable {F K : NF} {p : ι → Pt}

lemma Based.vert (hp : Based E F p) (g : F.Gal) : Based E F (VL E F p g) :=
  fun i => (Tint.mk F g).vert_defined (hp i)

lemma Based.mono (hp : Based E F p) (h : F ≤ K) : Based E K p :=
  fun i => Defined.mono h (hp i)

lemma Based.over (hp : Based E F p) (h : F ≤ K) (g : F.Gal) :
    Based E K (VL E F p g) := (hp.vert g).mono h

lemma Based.vert_eq (hp : Based E F p) (h : F ≤ K) (g : F.Gal)
    {g' : K.Gal} (h' : g' ∈ (Tint.mk F g).colors h) :
    VL E K p g' = VL E F p g :=
  funext fun i => Tint.vert_refine h (Tint.mem_colors .. |>.mp h') (hp i)

end

/-! ## Events inside the age box -/

section

variable {ι : Type} [Fintype ι] {h : ℝ} {a : ι → ℝ}
    {L : Type*} [RankLat L] (D : DownRep h a L)

lemma u_lt {x : Age ι} (hx : x ∈ ageBox h a)
    {m β t} (he : x ∈ event m β t) : x.1 < t :=
  lt_of_le_of_lt
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_max_right ..) ((ageBox_nonneg hx).2 i)))
    (mem_profileSupport.mp he)

lemma cut_event_u (m : Finset ι) (β t : ℝ) :
    D.cut (event m β t ⊓ Age.uPrefix t) = D.cut (event m β t) :=
  D.cut_eq fun _ hx => ⟨fun h => h.1, fun h => ⟨h, u_lt hx h⟩⟩

lemma cut_event_nonpos (m : Finset ι) (β : ℝ) {t : ℝ} (ht : t ≤ 0) :
    D.cut (event m β t) = ⊥ := by
  rw [← D.cut_bot]
  exact D.cut_eq fun _ hx =>
    ⟨fun h => not_lt_of_ge (ht.trans (ageBox_nonneg hx).1) (u_lt hx h), False.elim⟩

lemma cut_event_empty (β : ℝ) :
    D.cut (event ∅ β h) = D.cut ⊤ := by
  classical
  rw [event_empty]
  exact D.cut_eq fun _ hx => ⟨fun _ => trivial, fun _ => (mem_ageBox.mp hx).1.2⟩

lemma cut_event_single (i : ι) {β : ℝ} (hb : 0 < β) (t : ℝ) :
    D.cut (event {i} β t) ≤ D.cut (Age.yPrefix i (t / β)) := by
  classical
  rw [event_single]
  exact D.cut_le fun _ hx he => (lt_div_iff₀' hb).mpr
    ((le_add_of_nonneg_left (ageBox_nonneg hx).1).trans_lt ((TapeAtom.mem_event_pt hb.le).mp he))

end

/-! ## Component supports -/

/-- Component parameters. Use the layout at width `w`. -/
structure Sheet (E : Geo) (ι : Type) [Fintype ι] (w : ℝ) where
  C : ℝ
  s : Scale
  K : NF
  H : Hub C s K
  coord : Coord s
  a : ι → ℝ
  layout : Layout coord a

namespace Sheet

variable {E : Geo} {ι : Type} [Fintype ι] {w : ℝ} (S : Sheet E ι w)

abbrev Cut := (S.H.T S.coord w).Cut

abbrev down (B : Box) (c : Tint) (Q : ι → Pt) : DownRep B.h S.a S.Cut :=
  S.H.vdown E S.layout w B c Q

abbrev cell (B : Box) (c : Tint) : S.Cut := S.H.cell S.coord w B c

abbrev box (B : Box) : S.Cut := S.H.box S.coord w B

def color (B : Box) (F : NF) (p : ι → Pt) (g : F.Gal)
    (d : LowerSet (Age ι)) : S.Cut :=
  (S.down B ⟨F, g⟩ (VL E F p g)).cut d

def value (B : Box) (F : NF) (p : ι → Pt)
    (m : Finset ι) (β t : ℝ) : S.Cut :=
  ⨆ g : F.Gal, S.color B F p g (event m β t)

variable {B B' : Box} {F : NF} {p : ι → Pt}

lemma value_nonpos (m : Finset ι) (β : ℝ) {t : ℝ} (ht : t ≤ 0) :
    S.value B F p m β t = ⊥ :=
  bot_unique (iSup_le fun _ => (cut_event_nonpos _ m β ht).le)

variable [Hub.VDownAPI]

lemma color_top (hu : B.m ≤ w) (hF : F ≤ S.K) (hp : Based E F p) (g : F.Gal) :
    S.color B F p g ⊤ = S.cell B ⟨F, g⟩ :=
  S.H.vdown_top S.layout hu hF (hp.over hF g)

lemma color_le (hu : B.m ≤ w) (hF : F ≤ S.K) (hp : Based E F p)
    (g : F.Gal) (d) : S.color B F p g d ≤ S.cell B ⟨F, g⟩ := by
  rw [← S.color_top hu hF hp g]
  exact DownRep.cut_mono _ le_top

lemma value_empty [Hub.CellAPI] (hu : B.m ≤ w) (hF : F ≤ S.K)
    (hp : Based E F p) (β : ℝ) :
    S.value B F p ∅ β B.h = S.box B := by
  refine Eq.trans ?_ (S.H.box_split S.coord w B hF).symm
  exact iSup_congr fun g => (cut_event_empty _ β).trans (S.color_top hu hF hp g)

variable [Hub.RepAPI]

lemma value_raise (hu : B.m ≤ w) (hp : Based E F p)
    {F' : NF} (h : F ≤ F') (hF : F' ≤ S.K)
    (m : Finset ι) (β t : ℝ) :
    S.value B F p m β t = S.value B F' p m β t := by
  have e g d : S.color B F p g d = ⨆ g' ∈ (Tint.mk F g).colors h, S.color B F' p g' d := by
    refine (S.H.vdown_split S.layout (c := ⟨F, g⟩) hu h hF (hp.over (h.trans hF) g) d).trans ?_
    exact iSup_congr fun g' => iSup_congr fun hg' => by rw [color, hp.vert_eq h g hg']
  rw [value, value, iSup_congr (fun g => e g _)]
  refine le_antisymm (iSup_le fun _ => iSup₂_le fun g' _ => le_iSup_of_le g' le_rfl) ?_
  exact iSup_le fun g' => le_iSup_of_le (NF.res h g')
    (le_iSup₂_of_le g' ((Tint.mem_colors ..).mpr rfl) le_rfl)

lemma value_extend (hu : B'.m ≤ w) (hF : F ≤ S.K) (hp : Based E F p)
    (hb : B.band = B'.band) (hh : B.h ≤ B'.h)
    (m : Finset ι) (β : ℝ) :
    S.value B F p m β B.h = S.value B' F p m β B.h :=
  iSup_congr fun g => (S.H.vdown_extend S.layout hu (c := ⟨F, g⟩) hF hb hh
    (hp.over hF g) _).trans (cut_event_u _ m β B.h)

lemma value_parts (hu : B.m ≤ w) (hF : F ≤ S.K) (hp : Based E F p)
    {r : Finset Band} (hr : Band.Parts r B.band.lo B.band.hi)
    (m : Finset ι) (β : ℝ) :
    S.value B F p m β B.h =
      ⨆ I : r, S.value ⟨I.val, B.h, B.pos⟩ F p m β B.h := by
  unfold value
  symm
  rw [iSup_comm]
  refine iSup_congr fun g => ?_
  rw [iSup_subtype]
  exact (S.H.vdown_parts S.layout hu (c := ⟨F, g⟩) hF hr (hp.over hF g) _).symm

end Sheet

/-! ## Residual models -/

/-- Fixed throughout the first diagram construction. -/
structure Base where
  E : Geo
  C₀ : ℝ
  b : GRW
  I : Type
  U : Ultrafilter I
  free : UFree U
  K : I → NF
  n : I → ℕ
  high : High U K n
  H : ∀ i, Hub C₀ (b.scale (K i)) (K i)

namespace Base
variable (R : Base)

abbrev ι := Fin R.b.g

abbrev j : R.ι := ⟨0, R.b.g_pos⟩

lemma ev (F : NF) : ∀ᶠ i in R.U, F ≤ R.K i := R.high.exhausts F.field

variable (c : Chart R.ι) (w : ℝ)

abbrev Model := Residual R.U R.H c w

abbrev sheet (i : R.I) : Sheet R.E R.ι w :=
  ⟨R.C₀, _, _, R.H i, c.coord _, c.spans, c.layout _⟩

end Base

/-- Residual model in a given ambient. -/
inductive Seat (R : Base) (c : Chart R.ι) (w : ℝ) : Ambient.{1} Sector → Type 2
| mk (M : R.Model c w) : Seat R c w M.a

namespace Seat

variable {R : Base} {c : Chart R.ι} {w : ℝ} {A : Ambient.{1} Sector}
  (S : Seat R c w A)

def r : RLim R.U (fun _ => R.b.mass) (fun i => (R.sheet c w i).Cut) A.L :=
  rec (motive := fun B _ => RLim _ _ _ B.L) (fun M => M.r₁) S

lemma mk_lim (M : R.Model c w) (x) : (mk M).r.lim x = M.r₁.lim x := rfl

/-- Full-axes representation for one tint, at vertical labels. -/
def rep (B : Box) (z : Tint) (Q : R.ι → Pt) : DownRep B.h c.spans A.L :=
  S.r.down (fun i => (R.sheet c w i).down B z Q)

/-- Marked constant-weight support at horizontal labels. -/
def value (B : Box) (F : NF) (p : R.ι → Pt) (m : Finset R.ι) (β t : ℝ) : A.L :=
  S.r.lim (fun i => (R.sheet c w i).value B F p m β t)

def cell (B : Box) (z : Tint) : A.L := S.r.lim (fun i => (R.sheet c w i).cell B z)

def box (B : Box) : A.L := S.r.lim (fun i => (R.sheet c w i).box B)

lemma rep_cut (B z Q d) :
    (S.rep B z Q).cut d = S.r.lim (fun i => ((R.sheet c w i).down B z Q).cut d) := rfl

lemma value_eq (B F p m β t) :
    S.value B F p m β t =
      ⨆ g : F.Gal, (S.rep B ⟨F, g⟩ (VL R.E F p g)).cut (event m β t) :=
  S.r.lim_iSup (fun g i => (R.sheet c w i).color B F p g (event m β t))

variable {B B' : Box} {F : NF} {p : R.ι → Pt}

lemma value_nonpos (m : Finset R.ι) (β : ℝ) {t : ℝ} (ht : t ≤ 0) :
    S.value B F p m β t = ⊥ :=
  (S.r.lim_congr (.of_forall fun _ => Sheet.value_nonpos _ m β ht)).trans S.r.lim_bot

section

variable [Hub.VDownAPI]

lemma rep_top {z : Tint} {Q : R.ι → Pt} (hu : B.m ≤ w)
    (hQ : Based R.E z.F Q) :
    (S.rep B z Q).cut ⊤ = S.cell B z :=
  S.r.lim_congr ((R.ev z.F).mono fun i hi =>
    (R.H i).vdown_top _ hu hi (hQ.mono hi))

lemma value_empty [Hub.CellAPI] (hu : B.m ≤ w)
    (hp : Based R.E F p) (β : ℝ) :
    S.value B F p ∅ β B.h = S.box B :=
  S.r.lim_congr ((R.ev F).mono fun _ hi => Sheet.value_empty _ hu hi hp β)

variable [Hub.RepAPI]

lemma value_raise (hu : B.m ≤ w) (hp : Based R.E F p)
    {F' : NF} (h : F ≤ F')
    (m : Finset R.ι) (β t : ℝ) :
    S.value B F p m β t = S.value B F' p m β t :=
  S.r.lim_congr ((R.ev F').mono fun _ hi => Sheet.value_raise _ hu hp h hi ..)

lemma value_extend (hu : B'.m ≤ w) (hp : Based R.E F p)
    (hb : B.band = B'.band) (hh : B.h ≤ B'.h)
    (m : Finset R.ι) (β : ℝ) :
    S.value B F p m β B.h = S.value B' F p m β B.h :=
  S.r.lim_congr ((R.ev F).mono fun _ hi => Sheet.value_extend _ hu hi hp hb hh ..)

lemma value_parts (hu : B.m ≤ w) (hp : Based R.E F p)
    {r : Finset Band} (hr : Band.Parts r B.band.lo B.band.hi)
    (m : Finset R.ι) (β : ℝ) :
    S.value B F p m β B.h =
      ⨆ I : r, S.value ⟨I.val, B.h, B.pos⟩ F p m β B.h :=
  (S.r.lim_congr ((R.ev F).mono fun _ hi => Sheet.value_parts _ hu hi hp hr m β)).trans
    (S.r.lim_iSup _)

end

lemma estimates [Hub.VDownAPI] {C : ℝ} {T : AgeError.Input}
    (ht : Additivity.Guarantee R.E R.C₀ C T)
    {X : State R.ι} (N : Seat R c X.2 A) (hc : c.A = X.1)
    (hu : B.m ≤ X.2) {z : Tint} {Q : R.ι → Pt} (hQ : Based R.E z.F Q)
    {α : Type} [Fintype α] (e : α ↪ R.ι) :
    Fit.Estimates X B ((N.rep B z Q).res e) A.ht R.E C T z.F (Q ∘ e) := by
  let l i := (c.layout (R.K i)).select e
  have he : (N.rep B z Q).res e =
      N.r.down (fun i => (R.H i).vdown R.E (l i) X.2 B z (Q ∘ e)) :=
    N.r.down_congr ((R.ev z.F).mono fun i hi =>
      ((R.H i).vdown_select _ hu hi (hQ.mono hi) e).symm)
  rw [he]
  cases N with
  | mk M =>
    have := R.free
    exact ht (V := X.1.delta) M (tendsto_const_nhds.congr fun i =>
      by rw [← hc, c.pd.delta, c.mass_mul_vol]) l B z (Q ∘ e) hu (fun _ => hQ _)

lemma cell_indep [Hub.CellAPI] (F : NF) (hu : B.m ≤ w) :
    iSupIndep (fun g : F.Gal => S.cell B ⟨F, g⟩) :=
  S.r.indep ((R.ev F).mono fun i hi => (R.H i).color_indep _ hi hu)

lemma len_cell [Hub.CellAPI] {X : State R.ι} (hc : c.A = X.1)
    (hu : B.m ≤ w) (z : Tint) :
    len (S.cell B z) = X.boxRank B / z.F.deg := by
  refine tendsto_nhds_unique_of_eventuallyEq (S.r.tendsto_len _) tendsto_const_nhds ?_
  filter_upwards [R.ev z.F] with i hi
  change R.b.mass * len ((R.H i).cell (c.coord (R.K i)) w B z) = _
  rw [(R.H i).len_cell _ hi hu, Coord.mass, State.boxRank,
    ← hc, c.pd.delta, ← c.mass_mul_vol (R.K i)]
  ring

end Seat

/-! ## Local criteria -/

variable {E : Geo} {ι : Type} [Fintype ι] {w : ℝ}

namespace Sheet

variable (S : Sheet E ι w)

abbrev prim (p : Nat.Primes) (t : ℝ) : S.Cut := S.H.prim S.coord w p t

abbrev spec (v : S.K.Pl) (d : ℝ) (x : S.Cut) := S.H.spec v d x

lemma spec_mono (v : S.K.Pl) (d : ℝ) : Monotone (S.spec v d) := S.H.spec_mono ..

end Sheet

namespace Seat

variable {R : Base} {c : Chart R.ι} {A : Ambient.{1} Sector}
  (S : Seat R c w A)

lemma incl (s : Sector) {D : ℝ} {x y : ∀ i, (R.sheet c w i).Cut}
    (h : ∀ d, 0 < d → d < D →
      ∀ᶠ i in R.U, ∀ v ∈ s.group (R.K i),
        (R.sheet c w i).spec v d (x i) ≤ (R.sheet c w i).spec v d (y i)) :
    TapeIncl A.overlap s D (S.r.lim x) (S.r.lim y) := by
  cases S with
  | mk M => exact M.tapeIncl s h

lemma indep (s : Sector) {α : Type} [Finite α] {f : α → ∀ i, (R.sheet c w i).Cut}
    (h : ∀ d, 0 < d →
      ∀ᶠ i in R.U, ∀ v ∈ s.group (R.K i),
        iSupIndep (fun j => (R.sheet c w i).spec v d (f j i))) :
    TapeIndep A.overlap s (fun j => S.r.lim (f j)) := by
  cases S with
  | mk M => exact M.tapeIndep s h

end Seat

/-! ## Period and prime tests -/

lemma unram_I {p : Nat.Primes} (hg : E.Good p) : Unram IField.field p :=
  unram_IField (by have := hg.1; omega)

namespace Sheet

variable (S : Sheet E ι w) [Hub.CellAPI]

lemma box_prime {B : Box} {v : S.K.Pl} (hK : IField ≤ S.K) (hg : E.Good v.1)
    (ha : B.h * logp v.1 ≤ w) {u d : ℝ}
    (hd : d < B.band.lower * (u - B.h * logp v.1)) :
    S.spec v d (S.box B) ≤ S.spec v d (S.prim v.1 u) := by
  obtain ⟨k, he⟩ := (eventually_enough v.1 B d).exists
  rw [mul_comm] at hd
  exact (S.H.send_box_eq S.coord hK (v := v) (unram_I hg) he ha).symm.trans_le
    (S.H.send_slot_le_spec_prim S.coord _ _ he hd)

lemma spec_boxes {F : NF} (hK : F ≤ S.K) {v : S.K.Pl} (hun : Unram F.field v.1)
    {e : Envelope w} (he : e.l = logp v.1) (d : ℝ) :
    iSupIndep (fun j => S.spec v d (S.box (e.box j))) :=
  (S.H.spec_period S.coord hK (v := v) hun d (e.parts_period he) e.pos (e.mass_period he)).2

lemma boxes (e : Envelope w) : iSupIndep (fun j => S.box (e.box j)) :=
  S.H.box_indep S.coord _ e.apart e.sum_mass.le

lemma box_mono {B B'} (h : B ≤ B') : S.box B ≤ S.box B' :=
  S.H.box_mono _ _ h

end Sheet

namespace Seat

variable {R : Base} {c : Chart R.ι} {A : Ambient.{1} Sector}
  (S : Seat R c w A)

def prim (p : Nat.Primes) (u : ℝ) : A.L :=
  S.r.lim (fun i => (R.sheet c w i).prim p u)

variable [Hub.CellAPI]

lemma box_prime (s : Sector) (hg : R.E.Good s.p) (B : Box)
    (ha : B.h * logp s.p ≤ w) (u : ℝ) :
    TapeIncl A.overlap s (B.band.lower * (u - B.h * logp s.p))
      (S.box B) (S.prim s.p u) :=
  S.incl s (fun _ _ hd => (R.ev IField).mono fun i h v hv => by
    rw [← s.prime_of_mem_group v hv] at hg ha hd ⊢
    exact (R.sheet c w i).box_prime h hg ha hd)

lemma period (s : Sector) (hg : R.E.Good s.p)
    {h : ℝ} (hh : 0 < h) (ha : h * logp s.p ≤ w)
    (r : Finset Band) (hr : (r : Set Band).Pairwise Band.Apart)
    (hfit : ∃ x, ∀ I ∈ r, x ≤ I.lo ∧ I.hi ≤ x + logp s.p) :
    iSupIndep (fun I : r => S.box ⟨I.val, h, hh⟩) ∧
      TapeIndep A.overlap s (fun I : r => S.box ⟨I.val, h, hh⟩) := by
  obtain ⟨e, he, hh', hr'⟩ := Envelope.grow_period hh ha r hr hfit
  let g : r → e.bands := fun I => ⟨I.val, hr' I.property⟩
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun i : e.bands => i.val) h)
  have hb i (I : r) :
      (R.sheet c w i).box ⟨I.val, h, hh⟩ ≤ (R.sheet c w i).box (e.box (g I)) :=
    Sheet.box_mono _ ⟨le_rfl, hh'⟩
  constructor
  · exact S.r.indep (.of_forall fun i => ((Sheet.boxes _ e).comp hi).mono (hb i))
  refine S.indep s fun d _ => (R.ev IField).mono fun i hK v hv => ?_
  rw [← s.prime_of_mem_group v hv] at hg he
  exact (((R.sheet c w i).spec_boxes hK (v := v) (unram_I hg) he d).comp hi).mono
    (fun I => Sheet.spec_mono _ _ _ (hb i I))

end Seat

/-! ## Contact and Frobenius helpers -/

lemma dyad_field {p : Nat.Primes} (hg : E.Good p) (P Q : Dyad) :
    ∃ F : NF, Unram F.field p ∧
      (P : Pt) ∈ Defined E F.field ∧ (Q : Pt) ∈ Defined E F.field := by
  obtain ⟨n, hP, hQ⟩ := (P.eventually_mem_grid.and Q.eventually_mem_grid).exists
  have hp : p.val ≠ 2 := by have := hg.1; omega
  refine ⟨promote (gridField E (2^n)), unram_promote _ hp
    (BSD.unram_gridField hg (Label.not_dvd_two_pow_of_good hg n)), ?_, ?_⟩
  · exact Defined.mono (le_promote _) (grid_defined _ _ hP)
  · exact Defined.mono (le_promote _) (grid_defined _ _ hQ)

private lemma covers_zpow {F : NF} {s : AutC} {a : F.Gal}
    (h : Spec.Covers s a) (j : ℤ) :
    Spec.Covers (s ^ j) (a ^ j) := by
  induction j using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero]; exact Spec.Covers.one
  | succ j ih => rw [zpow_add_one, zpow_add_one]; exact ih.mul h
  | pred j ih => rw [zpow_sub_one, zpow_sub_one]; exact ih.mul h.inv

lemma dyadFrob_zpow (E : Geo) {p : Nat.Primes} (e : Pad p) (j : ℤ) (P : Dyad) :
    ((((dyadFrob E e).toEquiv : Equiv.Perm Dyad) ^ j) P : Pt) =
      E.auto ((arithFrob e)^j) P := by
  induction j using Int.induction_on generalizing P with
  | zero => rw [zpow_zero, zpow_zero, Model.auto_one]; rfl
  | succ j ih => rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, ih, Model.auto_mul]; rfl
  | pred j ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, ih, Model.auto_mul, Model.auto_inv]
    rfl

lemma tapeFrob_zero (E : Geo) (s : Sector) (j : ℤ) :
    TapeFrob E s j 0 0 := by
  intro _ _
  apply Subtype.ext
  rw [dyadFrob_zpow]
  exact map_zero _

private lemma vert_frob {K F : NF} (v : K.Pl) (hF : F ≤ K)
    (hun : Unram F.field v.1) (j : ℤ) {P Q : Dyad}
    (hP : (P : Pt) ∈ Defined E F.field)
    (hf : (((dyadFrob E v.lift).toEquiv : Equiv.Perm Dyad) ^ j) P = Q)
    (g : F.Gal) :
    (Tint.mk F (frobeniusAt (v.restrict hF).2 ^ j * g)).vert E Q =
      (Tint.mk F g).vert E P := by
  rw [← hf, dyadFrob_zpow]
  refine Tint.vert_act_lift _ (covers_zpow ?_ j) hP
  exact arithFrob_eq hun v.lift (v.restrict hF).2
    (fun x => congrArg norm (v.lift_coe (NF.inclusion hF x)))

lemma lift_norm (s : Sector) {K : NF} (hs : s.F ≤ K.field)
    {v : K.Pl} (hv : v ∈ s.group K) (x : s.F) :
    ‖v.lift x‖ = s.v.abs x :=
  (congrArg norm (v.lift_coe (IntermediateField.inclusion hs x))).trans
    ((s.mem_group hs _).mp hv x)

private lemma rel_sector (s : Sector) {j : ℤ} {P Q : Dyad} (hf : TapeFrob E s j P Q)
    {p : Nat.Primes} (hp : p = s.p)
    (e : Pad p) (he : ∀ x : s.F, ‖e x‖ = s.v.abs x) :
    (((dyadFrob E e).toEquiv : Equiv.Perm Dyad) ^ j) P = Q := by
  subst p
  exact hf e he

lemma contact_lift (s : Sector) {K : NF} (hs : s.F ≤ K.field)
    {v : K.Pl} (hv : v ∈ s.group K)
    {P Q : Pt} (hP : P ∈ Defined E s.F) (hQ : Q ∈ Defined E s.F) :
    contact E (.fin v.lift) P Q = contact E s.v.world P Q :=
  contact_congr (fun x hx => (lift_norm s hs hv ⟨x, hx⟩).trans
    (s.v.world_abs ⟨x, hx⟩).symm) hP hQ

lemma contact_ge {K : Amb} [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (e : Pad p) (hg : E.Good p) (hun : Unram K p)
    {P Q : Pt} (hP : P ∈ Defined E K) (hQ : Q ∈ Defined E K)
    (hc : 0 < contact E (.fin e) P Q) :
    logp p ≤ contact E (.fin e) P Q := by
  obtain ⟨n, hn⟩ := contact_unram e hg hun hP hQ
  have : n ≠ 0 := fun h => by simp [hn, h] at hc
  rw [hn]
  exact le_mul_of_one_le_left (logp_pos p).le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr this)

/-! ## Local transitions -/

omit [Fintype ι] in
lemma based_const {F : NF} {P : Pt} (h : P ∈ Defined E F.field) :
    Based E F (fun _ : ι => P) := fun _ => h

omit [Fintype ι] in
lemma based_single [DecidableEq ι] {F : NF} (j : ι) {P : Pt}
    (h : P ∈ Defined E F.field) : Based E F (Pi.single j P) := by
  intro i
  rcases eq_or_ne i j with rfl|hne
  · simpa
  · rw [Pi.single_eq_of_ne hne]; exact AddSubgroup.zero_mem _

namespace Sheet

variable (S : Sheet E ι w) [Hub.VDownAPI] [Hub.CellAPI]
    {v : S.K.Pl} {F : NF} {B B' : Box}

lemma spec_value (hg : E.Good v.1) (ha : B.h * logp v.1 ≤ w)
    (hF : F ≤ S.K) (hun : Unram F.field v.1)
    {p : ι → Pt} (hp : Based E F p) (m : Finset ι) (β t d : ℝ) :
    S.spec v d (S.value B F p m β t) =
      ⨆ g, S.spec v d (S.color B F p g (event m β t)) := by
  refine iSupIndep.image_iSup ?_ (S.spec_mono v d) (le_max_right ..) (S.H.len_spec v d)
  exact (S.H.spec_color_indep _ hF (v := v) hun ha d).mono fun g =>
    S.spec_mono _ _ (S.color_le (usable_of_active hg B ha) hF hp g _)

/-- Work componentwise over `s`. Join over colors: the reduced source
is the join of the reductions by independence. Use the band transition
with power `-j`: the new color uses Frobenius with power `j`, so vertical
labels match by the horizontal label rule. -/
lemma cross_sector (s : Sector) (hg : E.Good s.p)
    (ha : B.h * logp s.p ≤ w) (ha' : B'.h * logp s.p ≤ w)
    (hun : Unram F.field s.p) (hs : s.F ≤ S.K.field) (hF : F ≤ S.K)
    (j : ℤ) (hb : B'.band = B.band.shift (- (j : ℝ) * logp s.p))
    {P Q : Dyad} (hP : (P : Pt) ∈ Defined E F.field)
    (hf : TapeFrob E s j P Q)
    {d : ℝ} (hd : d ≤ (B'.h - B.h) * logp s.p * min B.band.lower B'.band.lower)
    (m : Finset ι) (β : ℝ) :
    ∀ v ∈ s.group S.K, S.spec v d (S.value B F (fun _ => P) m β B.h) ≤
      S.spec v d (S.value B' F (fun _ => Q) m β B'.h) := by
  intro v hv
  -- Change the prime variable before comparing maps on Cp.
  have hp := s.prime_of_mem_group v hv
  rw [← hp] at hg ha ha' hun hb hd
  have hf' := rel_sector s hf hp _ (lift_norm s hs hv)
  rw [S.spec_value hg ha hF hun (based_const hP)]
  rw [mul_assoc, mul_comm] at hd
  refine iSup_le fun g => ?_
  have hv := S.H.vdown_cross S.layout (v := v) (c := ⟨F, g⟩) hF ha ha' hun (-j)
    (by rw [Int.cast_neg, hb]) ((based_const hP).over hF g)
    (mask m fun _ => β) le_rfl le_rfl hd
  rw [neg_neg] at hv
  let g' := frobeniusAt (v.restrict hF).2 ^ j * g
  have he : VL E F (fun _ : ι => Q) g' = VL E F (fun _ => P) g :=
    funext fun _ => vert_frob v hF hun j hP hf' g
  refine hv.trans (S.spec_mono _ _ (le_iSup_of_le g' ?_))
  rw [color, he]
  exact le_rfl

/-- The contact at `s` also gives the contact at the actual place
(upstairs in `K`); it is at least `log p` by unramifiedness. Within
each color it equals the contact between the vertical labels on the
distinguished axis, at the twisted place for *each* color above that
color. -/
lemma contact_sector [DecidableEq ι] (s : Sector) (hg : E.Good s.p)
    (ha : B.h * logp s.p ≤ w)
    (hF : F ≤ S.K) (hun : Unram F.field s.p) (hs : s.F ≤ F.field)
    {P Q : Pt} (hP' : P ∈ Defined E s.F) (hQ' : Q ∈ Defined E s.F)
    (hc : 0 < contact E s.v.world P Q)
    {t d : ℝ} (hd : d ≤ (B.h - t) * contact E s.v.world P Q * B.band.lower)
    (j : ι) :
    ∀ v ∈ s.group S.K, S.spec v d (S.value B F (Pi.single j P) {j} 1 t) ≤
      S.spec v d (S.value B F (Pi.single j Q) {j} 1 B.h) := by
  intro v hv
  rw [← s.prime_of_mem_group v hv] at hg ha hun
  rw [← contact_lift s (hs.trans hF) hv hP' hQ'] at hc hd
  have hP := Defined.mono hs hP'
  have hQ := Defined.mono hs hQ'
  rw [S.spec_value hg ha hF hun (based_single _ hP),
    S.spec_value hg ha hF hun (based_single _ hQ)]
  refine iSup_mono fun g => ?_
  let β := mask {j} (fun _ => 1)
  have bj : β j = 1 := by simp [β, mask_apply]
  refine S.H.vdown_contact S.layout (c := ⟨F, g⟩) hF ha hg
    ((based_single j hP).over hF g) ((based_single j hQ).over hF g)
    β j (by rw [bj]; exact zero_lt_one) ?_
    (b := contact E (.fin v.lift) P Q) ?_ ?_ le_rfl ?_
  · intro i hi
    simp [VL, hi]
  · rw [bj, one_mul]
    exact contact_ge _ hg hun hP hQ hc
  · intro g' hg'
    simp only [VL, Function.comp_apply, Pi.single_eq_same]
    exact (Tint.contact_vert_color v hF hg' hP hQ).ge
  · rw [bj, div_one, mul_comm, ← mul_assoc]
    exact hd

end Sheet

namespace Seat

variable {R : Base} {c : Chart R.ι} {A : Ambient.{1} Sector}
    (S : Seat R c w A) [Hub.VDownAPI] [Hub.CellAPI]
    {F : NF} {B B' : Box}

lemma cross (s : Sector) (hg : R.E.Good s.p)
    (ha : B.h * logp s.p ≤ w) (ha' : B'.h * logp s.p ≤ w)
    (hun : Unram F.field s.p)
    (j : ℤ) (hb : B'.band = B.band.shift (- (j : ℝ) * logp s.p))
    {P Q : Dyad} (hP : (P : Pt) ∈ Defined R.E F.field)
    (hf : TapeFrob R.E s j P Q)
    (m : Finset R.ι) (β : ℝ) :
    TapeIncl A.overlap s
      ((B'.h - B.h) * logp s.p * min B.band.lower B'.band.lower)
      (S.value B F (fun _ => P) m β B.h)
      (S.value B' F (fun _ => Q) m β B'.h) := by
  refine S.incl s (fun d _ hd => ?_)
  filter_upwards [R.high.exhausts s.F, R.ev F] with i hs hF
  exact (R.sheet c w i).cross_sector s hg ha ha' hun hs hF j hb hP hf hd.le m β

lemma contact_step (s : Sector) (hg : R.E.Good s.p)
    (ha : B.h * logp s.p ≤ w)
    (hun : Unram F.field s.p) (hs : s.F ≤ F.field)
    {P Q : Pt} (hP : P ∈ Defined R.E s.F) (hQ : Q ∈ Defined R.E s.F)
    (hc : 0 < contact R.E s.v.world P Q)
    (t : ℝ) (j : R.ι) :
    TapeIncl A.overlap s ((B.h - t) * contact R.E s.v.world P Q * B.band.lower)
      (S.value B F (Pi.single j P) {j} 1 t)
      (S.value B F (Pi.single j Q) {j} 1 B.h) :=
  S.incl s (fun _ _ hd => (R.ev F).mono fun i hF =>
    (R.sheet c w i).contact_sector s hg ha hF hun hs hP hQ hc hd.le j)

end Seat

end OAI.NumberTheory.BSD.C04.First.Profiles

namespace OAI.NumberTheory.BSD.C04.First.Profiles

open RankCircuits RankCircuits.EC ShaFiniteness HeckeWeil.AR Filter
open BSD.C02

variable {α κ : Type} [Fintype α] [Fintype κ]

/-! ### Component witnesses -/

namespace Sheet

variable {E : Geo} {ι : Type} [Fintype ι] {w : ℝ} {X : State ι}
    (S : Sheet E ι w) (m : Mix E X α κ)
    (e : Envelope w) (F : NF) (j : ι) (n : ℕ)

def piece (B : Box) (z : Tint) (p : m.Slots n) : S.Cut :=
  (S.down B z (fun _ => m.lab z p)).cut (Age.yPrefix j (m.wt n p.1))

/-- Join of pieces for one symbol in one box and tint. -/
def patch (g : α ⊕ κ) (B : Box) (z : Tint) : S.Cut :=
  ⨆ p : m.slot n g, S.piece m j n B z ⟨g, p⟩

def batch : Batch (e.Block F) (fun g => ↥(m.slot n g)) S.Cut where
  cell b := S.cell (e.box b.1) ⟨F, b.2⟩
  atom b := S.piece m j n (e.box b.1) ⟨F, b.2⟩

lemma total_cut : total S.Cut = S.coord.vol S.K * max w 0 :=
  total_tapeCA S.H _ _

variable {m F j n} [Hub.VDownAPI]

lemma inside (h : m.Ready F S.K n) : (S.batch m e F j n).Inside := by
  intro b p
  refine (DownRep.cut_mono _ le_top).trans ?_
  exact (S.H.vdown_top _ (e.usable b.1) h.le (fun _ => h.defined b.2 p)).le

variable [Hub.CellAPI]

lemma split (h : m.Ready F S.K n) (hj : X.span m.v = S.a j) :
    (S.batch m e F j n).Split id := by
  constructor
  · exact S.H.cell_indep _ _ _ h.le (e.block_apart F) (e.block_mass F).le
  · exact fun b => S.H.vdown_indep S.layout (e.usable b.1) (c := ⟨F, b.2⟩) h.le
      _ _ _ (fun p _ => h.defined b.2 p) (fun _ => m.wt_nn ..)
      ((m.fit n).trans_eq hj) (h.inj b.2)

omit [Hub.VDownAPI] [Hub.CellAPI] in
private lemma indep_prod {L : Type*} [RankLat L] {G H : Type*} [Finite G] [Finite H]
    {f : G × H → L} (hr : iSupIndep (fun g => ⨆ h, f (g, h)))
    (hc : ∀ g, iSupIndep (fun h => f (g, h))) : iSupIndep f := by
  have e : iSupIndep (fun p : (Σ _ : G, H) => f (p.1, p.2)) :=
    (iSupIndep_sigma_iff _).mpr ⟨hr, hc⟩
  exact e.comp (Equiv.sigmaEquivProd G H).symm.injective

lemma split_spec (h : m.Ready F S.K n) (hj : X.span m.v = S.a j)
    (v : S.K.Pl) (hg : E.Good v.1) (hun : Unram F.field v.1)
    (he : e.l = logp v.1) (hs : m.Separated F v.1 n)
    (d : ℝ) : (S.batch m e F j n).Split (S.spec v d) := by
  have ha b : (e.box b).h * logp v.1 ≤ w := (e.mass_period he).le
  constructor
  · refine indep_prod ?_ (fun i => S.H.spec_color_indep _ h.le hun (ha i) d)
    exact (S.spec_boxes h.le hun he d).mono fun i =>
      iSup_le fun _ => S.spec_mono _ _ (S.H.cell_le_box _ _ _ h.le)
  · exact fun b => S.H.vdown_spec_indep S.layout (c := ⟨F, b.2⟩) h.le (ha b.1) hg
      _ _ _ (fun p _ => h.defined b.2 p) (fun _ => m.wt_nn ..)
      ((m.fit n).trans_eq hj) (h.inj b.2)
      (fun _ _ => hs b.2 _) d

lemma len_atom (h : m.Ready F S.K n) (hj : X.span m.v = S.a j)
    (b : e.Block F) (p : m.Slots n) :
    len ((S.batch m e F j n).atom b p) =
      S.coord.vol S.K / F.deg * (e.box b.1).m * (m.wt n p.1 / S.a j) := by
  unfold batch piece
  dsimp only
  rw [DownRep.len_cut, Age.real_yPrefix (e.box b.1).pos S.layout.pos,
    min_eq_left ((m.wt_le ..).trans_eq hj), max_eq_left (m.wt_nn ..)]
  rw [down, S.H.vdown_top _ (e.usable b.1) h.le (fun _ => h.defined b.2 p),
    S.H.len_cell _ h.le (e.usable b.1)]
  rfl

lemma sum_len (hw : 0 ≤ w) (h : m.Ready F S.K n) (hj : X.span m.v = S.a j)
    (g : α ⊕ κ) :
    (∑ b, ∑ p, len ((S.batch m e F j n).atom b ⟨g, p⟩)) =
      total S.Cut * (m.depth g / X.span m.v) := by
  simp_rw [S.len_atom e h hj, ← Finset.mul_sum, ← Finset.sum_div, Mix.slot_mass]
  rw [← Finset.sum_mul, ← Finset.mul_sum, e.block_mass,
    S.total_cut, max_eq_left hw, hj]
  rw [mul_comm w, ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast F.deg_pos.ne')]

omit [Hub.CellAPI] in
lemma point [Hub.RepAPI] (h : m.Ready F S.K n) (he : e.Covers m.B)
    (i : α) :
    S.value m.B F (fun _ => m.P i) {j} m.β (m.t i) ≤
      (S.batch m e F j n).group (.inl i) := by
  let I : e.bands := ⟨m.B.band, he.1⟩
  have hb : m.B ≤ e.box I := ⟨le_rfl, he.2⟩
  let q : m.slot n (.inl i) := ⟨0, Finset.mem_singleton_self _⟩
  refine iSup_le fun g => le_trans ?_
    ((S.batch m e F j n).atom_le_group (I, g) (.inl i) q)
  refine (cut_event_single _ j m.hβ _).trans ?_
  unfold batch piece; dsimp only
  rw [m.wt_pt]
  exact S.H.vdown_mono S.layout (e.usable I) h.le h.le hb le_rfl
    (fun _ => h.defined g ⟨.inl i, q⟩) _

end Sheet

/-! ### Independence in a residual model -/

namespace Seat

variable {R : Base} {c : Chart R.ι} {X : State R.ι}
    {A : Ambient.{1} Sector}

/-- Hypotheses on the family of cuts to be tested for independence.
Only the upper bound on wall lengths uses global ranks.
The patch hypothesis concerns usable boxes and tints one at a time. -/
structure Mixed (S : Seat R c X.2 A) (m : Mix R.E X α κ)
    (j : R.ι) (x : α ⊕ κ → A.L) : Prop where
  span : X.span m.v = c.spans j
  point (a : α) (F : NF) (hF : m.Based F) :
    x (.inl a) = S.value m.B F (fun _ => m.P a) {j} m.β (m.t a)
  length (a : κ) :
    len (x (.inr a)) ≤ total A.L * ((m.a a : ℝ) / X.span m.v)
  patch (a : κ) (ha : 0 < m.a a) (B : Box) (hu : B.m ≤ X.2) (z : Tint) :
    S.r.lim (fun i => (R.sheet c X.2 i).patch m j (R.n i) (.inr a) B z) ≤ x (.inr a)

variable [Hub.VDownAPI] [Hub.CellAPI] [Hub.RepAPI]
    {S : Seat R c X.2 A} {m : Mix R.E X α κ}
    {j : R.ι} {x : α ⊕ κ → A.L}

private lemma mixedAux (M : R.Model c X.2) {x : α ⊕ κ → M.a.L}
    (h : (mk M).Mixed m j x)
    {F : NF} (hF : m.Based F) {e : Envelope X.2} (he : e.Covers m.B) :
    iSupIndep x ∧
      ∀ s : Sector, R.E.Good s.p → TapeSplit R.E s.p m.P →
        Unram F.field s.p → e.l = logp s.p → TapeIndep M.a.overlap s x := by
  let D := R.sheet c X.2
  let b i := (D i).batch m e F j (R.n i)
  have hr := m.ev_ready R.high hF
  have hw := (m.B.m_pos.trans_le m.hu).le
  have hb : ∀ᶠ i in R.U, (b i).Inside ∧ (b i).Split id :=
    hr.mono fun i hi => ⟨(D i).inside e hi, (D i).split e hi h.span⟩
  have hx (g) : x g ≤ M.r₁.lim (fun i => (b i).group g) := by
    cases g with
    | inl a =>
      rw [h.point a F hF]
      exact M.r₁.lim_mono (hr.mono fun i hi => (D i).point e hi he a)
    | inr a =>
      rcases (m.ha a).eq_or_lt with hz|hp
      · have hu := h.length a
        rw [← hz, Rat.cast_zero, zero_div, mul_zero] at hu
        rw [len_eq_zero.mp (hu.antisymm (len_nonneg _))]
        exact bot_le
      exact Batch.le_group_of_fraction M b hb _ _
        (hr.mono fun i hi => (D i).sum_len e hw hi h.span (.inr a))
        (fun c => h.patch a hp _ (e.usable c.1) ⟨F, c.2⟩) (h.length a)
  obtain ⟨hi, hv⟩ := Batch.independent M b hb x hx
  refine ⟨hi, fun s hg hs hun hl => hv s fun d _ => ?_⟩
  filter_upwards [hr, m.ev_separated R.high F hg hs] with i hi hi'
  intro v hv
  rw [← s.prime_of_mem_group v hv] at hg hun hl hi'
  exact (D i).split_spec e hi h.span v hg hun hl hi' d

lemma Mixed.independent (h : S.Mixed m j x) :
    iSupIndep x ∧
      ∀ s : Sector, R.E.Good s.p → m.B.h * logp s.p ≤ X.2 →
        TapeSplit R.E s.p m.P → TapeIndep A.overlap s x := by
  cases S with
  | mk M =>
    constructor
    · obtain ⟨_, hF⟩ := m.exists_based
      obtain ⟨_, he⟩ := Envelope.cover m.hu
      exact (mixedAux M h hF he).1
    · intro s hg ha hs
      obtain ⟨_, hF, hun⟩ := m.exists_based_unram hg hs
      obtain ⟨_, hl, he⟩ := Envelope.cover_period hg ha
      exact (mixedAux M h hF he).2 s hg hs hun hl

end Seat

end OAI.NumberTheory.BSD.C04.First.Profiles

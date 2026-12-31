module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMARation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAEvidence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.TestRestTools

/-!
# Adjusted action

Exact part of the relay calculation.

* Provide the Dye rules for hard fields (see section on dyes).
* Pull to site coordinates, transforming the whole series exactly.
* Make a gauge subtraction. The result gives the adjusted value even
  if the original total label called for fast tests (nonstationary).

Then we give width controls for the soft multipliers (Soft ingredients).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Code
open scoped Matrix

variable [Zoom] {ι : Type} [Finite ι]

namespace Actor

/-! ## Exact pull -/

def move (p : Plane) (y : K) (g : Series ι MF) : Series ι MF :=
  ⟨fun m => p.siteF y (g m)⟩

open EE.Formal in
theorem exact_move [Cal.ZoomTheory] [PlaneTheory] [EE.Theory]
    {p : Plane} {w} (hp : p.Valid w) (site : SiteLaw p)
    {G : Rest} (hG : G.Valid) (cov : G.CovarianceLaw) {g : Series ι MF} (hg : Dressed G g)
    (lam : Series ι KC) (y m) :
    (G.site p y).scrap lam (move p y g) m = p.siteDen y (G.scrap lam g m) ∧
    (G.site p y).paper lam (move p y g) m = p.centered y (G.paper lam g m) := by
  have ch X : EE.Spot.IsChartAt (p.site y) X :=
    ⟨Cal.niceV_zoom.mpr ((site.reg_site y).holAt X), by rw [hp.geometry.site_det]; simp⟩
  have head : move p y g 0 = (G.site p y).gc := by
    change p.siteF y (g 0) = _
    rw [hg.head, cov.site_gc hp]
  have h := cov.site hp y
  rw [Evidence.scrap_eq h head, Evidence.paper_eq h head,
      Evidence.scrap_eq hG hg.head, Evidence.paper_eq hG hg.head,
      show move p y g = pull (p.site y) g from rfl]
  constructor
  · funext X
    have e := density_smul_pull (ch X) (hg.metric hG _) one_ne_zero lam G.mu
      (c := (G.site p y).mu) 1 (by simp [cov.site_mu hp]) m
    simp only [one_smul, inv_one, map_one, one_mul] at e
    rw [Plane.siteDen, ← e]
    have id : ((Cal.Jac (p.site y) X)⁻¹.map (algebraMap K KC)) *
        EE.Spot.jac KC (p.site y) X = 1 := by
      rw [EE.Spot.jac, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ch X).det_ne), map_one]
    rw [← mul_assoc _ (_ * _), ← mul_assoc, id, one_mul, mul_assoc,
        ← Matrix.transpose_mul, id, Matrix.transpose_one, mul_one]
  · funext X
    have vol := vol_pull (g := g) (c := (G.site p y).mu) G.mu (ch X) 1
      (by rw [cov.site_mu hp, one_mul])
    have e := lagr_pull (ch X) (hg.metric hG _) lam _ _ vol
    rw [map_one, one_mul] at e
    exact congrArg (· m) e

/-! ## Helpers -/

def tune (p : Plane) (y : K) : Label →+ Label where
  toFun := p.retune y
  map_add' := p.retune_add y
  map_zero' := by ext <;> simp [Plane.retune, Label.b, Label.q, Label.ell]

theorem tune_neutral (p : Plane) (y : K) {l : Label} (hl : Neutral l) :
    tune p y l = l := by
  change p.retune y l = _
  ext <;> simp [Plane.retune, Label.b, Label.q, Label.ell, hl.1]

theorem pave_divProduct [IntegrationTheory] [GenericTheory] {l : Label} {Z : Wind} (hz : Reg Z) (fz : Flo (-l) Z)
    {f : K4 → KC} (hf : Profile l f) :
    pave (divProduct Z f) = 0 := by
  unfold divProduct
  rw [pave_sum]
  refine Finset.sum_eq_zero fun i _ => Profile.pave_D
    ⟨hf.reg.mul (hz.apply i), hf.short.mono (by simp +contextual), ?_⟩ i
  simpa using hf.flo.mul (fz.apply i)

section
variable (p : Plane) (y : K) (u v : MF) (c : KC)

theorem zero_F : p.siteF y (0 : MF) = 0 := by funext; simp [Plane.siteF]
theorem zero_D : p.siteDen y (0 : MF) = 0 := by funext; simp [Plane.siteDen]
theorem add_F : p.siteF y (u+v) = p.siteF y u + p.siteF y v := by
  funext; simp [Plane.siteF, mul_add, add_mul]
theorem smul_F : p.siteF y (c • u) = c • p.siteF y u := by
  funext; simp [Plane.siteF]

end

theorem rates_dist (G : Rest) : rates (ι := ι) G 0 = G.rate := by
  ext m : 1; simp [rates]

/-! ## The layout for a battle -/

variable {B : Battle ι}

structure Layout (G : Rest) (t : Label →+ Label) (B : Battle ι) (δ : KC) (u : Duel ι)
    : Prop where
  duty : B.Duty
  neutral : B.Still → t B.topLabel = B.topLabel
  valid : G.Valid
  head : u 0 = G.gc
  scale : ¬ B.Still → δ = 0
  wears (m) : Wear (t (B.label m)) (u m)
  short (m) : m ≠ 0 → m ≠ mark → Short (u m)

namespace Layout

variable {G : Rest} {t : Label →+ Label} {δ : KC} {u : Duel ι}
    (U : Layout G t B δ u)

theorem freq (t : Label →+ Label) (B : Battle ι) (m) :
    MI.weight (t ∘ B.freq) m = t (B.label m) := by
  simp only [Function.comp_apply, Battle.label, MI.weight, map_sum, map_nsmul]

include U

theorem pages : Pages G (t ∘ B.freq) u (rates G δ) where
  head := U.head
  wears m := freq t B m ▸ U.wears m
  params m hm := by
    rw [freq]
    by_cases m₀ : m = 0
    · rw [m₀, Battle.label_zero, map_zero, neutral_iff]; exact .refl _
    by_cases mm : m = mark
    · rw [mm, rates_mark] at hm
      have hs : B.Still := by_contradiction fun h => hm (U.scale h)
      rw [mm, Battle.label_mark, map_neg, U.neutral hs, neutral_iff]
      simpa using (neutral_iff.mp hs).neg
    exact (hm (rates_off _ _ m₀ mm)).elim

theorem bound (i : ι) : Bound (some i) u (rates G δ) := by
  classical
  intro m hm
  have m₀ : m ≠ 0 := by rintro rfl; exact lt_irrefl _ hm
  have mm : m ≠ mark := by rintro rfl; simp [mark, MI.basis_apply] at hm
  exact ⟨U.short m m₀ mm, rates_off _ _ m₀ mm⟩

variable [LedgerTheory]

theorem profile {m} (h : ∀ i, 0 < m (some i)) :
    Profile (t (B.label m)) (G.paper (rates G δ) u m) := by
  have c := LedgerTheory.content U.valid U.pages
  obtain ⟨i⟩ : Nonempty ι := Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide) U.duty.size) |>.1
  rw [← freq]
  exact ⟨c.reg _, (c.short (U.bound i) (h i)).2, c.flo _⟩

theorem signal :
    Profile (t B.topLabel) (G.paper (rates G δ) u war) := by
  rw [← Battle.label_war]
  exact U.profile (fun _ => Nat.one_pos)

theorem value (hs : B.Still) : Profile 0 (G.paper (rates G δ) u war) := by
  apply U.signal.syn
  rw [U.neutral hs]; exact neutral_iff.mp hs

theorem value_mark : Profile 0 (G.paper (rates G δ) u bout) := by
  simpa using U.profile (m := bout) (by simp [bout_apply])

end Layout

/-! ## Site layout -/

variable [Request] [Design] [Forecast]

def Tough (s : Stage) (y : K) (l : Label) (u : MF) : Prop :=
  s.hard l (s.siteF (-y) u)

variable {s : Stage} {y : K} {lo : Code ι → Prop}

structure Setup (s : Stage) (B : Battle ι) : Prop extends B.Legal where
  plane : s.toPlane.Valid (s.fy s.geom)
  site : SiteLaw s.toPlane
  fields : B.t.G.FieldLaws

structure Rolled (s : Stage) (y : K) (B : Battle ι) (lo : Code ι → Prop)
    (δ : KC) (v : Duel ι) : Prop where
  head : v 0 = (bed s B.t y).gc
  scale : ¬ B.Still → δ = 0
  wears (m) : Wear (tune s.toPlane y (B.label m)) (v m)
  hard (m) : m ≠ 0 → m ≠ mark → Tough s y (B.label m) (v m)
  light (m) : m ≠ 0 → m ≠ mark → Light (v m)
  keeps (m) : m ≠ 0 → m ≠ mark → v m ≠ 0 →
    B.kept lo m ∨ ∃ i, B.kept lo i ∧ m = i+mark

def Solved (G : Rest) (B : Battle ι) (lo : Code ι → Prop) (δ : KC) (v : Duel ι) : Prop :=
  ∀ m, B.kept lo m → 2 ≤ m.size →
    keepOff 1 (G.scrap (rates G δ) v m) = 0 ∧
    keepOff 1 (G.scrap (rates G δ) v (m+mark)) = 0

variable {v : Duel ι} {δ : KC}

local notation "G'" => bed s B.t y
local notation "p" => s.toPlane

theorem Rolled.layout (V : Rolled s y B lo δ v) (h : Setup s B) :
    Layout G' (tune p y) B δ v where
  duty := h.toDuty
  neutral := tune_neutral _ _
  valid := h.fields.site h.plane y
  head := V.head
  scale := V.scale
  wears := V.wears
  short m hm mm := by
    have := h.site.profile_siteF (V.hard m hm mm).toProfile y
    rw [← h.site.add_siteF, neg_add_cancel, h.site.zero_siteF] at this
    exact this.short

theorem Rolled.camp [LedgerTheory] (V : Rolled s y B lo δ v) (h : Setup s B)
    (e : Solved G' B lo δ v) :
    Camp s y B lo δ v where
  valid := (V.layout h).valid
  head := V.head
  scale := V.scale
  wears := V.wears
  hard := V.hard
  light := V.light
  keeps := V.keeps
  solves _ ha hs := (e _ ha hs).1
  solves_mark _ ha hs := (e _ ha hs).2
  bill := (V.layout h).value
  bill_mark := (V.layout h).value_mark

/-! ## Moving to site -/

namespace Setup

variable {u : Duel ι} (h : Setup s B) (a : Armistice s B lo u)
    (mw : Wear (-B.topLabel) (u mark))
include h a mw

theorem layout :
    Layout B.t.G (AddMonoidHom.id Label) B 0 u where
  duty := h.toDuty
  neutral _ := rfl
  valid := h.valid
  head := a.head
  scale _ := rfl
  wears m := by
    by_cases hm : m = 0
    · rw [hm, Battle.label_zero, map_zero, a.head]
      exact ⟨h.fields.reg_gc, h.fields.still_gc.flo, h.fields.sym_gc⟩
    exact a.wears mw hm
  short m hm mm := (a.hard m hm mm).short

theorem rolled (mr : Reg (s.siteF y (u mark))) :
    Rolled s y B lo 0 (move p y u) where
  head := by
    change s.siteF y (u 0) = _
    rw [a.head]
    exact (h.fields.site_gc h.plane y).symm
  scale _ := rfl
  wears m := by
    have w := (layout h a mw).wears m
    refine ⟨?_, h.site.flo_siteF w.flo y, h.site.sym_siteF w.sym y⟩
    by_cases mm : m = mark
    · subst m; exact mr
    apply h.site.reg_siteF w.reg _ y
    by_cases hm : m = 0
    · rw [hm, a.head]
      exact .inr h.fields.still_gc
    exact .inl (a.hard m hm mm).short
  hard m hm mm := by
    change s.hard _ (s.siteF (-y) (s.siteF y (u m)))
    rw [← h.site.add_siteF, add_neg_cancel, h.site.zero_siteF]
    exact a.hard m hm mm
  light m hm mm := h.site.light_siteF (a.light m hm mm) y
  keeps m hm mm hn := a.keeps m hm mm (fun e => hn (by
    change s.siteF y (u m) = _
    rw [e, zero_F]))

variable [Cal.ZoomTheory] [PlaneTheory] [EE.Theory]

theorem solved : Solved G' B lo 0 (move p y u) := by
  have E m (he : keepOff 1 (B.t.G.hit u m) = 0) :
      keepOff 1 ((G').scrap (rates G' 0) (move p y u) m) = 0 := by
    have e := exact_move h.plane h.site h.valid h.fields.toCovarianceLaw
      (h.layout a mw).pages.dressed B.t.G.rate y m
    rw [rates_dist]
    rw [show (G').rate (σ := Option ι) = B.t.G.rate from rfl, bed]
    rw [e.1, ← h.site.keepOff_siteDen]
    unfold Rest.hit at he
    rw [he, zero_D, keepOff_zero]
  intro m hm hs
  exact ⟨E _ (a.solves m hm hs), E _ (a.solves_mark m hm hs)⟩

theorem costs [LedgerTheory] :
    let G := G'
    let cost := fun m =>
      pave (G.bill (move p y u) m) = pave (B.t.G.bill u m)
    (B.Still → cost war) ∧ cost bout := by
  have L := h.layout a mw
  have E m (he : Profile 0 (B.t.G.paper (rates B.t.G 0) u m)) :
      pave ((G').bill (move p y u) m) = pave (B.t.G.bill u m) := by
    have e := exact_move h.plane h.site h.valid h.fields.toCovarianceLaw
      L.pages.dressed B.t.G.rate y m
    rw [rates_dist] at he
    rw [Rest.bill, Rest.bill,
      show (G').rate (σ := Option ι) = B.t.G.rate from rfl,
      bed, e.2, h.site.pave_centered he]
  exact ⟨fun hs => E _ (L.value hs), E _ L.value_mark⟩

end Setup

/-! ## Gauge subtraction -/

structure Bend (s : Stage) (y : K) (B : Battle ι) (Z : Wind) (χ : KC) : Prop where
  reg : Reg Z
  horizontal : Horizontal Z
  flo : Flo (-s.retune y B.topLabel) Z
  fast : ¬ B.Still → χ = 0
  shift {m} : Active m → B.live m → ∀ {a b}, Tough s y (B.label m) a →
    Tough s y (B.label (m+mark)) b →
    Tough s y (B.label (m+mark)) (b - Lie Z χ a)

def shear (Z : Wind) (χ : KC) (v : Duel ι) : Duel ι :=
  ⟨fun m => if m none = 1 then v m - Lie Z χ (v (m-mark)) else v m⟩

section
omit [Request] [Design] [Forecast] [Finite ι]

theorem shear_off (Z : Wind) (χ : KC) (v : Duel ι) {m} (h : m none ≠ 1) :
    shear Z χ v m = v m := ite_eq_right h

theorem shear_base (Z : Wind) (χ : KC) (v : Duel ι) (m) (h : m none = 0) :
    v m = shear Z χ v m := (shear_off _ _ _ (by simp [h])).symm

theorem shear_mark (Z : Wind) (χ : KC) (v : Duel ι) {m} (h : m none = 0) :
    shear Z χ v (m+mark) = v (m+mark) - Lie Z χ (v m) := by simp [shear, h, mark]

theorem Lie_zero [Cal.ZoomTheory] (Z : Wind) (χ : KC) : Lie Z χ 0 = 0 := by
  ext X i j : 2
  simp [Lie, EE.Spot.lieCov, EE.lieCov, EE.Spot.dm, Cal.D_const]

-- If the coefficient changed, we know which degree was hit.

theorem changed [Cal.ZoomTheory] {Z : Wind} {χ : KC} {m} (h : shear Z χ v m ≠ v m) :
    ∃ i, i none = 0 ∧ v i ≠ 0 ∧ m = i+mark := by
  have e : m none = 1 := by_contradiction fun he => h (shear_off _ _ _ he)
  let i := m-mark
  have eq : m = i+mark := (tsub_add_cancel_of_le
    (MI.basis_le_iff.mpr (by simp [e]))).symm
  have i₀ : i none = 0 := by
    rw [eq] at e; simpa [mark] using e
  refine ⟨i, i₀, fun he => h ?_, eq⟩
  rw [eq, shear_mark _ _ _ i₀, he, Lie_zero, sub_zero]

end

namespace Bend

variable [Cal.ZoomTheory] [GaugeTheory]
    {Z : Wind} {χ : KC} (b : Bend s y B Z χ)
    (V : Rolled s y B lo 0 v)

include V
omit [GaugeTheory] in
theorem raised {m} (hm : m ≠ mark) (h : shear Z χ v m ≠ v m) :
    ∃ i, i none = 0 ∧ B.kept lo i ∧ i ≠ mark ∧ m = i+mark := by
  obtain ⟨i, i₀, hn, rfl⟩ := changed h
  have nz : i ≠ 0 := by rintro rfl; simp at hm
  have nm : i ≠ mark := by rintro rfl; simp [mark] at i₀
  refine ⟨i, i₀, ?_, nm, rfl⟩
  rcases V.keeps _ nz nm hn with hk | ⟨j, _, rfl⟩
  · exact hk
  · simp [mark] at i₀

include b

local notation "dχ" => (χ * B.t.G.lam)

theorem roll : Rolled s y B lo dχ (shear Z χ v) where
  head := (shear_base _ _ _ _ rfl).symm.trans V.head
  scale hf := by rw [b.fast hf, zero_mul]
  wears m := by
    by_cases e : shear Z χ v m = v m
    · rw [e]; exact V.wears m
    obtain ⟨i, i₀, _, rfl⟩ := changed e
    rw [shear_mark _ _ _ i₀]
    apply (V.wears _).sub
    rw [Battle.label_add, add_comm, Battle.label_mark, map_add, map_neg]
    refine ((GaugeTheory.lie b.reg).wear b.flo (V.wears i)).add ?_
    by_cases hs : B.Still
    · apply ((V.wears i).smul χ).syn
      rw [show s.retune y B.topLabel = _ from tune_neutral p y hs]
      simpa using ((neutral_iff.mp hs).neg.add (.refl (tune p y (B.label i)))).symm
    · rw [b.fast hs, zero_smul]
      exact .zero
  hard m m₀ mm := by
    by_cases e : shear Z χ v m = v m
    · rw [e]; exact V.hard m m₀ mm
    obtain ⟨i, i₀, hk, nm, rfl⟩ := raised V mm e
    rw [shear_mark _ _ _ i₀]
    exact b.shift hk.1 hk.2.1 (V.hard _ hk.1.1 nm) (V.hard _ m₀ mm)
  keeps m m₀ mm hn := by
    by_cases e : shear Z χ v m = v m
    · exact V.keeps _ m₀ mm (e ▸ hn)
    obtain ⟨i, i₀, hk, _, rfl⟩ := raised V mm e
    exact .inr ⟨i, hk, rfl⟩
  light m m₀ mm := by
    by_cases e : shear Z χ v m = v m
    · rw [e]; exact V.light m m₀ mm
    obtain ⟨i, i₀, hk, nm, rfl⟩ := raised V mm e
    rw [shear_mark _ _ _ i₀]
    have li := V.light _ hk.1.1 nm
    exact (V.light _ m₀ mm).sub (((GaugeTheory.lie b.reg).light b.horizontal
      (V.wears i).reg li).add (li.const_smul χ))

omit V b [GaugeTheory] [Cal.ZoomTheory] [Request] [Design] [Forecast] in
theorem rewrite (G : Rest) (Z : Wind) (χ δ : KC) (v : Duel ι) {m} (hm : m none = 0) :
    G.scrap (rates G δ) (shear Z χ v) m = G.hit v m ∧
    G.paper (rates G δ) (shear Z χ v) m = G.bill v m := by
  have iz i (hi : i ≤ m) : i none = 0 := Nat.eq_zero_of_le_zero (hm ▸ hi none)
  have hu i hi := (shear_base Z χ v i (iz i hi)).symm
  have hr i (hi : i ≤ m) : rates G δ i = G.rate i := by
    have ne : i ≠ mark := by rintro rfl; simpa [mark] using iz _ hi
    simp [rates, ne]
  exact ⟨G.scrap_congr hr hu, G.paper_congr hr hu⟩

variable [LedgerTheory] (h : Setup s B)
include h

theorem ward : Ward G' v (shear Z χ v) Z χ dχ :=
  LedgerTheory.ward (V.layout h).valid (V.layout h).pages.dressed
    ((b.roll V).layout h).pages.dressed b.reg (shear_base _ _ _) fun m hm => by
      rw [shear_mark _ _ _ hm, sub_sub_cancel]; rfl

theorem camp (e : Solved G' B lo 0 v) : Camp s y B lo dχ (shear Z χ v) := by
  apply (b.roll V).camp h
  intro m hm hs
  have i₀ := Code.none_eq_zero hm.1.le
  obtain ⟨e₁, e₂⟩ := e m hm hs
  rw [rates_dist] at e₁ e₂
  rw [(Bend.rewrite _ _ _ _ _ i₀).1]
  refine ⟨e₁, ?_⟩
  have w := congrArg (keepOff 1) ((b.ward V h).scrap m i₀)
  have r := ((LedgerTheory.content (V.layout h).valid (V.layout h).pages).scrap m).reg
  rw [rates_dist, ← Rest.hit] at r
  rw [keepOff_sub, (GaugeTheory.lie b.reg).null b.horizontal r e₁] at w
  exact (sub_eq_zero.mp w).symm.trans e₂

theorem value [IntegrationTheory] [GenericTheory] :
    pave ((G').paper (rates G' dχ) (shear Z χ v) bout) =
      pave ((G').bill v bout) - χ * pave ((G').bill v war) := by
  have r := (V.layout h).signal
  rw [rates_dist, ← Rest.bill] at r
  have e := congrArg pave ((b.ward V h).paper war rfl)
  rw [show ∀ f g : K4 → KC, pave (f-g) = pave f - pave g from pave_sub,
      show ∀ f g : K4 → KC, pave (f+g) = pave f + pave g from pave_add,
      pave_divProduct b.reg b.flo r, zero_add,
      show ∀ f, pave (χ • f) = χ * pave f from fun f => pave_smul f χ] at e
  exact (sub_eq_iff_eq_add'.mp e |> (eq_sub_iff_add_eq.mpr ∘ Eq.symm))

end Bend

/-! ## Transporting the receipt -/

section
open Dial (gain turn turn_apply gain_war)
variable [Cal.ZoomTheory]

theorem turn_camp (a : Camp s y B lo δ v) (z : Option ι → KC) :
    Camp s y B lo (z none * δ) (turn z v) where
  valid := a.valid
  head := by simpa [turn_apply] using a.head
  scale hf := by rw [a.scale hf, mul_zero]
  wears m := (a.wears m).smul _
  hard m hm h := by
    rw [turn_apply, smul_F]
    exact hard_smul (a.hard m hm h) _
  light m hm h := (a.light m hm h).const_smul (gain z m)
  keeps m hm h hn := a.keeps m hm h fun e => hn (by rw [turn_apply, e, smul_zero])
  solves m hm h := by
    dsimp only
    rw [Dial.scrap _ _ (Dial.rates _ _ _) (fun m => (a.wears m).reg), keepOff_smul,
        a.solves m hm h, smul_zero]
  solves_mark m hm h := by
    dsimp only
    rw [Dial.scrap _ _ (Dial.rates _ _ _) (fun m => (a.wears m).reg), keepOff_smul,
        a.solves_mark m hm h, smul_zero]
  bill hs := by
    dsimp only
    rw [Dial.paper _ _ (Dial.rates _ _ _) (fun m => (a.wears m).reg)]
    exact (a.bill hs).const_smul _
  bill_mark := by
    dsimp only
    rw [Dial.paper _ _ (Dial.rates _ _ _) (fun m => (a.wears m).reg)]
    exact a.bill_mark.const_smul _

theorem turn_receipt {g : Duel ι} {k H Z χ} (a : Camp s y B lo δ v)
    (b : Receipt s k y B g H Z χ 1 1 δ v) (r : ι → KC) (μ : KC) :
    ∃ d u, Camp s y B lo d u ∧ Receipt s k y B g H Z χ r μ d u := by
  let z := Option.elim' μ r
  refine ⟨_, _, turn_camp a z, ?_⟩
  have bill m :
      pave ((G').paper (rates G' (z none * δ)) (turn z v) m) =
      gain z m * pave ((G').paper (rates G' δ) v m) := by
    rw [Dial.paper _ _ (Dial.rates _ _ _) (fun m => (a.wears m).reg)]
    exact pave_smul _ (gain z m)
  constructor
  · rw [b.shift, one_mul, ← mul_assoc]; rfl
  · rw [turn_apply, b.test]; simp [z, mark]
  · intro i
    rw [turn_apply, b.leaf]; simp [z, leg]
  · intro i
    rw [turn_apply, b.leaf_mark]; simp [z, leg, mark]
  · intro hs
    dsimp only
    rw [bill, b.value hs, gain_war]
    simp [z]
  · dsimp only
    rw [bill, b.value_mark, bout, Dial.gain_add, gain_war]
    simp [z, mark, mul_comm]

end

variable [Cal.ZoomTheory] [PlaneTheory] [EE.Theory] [LedgerTheory] [GaugeTheory]
    [IntegrationTheory] [GenericTheory] [MajorityTheory]

/-- Compute in the local chart, adjusted gauge. -/
theorem relay {g : Duel ι} {k : K} {H : MF} {Z : Wind} {χ : KC}
    (h : Setup s B) (ready : B.Ready s) (fits : B.Matches s k) (near : B.Near y)
    (test : Tint s y (-B.topLabel) H) (reg : Reg (s.siteF y H))
    (b : Bend s y B (gauze s k y Z) χ)
    (c : HardCombat s B g) (minor : Minority lo) (r : ι → KC) (μ : KC) :
    ∃ d u, Camp s y B lo d u ∧ Receipt s k y B g H Z χ r μ d u := by
  let ψ := φ s k y Z
  let δ i := χ/2 - ψ (B.t.reed (B.n i))
  have fast (hf : ¬B.Still) : δ = 0 := by
    funext
    simp [δ, ψ, b.fast hf, φ, mt fits.2.mpr hf]
  obtain ⟨u, t⟩ := (MajorityTheory.rules ready).cut c minor near test 1 δ fast
  let a := t.toArmistice
  have mw : Wear (-B.topLabel) (u mark) := t.test.symm ▸ test.toWear
  have V := h.rolled a mw (y := y) (by rw [t.test]; exact reg)
  obtain ⟨sig, val⟩ := h.costs a mw (y := y)
  refine turn_receipt (b.camp V h (h.solved a mw)) ?_ r μ
  have mv m : move p y u m = s.siteF y (u m) := rfl
  constructor
  · rw [one_mul]
  · rw [← zero_add mark, shear_mark (m := 0) _ _ _ rfl, zero_add, V.head, mv, t.test, one_smul]
    rfl
  · intro i
    rw [← shear_base _ _ _ _ (none_eq_zero (leg_le_war i)), mv, t.leaf, smul_F]
  · intro i
    have resp : B.response H i = waveVar B.t k H (B.n i) := by
      simp [Battle.response, waveVar, fits.2]
    rw [shear_mark _ _ _ (none_eq_zero (leg_le_war i)), mv, mv, t.leaf_mark,
      t.leaf, resp, Pi.one_apply, one_smul, one_smul, add_F, smul_F, mul_one, one_smul]
    have e : χ / 2 + φ s k y Z (B.t.reed (B.n i)) = χ - δ i := by dsimp [δ, ψ]; ring
    dsimp only [Lie, Battle.X, gaugedVar]
    rw [e, sub_smul χ]; abel
  · intro hs
    dsimp only
    rw [(Bend.rewrite _ _ _ _ _ (m := war) rfl).2, sig hs, t.value hs]
  · have e : χ * pave ((G').bill (move p y u) war) = χ * B.signal g := by
      by_cases hs : B.Still
      · rw [sig hs, t.value hs]; simp
      · rw [b.fast hs, zero_mul, zero_mul]
    dsimp only
    rw [b.value V h, val, e, t.value_mark]
    have card : (MI.letters ι).card = Nat.card ι :=
      (size_code _).symm.trans (by rw [code_letters, size_war])
    simp only [δ, ψ, Pi.one_apply, Finset.prod_const_one, Finset.sum_sub_distrib,
      Finset.sum_const, card, nsmul_eq_mul, Battle.adjustment]
    ring

end Actor

/-! ## Isolated-note gauge normalization

For the gauge test Lie plus scale at a rest, an exact identity:
the direct test coefficient is

  `-d * (χ + f + fopp)`,

with `f` the observation of Lie variation of X. In particular
the direct test vanishes at the isolated root. Furthermore by sliding,
the unary normalization counterterm a must equal

  `(χ + f + fopp) / 2`.

We use this in the model, where it explains the odd combination
in `φ`.
-/

namespace Pitch

def f (t : Keyboard) (Z : Wind) (n : Note) : KC :=
  listen (t.pin n) (EE.Spot.lieCov Z (t.X n))

variable [IntegrationTheory] [GenericTheory] [GaugeTheory]

theorem dual {Z : Wind} (hz : Reg Z) (fz : Flo 0 Z) {l u v}
    (hu : Profile l u) (hv : Profile (-l) v) :
    couple u (EE.Spot.lieDen Z v) = -couple (EE.Spot.lieCov Z u) v := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  have hp : Profile 0 (pairing u v) := by rw [← add_neg_cancel l]; exact hu.eePair hv
  have e := congrArg pave ((GaugeTheory.lie hz).dual hu.reg hv.reg)
  rw [Actor.pave_divProduct hz (by simpa) hp] at e
  exact (pave_add _ _).symm.trans e

variable [Request] [Design] [Forecast] {s : Stage} {t : Keyboard} {Z : Wind}
    {χ : KC} {n : Note}

structure Input (s : Stage) (t : Keyboard) (Z : Wind) (χ : KC) : Prop where
  board : Mode.Board s t
  valid : t.G.Valid
  laws : t.G.FieldLaws
  scale : χ * t.G.lam = 0
  reg : Reg Z
  flo : Flo 0 Z
  horizontal : Horizontal Z
  speed : t.τ ≠ 0

variable (h : Input s t Z χ)
include h

namespace Input

omit [IntegrationTheory] [GenericTheory] in
theorem wear {l u} (hu : Wear l u) : Wear l (Lie Z χ u) := by
  have w := (GaugeTheory.lie h.reg).wear h.flo hu
  rw [zero_add] at w
  exact w.add (hu.smul χ)

theorem direct [CombatTheory] (hn : s.Tuned n) :
    t.direct (Lie Z χ t.G.gc) n = -t.d n * (χ + f t Z n + f t Z n.opp) := by
  have a := h.board.playing hn
  have b := h.board.playing a.opp
  have x := a.clean.profile
  have y := b.clean.profile
  rw [Note.lab_opp] at y
  have vx : Wear _ (t.X n) := ⟨x.reg, x.flo, a.clean.light.sym⟩
  have vy : Wear _ (t.X n.opp) := ⟨y.reg, y.flo, b.clean.light.sym⟩
  have lx := (GaugeTheory.lie h.reg).light h.horizontal x.reg a.clean.light
  have lx' : Light (Lie Z χ (t.X n)) := lx.add (a.clean.light.const_smul χ)
  have ly := (GaugeTheory.lie h.reg).light h.horizontal y.reg b.clean.light
  have ex := a.clean.eqn
  have ey := b.clean.eqn
  rw [add_zero] at ex
  rw [add_zero, a.d_opp, a.pin_opp] at ey
  have vh : Wear 0 t.G.gc := ⟨h.laws.reg_gc, h.laws.still_gc.flo, h.laws.sym_gc⟩
  have cyc := CombatTheory.trio h.valid (h.wear vh) vx vy
    (by simp [neutral_iff, Label.Syn.refl]) (.inr (.inl x.short))
  rw [Keyboard.direct, ← a.X_opp, ← cyc]
  have w := h.wear vx
  have e := congrArg (couple (t.X n.opp))
    ((GaugeTheory.gauge h.valid h.reg).first χ h.scale x.reg vx.sym)
  rw [couple_add_right, dual h.reg h.flo y
      (by rw [neg_neg]; exact h.laws.profile_L x),
      ← ly.couple_keepOff_right, ex,
      h.laws.couple_L vy.reg w.reg vy.flo w.flo vy.sym w.sym (.inl y.short),
      ← lx'.couple_keepOff_right, ey, couple_smul_right, couple_smul_right,
      couple_comm (Lie Z χ (t.X n)), Lie, couple_add_right, couple_smul_right,
      show couple (bar (t.pin n)) (t.X n) = 1 from a.clean.obs] at e
  rw [Rest.trio, f, f, a.pin_opp, listen, listen, bar_bar,
    couple_comm (t.pin n)]
  linear_combination e

variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory]

section
omit h [Request] [Design] [Forecast] [IntegrationTheory] [GenericTheory] [GaugeTheory]

def drag (Z : Wind) (p : Frame) (u : MF) : MF :=
  fun X => (∑ a, Z X a * KC.I * (p.t (Pi.single a 1) : KC)) • u X

theorem modulated (Z : Wind) (p : Frame) (δ : K) {u : MF} (hu : Reg u) :
    EE.Spot.lieDen Z (p.modulate δ u) =
      p.modulate δ (EE.Spot.lieDen Z u + δ • drag Z p u) := by
  ext X i j : 2
  let g := fun X => KC.phase (δ * p.t X)
  have D a : Cal.D a g X = g X * KC.I * ((δ : KC) * p.t (Pi.single a 1)) := by
    let L := δ • p.tLin
    have t := ((HasDifZ.id (x := X) (v := Pi.single a 1)).linear L).comp
      (Reg.phase.holAt _)
    rw [Cal.D_zoom, ← KC.ofK_mul]
    exact t.difZ.trans (hasDifZ_phase _ _).difZ
  have ng : Cal.nice g X := (p.reg_phase δ).holAt X
  have nu := Cal.niceM_zoom.mpr (hu.holAt X)
  change EE.Spot.lieDen Z (fun X => g X • u X) X i j = (g X • (_ + δ • drag Z p u X)) i j
  simp only [EE.Spot.lieDen, EE.lieDen, Matrix.of_apply,
      EE.Spot.dm_smul ng nu, D, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, drag]
  rw [Algebra.smul_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring!

omit [Cal.ZoomTheory] [ElemTheory] in
theorem reg_lieDen [TransferTheory] [FilterTheory] (hz : Reg Z) {u : MF} (hu : Reg u) :
    Reg (EE.Spot.lieDen Z u) := by
  apply Reg.matrix; intro i j
  simp only [EE.Spot.lieDen, EE.lieDen, Matrix.of_apply]
  rw [← Finset.sum_fn]
  exact .sum fun a _ =>
    ((((hz.apply a).mul ((hu.entry i j).D a)).add (((hz.apply a).D a).mul (hu.entry i j))).sub
      (((hz.apply i).D a).mul (hu.entry a j))).sub (((hz.apply j).D a).mul (hu.entry i a))

omit [Cal.ZoomTheory] [ArcTheory] [ElemTheory] in
theorem hol_pair {A : Set K} {u v : K → KM} (hu : Hol u A) (hv : Hol v A) :
    Hol (fun a => EE.pair (u a) (v a)) A :=
  .sum fun i _ => .sum fun j _ =>
    ((hu.apply i).apply j).mul ((hv.apply i).apply j)

end

omit [GaugeTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] [Cal.ZoomTheory]
    [ElemTheory] in
theorem slide (hn : s.Tuned n) :
    ∃ b : ℝ, s.slideR ≤ b ∧ ∀ δ ∈ disc b 0, s.Tuned (t.slide δ n) := by
  obtain ⟨a, ha⟩ := exists_price t.τ
  have cal := h.board.calibration (h.board.playing hn).reed
  refine ⟨max s.slideR (s.pinR - a), le_max_left _ _, fun δ hδ => ?_⟩
  rw [t.slide_eq_play n h.speed, cal.play_iff, add_sub_right_comm]
  exact ((cal.play_iff _).mp (by rwa [t.play_reed])).add
    (by rw [mem_disc, sub_zero] at hδ
        exact (ha.mul hδ.price).mono (by linarith [le_max_right s.slideR (s.pinR-a)]))

variable [TransferTheory] [FilterTheory]

/-- The observation in the formula for the direct term is differentiable
along the frequency slide. Cancel carrier phases and integrate by parts
to see this. -/
theorem hol_f (hn : s.Tuned n) :
    HolAt (fun δ => f t Z (t.slide δ n)) 0 := by
  obtain ⟨b, le, hb⟩ := h.slide hn
  let v j := EE.Spot.lieDen Z (bar (t.pin j))
  have d j (hj : s.Tuned j) : f t Z j = -couple (t.X j) (v j) := by
    have c := (h.board.playing hj).clean
    rw [dual h.reg h.flo c.profile c.slot.bar, neg_neg, couple_comm]
    rfl
  suffices Hol (fun δ => -couple (t.X (t.slide δ n)) (v (t.slide δ n))) (disc b 0) from
    (this.congr (fun _ hδ => (d _ (hb _ hδ)).symm)).at_disc mem_disc_self
  apply Hol.neg
  unfold couple
  refine hol_pave ?_ ?_ ?_
  · intro X
    have a := h.board.playing hn
    have one := (a.hol_X X).mono (show disc b 0 ⊆ _ from
      fun _ e => mem_disc.mpr ((mem_disc.mp e).mono le))
    have two : Hol (fun δ : K => v n X + (-δ) • drag Z t.toFrame (bar (t.pin n)) X) (disc b 0) :=
      (Hol.const _).add (Hol.id.neg.smul (Hol.const _))
    refine (hol_pair one two).congr fun δ _ => ?_
    dsimp only [v]
    rw [a.pin_slide, Frame.bar_modulate, modulated _ _ _ a.clean.slot.bar.reg,
        Frame.modulate, Frame.modulate, EE.pair_smul, EE.smul_pair]
    rfl
  · intro δ hδ
    have c := (h.board.playing (hb δ hδ)).clean
    exact (c.profile.reg.eePair (reg_lieDen h.reg c.slot.bar.reg)).lifts
  · intro δ hδ
    exact (h.board.playing (hb δ hδ)).clean.profile.short.eePair_left _

theorem unary [CombatTheory] {r} (hr : s.TestReed r) :
    t.a (Lie Z χ t.G.gc) r =
      (χ + f t Z (t.center r) + f t Z (t.center r).opp) / 2 := by
  let j := t.center r
  have c := h.board.calibration hr
  have hj : s.Tuned j := c.center
  have a := h.board.playing hj
  have ho : HolAt (fun δ => f t Z (t.slide δ j).opp) 0 := by
    simp_rw [← t.slide_opp]
    exact (by simpa using h.hol_f a.opp :
      HolAt (fun δ => f t Z (t.slide δ j.opp)) (-0)).comp HolAt.id.neg
  let k := t.slope r / |t.slope r|
  have nz : (k : KC) ≠ 0 :=
    (map_ne_zero (algebraMap K KC)).mpr (div_ne_zero c.slope_ne (abs_ne_zero.mpr c.slope_ne))
  have hd : HasDifZ (fun δ => (t.d (t.slide δ j) : KC)) 0 1 k := by
    rw [show k = t.d' j from c.sign.trans c.deriv.symm]
    exact ((a.hol_d.at_disc mem_disc_self).hasDifZ 1).linear (Algebra.linearMap K KC)
  have H := hd.neg.mul ((((HolAt.const χ).add (h.hol_f hj)).add ho).hasDifZ 1)
  obtain ⟨b, _, hb⟩ := h.slide hj
  have e := (H.congr (g := fun δ => t.direct (Lie Z χ t.G.gc) (t.slide δ j))
    ⟨b, fun _ hδ => (h.direct (hb _ hδ)).symm⟩).difZ
  rw [Keyboard.a, e, t.slide_zero, show t.d j = 0 from c.d, KC.ofK_mul]
  rw [KC.ofK_zero, neg_zero, zero_mul, add_zero, neg_mul, neg_neg,
      show ((2 : K) : KC) = 2 from map_ofNat (algebraMap K KC) 2, mul_comm (2 : KC)]
  exact mul_div_mul_left _ _ nz

end Input
end Pitch

end

section

open ZoomCalc

/-! ## Dyes: seasoning the hard ingredients -/

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {y : K}

abbrev Braid (s : Stage) (y : K) {A S : Type} [Arcs A] [Reps A S] [Zero A] [SMul KC A] :=
  Plait s.toPlane s.bandN y (A := A)

section
variable {l : Label} {u : MF}

theorem Dyed.braid (h : Dyed s y l u) : Braid s y l u :=
  ⟨h.reg, h.flo, h.within, h.ratio⟩

theorem Dyed.of_braid (p : Braid s y l u) (hu : SymF u) : Dyed s y l u :=
  ⟨⟨p.reg, p.flo, hu⟩, p.within, p.ratio⟩

theorem Ticket.iff_braid [ProfileTheory] (hs : s.Valid) (hl : Ticket s y l) :
    s.hard l u ↔ Braid s y l u :=
  hs.fieldHard.iff_plait hl.top hl.low hl.near

end

namespace Evidence

variable [ProfileTheory] {σ : Type} [Finite σ]

theorem medal_braid (hs : s.Valid) (l : σ → Label) :
    Medal (fun m => Braid s y (MI.weight l m)) where
  zero _ := .zero
  const _ := by rw [MI.weight_zero]; exact .const _
  neg h := h.neg
  add h k := h.add k
  mul h k := by rw [MI.weight_add]; exact h.mul k
  D h i := hs.fieldHard.plait_D h i

theorem hit_braid (hs : s.Valid)
    {G : Rest} (base : Braid s y 0 G.base)
    {l : σ → Label} {u : Series σ MF} (hu : ∀ n, Braid s y (MI.weight l n) (u n)) (n) :
    Braid s y (MI.weight l n) (G.hit u n) :=
  .matrix fun i j => by
    have med := medal_braid (y := y) hs l
    exact med.recipe (med.post_atoms (G := G) (lam := G.rate) (g := u)
      (by rw [MI.weight_zero]; exact base.apply)
      (med.seed (med.const (G.lam : KC)))
      (fun n => (hu n).entry)) (Invoice.density n i j)

theorem vat [LedgerTheory] (hs : s.Valid) (hy : Place s y)
    {G : Rest} (coat : G.Coat (s.fy (-0.1)) s.bandN) :
    Vat s y G := by
  classical
  have h := coat.toValid
  have r := hs.fieldStage.ratio_sleeve coat.sleeve hy
  exact {
    valid := h
    dip t _ hu := .of_braid ((t.iff_braid hs).mp hu)
    read t _ hu := (t.iff_braid hs).mpr hu.braid
    head := .of_braid (hs.fieldStage.plait_sleeve coat.field.gc hy) h.fieldLive.sym_gc
    L a := .of_braid (hs.fieldHard.plait_L h r a.braid)
      (h.fieldLive.sym_L a.reg a.sym)
    D2 a b := .of_braid (hs.fieldHard.plait_D2 h r a.braid b.braid)
      (h.field.sym_D2 a.reg b.reg a.sym b.sym)
    hit := by
      intro τ _ l u head dyed n
      refine .of_braid (hit_braid hs (hs.fieldHard.plait_base h r)
        (fun m => (dyed m).braid) n) ?_
      have p : Pages G l u G.rate := ⟨head, fun m => (dyed m).toWear, ?_⟩
      exact ((LedgerTheory.content h p).scrap n).sym
      intro m hm
      simp [Rest.rate, Series.C_apply] at hm
      rw [hm.1, MI.weight_zero]
      simp [Neutral] }

end Evidence
end

section
open ZoomCalc

theorem assembledLedger [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory] [ProfileTheory] :
    LedgerTheory :=
  Evidence.ledgerTheory (fun h => h.field)

theorem assembledGauge [LedgerTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [Cal.ZoomTheory] [ProfileTheory] : GaugeTheory :=
  Evidence.gaugeTheory (fun h => h.field)

theorem assembledDye [ProfileTheory] [LedgerTheory] : DyeTheory where
  keys hs _ hG _ hy := Evidence.vat hs hy (hs.fieldStage.coat hG)
  plane hs _ hy := Evidence.vat hs hy hs.fieldStage.coat_plane

theorem assembledMajority [DyeTheory] [ModeTheory] [WF.HardTheory] [CombatTheory]
    [Cal.ZoomTheory] [ProfileTheory] : MajorityTheory :=
  majorityOfFields (fun h => h.field)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Det.assembledLedger SmoothBranching.ADS.Ext.J.Det.assembledGauge
  SmoothBranching.ADS.Ext.J.Det.assembledDye SmoothBranching.ADS.Ext.J.Det.assembledMajority

/-!
# Soft ingredients

The test fields, plane proxies and gauge adjustments used in
the action calculation all live comfortably outside the high
frequency range of the waves. Here we check their support and
width properties for use as multipliers. In particular this
vindicates the exact gauged calculation with two rather different
roles for these fields:

* after losses, the gauged fields are still hard in the relevant
  calculations (in fact we can use the full hard condition);
* the new test and its Lie correction separately have good
  low-frequency width locally, in the site chart.

We finish the exact Camp calculation here.
Also we set up our perturbation cost tools (`Silk`, `Web`) and
prepare the estimates for the soft ingredients (including the
comparison on the adjusted test slot).
-/

section
namespace Actor
open scoped DPrice
open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

/-! ## Site chart on test widths -/

theorem width (s : Stage) : leafRate s ≤ s.bandN / 2 := by
  eprice [s.weight_pos]

theorem pitch (s : Stage) : s.pitchR ≤ s.bandR := by eprice [s.weight_pos]

theorem broad (s : Stage) : s.bandN / 2 ≤ s.bandR := by eprice [s.weight_pos]

theorem width_rel (s : Stage) : s.bandR < s.fy 0.4 := by eprice [s.weight_pos]

/-- A box for proving several width assertions at once. -/
def roll (s : Stage) (b t : K) : Set K4 :=
  {X | X 2 ∈ rink s ∧ X 3 ∈ disc (leafRate s) t ∧ Price (-s.bandR) (X 0 - b)}

theorem broad_leaf (s : Stage) : -s.bandR ≤ leafRate s := by eprice [s.weight_pos]

theorem rink_disc {x : K} (hx : x ∈ rink s) : disc (leafRate s) x ⊆ rink s := by
  intro z hz
  rw [← sub_add_cancel z x]
  exact ((mem_disc.mp hz).price.mono (broad_leaf s)).add hx

theorem roll_disc {X : K4} (hx : X 2 ∈ rink s) :
    disc (leafRate s) X ⊆ roll s (X 0) (X 3) :=
  fun _ h =>
    let g := mem_disc.mp h
    ⟨rink_disc hx (g.apply 2), g.apply 3, (g.apply 0).price.mono (broad_leaf s)⟩

section
variable [PlaneTheory] (hs : s.Valid)
include hs

theorem site_rink {y} (hy : Place s y) {X : K4} (hx : X 2 ∈ rink s) :
    s.site y X 2 ∈ rink s :=
  Price.add hx ((hy.mul ((hs.frame.plane.bounds.ξ_unit _).price)).mono
    (by simpa using neg_le_neg (pitch s)))

theorem W_sub {a b} (h : Price 0 (a-b)) : Price 0 (s.W a - s.W b) := by
  let B : s.toPlane.Bounds := hs.frame.plane.bounds
  rw [show s.W a - s.W b = (s.W a - 2*s.c*a) - (s.W b - 2*s.c*b) + 2*s.c*(a-b) by ring]
  zprice [(B.W a).price, (B.W b).price, B.c.price, h]

theorem site_roll {y} (hy : Place s y) (b t : K) :
    Set.MapsTo (s.site y) (roll s b t) (roll s (b+y*s.W t) t) := by
  rintro X ⟨x, xt, x0⟩
  refine ⟨site_rink hs hy x, xt, ?_⟩
  rw [show s.site y X 0 = X 0 + y*s.W (X 3) from rfl, add_sub_add_comm, ← mul_sub]
  exact x0.add ((hy.mul (W_sub hs ((mem_disc.mp xt).price.mono (leafRate_pos s).le))).mono
    (by simpa using neg_le_neg (pitch s)))

theorem site_hol (y b t : K) :
    Hol (fun X => s.site y X 0) (roll s b t) ∧ Hol (fun X => s.site y X 2) (roll s b t) := by
  have a (i) : Hol (fun X => X i) (roll s b t) := Hol.id.apply i
  have m : Set.MapsTo (fun X => X 3) (roll s b t) (disc (s.fy s.geom) t) :=
    fun _ h => (mem_disc.mp h.2.1).mono (plane_rate s)
  exact ⟨(a 0).add (.mul (.const y) ((hs.frame.plane.calculus.W_uniform.hol t).comp (a 3) m)),
    (a 2).add (.mul (.const y) ((hs.frame.plane.ξ_reg.hol t).comp (a 3) m))⟩

end

/-- A field of soft frequency compatible with site widths. -/
structure Art (s : Stage) (l : Label) {A S : Type} [Arcs A] [Reps A S] [SMul KC A]
    (u : K4 → A) : Prop where
  q : l.q = 0
  b : Price (s.fy 0.4) l.b
  reg : Reg u
  flo : Flo l u
  width (t) : Hol (onSlice u) (rink s ×ˢ disc (leafRate s) t)

variable {l : Label} {k y : K}

namespace Art

variable {A S : Type} [Arcs A] [Reps A S] [AddCommGroup A] [Module K A] [Module KC A]
    [SMulCommClass K KC A] [IsScalarTower K KC A] [Prices A] [Cart A] {u : K4 → A}
variable [PlaneTheory] [ElemTheory]

theorem hol_roll (h : Art s l u) (hs : s.Valid) (hy : Place s y) (b t : K) :
    Hol (s.centered y u) (roll s b t) := by
  obtain ⟨Y, x⟩ := site_hol hs y b t
  have m := site_roll hs hy b t
  have f : Hol (fun X => KC.phase (l.b * s.site y X 0)) (roll s b t) := by
    refine (hol_phase (l.b * (b+y*s.W t))).comp (.mul (.const _) Y) fun X hx => ?_
    rw [mem_disc, ← mul_sub]
    exact (h.b.mul (m hx).2.2).high (by linarith only [width_rel s])
  have a : Hol (fun X => s.site y X 3) (roll s b t) := Hol.id.apply 3
  refine (f.smul' ((h.width t).comp (x.pair a)
    fun _ hx => ⟨(m hx).1, (m hx).2.1⟩)).congr fun X _ => ?_
  simpa +unfoldPartialApp [onSlice, Plane.centered, ph, h.q]
    using (h.flo.from_section (s.site y X)).symm

theorem disc_center (h : Art s l u) (hs : s.Valid) (hy : Place s y) {X : K4}
    (hx : X 2 ∈ rink s) : Hol (s.centered y u) (disc (leafRate s) X) :=
  (h.hol_roll hs hy _ _).mono (roll_disc hx)

theorem disc_global (h : Art s l u) (hs : s.Valid) {X : K4} (hx : X 2 ∈ rink s) :
    Hol u (disc (leafRate s) X) := by
  simpa +unfoldPartialApp [Plane.centered, Plane.site_zero] using h.disc_center hs (.zero) hx

theorem braid (h : Art s l u) (hs : s.Valid) (hy : Place s y) : Braid s y l u := by
  apply Plait.of_no_charge h.q h.reg h.flo
  intro x t hx
  unfold onSlice
  refine (h.hol_roll hs hy 0 t).comp (f := fun z : K × K => section4 z.1 z.2) ?_ ?_
  · apply hol_pi_iff.mpr
    apply Plane.byFour
    · exact .const _
    · exact .const _
    · exact .fst .id
    · exact .snd .id
  have hx' : x ∈ rink s := (Roc.work_iff.mp hx).mono (by linarith only [broad s])
  have w := Actor.width s
  have n : 0 ≤ s.bandN := by linarith only [w, leafRate_pos s]
  exact fun z hz => ⟨rink_disc hx' (disc_anti w (Roc.work_disc n hx hz.1)),
    disc_anti (by linarith only [w, n]) hz.2, show Price _ ((0 : K) - 0) by simp⟩

end Art

/-! ## Actual and plane ingredients -/

theorem art_scion (hs : s.Valid) (hk : OkTag s k) {H} (h : Scion s k H) :
    Art s (tag s k) H :=
  let sh := Frequency.tag_shift hs hk
  ⟨sh.q, sh.b.mono (by eprice [s.weight_pos]), h.reg, h.flo, h.hol⟩

theorem tint [PlaneTheory] [ElemTheory] (hs : s.Valid) (hy : Place s y) (hk : OkTag s k)
    {H} (h : Scion s k H) : Tint s y (tag s k) H :=
  let a := art_scion hs hk h
  ⟨⟨a.reg, a.flo, h.sym⟩, a.q, (a.braid hs hy).ratio⟩

section
variable {d : ℕ} {ℓ : K}

theorem twig_width {f : K4 → KC} (h : Twig s ℓ d f) (t) :
    Hol (onSlice f) (rink s ×ˢ disc (leafRate s) t) := by
  unfold onSlice
  simp only [h.expand]
  apply Hol.sum
  intro i _
  have c : Hol (Twig.coeff d f i) (disc (leafRate s) t) :=
    (Twig.angleUniform (h.coefficient i).uniform 0).hol t
  exact (c.comp (.snd .id) fun _ hx => hx.2).mul
    (((Hol.id.fst).linear (Algebra.linearMap K KC)).pow i)

theorem art_metric {F : MF} (h : Twig s ℓ d F) : Art s (mute ℓ) F :=
  ⟨rfl, .zero, h.reg, h.flo,
    fun _ _ ha hs => arc_matrix_iff.mpr fun i j => twig_width (h.entry i j) _ ha hs⟩

theorem art_wind {Z : Wind} (h : Twig s ℓ d Z) : Art s (mute ℓ) Z :=
  ⟨rfl, .zero, h.reg, h.flo, fun _ => hol_pi_iff.mpr fun i => twig_width (h.apply i) _⟩
end

/-! ## Correcting a soft phase -/

/-- Label discrepancy for retuning, to be corrected by a carrier. -/
structure Smudge (s : Stage) (a : ℝ) (l : Label) : Prop where
  price : Price a l
  q : l.q = 0
  b : Price (s.fy 0.4) l.b
  ell : Price 0 l.ell

variable {a : ℝ}

namespace Smudge
variable [ElemTheory]

theorem art (h : Smudge s a l) : Art s l l.carrier :=
  ⟨h.q, h.b, l.reg_carrier, l.flo_carrier, Label.hol_slice_carrier
    (h.ell.mono (by rw [neg_nonpos]; exact (leafRate_pos s).le)) _⟩

theorem width (h : Smudge s a l) (X) : Hol l.carrier (disc (leafRate s) X) := by
  have b : Price 0 l.b := h.b.mono (by eprice [s.weight_pos])
  unfold Label.carrier
  simp only [h.q, zero_mul, add_zero]
  refine (hol_phase (l.b * X 0 + l.ell * X 3)).comp
    (.add (.mul (.const _) (Hol.id.apply 0)) (.mul (.const _) (Hol.id.apply 3)))
    fun z hz => ?_
  rw [mem_disc, add_sub_add_comm, ← mul_sub, ← mul_sub]
  exact ((b.mul_high ((mem_disc.mp hz).apply 0)).add
    (h.ell.mul_high ((mem_disc.mp hz).apply 3))).mono
    (by simpa using (leafRate_pos s).le)

end Smudge

def blot (s : Stage) (k y : K) : Label :=
  s.retune y (tag s k) - mute (tag s k).ell

theorem blot_cost [PlaneTheory] (hs : s.Valid) (hy : Place s y) (hk : OkTag s k) :
    Smudge s (s.fy 0.4) (blot s k y) := by
  let t := Frequency.tag_shift hs hk
  have b : (blot s k y).b = (tag s k).b := by
    change _ - y*_ - 0 = _
    rw [t.q, mul_zero, sub_zero, sub_zero]
  have q : (blot s k y).q = 0 := by
    change (tag s k).q - 0 = 0; rw [t.q, sub_zero]
  have pb : Price (s.fy 0.4) (blot s k y).b :=
    b.symm ▸ t.b.mono (by eprice [s.weight_pos])
  have pe : Price (s.fy 0.4) (blot s k y).ell := by
    change Price _ ((tag s k).ell + s.c*y*(2*(tag s k).b-y*(tag s k).q) - (tag s k).ell)
    rw [t.q, mul_zero, sub_zero, add_sub_cancel_left]
    have c : Price 0 s.c := hs.frame.plane.bounds.c.price
    dprice s.weight_pos [c, hy, t.b]
  exact ⟨⟨⟨pb, show Price _ (blot s k y).q from q.symm ▸ Price.zero⟩, pe⟩,
    q, pb, pe.mono (by eprice [s.weight_pos])⟩

namespace Smudge

theorem gauze_eq (h : Smudge s a (blot s k y)) (Z : Wind) :
    gauze s k y Z = fun X => (blot s k y).carrier X • Z X := by
  funext X
  have b : (blot s k y).b = (s.retune y (tag s k)).b := sub_zero _
  rw [Label.carrier, h.q, b, zero_mul, add_zero]
  rfl

variable [ElemTheory] {Z : Wind} {d : ℕ}
    (h : Smudge s a (blot s k y)) (z : Twig s (tag s k).ell d Z)
include h z

theorem gauze_width (X) : Hol (gauze s k y Z) (disc (leafRate s) X) := by
  rw [h.gauze_eq]
  exact (h.width _).smul' (z.uniform.hol _)

theorem gauze_braid [PlaneTheory] (hs : s.Valid) {r} (hr : Place s r) :
    Braid s r (s.retune y (tag s k)) (gauze s k y Z) := by
  rw [h.gauze_eq]
  have f := (h.art.braid hs hr).smul ((art_wind z).braid hs hr)
  rwa [show blot s k y + mute (tag s k).ell = _ from sub_add_cancel _ _] at f

end Smudge

/-! ## Moving a hard field to a site -/

theorem geometry (hs : s.Valid) : s.toPlane.Valid (s.fy s.geom) := hs.frame.plane

section
variable [ProfileTheory] (hs : s.Valid)
include hs

theorem siteLaw : SiteLaw s.toPlane := (geometry hs).fieldSite

theorem tough {u} (ticket : Ticket s y l) : Tough s y l u ↔ Braid s 0 (s.retune y l) u := by
  rw [Tough, ticket.iff_braid hs]
  constructor
  · intro h
    have := hs.fieldHard.plait_siteF h y
    rwa [← (siteLaw hs).add_siteF, neg_add_cancel, (siteLaw hs).zero_siteF, sub_self] at this
  · intro h
    have := hs.fieldHard.plait_siteF h (-y)
    rwa [Plane.retune_retune, neg_add_cancel, Plane.retune_zero, sub_neg_eq_add, zero_add] at this

theorem braid_lie {m} {Z : Wind} {u : MF} (hz : Braid s y l Z) (hu : Braid s y m u) :
    Braid s y (l+m) (EE.Spot.lieCov Z u) := by
  apply Plait.matrix
  intro i j
  rw [lieCov_entry]
  rw [Finset.sum_fn]
  apply Plait.sum
  intro a _
  exact (((hz.apply a).mul (hs.fieldHard.plait_D (hu.entry i j) a)).add
    ((hs.fieldHard.plait_D (hz.apply a) i).mul (hu.entry a j))).add
    ((hs.fieldHard.plait_D (hz.apply a) j).mul (hu.entry i a))

end

omit [Request] [Design] [Forecast] in
theorem horizontal [ElemTheory] {Z} (hz : Flo l Z) (q : l.q = 0) : Horizontal Z := by
  intro i X
  rw [(hz.apply i).D_U]
  simp [q]

variable {ι : Type} [Finite ι] {B : Battle ι} {Z : Wind} {χ : KC}

theorem test_syn (h : B.Matches s k) : (tag s k).Syn (-B.topLabel) := by
  constructor
  · exact eq_neg_of_add_eq_zero_right h.1.1
  · rw [Prod.snd_neg, sub_neg_eq_add, add_comm]
    exact h.1.2

omit [Request] [Design] [Forecast] in
theorem retune_syn (p : Plane) (y : K) {l m} (h : l.Syn m) :
    (p.retune y l).Syn (p.retune y m) := by
  simpa [Label.Syn, Plane.retune, Label.q, Label.b, Label.ell, h.1] using h.2

theorem bend [ProfileTheory] [ElemTheory] (t : B.Team s y) (fits : B.Matches s k)
    (z : Braid s 0 (s.retune y (tag s k)) Z) (fast : ¬B.Still → χ = 0) :
    Bend s y B Z χ := by
  have z' := z.syn (retune_syn _ _ (test_syn fits))
  rw [Plane.retune_neg] at z'
  refine ⟨z.reg, horizontal z.flo (mul_zero _), z'.flo, fast, ?_⟩
  intro m a live u v hu hv
  rw [tough t.valid (t.ticket a live)] at hu
  rw [tough t.valid (t.marked_ticket a live), Battle.label_add, Battle.label_mark,
    Plane.retune_add, Plane.retune_neg, add_comm] at hv ⊢
  apply hv.sub
  apply (braid_lie t.valid z' hu).add
  by_cases b : B.Still
  · have sy := tune_neutral s.toPlane y b
    rw [← zero_add (s.retune y (B.label m))] at hu
    refine ((hu.const_smul χ).syn ((?_: Label.Syn 0 _).add (.refl _)))
    rw [show s.retune y B.topLabel = B.topLabel from sy]
    simpa [Label.Syn, b.1] using b.2
  · rw [fast b, zero_smul]
    exact .zero

theorem result [ProfileTheory] [ElemTheory] [DyeTheory] [ModeTheory] [WF.HardTheory]
    [Cal.ZoomTheory] [PlaneTheory] [EE.Theory] [LedgerTheory] [GaugeTheory]
    [IntegrationTheory] [GenericTheory] [MajorityTheory]
    {g : Duel ι} {lo} {H F A L}
    (hs : s.Valid) (hy : Place s y) (hk : OkTag s k) (sc : Scion s k H)
    (pose : Pose s (tag s k).ell F Z χ A L)
    (ready : B.Ready s) (fits : B.Matches s k) (near : B.Near y)
    (c : HardCombat s B g) (minor : Minority lo) (r : ι → KC) (μ : KC) :
    ∃ d u, Camp s y B lo d u ∧ Receipt s k y B g H Z χ r μ d u := by
  have team := ready.team near
  have setup : Setup s B :=
    ⟨team.legal, geometry hs, siteLaw hs, team.legal.valid.field⟩
  have sh := Frequency.tag_shift hs hk
  have bend := bend team fits ((blot_cost hs hy hk).gauze_braid pose.twig hs .zero)
    (fun b => pose.fast (sh.ne hs (mt fits.2.mpr b)))
  have reg := hs.fieldHard.reg_siteF_zero sc.reg sc.flo sh.q y
  apply relay setup ready fits near _ reg bend c minor
  have a := tint hs hy hk sc
  have sy := test_syn fits
  exact ⟨a.toWear.syn sy, sy.q.symm.trans a.q, a.ratio⟩

end Actor
end

section
namespace Actor
open ZoomCalc

/-! ## Tracking perturbation costs

`Silk p c x y`: size bound with cost c (price −c),
with p additional price on the difference.
-/

structure Silk (p c : ℝ) {E : Type} [Sub E] [Prices E] (x y : E) : Prop where
  left : Price (-c) x
  right : Price (-c) y
  diff : Price (p-c) (x-y)

variable {p c d : ℝ}

namespace Silk

section
variable {E : Type} [Prices E] [AddCommGroup E] [PriceGroup E] {x y z v : E}

omit [PriceGroup E] in
theorem mono (h : Silk p c x y) (e : c ≤ d) : Silk p d x y :=
  ⟨h.left.mono (by gcongr), h.right.mono (by gcongr), h.diff.mono (by gcongr)⟩

omit [PriceGroup E] in
theorem lower (h : Silk p c x y) (e : d ≤ p) : Silk d c x y :=
  ⟨h.left, h.right, h.diff.mono (by gcongr)⟩

theorem same (h : Price (-c) x) : Silk p c x x := ⟨h, h, by simp⟩

theorem free (h : Price 0 x) : Silk p 0 x x := same (by simpa)

theorem zero : Silk p c (0 : E) 0 := same .zero

theorem symm (h : Silk p c x y) : Silk p c y x :=
  ⟨h.right, h.left, by simpa only [neg_sub] using h.diff.neg⟩

theorem trans (h : Silk p c x y) (k : Silk p c y z) : Silk p c x z :=
  ⟨h.left, k.right, by simpa only [sub_add_sub_cancel] using h.diff.add k.diff⟩

theorem of_right (hp : 0 ≤ p) (hy : Price (-c) y) (g : Price (p-c) (x-y)) :
    Silk p c x y :=
  ⟨by rw [← sub_add_cancel x y]; exact (g.mono (by linarith only [hp])).add hy, hy, g⟩

theorem neg (h : Silk p c x y) : Silk p c (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg]; exact h.symm.diff⟩

theorem add (h : Silk p c x y) (k : Silk p c z v) : Silk p c (x+z) (y+v) :=
  ⟨h.left.add k.left, h.right.add k.right,
    by rw [add_sub_add_comm]; exact h.diff.add k.diff⟩

theorem sub (h : Silk p c x y) (k : Silk p c z v) : Silk p c (x-z) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → E}
    (h : ∀ i ∈ s, Silk p c (f i) (g i)) :
    Silk p c (∑ i ∈ s, f i) (∑ i ∈ s, g i) where
  left := .sum fun i hi => (h i hi).left
  right := .sum fun i hi => (h i hi).right
  diff := by rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (h i hi).diff

theorem smul {A : Type} [Ring A] [Module A E] [Prices A] [PriceSMul A E]
    {a b : A} (h : Silk p c a b) (k : Silk p d x y) : Silk p (c+d) (a • x) (b • y) where
  left := (h.left.smul k.left).mono (by linarith only)
  right := (h.right.smul k.right).mono (by linarith only)
  diff := by
    rw [← sub_add_sub_cancel _ (b • x), ← sub_smul, ← smul_sub]
    exact ((h.diff.smul k.left).mono (by linarith only)).add
      ((h.right.smul k.diff).mono (by linarith only))

end

theorem mul {A : Type} [Ring A] [Prices A] [PriceGroup A] [PriceMul A] {x y z v : A}
    (h : Silk p c x y) (k : Silk p d z v) : Silk p (c+d) (x*z) (y*v) :=
  h.smul k

section
variable {m n E : Type} [Sub E] [Prices E] {a b : m → E} {x y : Matrix m n E}

theorem apply (h : Silk p c a b) (i) : Silk p c (a i) (b i) :=
  ⟨h.left.apply i, h.right.apply i, h.diff.apply i⟩

theorem pi (h : ∀ i, Silk p c (a i) (b i)) : Silk p c a b :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).diff⟩

theorem entry (h : Silk p c x y) (i j) : Silk p c (x i j) (y i j) :=
  ⟨h.left.entry i j, h.right.entry i j, h.diff.entry i j⟩

theorem matrix (h : ∀ i j, Silk p c (x i j) (y i j)) : Silk p c x y :=
  ⟨fun i j => (h i j).left, fun i j => (h i j).right, fun i j => (h i j).diff⟩

end

variable [Zoom]
open scoped ComplexConjugate

theorem conjKC {x y : KC} (h : Silk p c x y) : Silk p c (conj x) (conj y) :=
  ⟨h.left.conj, h.right.conj, by rw [← map_sub]; exact h.diff.conj⟩

theorem keep {X} {u v : MF} (h : Silk p c (u X) (v X)) (k) :
    Silk p c (keepOff k u X) (keepOff k v X) := by
  apply matrix
  intro i j
  rw [keepOff_apply, keepOff_apply]
  split
  · exact zero
  · exact h.entry ..

theorem pair {a b x y : KM} (h : Silk p c a b) (k : Silk p d x y) :
    Silk p (c+d) (EE.pair a x) (EE.pair b y) :=
  sum fun _ _ => sum fun _ _ => (h.entry ..).mul (k.entry ..)

open Invoice

theorem coeff {r s : Base KC} (h : Silk p c r s) (hc : 0 ≤ c) {d n f}
    (hf : Coeff d n f) : Silk p (n*c) (f r) (f s) where
  left := by simpa using hf.price (neg_nonpos.mpr hc) h.left
  right := by simpa using hf.price (neg_nonpos.mpr hc) h.right
  diff := (hf.price_sub (neg_nonpos.mpr hc) h.left h.right h.diff).mono (by linarith only)

variable {G H : Rest} {X : K4} {u v x y : MF} {e : ℝ}

theorem L (h : Silk p c (G.base X) (H.base X)) (hc : 0 ≤ c)
    (g : G.Valid) (f : H.Valid) (k : Silk p d (jet4 u X) (jet4 v X)) :
    Silk p (34*c+d) (G.L u X) (H.L v X) := by
  apply matrix
  intro i j
  rw [g.expand_L, f.expand_L]
  exact sum fun a _ => (h.coeff hc (kernel_L ..).recipe).mul (k.apply a)

theorem D2 (h : Silk p c (G.base X) (H.base X)) (hc : 0 ≤ c)
    (k : Silk p d (jet4 u X) (jet4 v X)) (l : Silk p e (jet4 x X) (jet4 y X)) :
    Silk p (39*c+d+e) (G.D2 u x X) (H.D2 v y X) := by
  apply matrix
  intro i j
  rw [G.expand_D2, H.expand_D2]
  exact sum fun a _ => sum fun b _ =>
    ((h.coeff hc (kernel_B ..).recipe).mul (k.apply a)).mul (l.apply b)

theorem recipe {σ : Type} {m : MI σ} {d n} {f : File σ KC → KC}
    (r : Recipe m d n f) (hc : 0 ≤ c) {a b : File σ KC}
    (h : ∀ j i, Silk p c (a i j) (b i j)) :
    Silk p (n*c) (f a) (f b) := by
  induction r with
  | atom => simpa using h ..
  | zero => exact zero
  | one => norm_num; exact free .one
  | half =>
    norm_num
    apply free
    unfold EE.half
    simpa only [map_inv₀, map_ofNat] using Price.complex (2⁻¹)
  | mono _ h ih => exact ih.mono (by gcongr)
  | neg _ ih => exact ih.neg
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => rw [Nat.cast_add, add_mul]; exact ih.mul jh

end Silk

/-! ## Local prices -/

/-- On a disc. -/
structure Web [Zoom] (p c w : ℝ) (X : K4) {A : Type} [Prices A] [Sub A] [Arcs A]
    (u v : K4 → A) : Prop where
  left : Hol u (disc w X)
  right : Hol v (disc w X)
  silk (Z) : Z ∈ disc w X → Silk p c (u Z) (v Z)

namespace Web
variable [Zoom] {w : ℝ} {X : K4}

theorem jet [ArcTheory] {u v : MF} (h : Web p c w X u v) (hw : 0 ≤ w) :
    Silk p (c+2*w) (jet4 u X) (jet4 v X) where
  left := by
    rw [neg_add']
    exact price_jet4 hw h.left fun Z hz => (h.silk Z hz).left
  right := by
    rw [neg_add']
    exact price_jet4 hw h.right fun Z hz => (h.silk Z hz).right
  diff := by
    rw [← jet4_sub (f := u) (g := v) (X := X) ⟨_, h.left⟩ ⟨_, h.right⟩, ← sub_sub]
    exact price_jet4 hw (h.left.sub h.right) fun Z hz => (h.silk Z hz).diff

theorem entry {u v : MF} (h : Web p c w X u v) (i j) :
    Web p c w X (fun Z => u Z i j) (fun Z => v Z i j) :=
  ⟨fun _ ha hs => arc_matrix_iff.mp (h.left ha hs) i j,
   fun _ ha hs => arc_matrix_iff.mp (h.right ha hs) i j,
   fun Z hz => (h.silk Z hz).entry i j⟩

theorem wind {u v : Wind} (h : Web p c w X u v) (i) :
    Web p c w X (fun Z => u Z i) (fun Z => v Z i) :=
  ⟨h.left.apply i, h.right.apply i, fun Z hz => (h.silk Z hz).apply i⟩

theorem center {A : Type} [Prices A] [Sub A] [Arcs A] {u v : K4 → A}
    (h : Web p c w X u v) : Silk p c (u X) (v X) :=
  h.silk _ mem_disc_self

variable [ArcTheory]

theorem D {u v : K4 → KC} (h : Web p c w X u v) (i) :
    Silk p (c+w) (Cal.D i u X) (Cal.D i v X) where
  left := by
    rw [neg_add']
    exact price_partial_disc h.left (fun Z hz => (h.silk Z hz).left) mem_disc_self i
  right := by
    rw [neg_add']
    exact price_partial_disc h.right (fun Z hz => (h.silk Z hz).right) mem_disc_self i
  diff := by
    have e : Cal.D i (u-v) X = Cal.D i u X - Cal.D i v X :=
      HolAt.difZ_sub (f := u) (g := v) (x := X) ⟨_, h.left⟩ ⟨_, h.right⟩ _
    rw [← e, ← sub_sub]
    exact price_partial_disc (h.left.sub h.right) (fun Z hz => (h.silk Z hz).diff) mem_disc_self i

theorem lie {u v : MF} {Z Y : Wind} (h : Web p c w X Z Y) (k : Web p d w X u v) :
    Silk p (c+w+d) (EE.Spot.lieCov Z u X) (EE.Spot.lieCov Y v X) := by
  apply Silk.matrix
  intro i j
  rw [congrFun (lieCov_entry Z u i j) X, congrFun (lieCov_entry Y v i j) X,
    Finset.sum_apply, Finset.sum_apply]
  exact Silk.sum fun a _ =>
    ((((h.wind a).center.mul ((k.entry i j).D a)).mono (by linarith only)).add
    (((h.wind a).D i).mul (k.entry a j).center)).add
    (((h.wind a).D j).mul (k.entry i a).center)

end Web

end Actor
end

namespace Actor
open ZoomCalc

/-! ## Comparing in the shop

We compare at Y and x in the large belt of radius `rink`,
on the circuit range needed for integration, with no restriction
on U. This is enough even when comparing to derive solution
estimates: there we compare *twisted* fields so that these estimates
work globally to the same precision via the translation character.
-/

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {y : K} {X : K4}

structure Shop (s : Stage) (X : K4) : Prop where
  x : X 2 ∈ rink s
  Y : X 0 ∈ rink s
  circuit : Price 0 (X 3)

/-- Cost sufficient for geometry and soft ingredients. -/
abbrev pigment (s : Stage) := s.ny (s.v 230.395)

namespace Shop

theorem broad_nonneg (s : Stage) : 0 ≤ s.bandR := by eprice [s.weight_pos]

theorem pigment_nonneg (s : Stage) : 0 ≤ pigment s := by eprice [s.weight_pos]

theorem leaf (s : Stage) : leafRate s ≤ s.bandR := (width s).trans (broad s)

theorem rink_of_price {x} (h : Price 0 x) : x ∈ rink s :=
  h.mono (neg_nonpos.mpr (broad_nonneg s))

theorem disc_closed (h : Shop s X) {w Y} (hw : leafRate s ≤ w)
    (hy : Y ∈ disc w X) : Shop s Y :=
  let f := mem_disc.mp (disc_anti hw hy)
  ⟨rink_disc h.x (f.apply 2), rink_disc h.Y (f.apply 0), by
    rw [← sub_add_cancel (Y 3) (X 3)]
    exact ((f.apply 3).price.mono (leafRate_pos s).le).add h.circuit⟩

theorem site [PlaneTheory] (h : Shop s X) (hs : s.Valid) (hy : Place s y) :
    Shop s (s.site y X) := by
  have : Price 0 (s.W (X 3)) := by
    have z : s.W 0 = 0 := (geometry hs).calculus.W_odd.map_zero
    simpa [z] using W_sub hs (a := X 3) (b := 0) (by simpa using h.circuit)
  exact ⟨site_rink hs hy h.x,
    Price.add h.Y ((hy.mul this).mono (by simpa using neg_le_neg (pitch s))),
    h.circuit⟩

end Shop

open Shop

/-! ## Background comparison -/

/-- The Penrose backdrop. -/
structure Backdrop (s : Stage) (G : Rest) : Prop where
  hol (X : K4) : Hol G.gc (disc (leafRate s) X)
  base (X : K4) : X 2 ∈ rink s → Silk (s.fy 0.4) (6*s.bandR) (G.base X) (s.rest.base X)
  gc (X : K4) : X 2 ∈ rink s → Silk (s.fy 0.4) (6*s.bandR) (G.gc X) (s.rest.gc X)
  lam : Price (s.fy 0.4) G.lam

namespace Backdrop

variable {G : Rest}

abbrev focus (s : Stage) := s.fy ((1-s.β)/2)
abbrev tube (s : Stage) := s.fy s.b'

theorem focus_gap (s : Stage) : s.fy 0.4 ≤ focus s - s.bandR - 6*tube s :=
  by eprice [s.weight_pos]

theorem strict (s : Stage) : s.bandR + 6*tube s < focus s := by eprice [s.weight_pos]

theorem α (s : Stage) : ExactPrice (focus s) s.α := .mon _

theorem silk {A : Type} [AddCommGroup A] [Prices A] {a x y : A}
    (h : Bridge (-6*s.bandR) (focus s-s.bandR-6*tube s) a x y) :
    Silk (s.fy 0.4) (6*s.bandR) x a :=
  ⟨by simpa using h.plus, by simpa using h.center,
    h.gap.mono (by linarith only [focus_gap s])⟩

variable [ProfileTheory]

theorem ofTape {H}
    (coat : G.Coat (tube s-focus s) (tube s))
    (tape : ∀ X : K4, X 2 ∈ rink s →
      Rest.Tape s.bandR (focus s-s.bandR-6*tube s) s.rest G H X) : Backdrop s G where
  hol X := (coat.field.gc.uniform.hol X).mono (disc_anti (max_le
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos])))
  base X hx := silk (tape X hx).base
  gc X hx := silk (tape X hx).gc
  lam := by
    have := (tape 0 (show Price _ (0:K) from .zero)).lam.gap
    rw [show s.rest.lam = 0 from rfl, sub_zero, zero_add] at this
    exact this.mono (focus_gap s)

theorem ideal (hs : s.Valid) : Backdrop s s.rest :=
  let t := hs.fieldStage.plane.fieldTape
  ofTape (t.coat _) (fun _ hx => t.tape (broad_nonneg _) hx _)

theorem keys (hs : s.Valid) (hg : s.Timber G) : Backdrop s (s.keys G).G :=
  let t := hs.fieldStage.plane.fieldTape
  ofTape (t.coat_pen hg (α s)) (fun _ => t.tape_pen hg (α s) le_rfl (broad_nonneg _) (strict _))

theorem local_bed (hs : s.Valid) (hg : s.Timber G) (hy : Place s y) :
    Backdrop s (bed s (s.keys G) y) :=
  let p := hs.fieldStage.plane
  let t := p.fieldTape
  ofTape ((t.coat_pen hg (α s)).field.site p
    (hy.mono (by eprice [s.weight_pos])))
    (fun _ => t.tape_site hg (α s) le_rfl (broad_nonneg _) (strict _)
      (hy.mono (neg_le_neg (pitch s))))

theorem web (b : Backdrop s G) (hs : s.Valid) (x : Shop s X) :
    Web (s.fy 0.4) (6*s.bandR) (leafRate s) X G.gc s.rest.gc :=
  ⟨b.hol _, (ideal hs).hol _, fun _ hz => b.gc _ (x.disc_closed le_rfl hz).x⟩

end Backdrop

variable {k : K} {H T L : MF} {Z : Wind} {χ : KC} {A : K}

theorem spread {E R : Type} [AddCommGroup E] [Module K E] [Module KC E]
    [Arcs E] [Reps E R] [Prices E] [PriceGroup E] [PriceSMul K E]
    {ℓ d p r} {f : K4 → E} (h : Twig s ℓ d f) (b : Balm p f)
    (hr : 0 ≤ r) (hx : Price (-r) (X 2)) :
    Price (p - d*r) (f X) := by
  rw [h.sect X, show p-d*r = d*(-r)+p by ring]
  exact (h.low _).grow (fun _ h => b _ h) (neg_nonpos.mpr hr) hx

theorem price_Z {F} (pose : Pose s (tag s k).ell F Z χ A L) (hx : X 2 ∈ rink s) :
    Price (-pigment s) (Z X) :=
  (spread pose.twig pose.balm (broad_nonneg _) hx).mono (by eprice [s.weight_pos])

theorem price_T (lawn : Lawn s k H T) (hx : X 2 ∈ rink s) :
    Price (s.ny (-s.v 230.39)) (T X) :=
  (spread lawn.twig lawn.balm (broad_nonneg _) hx).mono (by eprice [s.weight_pos])

theorem silk_slice (lawn : Lawn s k H T) {x} (hx : x ∈ rink s) (t) :
    Silk (s.fy 0.3) (-s.ny (-s.v 230.39)) (H (section4 x t)) (T (section4 x t)) :=
  .of_right (by eprice [s.weight_pos]) (by rw [neg_neg]; exact price_T lawn hx)
    ((lawn.match_on x hx t).mono (by eprice [s.weight_pos]))

theorem medic (lawn : Lawn s 0 H T) : Medic s H :=
  ⟨lawn.toScion, fun X hx => lawn.flo.price_of_section X
    (fun t _ => by simpa using (silk_slice lawn hx t).left)⟩

omit [Request] [Design] [Forecast] in
theorem silk_phase {p c} {a : K} (h : Price (p-c) a) (hc : 0 ≤ c) :
    Silk p c (KC.phase a) 1 where
  left := (Price.phase _).mono (by simpa)
  right := Price.one.mono (by simpa)
  diff := by simpa using Price.phase_sub (a := a) (b := 0) (by simpa using h)

theorem Smudge.silk {p l} (h : Smudge s p l) (x : Shop s X) :
    Silk p s.bandR (l.carrier X) 1 := by
  refine silk_phase ?_ (broad_nonneg _)
  rw [h.q, zero_mul, add_zero, sub_eq_add_neg]
  exact (h.price.1.1.mul x.Y).add
    (h.price.2.mul (x.circuit.mono (neg_nonpos.mpr (broad_nonneg _))))

theorem silk_test (hs : s.Valid) (hk : OkTag s k) (lawn : Lawn s k H T) (x : Shop s X) :
    Silk (s.fy 0.3) (pigment s) (H X) (T X) := by
  have sh := Frequency.tag_shift hs hk
  rw [lawn.flo.from_section, lawn.twig.sect X, ph]
  simp only [sh.q, zero_mul, mul_zero, add_zero]
  have i := silk_phase (c := 0) (p := s.fy 0.3)
    ((sh.b.mul x.Y).mono (by eprice [s.weight_pos])) le_rfl
  have := i.smul (silk_slice lawn x.x (X 3))
  rw [one_smul] at this
  exact this.mono (by eprice [s.weight_pos])

variable [PlaneTheory] [ElemTheory]

theorem test_width (hs : s.Valid) (hk : OkTag s k) (lawn : Lawn s k H T)
    (x : Shop s X) {w} (hw : leafRate s ≤ w) :
    Web (s.fy 0.3) (pigment s) w X H T :=
  ⟨((art_scion hs hk lawn.toScion).disc_global hs x.x).mono (disc_anti hw),
   (lawn.twig.uniform.hol X).mono (disc_anti hw),
   fun _ hz => silk_test hs hk lawn (x.disc_closed hw hz)⟩

theorem web_wind (hs : s.Valid) (hy : Place s y) (hk : OkTag s k)
    {F} (pose : Pose s (tag s k).ell F Z χ A L)
    (x : Shop s X) {w} (hw : leafRate s ≤ w) :
    Web (s.fy 0.4) (s.bandR + pigment s) w X (gauze s k y Z) Z := by
  have b := blot_cost hs hy hk
  refine ⟨(b.gauze_width pose.twig X).mono (disc_anti hw),
    (pose.twig.uniform.hol X).mono (disc_anti hw), fun R hR => ?_⟩
  rw [b.gauze_eq]
  have r := x.disc_closed hw hR
  simpa using (b.silk r).smul (.same (price_Z pose r.x))

variable [ProfileTheory]

open scoped Matrix

omit [PlaneTheory] [ElemTheory] in
theorem Silk.site {u v : MF} {p c}
    (h : Silk p c (u (s.site y X)) (v (s.site y X)))
    (hs : s.Valid) (hy : Place s y) (x : Shop s X) :
    Silk p (c + 4*s.bandR) (s.siteF y u X) (s.siteF y v X) := by
  let J := Cal.Jac (s.site y) X

  have q : Price (-2*s.bandR) J := (geometry hs).fieldTape.price_jac
    (broad_nonneg _) (hy.mono (neg_le_neg (pitch s))) x.x
  let M := J.map (algebraMap K KC)
  have r : Price (-(2*s.bandR)) M := by
    rw [← neg_mul]
    exact fun i j => (q.entry i j).ofK
  have rt : Price (-(2*s.bandR)) Mᵀ := fun i j => r.entry j i
  exact (((Silk.same rt).mul h).mul (.same r)).mono (by linarith only)

theorem gauged_price [ArcTheory] (hs : s.Valid) (hy : Place s y) (hk : OkTag s k)
    {G} (hg : s.Timber G) (lawn : Lawn s k H T)
    (pose : Pose s (tag s k).ell (s.siteF y T) Z χ A L) (x : Shop s X) :
    Price (s.fy 0.2) ((gauged s (s.keys G) k y H Z χ - A • L) X) := by
  have g := (Backdrop.local_bed hs hg hy).web hs x
  have b := (web_wind hs hy hk pose x le_rfl).lie g
  have o := b.add (((Silk.free pose.scale).smul g.center).mono (by eprice [s.weight_pos]))
  have a := (silk_test hs hk lawn (x.site hs hy)).site hs hy x
  have both := (a.mono (d := s.fy 0.1) (by eprice [s.weight_pos])).sub
    ((o.mono (by eprice [s.weight_pos])).lower (by eprice [s.weight_pos]))
  rw [← sub_eq_iff_eq_add'.mpr pose.eqn]
  exact both.diff.mono (by eprice [s.weight_pos])

variable [ArcTheory]

omit [Request] [Design] [Forecast] [PlaneTheory] [ElemTheory] [ProfileTheory] in
theorem hol_lie {u : MF} {w} (h : Hol Z (disc w X)) (k : Hol u (disc w X)) :
    Hol (EE.Spot.lieCov Z u) (disc w X) := by
  have f (i j) : Hol (fun Y => u Y i j) (disc w X) :=
    fun _ ha hs => arc_matrix_iff.mp (k ha hs) i j
  have d {a : K4 → KC} (ha : Hol a (disc w X)) (i) : Hol (Cal.D i a) (disc w X) :=
    ha.hol_difZ_const (.disc ..) _
  have e (i j) : Hol (fun Y => EE.Spot.lieCov Z u Y i j) (disc w X) := by
    rw [lieCov_entry, Finset.sum_fn]
    exact .sum fun a _ => (((h.apply a).mul (d (f i j) a)).add
      ((d (h.apply a) i).mul (f a j))).add ((d (h.apply a) j).mul (f i a))
  exact fun _ ha hs => arc_matrix_iff.mpr fun i j => e i j ha hs

theorem gauged_width (hs : s.Valid) (hy : Place s y) (hk : OkTag s k)
    {G} (hg : s.Timber G) (sc : Scion s k H)
    (z : Hol (gauze s k y Z) (disc (leafRate s) X)) (hx : X 2 ∈ rink s) :
    Hol (gauged s (s.keys G) k y H Z χ) (disc (leafRate s) X) := by
  have g := (Backdrop.local_bed hs hg hy).hol X
  have h := (art_scion hs hk sc).disc_center hs hy hx
  have M := ((((geometry hs).fieldTape.sleeve_jac (leafRate s) y).uniform.hol X).mono
    (disc_anti (max_le le_rfl (plane_rate s)))).linear (Algebra.linearMap K KC).mapMatrix
  have Mt := M.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  exact ((Mt.mul h).mul M).sub ((hol_lie z g).add ((Hol.const χ).smul' g))

end Actor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

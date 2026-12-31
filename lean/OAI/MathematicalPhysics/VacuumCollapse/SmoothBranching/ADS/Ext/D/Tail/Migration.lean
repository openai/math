module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief

/-!
# Migrating pen geometry through an annular region upgrade

A technical ingredient for using the WKB solver during a change of
ledger of regularity properties (ADS, dann). This change concerns
extra properties for the coefficient class, not the geometry fields.
But it's important that they can still be licensed using the new ledger.

* An old group of pens remains valid in the new ledger: among themselves
  all the interactions remain licensed.
* We also have an ambient certificate covering even our new pens and
  guest. It's been calculated at an easier coefficient class.
* The new ledger accepts a core localization from that class; and the
  additional features are active only in the core.

Then we can migrate to a valid new certificate for all pens and guest,
without changing any geometry. We check how to cut **representatives**
of fields in the ambient stock, checking also the geometric interface
terms for pairs not covered by the old license. E.g.:

* In wing-against tests, if only the earlier palette is core-limited,
  then an interface term lives where this palette is active at the
  pose-hit point. Thus localizing doesn't affect the test at the
  corresponding *original* point (we have margin across this shift).
* The cut rider of a mast interaction still has all the required
  properties. These concern pairs of points along an earlier ruling:
  when the new rider is claiming a haul, localization is trivial on the
  claimed endpoint (mast and earlier palette are both active there).
  Thus it's really an old haul, and similarly both are active at the
  *other* endpoint by an old haul law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Migration

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Counter Crown Stave
variable [Zoom] {β ρ : Type}
local notation "V" => (ρ → K)
local notation "Coeff" => (Ground β ρ → Prop)

private theorem pos {t : K} (h : Bright t) : 0 < t := by
  obtain ⟨_,hc,h⟩ := h
  have := K.real_strictMono hc
  rw [map_zero] at this
  exact this.trans_le h

private theorem shine {n : ℕ} {x : K} (h : flare n x ≠ 0) : Bright x := by
  refine ⟨1 / (2 ^ (n+1)), by positivity, ?_⟩
  rw [map_div₀, map_one, map_pow, map_ofNat, div_le_iff₀' (by positivity)]
  by_contra! l
  exact h (by rw [flare, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr l.le), KC.ofK_zero])

private theorem light {c : Chart K} (hc : c.Legal) {a} (ha : Bright (c.light a)) :
    Bright (c.pad (c.pos a)) := (hc.pad_at (pos ha)).symm ▸ ha

private theorem afloat {m : Mast} {x} (h : m.Afloat x) :
    Bright (m.mark x) :=
  ⟨1/2, by norm_num, h _ (by norm_num)⟩

private theorem widen {r : Gear} (hr : r.Valid) : r.band (1/10) (9/10) ⊆ r.band (-1) 1 := by
  unfold Gear.band
  split
  · rintro z ⟨k,ik,h,h'⟩
    refine ⟨k,ik, le_trans ?_ h, le_trans h' ?_⟩
    · exact mul_le_mul_of_nonneg_right (by norm_num) hr.port_pos.le
    · exact mul_le_mul_of_nonneg_right (by norm_num) hr.port_pos.le
  · exact le_rfl

/-! ## Localizing geometry coefficients -/

/-- Geometry active only in the core. -/
def Small (C : Set K4) (c : β → V → Chart K) : Prop :=
  ∀ b v x, Bright ((c b v).pad x) → x ∈ C

/-- The new stock accepts any ambient coefficient localized with χ.
The cutoff equals one through the core with a margin. -/
structure Bridge (χ : K4 → K) (A B : Coeff) (C : Set K4) (d : ℝ) : Prop where
  halo {x y} : x ∈ C → Price d (x - y) → χ y = 1
  cut {f} : A f → B (fun b z => (χ z.2 : KC) * f b z)
  zero : B (fun _ _ => 0)
  one : B (fun _ _ => 1)

namespace Bridge

variable {χ : K4 → K} {A B : Ground β ρ → Prop} {C : Set K4} {d : ℝ}
variable (h : Bridge χ A B C d)
include h

private theorem core {x} (hx : x ∈ C) : χ x = 1 := h.halo hx (by rw [sub_self]; exact Price.zero)

section
variable {c : β → (ρ → K) → Chart K}

private theorem localize {Y} (a : Chart.Admits c A Y)
    (support : ∀ b v x, Bright ((c b v).light x) →
      Y b (v,x) ≠ 0 → χ ((c b v).pos x) = 1) : Chart.Admits c B Y := by
  intro n
  obtain ⟨_,hf,e⟩ := a n
  refine ⟨_, h.cut hf, fun b v x hx => ?_⟩
  rw [← e b v x hx]
  by_cases hz : Y b (v,x) = 0
  · rw [hz, mul_zero]
  rw [support b v x (shine hx) hz, KC.ofK_one, one_mul]

private theorem admits (lc : ∀ b v, (c b v).Legal) (hc : Small C c) (Y) (a : Chart.Admits c A Y) :
    Chart.Admits c B Y :=
  h.localize a fun b v _ l _ => h.core (hc _ _ _ (light (lc b v) l))

end

private theorem byCut {f} (a : A f) {g}
    (eqn : ∀ b v x, (χ x : KC) * f b (v,x) = g b (v,x)) : B g := by
  have : (fun b z => (χ z.2 : KC) * f b z) = g :=
    funext fun b => funext fun z => eqn b z.1 z.2
  exact this ▸ h.cut a

private theorem installed {p : Palette β ρ} {W} (a : p.Installed W A)
    (lc : ∀ b v, (p.chart b v).Legal) (hc : Small C p.chart) :
    p.Installed W B := by
  have l := h.admits lc hc
  exact {
    pad n := h.byCut (a.pad n) (by
      intro b v x
      by_cases t : flare n ((p.chart b v).pad x) = 0
      · rw [t, mul_zero]
      · rw [h.core (hc b v x (shine t)), KC.ofK_one, one_mul])
    jac z i := l _ (a.jac z i)
    inv_fst z i := l _ (a.inv_fst z i)
    inv_snd z := l _ (a.inv_snd z)
    stretch := l _ a.stretch
    limit s n := l _ (a.limit s n)
    slope := a.slope.mono l
    g := l _ a.g
    gSlope := a.gSlope.mono l }

private theorem wing {r g} {f : β → V → Wing K} (a : Wing.Stocked A r g f)
    (lc : ∀ b v, (f b v).chart.Legal) (hc : Small C (fun b v => (f b v).chart)) :
    Wing.Stocked B r g f := by
  have l := h.admits lc hc
  exact {
    leg := l _ a.leg
    shine := a.shine.mono l
    canvas := a.canvas.mono l
    hinge := l _ a.hinge
    q i j := l _ (a.q i j)
    p i j := l _ (a.p i j)
    theta z := l _ (a.theta z)
    mesh i j := l _ (a.mesh i j)
    mesh_inv i j := l _ (a.mesh_inv i j)
    fine z := l _ (a.fine z)
    u z k := l _ (a.u z k)
    skew_fst z i := l _ (a.skew_fst z i)
    skew_snd z := l _ (a.skew_snd z)
    unskew_fst z i := l _ (a.unskew_fst z i)
    unskew_snd z := l _ (a.unskew_snd z)
    drift z := (a.drift z).mono l
    pose hz := by
      have s := a.pose hz
      exact {
        w i j := l _ (s.w i j)
        pol i j := l _ (s.pol i j)
        jac i j := l _ (s.jac i j)
        jac_inv i j := l _ (s.jac_inv i j)
        opt i := l _ (s.opt i)
        opt_inv := l _ s.opt_inv
        frame i j := l _ (s.frame i j)
        frame_inv i j := l _ (s.frame_inv i j)
        screen i j := l _ (s.screen i j)
        screen_inv i j := l _ (s.screen_inv i j)
        area := l _ s.area
        area_inv := l _ s.area_inv
        cq := l _ s.cq
        quad t := l _ (s.quad t) } }

private theorem stocked {r r' g s s' m m'}
    (a : Stave.Stocked A r g s m)
    (old : Stave.Stocked B r' g s' m')
    (lc : ∀ e b v, ((s b v).wing e).chart.Legal)
    (hc : ∀ e, Small C (fun b v => ((s b v).wing e).chart))
    (dark : ∀ b v, (m b v).mark = 0) :
    Stave.Stocked B r g s m := by
  have blank (n b v x) : flare n ((m b v).mark x) = 0 := by
    by_contra hz
    have := pos (shine hz)
    rw [dark, Pi.zero_apply] at this
    exact (lt_irrefl _ this)
  exact {
    nominal := old.nominal
    nominal_inv := old.nominal_inv
    vol := old.vol
    vol_inv := old.vol_inv
    wing e := h.wing (a.wing e) (lc e) (hc e)
    mast := {
      val := by
        simp only [dark, Pi.zero_apply, KC.ofK_zero]
        exact h.zero
      phase _ := by
        simp only [dark, Pi.zero_apply, mul_zero, KC.phase_zero]
        exact h.one }
    freq _ _ := by
      simp only [blank, zero_mul]
      exact h.zero
    symbol_inv _ := by
      simp only [blank, zero_mul]
      exact h.zero }

/-! ## Interaction

Regardless of which packet came from older stock, we have control
when both geometry fields are simultaneously appreciable. Core
containment of the new packet suffices.
-/

private theorem attack {r g f H c u} (a : Wing.Against A r g f H c u)
    (hr : r.Valid) (hd : r.b = d)
    (l : ∀ b v, (f b v).Rich r (g b v))
    (small : Small C (fun b v => (f b v).chart) ∨ Small C c) :
    Wing.Against B r g f H c u where
  low := a.low
  relative := a.relative
  probe n _ t z band size :=
    h.localize (a.probe n t z band size) fun b v x bright lit => by
      rcases small with hc | hc
      · exact h.core (hc b v _ (light (l b v).chart bright))
      apply h.halo (hc b v _ (shine (left_ne_zero_of_mul lit)))
      have hs := ((l b v).posed (widen hr z) bright).hit_small
      exact hs.mono (by
        rw [← hd]
        linarith only [hr.lt_pitch, hr.cost_nonneg.trans hr.cost_le])

private theorem tiles {r s m H c u ride} (a : Mast.Against A r s m H c u ride)
    (lc : ∀ b v, (c b v).Legal)
    (contact : ∀ b v x, Bright ((c b v).pad x) → Bright ((m b v).mark x) → x ∈ C) :
    Mast.Against B r s m H c u (fun b v x => χ x * ride b v x) := by
  have hauling {b v x y} (k : (m b v).Haul (c b v) (fun x => χ x * ride b v x) x y) :
      (m b v).Haul (c b v) (ride b v) x y ∧ χ x = 1 ∧ χ y = 1 := by
    have pads : Bright ((c b v).pad x) ∧ Bright ((c b v).pad y) := by
      obtain ⟨_,_,_,e,e',rfl,rfl⟩ := k.2.2
      exact ⟨light (lc b v) e, light (lc b v) e'⟩
    have ey := h.core (contact _ _ _ pads.2 (afloat k.1))
    have hy : ride b v y = 1 := by
      simpa only [ey, one_mul] using k.2.1
    have ky : (m b v).Haul (c b v) (ride b v) x y := ⟨k.1,hy,k.2.2⟩
    exact ⟨ky, h.core (contact _ _ _ pads.1 (afloat (a.holds ky).1)), ey⟩
  exact {
    coeff := h.byCut a.coeff fun _ _ _ => (KC.ofK_mul ..).symm
    decide p bm := by
      rw [h.core (contact _ _ _ p bm), one_mul]
      exact a.decide p bm
    holds k := by
      obtain ⟨hk,hx,_⟩ := hauling k
      rw [hx, one_mul]
      exact a.holds hk
    twist t := by
      obtain ⟨_,_,hF,hG,e⟩ := a.twist t
      refine ⟨_,_,h.cut hF,h.cut hG,?_⟩
      intro b v x y k
      obtain ⟨hk,hx,hy⟩ := hauling k
      rw [hx, hy, KC.ofK_one, one_mul, one_mul]
      exact e hk
    low p bm := by
      rw [h.core (contact _ _ _ p bm), one_mul]
      exact a.low p bm
    probe n _ t band size := by
      refine h.byCut (a.probe n t band size) ?_
      intro b v x
      dsimp only
      by_cases k : flare n ((c b v).pad x) * flare n ((m b v).mark x) = 0
      · rw [k, zero_mul, zero_mul, zero_mul, zero_mul, mul_zero]
      · have ex := contact b v x (shine (left_ne_zero_of_mul k)) (shine (right_ne_zero_of_mul k))
        rw [h.core ex, KC.ofK_one, one_mul, one_mul] }

end Bridge

/-! ## Terrain migration -/

/-- A new soil must be untiled and active only in the core. -/
def Fresh (C : Set K4) (s : Soil β ρ) : Prop :=
  s.tiled = false ∧ ∀ j, Small C (s.palette 0 j).chart

variable [Request] [Design] [Forecast] {p : Plan} {t : Toll}

/-- Old certificate. Covers some of the pens (enough to include at
least one pen in every occupied year) but with full control over the
ledger. -/
structure History (e : Terrain p β ρ) (m : Mileage) (t : Toll) (B : Coeff)
    (new : p.Leaf → Prop) : Prop where
  soil (i) : ¬ new i → (e.soil i).Firm t (i.year m) (e.leaflet i) i.cell B
  against (i j) : ¬ new i → ¬ new j → j < i → ∀ v,
    (e.soil i).Against t (i.year m) (e.leaflet i) i.cell B ((e.soil j).palette 0 v)
  witness (i : p.Leaf) : ∃ j, ¬ new j ∧ j.stand = i.stand

variable {A B : Ground β ρ → Prop}
variable {C : Set K4} {s : Soil β ρ} {z : Year} {l : Leaflet K} {i : Year.Cell}

private theorem chart (f : s.Firm t z l i A) (j b v) :
    ((s.palette 0 j).chart b v).Legal :=
  ((f.stave b).wing j).chart.legal v

private theorem dark (f : s.Firm t z l i A) (hs : Fresh C s) (b v) :
    (s.masts b v).mark = 0 :=
  ((f.mast b).legal v).untiled hs.1

namespace Bridge

variable {χ : K4 → K} (h : Bridge χ A B C t.charge)
include h

private theorem soil {s' : Soil β ρ} {z' l' i'}
    (f : s.Firm t z l i A) (hs : Fresh C s)
    (old : s'.Firm t z' l' i' B) (eqn : s'.base = s.base) :
    s.Firm t z l i B where
  stocked := by
    have eq : s'.bases = s.bases := congrArg Function.curry eqn
    have a := old.stocked
    rw [eq] at a
    exact h.stocked f.stocked a (chart f) hs.2 (dark f hs)
  installed j := h.installed (f.installed j) (chart f j) (hs.2 j)
  __ := f

variable [Stave.Theory] [Finite ρ]

private theorem against (f : s.Firm t z l i A) {c}
    (a : s.Against t z l i A c)
    (lc : ∀ b v, (c.chart b v).Legal) (small : Fresh C s ∨ Small C c.chart) :
    s.Against t z l i B c where
  wing j := h.attack (a.wing j) f.valid rfl
    (fun b v => ((f.stave b).rich v).pen j)
    (small.imp_left fun hs => hs.2 j)
  mast := by
    obtain ⟨_,a'⟩ := a.mast
    refine ⟨_, h.tiles a' lc ?_⟩
    intro b v x pad mark
    rcases small with hs | hs
    · have := pos mark
      rw [dark f hs, Pi.zero_apply] at this
      exact (lt_irrefl _ this).elim
    · exact hs b v x pad

/-- Migrating the coefficient certificate across introductions of
pens and a guest. -/
theorem firm {e : Terrain p β ρ} {m new}
    (f : e.Firm m t A)
    (fresh : ∀ i, new i → Fresh C (e.soil i))
    (guest : ∀ j, Small C (fun b v => (e.guest j b v).chart))
    (old : History e m t B new) :
    e.Firm m t B where
  leaflet := f.leaflet
  soil i := by
    by_cases hi : new i
    · obtain ⟨j,hj,k⟩ := old.witness i
      refine h.soil (f.soil i) (fresh i hi) (old.soil j hj) ?_
      exact congrArg (fun d b => ((e.scene d).lobby b).base) k
    · exact old.soil i hi
  guest j := ⟨(f.guest j).quality, h.installed (f.guest j).installed
    (fun b => ((f.guest j).quality.chart b).legal) (guest j)⟩
  against i c lt := by
    have a := f.against i c lt
    cases c using p.colorCases with
    | pen j v =>
      rw [Terrain.palette_pen] at a ⊢
      by_cases k : new i ∨ new j
      · exact h.against (f.soil i) a (chart (f.soil j) v)
          (k.imp (fresh i) (fun hj => (fresh j hj).2 v))
      · have hj : j < i := Plan.Leaf.packet_mono.lt_iff_lt.mp lt
        exact old.against i j (mt Or.inl k) (mt Or.inr k) hj v
    | guest j =>
      rw [Terrain.palette_guest] at a ⊢
      exact h.against (f.soil i) a (fun b => ((f.guest j).quality.chart b).legal)
        (.inr (guest j))

end Bridge

/-- Old certificate from moving an earlier scene into one stand.
This uses the payments not only on old pens but between pairs of old
pens, with no need to include an old guest. -/
theorem history {p' : Plan} {e : Terrain p β ρ} {e' : Terrain p' β ρ}
    {m m'} {new : p.Leaf → Prop}
    (f : e'.Firm m' t B) {d d' : Stand}
    (solo : ∀ i : p.Leaf, i.stand = d)
    (year : d.year m = d'.year m')
    (leaflet : (e.scene d).leaflet = (e'.scene d').leaflet)
    (slots : ∀ i, ¬ new i → i.cell ∈ p'.cells d')
    (soil : ∀ i, ¬ new i → (e.scene d).soil i.cell = (e'.scene d').soil i.cell)
    (witness : ∃ i, ¬ new i) :
    History e m t B new where
  soil i hi := by
    unfold Terrain.soil Plan.Leaf.year Terrain.leaflet
    rw [solo, soil i hi, year, leaflet]
    exact f.soil ⟨_,_,slots i hi⟩
  against i j hi hj lt v := by
    unfold Terrain.soil Plan.Leaf.year Terrain.leaflet
    rw [solo, solo, soil i hi, soil j hj, year, leaflet]
    let i' : p'.Leaf := ⟨_,_,slots i hi⟩
    let j' : p'.Leaf := ⟨_,_,slots j hj⟩
    have b := (Plan.Leaf.lt_iff_cell ((solo j).trans (solo i).symm)).mp lt
    have k : j' < i' := (Plan.Leaf.lt_iff_cell (show j'.stand = i'.stand from rfl)).mpr b
    have := f.against i' (j'.seat.wing v) (Plan.Leaf.packet_mono k)
    rw [Terrain.palette_pen] at this
    exact this
  witness i := by
    obtain ⟨j,hj⟩ := witness
    exact ⟨j,hj,(solo j).trans (solo i).symm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Migration

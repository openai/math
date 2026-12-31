module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportPortfolio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Award
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex

/-!
# Passport: getting terrain from portfolio checks, and changing parameters

The terrain in a staged exterior WKB solve determines the pen geometry.
Its `Firm` condition supplies, in particular, regularity and Lipschitz
control for move coefficients (from a suitable stock of coefficients).

* `Diploma`: the compatibility checks between the pens of the two
  years/stages and guest palette. Thus each geometry sector can verify its
  pens in isolation, and prove clearance against the earlier palettes.
  The weather determines the allowable ground coefficients.
* Parameter changes: given pullback permission on ground coefficients,
  `Terrain.Firm.pull` lets one specialize parameters in the terrain
  without having to redo the geometry checks. For example, the new family
  can probe a fixed time-offset among the offsets covered by the old; there
  can also be new spectator variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Crown DSL Pen ZoomCalc Counter

namespace Silo.Passport

open Tabs

variable [Zoom] [Request] [Design] [Forecast] {ρ : Type}

def Portfolio.lobby (p : Portfolio ρ) (v : ρ → K) : Lobby K where
  stave a := p.stave a v
  base := p.base v
  glass a := Glass.make (p.leaflet.tau a) (p.base v) (p.stave a v) (p.band a v)

def Portfolio.scene (p : Portfolio ρ) : Crown.Scene Unit ρ where
  leaflet := p.leaflet
  lobby v := p.lobby v.2
  aux a := ⟨(p.stave a 0).port, (p.stave a 0).tiled, fun v => p.mast a v.2⟩

def terrain (p : Plan) (u : Stand → Portfolio ρ)
    (f : Fin p.cameo.colors → (ρ → K) → Ruling) : Terrain p Unit ρ where
  scene s := (u s).scene
  guest j _ := f j

structure Diploma (p : Plan) (m : Mileage) (t : Toll) (P : Weather ρ)
    (u : Stand → Portfolio ρ) (f : Fin p.cameo.colors → (ρ → K) → Ruling) : Prop where
  year (s) : p.occupied s → (u s).year = s.year m
  valid (s) : (u s).Valid P t (p.cells s)
  after : (u .now).After P t p.now (u .ahead) p.ahead
  guest (j) : Admitted P t (f j)
  beats (j) : (u .now).Beats P t p.now (f j)

namespace Diploma

variable {p : Plan} {m : Mileage} {t : Toll} {P : Weather ρ}
  {u : Stand → Portfolio ρ} {f : Fin p.cameo.colors → (ρ → K) → Ruling}

theorem leaf_year (h : Diploma p m t P u f) (i : p.Leaf) :
    (u i.stand).year = i.year m :=
  h.year _ i.occupied

theorem aura (h : Diploma p m t P u f) : (terrain p u f).Aura t where
  soil i := (h.valid i.stand).aura i.mem
  guest j := (h.guest j).token

theorem cross (h : Diploma p m t P u f) {i j : p.Leaf} (hlt : j < i) (e : Bool) :
    Against P t ((u i.stand).gear t i.cell) (u i.stand).base
      ((u i.stand).stave i.cell) ((u i.stand).mast i.cell) ((u j.stand).ruling j.cell e) := by
  have a := i.mem
  have b := j.mem
  rcases (j.stand_le hlt.le).eq_or_lt with k | k
  · rw [k] at b ⊢
    exact (h.valid i.stand).pair a b ((j.lt_iff_cell k).mp hlt) e
  · obtain ⟨bj,ai⟩ := Stand.lt_iff.mp k
    rw [ai] at a ⊢
    rw [bj] at b ⊢
    exact h.after _ b e _ a

theorem firm [Finite ρ] [Tabs.Theory]
    (h : Diploma p m t P u f) (ht : Balanced t) (hP : Weather.Valid P) :
    (terrain p u f).Firm m t (Air P) where
  leaflet i := by
    rw [← h.leaf_year i]
    exact (h.valid i.stand).leaflet i.occupied
  soil i := by
    rw [← h.leaf_year i]
    exact (h.valid i.stand).firm i.mem hP
  guest j := (h.guest j).anchor ht hP
  against i c := by
    rw [← h.leaf_year i]
    cases c using p.colorCases with
    | pen j e =>
      intro hji
      rw [Terrain.palette_pen]
      have hlt := (Plan.Leaf.packet_mono.lt_iff_lt (a := j) (b := i)).mp hji
      exact (h.valid i.stand).against i.mem hP ht ((h.valid j.stand).admitted j.mem e)
        (h.cross hlt e) (j.band t)
    | guest j =>
      intro hji
      rw [Terrain.palette_guest]
      have he := (i.guest_lt_iff (h := p.visits_of_color j)).mp hji
      refine (h.valid i.stand).against i.mem hP ht (h.guest j) ?_ t.hGuest
      have a := i.mem
      rw [he] at a ⊢
      exact h.beats j _ a

theorem deserves [Glass.Theory] [Finite ρ]
    (h : Diploma p m t P u f) :
    (terrain p u f).Deserves m t := by
  intro i b
  unfold Terrain.gear
  rw [← h.leaf_year i]
  exact Glass.Theory.deserves ((h.valid i.stand).guard i.mem)

end Diploma
end Silo.Passport

/-! ## Reindexing -/

open Stave (Reindexes)

variable [Zoom] {β β' ρ ρ' : Type}
  {A : Ground β ρ → Prop} {A' : Ground β' ρ' → Prop}

abbrev Crown.casePull (i : β' → β) (π : β' → (ρ' → K) → ρ → K)
    (q : β' × (ρ' → K)) : β × (ρ → K) :=
  (i q.1, π q.1 q.2)

namespace DSL.Palette

abbrev relabel (c : Palette β ρ) (k : β' × (ρ' → K) → β × (ρ → K)) : Palette β' ρ' :=
  ⟨c.band, Stave.reindex (Function.curry k) c.rule⟩

theorem Replace.relabel {c c' : Palette β ρ} (h : c.Replace c')
    (k : β' × (ρ' → K) → β × (ρ → K)) :
    (c.relabel k).Replace (c'.relabel k) :=
  ⟨h.band, fun _ _ => h.rule _ _⟩

theorem Installed.relabel {c : Palette β ρ} {w} (h : c.Installed w A)
    (k : β' × (ρ' → K) → β × (ρ → K)) (hk : Reindexes (Function.curry k) A A') :
    (c.relabel k).Installed w A' where
  pad n := (hk _ (h.pad n) : _)
  jac d i := (hk.admits _ (h.jac d i) : _)
  inv_fst d i := (hk.admits _ (h.inv_fst d i) : _)
  inv_snd d := (hk.admits _ (h.inv_snd d) : _)
  stretch := (hk.admits _ h.stretch : _)
  limit s n := (hk.admits _ (h.limit s n) : _)
  slope := (hk.admits.band _ h.slope : _)
  g := (hk.admits _ h.g : _)
  gSlope := (hk.admits.band _ h.gSlope : _)

theorem Quality.relabel [ArcTheory] [Finite ρ] [Finite ρ']
    {c : Palette β ρ} {w η cost} (h : c.Quality w η cost)
    (i : β' → β) (π : β' → (ρ' → K) → ρ → K) (hπ : ∀ b, Stave.Mild (π b)) :
    (c.relabel (casePull i π)).Quality w η cost where
  band := h.band
  nonneg := h.nonneg
  fee := h.fee
  cost_nonneg := h.cost_nonneg
  chart b := (h.chart (i b)).comp (hπ b) h.nonneg
  warp b := (h.warp (i b)).comp (hπ b) h.nonneg

end DSL.Palette

namespace Pen.Glass

variable [ArcTheory] [Finite ρ] [Finite ρ'] {r : Stave.Gear}
  {π : (ρ' → K) → ρ → K}

theorem Coated.pull {u} (h : Coated r u)
    (hπ : Stave.Mild π) (hb : 0 ≤ r.b) (hp : 0 ≤ r.pitch) :
    Coated r (u ∘ π) where
  uniform := hπ.prodLeft.pre (mul_nonneg (by norm_num) hp) h.uniform
  hol v x p hl :=
    let hb' : 0 ≤ 1000 * r.b := mul_nonneg (by norm_num) hb
    (h.hol (π v) x p hl).comp ((hπ.prodLeft.uniform.mono' hb').hol (v,x,p))
      (hπ.prodLeft.maps_disc hb' _)

theorem Deserves.pull {τ g s f} (h : Deserves r τ g s f)
    (hπ : Stave.Mild π) (hb : 0 ≤ r.b) (hp : 0 ≤ r.pitch) :
    Deserves r τ (g ∘ π) (s ∘ π) (f ∘ π) where
  test v := h.test (π v)
  χ i := (h.χ i).pull hπ hb hp
  I i := (h.I i).pull hπ hb hp

end Pen.Glass

variable {t : Toll} {f : β → (ρ → K) → Ruling}

theorem Toll.Token.relabel [ArcTheory] [Finite ρ] [Finite ρ']
    (h : t.Token f)
    (i : β' → β) (π : β' → (ρ' → K) → ρ → K) (hπ : ∀ b, Stave.Mild (π b)) :
    t.Token (Stave.reindex (Function.curry (casePull i π)) f) := by
  obtain ⟨_,r,q⟩ := h
  exact ⟨_, r.relabel (casePull i π), q.relabel i π hπ⟩

variable [Request] [Design]

theorem Counter.Anchor.relabel [ArcTheory] [Finite ρ] [Finite ρ']
    (h : Anchor t A f)
    (i : β' → β) (π : β' → (ρ' → K) → ρ → K) (hπ : ∀ b, Stave.Mild (π b))
    (hk : Reindexes (Function.curry (casePull i π)) A A') :
    Anchor t A' (Stave.reindex (Function.curry (casePull i π)) f) :=
  ⟨h.quality.relabel i π hπ, h.installed.relabel _ hk⟩

namespace Crown

variable [Forecast] {p : Plan}

def Scene.reindex (s : Scene β ρ) (k : β' × (ρ' → K) → β × (ρ → K)) : Scene β' ρ' where
  leaflet := s.leaflet
  lobby b := s.lobby (k b)
  aux a := {s.aux a with mast := fun b => (s.aux a).mast (k b)}

namespace Terrain

def reindex (e : Terrain p β ρ) (k : β' × (ρ' → K) → β × (ρ → K)) : Terrain p β' ρ' where
  scene s := (e.scene s).reindex k
  guest j := Stave.reindex (Function.curry k) (e.guest j)

theorem palette_reindex (e : Terrain p β ρ)
    (k : β' × (ρ' → K) → β × (ρ → K)) (t : Toll) (c : p.tune.Color) :
    (e.reindex k).palette t c = (e.palette t c).relabel k := by
  cases c using p.colorCases with
  | pen i b =>
    rw [palette_pen, palette_pen]
    rfl
  | guest j =>
    rw [palette_guest, palette_guest]
    rfl

variable [ArcTheory] [Finite ρ] [Finite ρ']
  {e : Terrain p β ρ} {m : Mileage}

theorem Aura.pull (h : e.Aura t)
    (i : β' → β) (π : β' → (ρ' → K) → ρ → K) (hπ : ∀ b, Stave.Mild (π b)) :
    (e.reindex (casePull i π)).Aura t where
  soil a b := (h.soil a b).relabel i π hπ
  guest j := (h.guest j).relabel i π hπ

theorem Firm.pull (h : e.Firm m t A)
    (i : β' → β) (π : β' → (ρ' → K) → ρ → K) (hπ : ∀ b, Stave.Mild (π b))
    (hk : Reindexes (Function.curry (casePull i π)) A A') :
    (e.reindex (casePull i π)).Firm m t A' where
  leaflet := h.leaflet
  soil a := {
    valid := (h.soil a).valid
    stave b := ((h.soil a).stave (i b)).comp (hπ b)
    mast b := ((h.soil a).mast (i b)).comp (hπ b) (h.soil a).valid
    stocked := (h.soil a).stocked.comp _ hk
    installed o := ((h.soil a).installed o).relabel _ hk }
  guest j := (h.guest j).relabel i π hπ hk
  against a c hlt := by
    rw [palette_reindex]
    exact Stave.Against.comp (h.against a c hlt) _ hk

theorem Deserves.pull (h : e.Deserves m t)
    (i : β' → β) (π : β' → (ρ' → K) → ρ → K) (hπ : ∀ b, Stave.Mild (π b))
    (hc : 0 ≤ t.charge) :
    (e.reindex (casePull i π)).Deserves m t :=
  fun a b => (h a (i b)).pull (hπ b) hc ((a.year m).width_pos ..).le

end Terrain
end Crown

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

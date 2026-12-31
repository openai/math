module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Display
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Wealth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Real renderer for synthetic solves

Use Crown's real renderer on the corresponding activation card.
In particular, both the cost scales it needs can be chosen already
at the current year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false

noncomputable section

open Ultra ZoomCalc Radial Crown Counter

variable [Request] [Design] [Forecast]

def budget (p : Menu) (x : ℝ) : RenderCost where
  scale := x ^ (-((p.ratio : ℝ) * p.v 205))
  rate := x ^ (-1 / (p.v 244.9 : ℝ))

theorem budget_clean [Zoom] {b : Roster} (h : b.Valid) {x : K} {X : Hy ℝ}
    (s : Calendar.Stamp (-b.y.x) x) (read : Reads x X) :
    RenderCost.Clean (budget b.y.menu X)
      (max (b.meter b.z).w (b.meter b.z).ow) b.y.η := by
  constructor
  · obtain ⟨r, t⟩ := s.read_rpow read (-((b.y.menu.ratio : ℝ) * b.y.menu.v 205))
    rw [neg_mul_neg, ← mul_assoc] at t
    refine ⟨_, ?_, ?_, _, t.exactPrice, r⟩
    · eprice [b.y.pos]
    · change max (b.z.x * c 190) (b.z.x * c 191) ≤ _
      rcases show b.z = b.y ∨ b.m.Long from h.bills.mileage with hz | ⟨-, hz⟩
      · rw [hz]
        exact max_le (by eprice [b.y.pos]) (by eprice [b.y.pos])
      · rw [show b.z.x = b.y.f from hz]
        exact max_le (by eprice [b.y.pos]) (by eprice [b.y.pos])
  · obtain ⟨r, t⟩ := s.read_rpow read (-1 / (b.y.menu.v 244.9 : ℝ))
    rw [← mul_div_assoc, neg_mul_neg, mul_one] at t
    exact ⟨_, by eprice [b.y.pos], le_rfl, _, t.exactPrice, r⟩

def dyed (m : MetricSlice ℝ) : MFR := fun x => (m x).map Complex.ofReal

namespace Reel

variable (r : Reel)

def act (cs : Cells) : Card cs.plan ℝ ℂ where
  Λ := r.lam
  stage j := ⟨r.leaflet j.stand, r.lobby j.stand⟩
  pen j := r.prog j.stand j.cell

variable [Pen.Press]

def run (render : Pen.Render) (m : MetricSlice ℝ) (p : Menu)
    (cs : Cells) (menus : cs.plan.Leaf → Menu) : MFR × OHR :=
  screenR render (budget p r.X) cs.no_tone menus (p.v 241.25) (r.act cs)
    (fun h => (cs.no_guest h).elim) (dyed m)

def go (render : Pen.Render) (m : MetricSlice ℝ) : MFR × OHR :=
  r.run render m (r.menu .now) r.cells (fun j => r.menu j.stand)

end Reel

section
variable [Zoom]
variable {d : Docket} {i : Ink} {g : Sheet} {v : K} {r : Hy Reel} {m : Hy (MetricSlice ℝ)}
variable {render : Pen.Render}

lemma linked (L : d.Link i v r) : (d.card i v).Link (r.act d.cells) where
  lambda := L.lam.ofK
  stage j :=
    have a := d.filled j
    have c := L.lobby _ a
    have hc := Cells.active j
    ⟨L.leaflet _ a, c.base,
      fun _ h => c.stave _ ((Finset.mem_singleton.mp h).symm ▸ hc),
      fun _ h => c.glass _ ((Finset.mem_singleton.mp h).symm ▸ hc)⟩
  pen j := L.prog _ _ (Cells.active j)

variable [Pen.Press]

lemma run_go (L : d.Link i v r) :
    Ev (r.run render m d.y.menu d.cells (d.plan.menus d.m) = r.go render m) := by
  have h : Ev (∀ j : d.plan.Leaf, d.plan.menus d.m j = r.menu j.stand) :=
    Filter.eventually_all.mpr fun j => (L.menus _ (d.filled j)).mono fun e => e.symm
  filter_upwards [h, L.cells, L.menu] with _ k s p
  rw [Reel.go, s, p, funext k]

variable [Pen.Chief] [ReceiptTheory] [Crown.Theory] [Crown.Display]

lemma shows (hr : render.Valid) (hd : d.Ready) (hi : d.Usable i) (hg : d.Trusted g)
    (L : d.Link i v r) (hm : Models (slice g v) m) :
    Hosts phase (d.film i g v) (r.run render m d.y.menu d.cells (d.plan.menus d.m)) := by
  have b := hd.toValid.bills
  obtain ⟨u, c⟩ := hd.check b
  obtain ⟨_, build⟩ := c.booking.build c.license (Agency.allows_zero _)
  have pay := hg.wellPaid hd.toValid b hi u (Docket.here v)
  obtain ⟨_, read, pos, price⟩ := L.X
  have clean := budget_clean hd.toValid (.of_exact price pos) read
  have dye : Models ((d.screenplay i g).bed (Docket.here v)) (dyed m) :=
    fun _ hx _ hy i j => ((hm hx hy).entry i j).ofK
  have cert := build.hosts (visitor := fun h => (d.cells.no_guest h).elim)
    d.cells.no_tone .badge (c.buy hi hg) pay hr clean (linked L)
    (fun h => (d.cells.no_guest h).elim) dye
  have eq : (u.tape (Docket.here v)).guest = fun h => (d.cells.no_guest h).elim :=
    funext (fun h => (d.cells.no_guest h).elim)
  rw [eq] at cert
  exact cert

end

variable [Pen.Press] [Pen.Chief] [ReceiptTheory] [Crown.Theory] [Crown.Display]

@[instance_reducible] public def stagecraftOfRender {render : Pen.Render} (hr : render.Valid) : Marshal.Display where
  estate r m x := ((r.go render m).1 x).map Complex.re
  energy r m z := ((r.go render m).2 z).re
  renders := by
    intro _ d i g v r m hd hi hg L hm
    obtain ⟨h, k⟩ := shows hr hd hi hg L hm
    have e := run_go (render := render) (m := m) L
    constructor
    · intro x hx y hy i j
      exact ((h hx hy).entry i j).re.congr
        (e.mono fun t => congrArg (fun p : MFR × OHR => (p.1 y i j).re) t)
    · intro z hz w hw
      exact (k hz hw).re.congr (e.mono fun t => congrArg (fun p : MFR × OHR => (p.2 w).re) t)

@[instance_reducible, expose] public def stagecraft [Pen.RenderTheory] : Marshal.Display :=
  stagecraftOfRender Pen.RenderTheory.exists_valid.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Marshal.stagecraft

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

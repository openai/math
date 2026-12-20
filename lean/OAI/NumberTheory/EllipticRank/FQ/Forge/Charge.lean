module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Rack
public import OAI.NumberTheory.EllipticRank.FQ.Press.Shear

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

variable {z : Input} {x y : Bed z} (ω : Oracle.Eye) (v : Mode z)
variable {s : HFinset (keys (abc z))} {g h : Guard (abc z)}

namespace Firing

@[internal] def back (g : Guard (abc z)) := rack v (root g)

theorem free_back (hg : (stock z).Ok g) : (back v g).Free ω v (root g) :=
  free_rack ω _ _ (fits_root hg)

/-- Price guard via assignment on support. -/
def charge (g : Guard (abc z)) :=
  ((back v g).panel v g).price ω

@[internal] def invoice (g : Guard (abc z)) :=
  ((back v g).panel v g).reader

theorem reads (hg : (stock z).Ok g) : Reads z ω (invoice v g) (charge ω v g) :=
  (good_panel _ _ (free_back ω v hg).ok.1 hg).reads _

theorem legal_charge :
    Legal (fun (v : Mode z) g (_ : (stock z).Ok g) => charge ω v g) := by
  legal_intro P v hv g hg h hh
  exact plot_reads (r := fun i => invoice (v i) (g i)) (by legal) (fun i => reads ω _ (h i))

variable {ω v} {p : Firing x} {q : Firing y}

/-- DPI: assignment free on support gives maximum price. -/
theorem Free.max (hp : p.Free ω v s) (hq : q.Ok ω v)
    (hg : (stock z).Ok g) (hs : root g ≤ s) :
    (q.panel v g).price ω ≤ (p.panel v g).price ω := by
  obtain ⟨f,d,e⟩ := hp.lifts q hq
  rw [← panel_agree v e hs, panel_pre]
  exact Song.dpi ω d (p.good_panel v hp.ok.1 hg)

theorem Ok.le (hp : p.Ok ω v) (hg : (stock z).Ok g) :
    (p.panel v g).price ω ≤ charge ω v g :=
  (free_back ω v hg).max hp hg le_rfl

theorem Free.charge_eq (hp : p.Free ω v s) (hg : (stock z).Ok g)
    (hs : root g ≤ s) :
    charge ω v g = (p.panel v g).price ω :=
  le_antisymm (hp.max (free_back ω v hg).ok hg hs) (hp.ok.le hg)

variable (ω v)

theorem compare (hg : (stock z).Ok g) (hh : (stock z).Ok h)
    (e : ∀ (x : Bed z) (p : Firing x), p.panel v g ≤ p.panel v h) :
    charge ω v g ≤ charge ω v h :=
  have hp := (free_back ω v hg).ok
  ((good_panel _ _ hp.1 hg).mono ω (good_panel _ _ hp.1 hh) (e _ (back v g))).trans
    (hp.le hh)

theorem empty : charge ω v ⊥ = 0 := by
  unfold charge
  rw [show (back v ⊥).panel v ⊥ = 0 from by standardize; simp, Song.price_zero]

theorem mono (hh : (stock z).Ok h) (l : g ≤ h) :
    charge ω v g ≤ charge ω v h := by
  apply compare _ _ (hh.down l) hh
  standardize with l; intros; exact Assign.panel_mono _ _ _ _ l

end Firing

@[internal] def Equal {v : Mode z} (t u : Song x v) := ★(Ties t u)

variable {v}

theorem price_eq {t u : Song x v} (ht : t.Good) (hu : u.Good) (e : Equal t u) :
    t.price ω = u.price ω :=
  le_antisymm (ht.mono ω hu (by standardize with e; exact e.le))
    (hu.mono ω ht (by standardize with e; exact e.ge))

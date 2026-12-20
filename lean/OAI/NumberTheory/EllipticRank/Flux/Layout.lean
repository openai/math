module
public import OAI.NumberTheory.EllipticRank.Flux.Fill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj Harp

include z in
omit [Regime z] in
theorem card_union : hcard (UnionObj I J) = hcard I + hcard J := by
  have i := z.G.small_hFinite I
  have j := z.G.small_hFinite J
  standardize with i j
  simp

theorem cell_budget (p : Job m) :
    (EjS 20).Mod (hcard (Menu.Cells p)) := by
  have i : (EjS 20).Small Page := Scale.small_hFin (by xrtrop)
  have j : (EjS 20).Small p.K := p.ok.columns_small.mono (by xrtrop)
  exact Scale.small_mod _ _

theorem eyes_budget (p : Job m) : (EjS 20).Mod (hcard p.Eyes) := by
  have i : (EjS 20).Small Repeat := Scale.small_hFin (by xrtrop)
  have j : (EjS 20).Small p.guards := p.ok.guards_small.mono (by xrtrop)
  exact Scale.small_mod _ _

theorem remainder (n : ℕˢ) (hn : (EjS 20).Mod n) :
    ∃ R : NSA.Obj.{0}, z.G.Small R ∧
      (hcard R + n = EjN 21) ∧ tier z 21 / 2 ≤ z.G.res (hcard R) := by
  have h : n ≤ EjN 21 := by xrtrop +cash
  have e : EjN 21 - n + n = EjN 21 := by
    standardize with h
    exact Nat.sub_add_cancel h
  have g : ((EjN 21 - n : ℕˢ) : ℝˢ) + n = EjN 21 := by exact_mod_cast e
  refine ⟨HFin (EjN 21 - n), Scale.small_hFin (by xrtrop), ?_, ?_⟩
  · simpa using e
  · rw [hcard_hFin]; xrtrop

namespace Menu
variable (d : Menu p)

theorem edge_count :
    ∃ J : NSA.Obj.{0}, z.G.Small J ∧ (EjS 20).Mod (hcard J) ∧
      (m.lip * z.G.res (hcard J) / d.denom).val =ₐ[payScale.v] 1 := by
  refine ⟨HFin (hnfloor (d.denom / m.lip).val), ?_, ?_⟩
  · exact Scale.small_hFin (by xrtrop +cash)
  rw [hcard_hFin]
  constructor
  · xrtrop +cash
  let x := z.G.res (hnfloor (d.denom / m.lip).val)
  have e : m.lip * x / d.denom = 1 + (x - d.denom / m.lip) * (m.lip/d.denom) := by
    have l : m.lip ≠ 0 := by xrtrop
    field_simp [d.denom_pos.ne']
    ring
  rw [e]
  unfold x
  xrtrop +cash only

variable {T : NSA.Obj.{0}} [Testable T]

/-- Two free cuts and an auxiliary bin cut. -/
abbrev Trial := p.V.Sub × p.V.Sub × d.Bin.Sub

/-- The layout of diagonal competitors: each of two cuts repeated `I` times,
  plus auxiliary bin. -/
abbrev tray (I : NSA.Obj.{0}) [z.G.Small I] : Mold m d.Trial :=
  ((p.MoldV Prod.fst).pow I).prod (((p.MoldV (fun a => a.2.1)).pow I).prod
    (d.moldBin (fun a => a.2.2)))

/-- Intended travel charge up to a constant:
  `ask` terms plus distance of bin cut to probe. -/
def tariff (r s t : z.G.R) (x : d.Trial) :=
  ask p.base r s t x.1 x.2.1 + x.2.2.travel (d.probe x.2.1)

/-- Aside from reserved `need` slots, accommodate guard links and
  fill all remaining slots to charge a desired signed rate (rounded). -/
theorem column (u : d.Trial → p.V.Sub) (need : ℕˢ) (hneed : (EjS 20).Mod need)
    (v : T → z.G.R) (hv : Legal v) (b : ∀ t, payScale.Mod (v t).val) :
    ∃ (L : NSA.Obj.{0}) (_ : z.G.Small L), hcard L + need = EjN 21 ∧
      ∃ s : T → z.G.R, Legal s ∧
      (∀ t, (m.lip * s t / d.denom).val =ₐ[payScale.v] (v t).val) ∧
      Offer p.pool ((p.MoldV u).pow L)
        (fun t x => s t * (u x).dim + 2 * tier z 20 * p.base.leaks (u x)) := by
  obtain ⟨R,hR,c,cr⟩ := remainder (z:=z) (hcard p.Eyes + need)
    (by xrtrop +cash [p.eyes_budget])
  obtain ⟨s,hs,e,o⟩ := unary_offer (I:=R) u
    (fun t => v t * d.denom / m.lip) (by legal) (fun t => by
      xrtrop only [b t, cr])
  refine ⟨UnionObj R p.Eyes, inferInstance, ?_, s, hs, fun t => ?_,
    Offer.via (o.prod (guard_offer u)) (Mold.Folds.split ..) (p.canvas.pow _)⟩
  · rw [card_union (z:=z),add_assoc,c]
  have eq : m.lip * s t / d.denom = v t +
      (s t - v t * d.denom / m.lip) * (m.lip/d.denom) := by
    have l : m.lip ≠ 0 := by xrtrop
    field_simp [d.denom_pos.ne']
    ring
  rw [eq]
  xrtrop only [e t]

theorem canvas_tray : Nonempty (Canvas p.pool (d.tray I).carrier) :=
  ⟨(p.canvas.pow I).prod ((p.canvas.pow I).prod d.has_canvas.some)⟩

/-- Full layout: offer tariff on tray with desired coefficients, legally
  for a family of tilts. -/
theorem layout (ci : hcard I = EjN 21)
    (τ : T → z.G.R) (hτ : Legal τ) (ht : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    ∃ (r : z.G.R) (s w : T → z.G.R), Legal s ∧ Legal w ∧
      (∀ t, d.Numbers (τ t) r (s t) (w t)) ∧
      Offer p.pool (d.tray I) (fun t => d.tariff r (s t) (w t)) := by
  let u (x : d.Trial) := x.1
  let v (x : d.Trial) := x.2.1
  let k (x : d.Trial) := x.2.2
  obtain ⟨E,he,be,re⟩ := d.edge_count
  obtain ⟨L,hl,cl,s,hs,es,ol⟩ :=
    d.column u _ be τ hτ (fun t => by xrtrop only [ht t])
  obtain ⟨R,hr,cr,w,hw,ew,oo⟩ :=
    d.column v (hcard E + hcard (Cells p)) (by xrtrop +cash [p.cell_budget])
      (fun t => τ t + d.rate / d.denom) (by legal) (fun t => by
        xrtrop only [ht t])
  let ux := p.MoldV u
  let vy := p.MoldV v
  have x : (ux.pow I).Folds ((ux.pow L).prod (ux.pow E)) :=
    (Mold.Folds.rename ux (I:=I) (J:=UnionObj L E) (by rw [ci,card_union (z:=z),cl])).trans
      (.split ..)
  have y : (vy.pow I).Folds ((vy.pow E).prod ((vy.pow R).prod (vy.pow (Cells p)))) := by
    refine (Mold.Folds.rename vy (J:=UnionObj E (UnionObj R (Cells p))) ?_).trans
        ((Mold.Folds.split ..).trans (.prod (.refl _) (.split ..)))
    rw [ci,card_union (z:=z),card_union (z:=z),add_left_comm,cr]
  have y' := (y.prod (.refl (d.moldBin k))).trans ((Mold.Folds.assoc ..).trans
    (.prod (.refl _) (.assoc ..)))
  have f := (x.prod y').trans ((Mold.Folds.assoc ..).trans
    (.prod (.refl _) (.unassoc ..)))
  have g := (ol.prod ((edge_offer E u v).prod (oo.prod (d.tube_offer v k)))).via
    f d.canvas_tray.some
  refine ⟨_,s,w,hs,hw,fun t => ⟨re,es t,ew t⟩,?_⟩
  convert g using 1
  funext t a
  simp only [tariff,ask,u,v,k]
  ring

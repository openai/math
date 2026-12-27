module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FundLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Matrix prices in the sharp plot

`good_fund` etc.: actual arrows read off entry prices and conversely
(with size, source projector and denomination as appropriate).
`paid_feed`: how the estimate detects lifts on VP.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {I J : Type} {b : Budget I}

section

variable {P : Probe} [P.Saturated] {W : Ban ℝ P}
    {R : Type*} [Ring R] {ρ : R →+* End W}
    {X Y : I → Raw R} {F : ∀ i, X i ⟶ Y i} {m n : I → Log.Shape}

/-- Sharp prices in range, on entries. -/
abbrev Highlights (ρ : R →+* End W) (b : Budget I)
    (M : ∀ i, Matrix (m i) (n i) R) : Prop :=
  Highlight (b.comp Sigma.fst)
    (fun k : Σ i, m i × n i => (ρ (M k.1 k.2.1 k.2.2)).coeHom)

theorem Highlights.entries {M : ∀ i, Matrix (m i) (n i) R} (h : Highlights ρ b M)
    (r : J → I) (hr : (b.comp r).Snug) :
    Ban.PaidEntries ρ .subq (b.comp r).u (fun j => M (r j)) :=
  h (fun k : Σ j, m (r j) × n (r j) => ⟨r k.1,k.2⟩) (hr.comp Sigma.fst)

theorem Highlights.toEval (c : b.Fits (fun i => (X i).shape))
    (d : b.Fits (fun i => (Y i).shape))
    (h : Highlights ρ b (fun i => (F i).matrix)) :
    Highlight b (fun i => (Ban.evalRaw ρ).map (F i)) := by
  intro J r hr
  exact Ban.affordable_evalRaw (F := fun j => F (r j))
    (hr.expLin (c.comp r)) (hr.expLin (d.comp r)) (h.entries r hr)

theorem Highlights.ofEval (c : b.Fits (fun i => (X i).shape))
    (hx : Highlights ρ b (fun i => (X i).proj))
    (h : Highlight b (fun i => (Ban.evalRaw ρ).map (F i))) :
    Highlights ρ b (fun i => (F i).matrix) := by
  intro J q hq
  let r (j : J) := (q j).1
  have hr : (b.comp r).Snug := hq
  have p := Ban.paidEntries_of_evalRaw (F := fun j => F (r j))
    (hr.expLin (c.comp r)) (hx.entries r hr) (h r hr)
  exact Affordable.reindex p (fun j => ⟨j,(q j).2⟩)

theorem ordinaryEval (c : b.Fits (fun i => (X i).shape))
    (d : b.Fits (fun i => (Y i).shape))
    (h : Ban.OrdinaryEntries ρ b.u (fun i => (F i).matrix)) :
    Ordinary b.u (fun i => (Ban.evalRaw ρ).map (F i)) :=
  ordinary_iff_weight.mpr <|
    Ban.scaledWeight_evalRaw ((b.moderate c).scaled _) ((b.moderate d).scaled _)
      (ordinary_iff_weight.mp h)

end

section
variable (R : P2.Realization) (cash : Bool)
variable {X Y : I → Raw (Metal R)} {F : ∀ i, X i ⟶ Y i}

theorem highlight_of_light {C : Type*} [Category* C] [Preadditive C] [Price C]
    {X Y : I → C} {F : ∀ i, X i ⟶ Y i} (hb : b.Light) (h : Ordinary b.u F) :
    Highlight b F := by
  intro J r hr M
  obtain ⟨s, hs, p⟩ := (h.reindex r).mild (Poly.refl (b.comp r).u) M
  obtain ⟨A, hA⟩ := hr.poly_bd ((hb.comp r).u_poly.trans hs)
  exact ⟨_, .const _ _ A, fun j => price_mono (p j) ((le_abs_self _).trans (hA j)) le_rfl⟩

theorem tame_fund_loose {x : I → Metal R} :
    (fund R true).Tame b.loose x ↔
      Lat.Tame b.u (fun i => (R.W.act (ore R (x i))).coeHom) := by
  rw [fund_tame, terms_iff_currency, ← b.loose_u]
  refine ⟨Currency.tame, fun h => ?_⟩
  have o := ordinary_iff_weight.mpr h.weight
  exact ⟨o, highlight_of_light b.loose_light o, fun _ => h.denom⟩

theorem ordinary_fund (h : (fund R cash).Good b (fun i => (F i).matrix)) :
    Ordinary b.u F :=
  ordinaryEval (ρ := R.W.actArch.comp (ore R)) h.col h.row
    ((fund_tame R cash).mp h.tame).ordinary

theorem highlight_fund (h : (fund R cash).Good b (fun i => (F i).matrix)) :
    Highlight b F :=
  Highlights.toEval (ρ := R.W.actArch.comp (ore R)) h.col h.row
    ((fund_tame R cash).mp h.tame).highlight

def Floats {m n : I → Log.Shape} (b : Budget I)
    (M : ∀ i, Matrix (m i) (n i) (Metal R)) : Prop :=
  Lat.DenomTame (fun p : Σ i, m i × n i => b.u p.1)
    (fun p => (R.W.act (ore R (M p.1 p.2.1 p.2.2))).coeHom)

theorem floats_fund {m n : I → Log.Shape} {M : ∀ i, Matrix (m i) (n i) (Metal R)}
    (h : (fund R cash).Good b M) (c : cash = true) : Floats R b M :=
  ((fund_tame R cash).mp h.tame).denom c

/-- Recovery of all the entry prices from the operator prices once
the source frame is controlled. Of course the archimedean
price statements cannot see denominators: still check these `Floats`
separately if dealing in cash. -/
theorem good_fund
    (x : (fund R cash).Good b (fun i => (X i).proj))
    (y : b.Fits (fun i => (Y i).shape))
    (o : Ordinary b.u F) (h : Highlight b F)
    (d : cash = true → Floats R b (fun i => (F i).matrix)) :
    (fund R cash).Good b (fun i => (F i).matrix) := by
  let ρ := R.W.actArch.comp (ore R)
  have tx := (fund_tame R cash).mp x.tame
  refine ⟨y, x.row, (fund_tame ..).mpr ⟨?_, ?_, d⟩⟩
  · exact (Ban.ordinary_evalRaw_iff (F := F) (ρ := ρ)
      (b.moderate x.row) (b.moderate y) tx.ordinary).mp o
  · exact Highlights.ofEval (ρ := ρ) (F := F) x.row tx.highlight h

/-- Upgrade from the loose budget by checking only the sharp archimedean price. -/
theorem good_fund_loose
    (x : (fund R cash).Good b (fun i => (X i).proj))
    (y : b.Fits (fun i => (Y i).shape))
    (old : (fund R cash).Good b.loose (fun i => (F i).matrix))
    (h : Highlight b F) :
    (fund R cash).Good b (fun i => (F i).matrix) := by
  refine good_fund R cash x y ?_ h (fun c => ?_)
  · rw [← b.loose_u]
    exact ordinary_fund R cash old
  · simpa only [Floats, b.loose_u] using floats_fund R cash old c

end

variable (R : P2.Realization) (cash : Bool)

theorem good_vein {X Y : I → Raw R.A} {F : ∀ i, X i ⟶ Y i}
    (x : (fund R cash).Good b (fun i => (X i).proj.map (vein R)))
    (y : b.Fits (fun i => (Y i).shape))
    (old : R.plot.Good b.loose (fun i => (F i).matrix))
    (h : Highlight b F) :
    (fund R cash).Good b (fun i => (F i).matrix.map (vein R)) :=
  good_fund_loose R cash (F := fun i => (Raw.baseChange (vein R)).map (F i))
    x y ((drain R cash).map_good old) h

theorem highlight_quick {C : Type*} [Category* C] [Preadditive C] [Price C]
    {X Y : I → C} {F : ∀ i, X i ⟶ Y i} {u : I → ℝ} :
    Highlight (.quick u) F ↔ SubQ u F :=
  ⟨fun h =>
    (h.subQ (Poly.refl _)).rescale (Budget.speed_quick u) (Budget.quick_speed u),
   fun h =>
    .of_subQ (h.rescale (Budget.quick_speed u) (Budget.speed_quick u))⟩

theorem quick_fund {X Y : I → Raw (Metal R)} {F : ∀ i, X i ⟶ Y i} {u : I → ℝ}
    (h : (fund R cash).Good (.quick u) (fun i => (F i).matrix)) :
    Ordinary u F ∧ SubQ u F :=
  ⟨(ordinary_fund R cash h).mono (Budget.speed_quick u).poly,
    highlight_quick.mp (highlight_fund R cash h)⟩

theorem ordinary_loose {X Y : I → Raw (Metal R)} {F : ∀ i, X i ⟶ Y i} {u : I → ℝ}
    (h : (fund R cash).Good (Budget.quick u).loose (fun i => (F i).matrix)) :
    Ordinary u F :=
  (ordinary_fund R cash h).mono ((Budget.speed_quick u).trans (Budget.quick u).loose_lin).poly

/-- Upgrading with concrete frames: precisely detect the loose VP arrows which
admit the sharp price. -/
theorem relax_highlight {S : I → Subring (Metal R)} {X Y : VP (fund R cash) b S}
    (hx : X.IsConcrete) (hy : Y.IsConcrete)
    (f : (VP.relax b.linLe_loose.le).obj X ⟶ (VP.relax b.linLe_loose.le).obj Y) :
    (∃ g : X ⟶ Y, (VP.relax b.linLe_loose.le).map g = f) ↔ Highlight b f.raw := by
  have h (Z : VP (fund R cash) b S) (hz : Z.IsConcrete) :
      ((VP.relax b.linLe_loose.le).obj Z).IsConcrete :=
    Z.license_pull hz _ b.linLe_loose.le
  constructor
  · rintro ⟨g, rfl⟩
    exact highlight_fund R cash ((VP.good_iff_concrete hx hy _).mp g.good)
  · intro hf
    refine ⟨⟨f.raw, f.over, (VP.good_iff_concrete hx hy _).mpr ?_⟩, rfl⟩
    exact good_fund_loose R cash hx.good hy.good.row
      ((VP.good_iff_concrete (h _ hx) (h _ hy) _).mp f.good) hf

theorem paid_feed {S : I → Subring R.A} {S' : I → Subring (Metal R)}
    (hs : ∀ i x, x ∈ S i → vein R x ∈ S' i) {X Y : VP R.plot b S}
    (hx : X.IsConcrete) (hy : Y.IsConcrete)
    (f : (VP.relax b.linLe_loose.le).obj X ⟶ (VP.relax b.linLe_loose.le).obj Y) :
    (∃ g : ((drain R cash).vp hs).obj X ⟶ ((drain R cash).vp hs).obj Y,
      (VP.relax b.linLe_loose.le).map g = ((drain R cash).vp hs).map f) ↔
      Highlight b f.raw :=
  relax_highlight R cash ((drain R cash).isConcrete hs hx)
    ((drain R cash).isConcrete hs hy) (((drain R cash).vp hs).map f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

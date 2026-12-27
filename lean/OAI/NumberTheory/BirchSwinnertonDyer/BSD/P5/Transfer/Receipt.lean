module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Meter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

/-!
# Ordinary gauges on a shelf

One can recover ordinary section prices by reading at a detecting band. Consequently,
in boarding a section gauge, we can omit checking the ordinary bounds on its display
provided we pay for this reading (and its split) in displayed prices.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 _root_.CategoryTheory CategoryTheory BSD.Bound Log

variable {I J : Type} {C : Context} {u : I → ℝ}

open Counter Spindle Wide

private lemma billed {M N : I → Raw C.R.A} {f : ∀ i, M i ⟶ N i}
    (h : C.tame.GoodMap u f) : Ordinary u f :=
  .cases (fun i => f i = 0) (Ordinary.zero.congr (fun i => i.property.symm))
    (C.R.W.plotA_ordinary (Raw.OnSupport.good h Subtype.val Subtype.property))

variable {X : I → Ribbon} {K : ℝ} {a b : I → Capstone.Pole}
    {p : I → Place ℚ}

lemma moderate_bands (x : Ribbon.Ctrl C u X)
    (mp : Near u p) {k l} (mk : ExpLin u k) (ml : ExpLin u l) :
    Moderate u (fun i => Fintype.card (bands C X p k l i).shape) := by
  have h := Plot.Good.row ((x.tame.here.band mp.moderate).B mk.moderate ml.moderate)
  simpa [Budget.Fits,ScaledModerate,Budget.basic,Moderate] using h

namespace Counter.Fresh
variable (h : Fresh C X u K a)

lemma lower (x : Ribbon.Ctrl C u X) (mp : Near u p) (ha : Fresh C X u K a) :
    ∃ b, Spent C X u K b ∧ ∀ i, Bump (p i) (b i) (a i) := by
  have ma := ha.small
  have fee := x.floor.min (.const u (-K-C.R.b))
  exact ⟨fun i => lowerTo (min ((X i).floor C) (-K-C.R.b)) (a i) (p i),
    ⟨ma.update mp (((fee.sub ma.degree).add (ma.eval p)).min (ma.eval p)),
     fun i => (lowerTo_deg ..).trans (min_le_left ..),
     fun i => le_sub_iff_add_le'.mp ((lowerTo_deg ..).trans (min_le_right ..))⟩,
    fun i => lowerTo_bump ..⟩

lemma ordinary (x : Ribbon.Ctrl C u X) (mp : Near u p)
    {l} (ml : ExpLin u l) : Ordinary u (h.grab p l) :=
  silk_ordinary (billed (x.tame.here.read mp.moderate h.small.smallPole h.exp.moderate
    ml.moderate h.high (fun _ => le_rfl)))

lemma via (x : Ribbon.Ctrl C u X) (r : Spent C X u K b)
    (mp : Near u p) (le : ∀ i, Bump (p i) (b i) (a i))
    {M : RawSeq C I} {f : RawArrow M (leaves C X a)}
    (cheap : Ordinary u (fun i => f i ≫ h.grab p (start p b) i)) :
    Ordinary u f :=
  (cheap.comp (silk_ordinary (billed (x.frame_tame.here.detect mp.moderate
    r.small.smallPole h.small.smallPole r.low h.high le)))).congr
    (fun i => by rw [Category.assoc,grab,← (silk C).map_comp,
      SplitMono.id,(silk C).map_id,Category.comp_id])


variable {s : I → Set ℝ} {D : RawSeq C I}

lemma check (x : Ribbon.Ctrl C u X) (r : Spent C X u K b)
    (mp : Near u p) (le : ∀ i, Bump (p i) (b i) (a i))
    (bar : Meter u s (bands C X p (start p a) (start p b)))
    {t : RawArrow (bands C X p (start p a) (start p b)) (leaves C X a)}
    (e : ∀ i, h.grab p (start p b) i ≫ t i = 𝟙 _)
    {put : RawArrow (leaves C X a) D}
    {run : RawArrow D (leaves C X a)}
    (back : Stamp u s (fun i => bar.run i ≫ t i ≫ put i))
    (forth : Stamp u s (fun i => run i ≫ h.grab p (start p b) i ≫ bar.put i)) :
    Ordinary u put ∧ Ordinary u run :=
  ⟨((h.ordinary x mp (r.exp (p:=p))).comp
      (bar.put_ok.ordinary.comp back.deal.ordinary)).congr (fun i => by
        rw [bar.id_assoc, ← Category.assoc, e, Category.id_comp]),
   h.via x r mp le ((forth.deal.ordinary.comp bar.run_ok.ordinary).congr
     (by simp [bar.id]))⟩

end Counter.Fresh


structure Idle {M : RawSeq C I} {s} (x : Meter u s M) : Prop where
  put : Stamp u s x.put
  run : Stamp u s x.run

lemma Idle.raw {M : RawSeq C I} {s : I → Set ℝ} (o : ∀ i, (M i).over (C.inBlock (s i))) (slim : SlimRaw u M) :
    Idle (Meter.raw o slim) :=
  ⟨Stamp.id o,Stamp.id o⟩

/-- A shelf on a scalar rectangle has ordinary sharp gauges on the bands. -/
structure Desk (C : Context) (X : I → Ribbon) (u : I → ℝ) (K : ℝ) (s : I → Set ℝ)
    extends Shelf C X u K s where
  idle {p : I → Place ℚ} (mp : Near u p) {k l} (mk : ExpLin u k) (ml : ExpLin u l) : Idle (bar mp mk ml)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

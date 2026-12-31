module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Loom

/-!
# Column symbol of the coil

Spool synthesis (Paper III §§N2–3). A spatial scalar multiplying an
unreduced stress draws through the coil by a first-order product
rule with columnar operations as coefficients. In particular, the
vertical symbol is **zero**. This is important as we can only afford
to route the horizontal derivatives of certain scalars; see Render.

We also show that the coefficients preserve cheapness, timing and
support, i.e., take shapes to shapes.

Main results:
* `coil_symbol`, describing `coilSym`; corollary `coil_duct`.
* `coilSym_vertical`; `Shape.coilSym_shape`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

section

/-!
## Symbols

First-order operations on columns. Write the product with a spatial
scalar via these symbols.

-/

variable [Scale] {b : Board} {a : 𝓡}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {G : Type} {G₀ : ℕ → Type} [Model G G₀] [NormedAddCommGroup G] [NormedSpace 𝓡 G]

theorem Natural.column_sum [ModelVectorSpace E E₀] {T : FieldOn E → FieldOn F}
    {ι : Type} [Fintype ι] {g : ι → FieldOn E} {c : ι → 𝓡}
    {p : Event} {f : FieldOn E}
    (h : Natural b a T) (hp : p ∈ b.dom) (hg : ∀ i, RegularOn (g i) b.dom)
    (e : ∀ t ∈ b.U, f (t, p.2) = ∑ i, c i • g i (t, p.2)) :
    T f p = ∑ i, c i • T (g i) p := by
  have hr i : RegularOn (c i • g i) b.dom := (RegularOn.const _).smul (hg i)
  refine Eq.trans ?_ ((h.sum (u := Finset.univ) (fun i _ => hr i) hp).trans
    (Finset.sum_congr rfl (fun i _ => h.smul (hg i) (c i) hp)))
  exact h.eq hp.1 hp.2 fun t ht => e t (h.sub_interval hp.1 ht)

namespace Spool

/-- Index for product-rule expansion. -/
abbrev Letter := Option (Fin 3)

/-- Either identity or one spatial derivative. -/
def accent : Letter → (AsymptoticVector3 → 𝓡) → (AsymptoticVector3 → 𝓡)
  | none => id
  | some j => dirDerivWithin univ (asymptoticUnitVec j)

/-- A first-order operation (`none`) together with its principal
coefficients. -/
structure Symbol (b : Board) (T : Letter → FieldOn E → FieldOn F) : Prop where
  duct (i) : Duct b (T i)
  expand {p : Event} {f : AsymptoticVector3 → 𝓡} {S : FieldOn E} :
    p ∈ b.dom → RegularOn f b.Ω → RegularOn S b.dom →
    T none (fun q => f q.2 • S q) p = ∑ i, accent i f p.2 • T i S p

namespace Symbol

variable {T : Letter → FieldOn E → FieldOn F}

theorem prod {L : Letter → FieldOn E → FieldOn G}
    (h : Symbol b T) (h' : Symbol b L) :
    Symbol b (fun i S p => (T i S p, L i S p)) where
  duct i := (h.duct i).prod (h'.duct i)
  expand hp hf hs := by
    rw [h.expand hp hf hs, h'.expand hp hf hs]
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]

theorem post [ModelVectorSpace F F₀] {L : FieldOn F → FieldOn G}
    (h : Symbol b T) (h' : Natural b a L) :
    Symbol b (fun i S => L (T i S)) where
  duct i := h'.duct.comp (h.duct i)
  expand hp hf hs :=
    h'.column_sum hp (fun i => (h.duct i).reg hs) fun _ ht => h.expand ⟨ht, hp.2⟩ hf hs

theorem pre {L : FieldOn G → FieldOn E} (h : Symbol b T) (h' : Natural b a L) :
    Symbol b (fun i S => T i (L S)) where
  duct i := (h.duct i).comp h'.duct
  expand hp hf hs :=
    ((h.duct _).congr (h'.scale hs _) hp).trans (h.expand hp hf (h'.reg hs))

end Symbol

open Matrix

/-- Divergence and its principal coefficients. -/
def divSym (g : Vie) : Letter → FieldOn AsymptoticMatrix3 → FieldOn AsymptoticVector3
  | none => g.div
  | some j => fun S p => S p *ᵥ (g.F p)⁻¹ j

theorem div_symbol {g : Vie} (hg : g.OK b) (hb : b.OK) : Symbol b (divSym g) := by
  have ho : IsOpen b.dom := hb.openU.isOpen.prod hb.openΩ.isOpen
  constructor
  · rintro (_ | i)
    · exact hg.div hb
    · exact Canal.pointwise ho (L := fun p S => S *ᵥ (g.F p)⁻¹ i)
        (fun _ _ _ => add_mulVec ..) (fun _ _ _ => smul_mulVec ..)
        (RegularOn.id.snd.mulVec ((hg.reg_inverse.rowApply i).comp RegularOn.id.fst fun _ hz => hz.1))
  intro p f S hp hf hs
  rw [Fintype.sum_option]
  have fs : RegularOn (fun q => f q.2) b.dom := hf.comp RegularOn.id.snd fun _ h => h.2
  refine (hg.div_smul hb hp (fs.regAt (ho.mem_nhds hp)) (hs.regAt (ho.mem_nhds hp))).trans
    (congrArg (f p.2 • g.div S p + ·) ?_)
  have e : g.grad (fun q => f q.2) p = ∑ i, accent (some i) f p.2 • (g.F p)⁻¹ i := by
    funext j
    rw [Finset.sum_apply]
    unfold Vie.grad Shot.grad mulVec dotProduct
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm ((g.F p)⁻¹ i j) _
  simp only [e, mulVec_sum, mulVec_smul, divSym]

end Spool
end

namespace Spool.Loom
open scoped QuickWeave

variable [Scale] [Params] [Loom]

section

/-!
## The specific thread is first-order columnar

See `coilSym` for its symbol. The construction is purely compositional.
A useful corollary of the symbol calculation is the duct property
without further work.

-/

open Matrix

variable (σ : Leg)

theorem reduce_nat : Natural b σ.anchor (g.reduce σ.anchor) :=
  Performs.reduce.natural board (anchor_mem σ) vie.reg_scene

theorem reduceK_nat : Natural b σ.anchor (g.reduceK σ.anchor) :=
  Performs.reduceK.natural board (anchor_mem σ) vie.reg_scene

theorem reduceD_nat : Natural b σ.anchor (g.reduceD σ.anchor) :=
  Performs.reduceD.natural board (anchor_mem σ) vie.reg_scene

theorem craft_nat : Natural b σ.anchor (g.craft σ.anchor) :=
  Performs.craft.natural board (anchor_mem σ) vie.reg_scene

theorem passive_nat : Natural b σ.anchor (g.L.passive σ.anchor) :=
  Performs.passive.natural board (anchor_mem σ) vie.regL

theorem bay_nat : Natural b σ.anchor (g.L.bay σ.anchor) :=
  Performs.bay.natural board (anchor_mem σ) vie.regL

theorem bloom_nat : Natural b σ.anchor (g.L.bloom σ.anchor) :=
  Performs.bloom.natural board (anchor_mem σ) vie.regL

/-- Combine Skew and Scalar parts. -/
def visor (p : Event) (x : AsymptoticVector3 × AsymptoticVector3) : AsymptoticVector3 :=
  (g.L p).normal *ᵥ x.1 + (g.L p).proj *ᵥ x.2

/-- Symbol of the restoration velocity. -/
def deltaVSym (i : Letter) (S : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticVector3 :=
  visor p (divSym g i (g.reduceK σ.anchor S) p,
    divSym g i (fun q => g.reduceD σ.anchor S q • 1) p)

/-- Coil (`none`) and three symbol terms (`some`). -/
def coilSym (i : Letter) (S : FieldOn AsymptoticMatrix3) : FieldOn Spindle :=
  wind (divSym g i (g.reduce σ.anchor S)) (deltaVSym σ i S) σ

theorem visor_nat : Natural b σ.anchor (fun f p => visor p (f p)) := by
  refine Natural.pointwise board (anchor_mem σ) ?_ ?_ ?_
  · intro p x y
    simp only [visor, Prod.fst_add, Prod.snd_add, mulVec_add]
    exact add_add_add_comm ..
  · intro p c x
    simp only [visor, Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add]
  · have hl := vie.regL
    have h : RegularOn (fun z : Event × (AsymptoticVector3 × AsymptoticVector3) => g.L z.1)
      (b.dom ×ˢ univ) :=
      hl.comp RegularOn.id.fst fun _ hz => hz.1
    have d := h.snd.snd.snd
    have mn := d.vecMulVec d
    exact (mn.mulVec RegularOn.id.snd.fst).add
      (((RegularOn.const _).sub mn).mulVec RegularOn.id.snd.snd)

theorem deltaV_symbol : Symbol b (deltaVSym σ) := by
  have iso : Natural b σ.anchor (fun (f : FieldOn 𝓡) p => f p • (1 : AsymptoticMatrix3)) :=
    Natural.pointwise board (anchor_mem σ) (L := fun _ x => x • (1 : AsymptoticMatrix3))
      (fun _ _ _ => add_smul ..) (fun _ _ _ => mul_smul ..) (by fun_prop)
  have h := div_symbol vie board
  exact ((h.pre (reduceK_nat σ)).prod
    (h.pre (iso.comp (reduceD_nat σ)))).post (visor_nat σ)

theorem pair_spindle : Natural b σ.anchor
    (fun (f : FieldOn (AsymptoticVector3 × AsymptoticVector3)) p =>
    (![(f p).1, (f p).2, 0] : Spindle)) := by
  refine Natural.pointwise board (anchor_mem σ)
    (L := fun _ (x : AsymptoticVector3 × AsymptoticVector3) => ![x.1, x.2, 0]) ?_ ?_ ?_
  · intros; funext i; fin_cases i <;> simp
  · intros; funext i; fin_cases i <;> simp
  · refine RegularOn.pi ?_
    intro i; fin_cases i
    · exact RegularOn.id.snd.fst
    · exact RegularOn.id.snd.snd
    · exact RegularOn.const _

theorem wind_nat : Natural b σ.anchor (fun (f : FieldOn (AsymptoticVector3 × AsymptoticVector3)) =>
    wind (fun p => (f p).1) (fun p => (f p).2) σ) := by
  cases σ with
  | plus =>
    exact (pair_spindle .plus).comp <|
      ((passive_nat .plus).comp
        (Natural.pointwise board start_mem
          (L := fun _ (x : AsymptoticVector3 × AsymptoticVector3) => -x.1)
          (fun _ _ _ => neg_add ..) (by simp) (by fun_prop))).prod
      ((bay_nat .plus).comp
        (Natural.pointwise board start_mem
          (L := fun _ (x : AsymptoticVector3 × AsymptoticVector3) => x.2)
          (by simp) (by simp) (by fun_prop)))
  | minus =>
    exact (pair_spindle .minus).comp
      (Natural.pointwise board finish_mem
        (L := fun _ (x : AsymptoticVector3 × AsymptoticVector3) => (-x.2, (0 : AsymptoticVector3)))
        (fun _ _ _ => Prod.ext (neg_add ..) (zero_add _).symm)
        (by intros; ext <;> simp) (by fun_prop))

theorem coil_symbol : Symbol b (coilSym σ) :=
  (((div_symbol vie board).pre (reduce_nat σ)).prod (deltaV_symbol σ)).post (wind_nat σ)

theorem coil_duct : Duct b (coil σ) := (coil_symbol σ).duct none

/-- No vertical derivative in the coil. The divergence of the reduced
stress uses no such derivative. In the correction velocity:

* For K, taking the normal part of K*N gives zero (skewness).
* For d, taking the tangential part of (dI)*N gives zero. -/
theorem coilSym_vertical {S : FieldOn AsymptoticMatrix3} (hs : RegularOn S b.dom) :
    EqOn (coilSym σ (some 2) S) 0 b.dom := by
  let f p := (divSym g (some 2) (g.reduce σ.anchor S) p, deltaVSym σ (some 2) S p)
  suffices e : EqOn f 0 b.dom from ((wind_nat σ).congr e).trans (wind_nat σ).zero
  intro p hp
  have h := vie.spot _ hp
  -- Contracting divergence's vertical symbol uses the conormal N.
  have n : (g p).F⁻¹ 2 = (g p).F.det⁻¹ • (g p).L.N := by
    funext i
    have eq := h.dual_F ((g p).F⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det.ne'),
      one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at eq
    rw [Pi.smul_apply, smul_eq_mul, eq, inv_mul_cancel_left₀ h.det.ne']
    rfl
  refine Prod.ext ?_ ?_
  · simp only [f, divSym, Vie.F, n, mulVec_smul, h.reduce_mul_N, smul_zero]
    rfl
  · have k := g.reduceK_skew board (anchor_mem σ) hs hp
    simp only [f, deltaVSym, visor, divSym, Vie.F, Vie.L, n, smul_mulVec, one_mulVec, mulVec_smul]
    rw [h.lamp.normal_mul, skew_form_zero k, Lamp.proj, sub_mulVec, one_mulVec, h.lamp.normal_N]
    simp

end

section

/-!
## Column operations and coil on shapes

We need to put the coil symbol coefficients through the rack as shapes.

-/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {C : Type} {C₀ : ℕ → Type} [Model C C₀] [NormedAddCommGroup C] [NormedSpace 𝓡 C]
variable {ι : Type} [Index ι] {u : ι → Node} {A B : ℝ} {K : Set AsymptoticVector3} {σ : Leg}

omit [Loom] in
theorem guard_interval {i t} (hn : ¬ σ.guardTime i t) :
    ∀ s ∈ uIcc σ.anchor t, ¬ σ.guardTime i s := by
  have hg : 0 ≤ gap 686 := (cpowN_pos _).le
  cases σ with
  | plus =>
    exact fun _ hs => not_lt_of_ge (hs.2.trans (max_le
      ((time_span i).1.trans (le_add_of_nonneg_right hg)) (not_lt.mp hn)))
  | minus =>
    exact fun _ hs => not_lt_of_ge ((le_min
      ((sub_le_self _ hg).trans (time_span i).2) (not_lt.mp hn)).trans hs.1)

theorem Guard.natural {i} {f : FieldOn E} {T : FieldOn E → FieldOn F}
    (hf : Guard σ i f) (h : Natural b σ.anchor T) : Guard σ i (T f) :=
  fun _ ht hn _ hx => h.zero_at (venue.wide ht) hx fun _ hs =>
    hf _ (ordConnected_Icc.uIcc_subset (anchor_wide σ) ht hs) (guard_interval hn _ hs) _ hx

theorem Shape.performs [ModelVectorSpace E E₀] [ModelVectorSpace F F₀] [ModelVectorSpace C C₀]
    {Z : Type} {scene : Z → FieldOn C}
    {T : Z → 𝓡 → FieldOn E → FieldOn F} {k : ℕ} {z : Z} {f : ι → FieldOn E}
    (hf : Shape σ u K f A)
    (h : Performs scene T k) (hz : Tab web (scene z) (cost 545)) :
    Shape σ u K (fun i => T z σ.anchor (f i)) (cost 545 ^ k * A) :=
  have n := h.natural board (anchor_mem σ) hz.reg
  ⟨h.bill board speed (anchor_wide σ) (one_le_cost _) (.const hz) hf.bill,
    fun i => n.holds (hf.holds i), fun i => (hf.waits i).natural n⟩

variable [HarmonicTransfer.FarApart]

theorem lantern : Tab web g.L (cost 545) :=
  day.rate.L.restrict sunny_web.box

theorem scene_price : Tab web g.scene (cost 545) :=
  (lantern.prod (day.rate.A.restrict sunny_web.box)).mono (max_le le_rfl le_rfl)

theorem inverse_price : Tab web (fun p => (g.F p)⁻¹) (cost 545 ^ 3) :=
  day.rate.invF.restrict sunny_web.box

theorem normal_price : Tab web (fun p => (g.L p).normal) (cost 546) :=
  (lantern.snd.snd.snd.vecMulVec lantern.snd.snd.snd).mono (by tfast)

theorem proj_price : Tab web (fun p => (g.L p).proj) (cost 546) :=
  ((Tab.const 1).sub normal_price).mono (by rw [norm_one]; tfast)

namespace Shape

omit [HarmonicTransfer.FarApart] in
theorem mulVec {f : ι → FieldOn AsymptoticVector3} {F : FieldOn AsymptoticMatrix3}
    (h : Shape σ u K f A) (hf : Tab web F B) :
    Shape σ u K (fun i p => F p *ᵥ f i p) (B * A) :=
  h.modify ((Bill.const hf).mulVec h.bill) fun _ _ e => by rw [e, Matrix.mulVec_zero]

theorem divSym_shape {S : ι → FieldOn AsymptoticMatrix3}
    (h : Shape σ u v.R S (cost 661)) (j : Letter) :
    Shape σ u v.R (fun i => divSym g j (S i)) (cost 662) := by
  cases j with
  | some j =>
    exact h.modify
      ((h.bill.mulVec (.const (inverse_price.rowApply j))).mono (by tfast))
      fun _ _ e => by simp only [divSym, e, Matrix.zero_mulVec]
  | none =>
    have d := vie.div board
    refine ⟨⟨d.store h.bill.store, fun i => ?_⟩, fun i =>
      d.holds venue.inner.isClosed (h.holds i), ?_⟩
    · exact (vie.tab_div board inverse_price (h.bill.tab i)
        (R := cost 645) (by tfast) (fun _ _ _ => .inl Subset.rfl)).mono (by tfast)
    intro i t ht hn x hx
    exact (Shot.div_congr (g.shot t)
      (Filter.eventually_of_mem (openΩ.isOpen.mem_nhds hx) (h.waits i t ht hn))).trans
        ((vie.shot (venue.wide ht)).div_const openΩ hx 0)

theorem winds {f g : ι → FieldOn AsymptoticVector3} (hf : Shape σ u K f (cost 663))
    (hg : Shape σ u K g (cost 663)) :
    Shape σ u K (fun i => wind (f i) (g i) σ) (cost 664) := by
  cases σ with
  | plus =>
    exact .bundle
      ((hf.neg.performs Performs.passive lantern).mono (by tfast))
      ((hg.performs Performs.bay lantern).mono (by tfast))
      (.zero (by tfast))
  | minus =>
    exact .bundle (hg.neg.mono (by tfast)) (.zero (by tfast)) (.zero (by tfast))

theorem coilSym_shape {S : ι → FieldOn AsymptoticMatrix3}
    (h : Shape σ u v.R S (cost 660)) (j : Letter) :
    Shape σ u v.R (fun i => coilSym σ j (S i)) (cost 664) := by
  refine winds
    ((((h.performs Performs.reduce scene_price).mono (by tfast)).divSym_shape j).mono (by tfast)) ?_
  have sk := ((h.performs Performs.reduceK scene_price).mono (by tfast)).divSym_shape j
  have iso : Shape σ u v.R (fun i p => g.reduceD σ.anchor
    (S i) p • (1 : AsymptoticMatrix3)) (cost 661) := by
    have d := h.performs Performs.reduceD scene_price
    exact d.modify ((d.bill.smul (.const (.const (1 : AsymptoticMatrix3)))).mono
      (by rw [norm_one]; tfast))
      fun _ _ e => by rw [e, zero_smul]
  exact ((sk.mulVec normal_price).add ((iso.divSym_shape j).mulVec proj_price)).mono (by tfast)

end Shape

end

end Spool.Loom

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes

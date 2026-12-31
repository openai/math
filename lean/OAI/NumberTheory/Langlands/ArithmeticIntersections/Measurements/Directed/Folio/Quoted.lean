module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Choir
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
public import Mathlib.MeasureTheory.Measure.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.HasPrices.FeedbackUnique
import OAI.Probability.Langlands.CappedBasic

/-!
# Reading off prices after summand shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Clips
open scoped Ac NNReal

variable {N L : Type}

section
variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H]

/-- `p` is the actual price of this permissible tensor. -/
def Quoted (p : WithBot ℝ) (q : Price C H) (good : C → Prop)
    (A B : Ports C) [Finite L] (F : Tensor.Format (H × ℝ) L) (s : L → ℝ)
    (f : L → Mor A.obj B.obj) : Prop :=
  Allowed good A B F s f ∧ p = q.val A B F s f

end

variable {R : Arith} {W : Set R.Place}
  [Compatible R] [SlopeTensor R] [∀ v : W, v.val.Central] {A B : Bank}
  (X : Stair W A) (Y : Stair W B) {f : L → Mor X.obj Y.obj}
  {r : ℝ} {q : System W N} {p : Price (library W) (RayStar N)}

namespace Stair

/-- In `domination` and `voyage`, generic boosted prices are actual full
generic prices, with summand-shifted flags on palette `c`. -/
theorem day_quotes [Finite L] (h : Schedule W N) (hr : 0 < r)
    (hp : Librarian r q.gen p)
    (d : Ticket A B N L) (c : ℝ≥0)
    (hs : d.format.LocalSum d.score)
    (hf : ∀ i, Runs (X.g.ports d.src) (Y.g.ports d.tgt) (f i)) :
    let a := (X.rack c r d.inp).ports d.src
    let b := (Y.rack c r d.out).ports d.tgt
    Quoted (X.day Y q f c d) p Good a b d.format d.score
      (fun i => ((album W).unmask a b).symm (f i)) := by
  have := h.sing
  have := h.slide
  obtain ⟨v,hv⟩ := h.suitable
  let hn := fun (x : R.Bundle) hx => h.hues (x := x) hx c
  have xf := X.rack_fit c hn hp hr hv
  have yf := Y.rack_fit c hn hp hr hv
  have x0 := xf 0
  have y0 := yf 0
  rw [rack_zero] at x0 y0
  have al := X.choir_allowed Y c hn d hs hf
  let g := fun i => (X.openCase Y c d.src d.tgt).symm (f i)
  intro a b
  have sw : (fun i => ((album W).unmask a b).symm (f i)) =
      switch (X.choir c) (Y.choir c) (X.rack c r d.inp) (Y.rack c r d.out) g := by
    funext i
    apply ((album W).unmask a b).injective
    erw [Equiv.apply_symm_apply]
    symm
    exact (switch_truss _ _ _ _ _ (fun i => flag (a.wire i)) _ (fun i => flag (b.wire i))
      g i d.src d.tgt).trans (Equiv.apply_symm_apply ..)
  rw [sw,X.day_eq Y c hn d hp hs hf]
  exact ⟨allowed_switch _ _ _ _ (xf _) (yf _) al,
    boosted_eq _ _ _ _ hp.book.toLaw x0 y0 (xf _) (yf _) al⟩

end Stair

variable (v : W)

/-- Local biproduct lattices with the given shift scores (price units). -/
abbrev Light (r : ℝ) {x : A.Cells v.val.L}
    (P : Piles A x) (s : A.Weights) :=
  ∀ i, Lit v (P i) fun j => s i j / r

omit [SlopeTensor R] in
theorem exists_light [SlideHN R] (r : ℝ)
    (x : A.Cells v.val.L)
    (hx : ∀ i j, Bundle.BoundedSlopes (x i j)) (s : A.Weights) :
    ∃ P : Piles A x, Light v r P s :=
  let x' : A.Cells R.B := x
  let B := fun i =>
    (BiproData.exists_data (lamps v (x' i) (fun j => s i j / r))).some
  ⟨_, fun i => lit_chandelier v (hx i) (B i)⟩

namespace Stair

/-- Local boosted prices are actual prices on shifted lattice ports.
The entry switches models via the identification of the two sums,
identity on component slots. -/
theorem night_quotes [Finite L] (hq : q.Law r)
    (d : Ticket A B N L)
    (hs : d.format.LocalSum d.score)
    (hf : ∀ i, Runs ((X.l v).ports d.src) ((Y.l v).ports d.tgt) (atPlace v (f i)))
    {P Q} (hx : Light v r P d.inp) (hy : Light v r Q d.out)
    (w : q.world v) :
    Quoted (X.night Y q f v w d) (q.loc v w) Bundle.BoundedSlopes
      (P.ports d.src) (Q.ports d.tgt) d.format d.score
      (switch (X.l v) (Y.l v) P Q fun i => atPlace v (f i)) := by
  have hp : P.Fitting (q.loc v w) Bundle.BoundedSlopes d.inp :=
    fun i => Lit.fits v (hx i) hq (X.blocks i) w
  have hs' : Q.Fitting (q.loc v w) Bundle.BoundedSlopes d.out :=
    fun i => Lit.fits v (hy i) hq (Y.blocks i) w
  have al : Allowed (C := v.val.L) Bundle.BoundedSlopes
      ((X.l v).ports d.src) ((Y.l v).ports d.tgt)
      d.format d.score (fun i => atPlace v (f i)) := ⟨X.bounded,Y.bounded,hs,hf⟩
  exact ⟨allowed_switch _ _ _ _ hp hs' al, boosted_eq _ _ _ _ (hq.loc v w).toLaw
    (X.l_fit hq v w) (Y.l_fit hq v w) hp hs' al⟩

end Stair

/-! ## Uniqueness of connection -/

theorem Schedule.elementary (h : Schedule W N) : HasPrices W N := by
  intro r hr
  obtain ⟨q,p,l,k,_⟩ := h.prices r hr
  exact ⟨q,l,k⟩

theorem Schedule.gen_unique (h : Schedule W N)
    {x y z : library W} (hx : Good x) (hy : Good y) (hz : Good z)
    {f : Mor (x ⊗ₒ z) (y ⊗ₒ z)} {g g' : Mor x y}
    (h₁ : Feedback z f g) (h₂ : Feedback z f g') : g = g' := by
  have ha (a : Mor x y) (h : Feedback z f a) :
      Feedback (X := x.1) (Y := y.1) z.1 f a := by
    obtain ⟨m,p,q,h⟩ := h
    exact ⟨m.1,p,q,h⟩
  exact h.elementary.feedback_gen hx.1 hy.1 hz.1 (ha g h₁) (ha g' h₂)

/-! ## Elementary sum conventions -/

variable {C : Ac.{0}} {I : Type} [Finite I] {x : I → C}
  (P Q : BiproData x)

theorem carry_incl (i : I) :
    P.incl i ≫ₐ (carry P Q).hom = Q.incl i := by
  change _ ≫ₐ P.iso.hom ≫ₐ Q.iso.inv = _
  rw [← Mor.seq_assoc, P.incl_iso_hom, Q.incl_iso_inv]

theorem carry_self : (carry P P).hom = aid _ :=
  P.iso.hom_inv

/-- To take no shifts on a wire, in particular. -/
def solo (z : C) : BiproData (fun _ : Unit => z) where
  obj := z
  incl _ := aid z
  proj _ := aid z
  diag _ := Mor.aid_seq _
  off h := False.elim (h rfl)
  ext_out h := by simpa using h ()

omit [SlopeTensor R] in
theorem glass_solo (z : R.B) (F : Badge z) :
    glass (solo z) (fun _ => F) = F := by
  have e : (R.gen.map (aid z)).ScoreCost F F 0 := by
    rw [R.gen.map_aid]
    exact Mor.aid_scoreCost F
  exact (vitrage_unique (R.gen.mapBipro (solo z)) _ (U := F) (fun _ => e) (fun _ => e)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith
open scoped Ac

theorem lattice_cost {R : Arith} {v : R.Place} {x : R.Bundle} (L : v.Lat x) :
    ∃ a b, x.Budget L.form.rep (aid _) (v.twist a) ∧
      L.form.rep.Budget x (aid _) (v.twist b) := by
  obtain ⟨_,a,_,ha⟩ := L.near.symm
  obtain ⟨_,b,_,hb⟩ := L.near
  refine ⟨a,b,?_,?_⟩
  · erw [Bundle.budget_form_iff,Form.form_rep]
    exact (Form.le_iff _ _).mp ha
  · erw [Bundle.budget_form_iff,Form.form_rep]
    exact (Form.le_iff _ _).mp hb

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Probability.Langlands

private theorem cmp {x y : WithBot ℝ} (h : ∀ a : ℝ, y ≤ ↑a → x ≤ ↑a) : x ≤ y := by
  cases y
  · cases x
    · exact le_rfl
    · rename_i a
      obtain ⟨b,hb⟩ := exists_lt a
      exact False.elim (hb.not_ge (WithBot.coe_le_coe.mp (h b bot_le)))
  · exact h _ le_rfl

theorem thermal_support {μ : Measure ℝ} (h : Capped μ) :
    IsLUB (((↑) : ℝ → WithBot ℝ) '' μ.support) (thermal μ 0) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    refine cmp fun a ha => WithBot.coe_le_coe.mpr ?_
    by_contra! e
    exact Measure.subset_compl_support_of_isOpen isOpen_Ioi (h.thermal_zero_le.mp ha) e hx
  · intro y hy
    refine cmp fun a ha => h.thermal_zero_le.mpr ?_
    apply measure_mono_null _ Measure.measure_compl_support
    exact fun x hx hm => not_lt_of_ge
      (WithBot.coe_le_coe.mp ((hy (mem_image_of_mem _ hm)).trans ha)) hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

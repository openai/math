module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Terms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Ordinary price everywhere; subquadratic in range

`Highlight` is the in-range estimate; `Currency` combines it with the
ordinary and denominator bounds. They are well-behaved in the budget
and allow the sums and chains to build a plot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5

variable {I J : Type}

namespace Log.Budget

namespace Snug

variable {b c : Budget I} {f : I → ℝ}

lemma comp (h : b.Snug) (r : J → I) : (b.comp r).Snug :=
  Poly.comp h r

lemma poly_bd (h : b.Snug) (hf : Poly b.v f) : ∃ C, ∀ i, |f i| ≤ C := by
  obtain ⟨P,hP⟩ := Poly.trans h hf
  exact ⟨P |0|, hP⟩

lemma bounded (h : b.Snug) : ∃ C, ∀ i, |b.v i| ≤ C :=
  h.poly_bd (.refl _)

private lemma scale_lin {g : I → ℝ} (h : b.Snug)
    (hf : Poly b.v (fun i => f i / scale (g i))) : Lin (fun i => scale (g i)) f := by
  obtain ⟨C,hC⟩ := h.poly_bd hf
  refine ((Lin.refl _).const_mul C).of_le' fun i => ?_
  exact (div_le_iff₀ (scale_pos _)).mp (by
    simpa [abs_div, abs_of_pos (scale_pos _)] using hC i)

lemma mono (h : b.Snug) (le : c.Le b) : c.Snug :=
  Poly.trans h le.rel

lemma expLin (h : b.Snug) (hf : ScaledModerate b.v b.T f) : ExpLin b.u f :=
  b.scale_lin.trans (h.scale_lin hf)

lemma lin (h : b.Snug) : Lin (fun i => scale (b.T i)) b.u :=
  h.scale_lin Le.rfl.u_ratio

lemma comparable (h : b.Snug) (le : c.Le b) : Lin b.u c.u ∧ Lin c.u b.u :=
  ⟨b.scale_lin.trans (h.scale_lin le.u_ratio),
    c.scale_lin.trans <| (h.scale_lin le.scaleRatio').trans h.lin⟩

end Snug
end Log.Budget

namespace P5.Windfall

open _root_.CategoryTheory CategoryTheory

section

variable {C : Type*} [Category* C] [Preadditive C] [Price C]
variable {X Y Z : I → C} {F G : ∀ i, X i ⟶ Y i}

namespace Highlight

variable {b c : Budget I}

lemma of_subQ (h : SubQ b.u F) : Highlight b F :=
  fun _ r _ => h.reindex r

lemma subQ (h : Highlight b F) (hb : b.Snug) : SubQ b.u F :=
  h id hb

lemma reindex (h : Highlight b F) (r : J → I) :
    Highlight (b.comp r) (fun j => F (r j)) :=
  fun _ s => h (r ∘ s)

lemma mono (h : Highlight b F) (le : b.Le c) : Highlight c F := by
  intro _ r hr
  obtain ⟨h₁,h₂⟩ := hr.comparable (le.comp r)
  exact (h r (hr.mono (le.comp r))).rescale h₁ h₂

lemma congr (h : Highlight b F) (e : ∀ i, F i = G i) : Highlight b G :=
  funext e ▸ h

lemma comp {G : ∀ i, Y i ⟶ Z i} (h : Highlight b F) (k : Highlight b G) :
    Highlight b (fun i => F i ≫ G i) :=
  fun _ r hr => (h r hr).comp (k r hr)

lemma sub (h : Highlight b F) (k : Highlight b G) :
    Highlight b (fun i => F i - G i) :=
  fun _ r hr => (h r hr).sub (k r hr)

lemma sum {K : I → Type} [∀ i, Fintype (K i)] {F : ∀ i, K i → (X i ⟶ Y i)}
    (hc : ScaledModerate b.v b.T (fun i => Fintype.card (K i)))
    (h : Highlight (b.comp Sigma.fst) (fun p : Sigma K => F p.1 p.2)) :
    Highlight b (fun i => ∑ j, F i j) := by
  intro J r hr
  refine .sum (hr.expLin (hc.comp r)) ?_
  exact h (fun p : Σ j, K (r j) => ⟨r p.1,p.2⟩) (hr.comp Sigma.fst)

lemma chain {N : I → ℕ} {V : ∀ i, Fin (N i+1) → C}
    {f : ∀ i (j : Fin (N i)), V i (src j) ⟶ V i (tgt j)}
    (hn : Poly b.v (fun i => N i))
    (h : Highlight (b.comp Sigma.fst)
      (fun p : Σ i, Fin (N i) => f p.1 p.2)) :
    Highlight b (fun i => BSD.chain (f i)) := by
  intro J r hr
  have jn := hr.poly_bd (hn.comp r)
  refine Affordable.chain (f := fun j => f (r j)) ?_ ?_
  · exact h (fun p : Σ j, Fin (N (r j)) => ⟨r p.1,p.2⟩) (hr.comp Sigma.fst)
  · obtain ⟨c,hc⟩ := jn
    exact ⟨⌈c⌉₊, fun j => by
      exact_mod_cast ((le_abs_self _).trans (hc j)).trans (Nat.le_ceil c)⟩

end Highlight

end

open P3.Vol

universe u
variable {P : Probe.{u}} [P.Saturated]

section

variable {X Y Z : I → Lat P}

/-- Subquadratic price and ordinary arithmetic tameness.
Without cash, keep both price bounds but do not require denominator control. -/
structure Currency (cash : Bool) (b : Budget I) (F : ∀ i, X i ⟶ Y i) : Prop where
  ordinary : Ordinary b.u F
  highlight : Highlight b F
  denom : cash = true → Lat.DenomTame b.u F

namespace Currency

variable {cash : Bool} {b c : Budget I} {F G : ∀ i, X i ⟶ Y i}

lemma mono (h : Currency cash b F) (le : b.Le c) : Currency cash c F :=
  ⟨h.ordinary.mono le.size, h.highlight.mono le, fun hcash => (h.denom hcash).mono le.size⟩

lemma reindex (h : Currency cash b F) (r : J → I) :
    Currency cash (b.comp r) (fun j => F (r j)) :=
  ⟨h.ordinary.reindex r, h.highlight.reindex r, fun hcash => (h.denom hcash).reindex r⟩

lemma of_scaledTame (h : Lat.ScaledTame b F) : Currency cash b F := by
  refine ⟨?_, ?_, fun _ => h.denom⟩
  · exact (ordinary_iff_weight.mpr h.tame.weight)
  · intro J r hr
    exact (h.reindex r).weight.affordable (b.comp r).scale_lin hr.lin hr.bounded (.const ..)

lemma tame (h : Currency true b F) : Lat.Tame b.u F :=
  ⟨ordinary_iff_weight.mp h.ordinary, h.denom rfl⟩

lemma sub (h : Currency cash b F) (k : Currency cash b G) :
    Currency cash b (fun i => F i - G i) :=
  ⟨by simp only [sub_eq_add_neg]; exact h.ordinary.add k.ordinary.neg,
   h.highlight.sub k.highlight, fun c => (h.denom c).sub (k.denom c)⟩

lemma comp {G : ∀ i, Y i ⟶ Z i} (h : Currency cash b F) (k : Currency cash b G) :
    Currency cash b (fun i => F i ≫ G i) :=
  ⟨h.ordinary.comp k.ordinary, h.highlight.comp k.highlight, fun c => (h.denom c).comp (k.denom c)⟩

lemma sum {K : I → Type} [∀ i, Fintype (K i)] {F : ∀ i, K i → (X i ⟶ Y i)}
    (hc : ScaledModerate b.v b.T (fun i => Fintype.card (K i)))
    (h : Currency cash (b.comp Sigma.fst) (fun p : Sigma K => F p.1 p.2)) :
    Currency cash b (fun i => ∑ j, F i j) :=
  ⟨Ordinary.sum (b.moderate hc) h.ordinary, Highlight.sum hc h.highlight,
    fun c => .sum F (b.moderate hc) (h.denom c)⟩

lemma chain {N : I → ℕ} {V : ∀ i, Fin (N i+1) → Lat P}
    {f : ∀ i (j : Fin (N i)), V i (src j) ⟶ V i (tgt j)}
    (hn : Poly b.v (fun i => N i))
    (h : Currency cash (b.comp Sigma.fst)
      (fun p : Σ i, Fin (N i) => f p.1 p.2)) :
    Currency cash b (fun i => BSD.chain (f i)) :=
  ⟨Ordinary.chain h.ordinary (hn.mono b.v_lin.poly), Highlight.chain hn h.highlight,
    fun c => .chain (hn.mono b.v_lin.poly) (h.denom c)⟩

end Currency
end

/-- Subquadratic projective control uses a two-budget plot too,
replacing precision-polynomial linear costs by subquadratic in range.
As with the [two-parameter plots](P3/Vol/Lat/Plot.lean),
we can start from any ring action. -/
def mintPlot {R : Type*} [Ring R] {W : Lat P}
    (ρ : R →+* End W) (cash : Bool) : Plot R where
  Tame b x := Currency cash b (fun i => (ρ (x i)).coeHom)
  bit hx := Currency.of_scaledTame ((Lat.plotOf ρ).bit hx)
  sub hx hy := by simpa using hx.sub hy
  mul hx hy := by simpa [-End.mul_def] using hy.comp hx
  reindex r le hx := (hx.reindex r).mono le
  sum x hc hx := by
    simp only [map_sum, End.coeHom_sum]
    apply Currency.sum hc
    exact hx
  prod {I} {b} {n} x hn hx := by
    simp only [End.coeHom_map_prod_ofFn]
    apply Currency.chain (V := fun _ _ => W) hn
    exact hx.reindex (fun k : Σ i, Fin (n i) => ⟨k.1, k.2.rev⟩)

variable (R : P2.Realization) (cash : Bool)

theorem terms_iff_currency {I : Type} {b : Budget I} {x : I → Metal R} :
    Terms R cash b x ↔ Currency cash b (fun i => (R.W.act (ore R (x i))).coeHom) :=
  ⟨fun t => ⟨t.ordinary, t.highlight, t.denom⟩,
   fun h => ⟨h.ordinary, h.highlight, h.denom⟩⟩

end P5.Windfall
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

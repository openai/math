module

public import OAI.NumberTheory.Langlands.Calibration.Pool
import OAI.NumberTheory.Langlands.DelayedPrice.Delay
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Lit prices and admitted directions on delayed bounded ultraproducts

Use the pool transfer, indexing also by the fitting approximants.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open DG BUP _root_.CategoryTheory Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] (s : Series U C)
  (b : ∀ i, Price (C i).triCat → Prop)

abbrev Fit := Σ i, {P // b i P}

def prism : Filter (Fit b) where
  sets := {S | ∀ᶠ i in U.f, ∀ᶠ P in (s.d i).near, ∀ h, (⟨i,P,h⟩ : Fit b) ∈ S}
  univ_sets := .of_forall fun _ => .of_forall fun _ _ => trivial
  sets_of_superset := fun h a => h.mono fun _ u => u.mono fun _ x k => a (x k)
  inter_sets := fun u v => u.mp <| v.mono fun _ w x => (x.and w).mono fun _ a h =>
    ⟨a.1 h,a.2 h⟩

lemma event {p : Fit b → Prop} : (∀ᶠ j in prism s b, p j) ↔
    ∀ᶠ i in U.f, ∀ᶠ P in (s.d i).near, ∀ h, p ⟨i,P,h⟩ := .rfl

lemma proper (a : ∀ᶠ i in U.f, (s.d i).Approx (b i)) : (prism s b).NeBot := by
  refine (frequently_true_iff_neBot _).mp fun z => ?_
  obtain ⟨i,a,m⟩ := (a.and ((event ..).mp z)).exists
  exact (s.d i).frequently_near a (m.mono fun _ h k => h k trivial)


lemma cv {f : ∀ i, Price (C i).triCat → ℝ} {g : I → ℝ} {x : ℝ}
    (t : ∀ i, Tendsto (f i) (s.d i).near (𝓝 (g i))) (l : Tendsto g U.f (𝓝 x)) :
    Tendsto (fun j : Fit b => f j.1 j.2.1) (prism s b) (𝓝 x) := by
  refine tendsto_nhds.mpr fun S h m => ?_
  apply (event s b).mpr
  filter_upwards [l.eventually (h.mem_nhds m)] with i e
  exact ((t i).eventually (h.mem_nhds e)).mono fun _ p _ => p

variable {s} {K : BUP U C} [Stable K.pre] [U.CI] [BUP.Law]
  {A : Ac.{0}} [Tensor A]
  {S : ∀ i, ActionA (C i).triCat.ac A} {T : ActionA K.cat.triCat.ac A}
  (m : K.Matches s) (a : K.SeriesMove S T)

def prismPool (m : K.Matches s) (a : K.SeriesMove S T) :
    Pool (prism s b) (fun j => S j.1) (fun j => j.2.1) T m.fare where
  B := K.pre.triCat
  R := a.pre
  f j := (K.eval j.1).h
  e j := (K.eval j.1).exact
  slip j := a.eval j.1
  g := K.q.h
  d := K.q.exact
  move := a.quot
  frac := ⟨_, m.valid.verdier.toFractions⟩
  mass X := cv s b (f := fun i P => P.mass (X.1 i)) (g := fun i => (s.d i).mass (X.1 i))
    (fun i => (s.d i).tendsto_mass (X.1 i)) (m.stamp X).tendsto_mass
  r p X := cv s b (f := fun i P => P.r p (X.1 i)) (g := fun i => (s.d i).r p (X.1 i))
    (fun i => (s.d i).tendsto_r p (X.1 i)) ((m.stamp X).tendsto_r p)
  band X := by
    obtain ⟨x,y,h⟩ := (m.bulk.mp X.2).band
    obtain ⟨k,b⟩ := s.bddK
    refine ⟨x-k,y+k,(event ..).mpr ?_⟩
    filter_upwards [h,b] with i p u
    exact (s.d i).eventually_fits.mono fun P e _ =>
      ⟨P.high_mono (e.disp.high p.1) (by linarith),
        P.low_mono (e.disp.low p.2) (by linarith)⟩

variable [Abel A] [Measured A] [TensorMeasured A] [Law.Calc] [Law.EnvelopeAPI]
include a

public lemma Lit.delayed (h : ∀ᶠ i in U.f, (s.d i).Approx (Lit (S i))) :
    Lit T m.fare :=
  haveI := proper _ _ h
  (prismPool (fun i => Lit (S i)) m a).lit fun j => j.2.2

public lemma Color.delayed {x : ∀ i, (C i).triCat → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ᶠ i in U.f, (s.d i).Approx (fun P => Color (S i) P (5/8) k (x i)))
    {y : K.cat.triCat → ℝ} (iso : ∀ ⦃u v⦄, (u ≅ v) → y u = y v)
    (t : ∀ X, Tendsto (fun i => x i (X.1 i)) U.f (𝓝 (y (K.ob X)))) :
    Color T m.fare (3/4) k y :=
  haveI := proper _ _ h
  (prismPool (fun i P => Color (S i) P (5/8) k (x i)) m a).color (fun j => j.2.2) hk iso fun X =>
    cv _ _ (f := fun i _ => x i (X.1 i)) (fun _ => tendsto_const_nhds) (t X)

public lemma dir_delayed {x : ∀ i, (C i).triCat → ℝ} {k : ℝ}
    (h : ∀ᶠ i in U.f, (s.d i).Approx (fun P => Dyed (S i) P ∧ x i ∈ dir (S i) P))
    (b : ∀ᶠ i in U.f, ∀ X, |x i X| ≤ k * (s.d i).mass X)
    {y : K.cat.triCat → ℝ} (iso : ∀ ⦃u v⦄, (u ≅ v) → y u = y v)
    (t : ∀ X, Tendsto (fun i => x i (X.1 i)) U.f (𝓝 (y (K.ob X)))) :
    y ∈ dir T m.fare := by
  have p : 0 < max k 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine (Color.delayed m a (k := 200 * max k 1) (by positivity) ?_ iso t).mem_dir le_rfl
  filter_upwards [h,b] with i h b
  intro W f ε e
  obtain ⟨P,⟨d,l⟩,g,u⟩ := h W f e
  exact ⟨P, d l (fun X => (b X).trans (mul_le_mul (le_max_left ..)
    (g.mass X) ((s.d i).mass_nonneg _) p.le)) p, g, u⟩

public lemma Admits.delayed {z : ∀ i, (C i).triCat → ℂ} {k : ℝ}
    (h : ∀ᶠ i in U.f, (s.d i).Approx (fun P => Dyed (S i) P ∧ Admits (S i) P (z i)))
    (b : ∀ᶠ i in U.f, ∀ X, ‖z i X‖ ≤ k * (s.d i).mass X)
    {y : K.cat.triCat → ℂ} (iso : ∀ ⦃u v⦄, (u ≅ v) → y u = y v)
    (t : ∀ X, Tendsto (fun i => z i (X.1 i)) U.f (𝓝 (y (K.ob X)))) :
    Admits T m.fare y := by
  refine ⟨dir_delayed m a (k := k) (x := fun i X => (z i X).re) ?_ ?_
      (fun _ _ e => congrArg Complex.re (iso e))
      (fun X => (Complex.continuous_re.tendsto _).comp (t X)),
    dir_delayed m a (k := k) (x := fun i X => (z i X).im) ?_ ?_
      (fun _ _ e => congrArg Complex.im (iso e))
      (fun X => (Complex.continuous_im.tendsto _).comp (t X))⟩
  · exact h.mono fun i h W f _ e => (h W f e).imp fun _ g => ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  · exact b.mono fun i b X => (Complex.abs_re_le_norm _).trans (b X)
  · exact h.mono fun i h W f _ e => (h W f e).imp fun _ g => ⟨⟨g.1.1,g.1.2.2⟩,g.2⟩
  · exact b.mono fun i b X => (Complex.abs_im_le_norm _).trans (b X)

end OAI.NumberTheory.Langlands.Calibration

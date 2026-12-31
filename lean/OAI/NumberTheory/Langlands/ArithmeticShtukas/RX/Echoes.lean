module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Menu
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Hot response over a month.
`Echoes` sums up the two tests (month-variable gains and
EP seal), and is stable under angle refinements. For any *fixed*
legacy cut we separately quote a possibly larger source, also stably.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open Filter Topology WireSys Diagonal

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {J : ChartBook S} {M : PackOn J K}
variable {P H : WireSys K} {A B : Stock K.op S}
variable {g : Console M.op P.op A}

namespace Test
variable {D : Desk M} (t : Test g D) (s : Seal P A D)
variable {X : K} (x y : A.sys.pred X.op)

/-- Loss in gap test on two inputs. -/
def loss := dist x y - dist (t.hot x) (t.hot y)

/-- Seal test. -/
def mismatch := dist (t.hot x) (t.link (s.hot x))

end Test

variable {I Θ : Type} (U : UFrame I) {D : I → Desk M}
  (age : I → Θ)
  {L : WireSys K.op} (inc : L.Emb A.sys)
  (s : ∀ i, Seal P A (D i)) (m : ∀ i, Menu g (D i))

/-- Month-variable Legacy hotline. -/
structure Echoes : Prop where
  loss (b : ∀ i, (m i).Arm) {X : K} (x y : Θ → L.pred X.op) :
    Tendsto (fun i => ((m i).test (b i)).loss (inc (x (age i))) (inc (y (age i))))
      U.f (𝓝 0)
  ep (b : ∀ i, (m i).Arm) (hb : ∀ i, (m i).ep (b i))
    {X : K} (x : Θ → L.pred X.op) :
    Tendsto (fun i => ((m i).test (b i)).mismatch (s i) (inc (x (age i))))
      U.f (𝓝 0)

variable {U age inc s m}

theorem Encore.echoes
    (r : Console M.op H.op B)
    {add : H.Emb P} (send : B.sys.Emb A.sys)
    (map : ∀ i {X : K} (x : H.pred (M.bat i ⊗ₒ X)),
      send (shut r i x) = shut g i (add x))
    (hc : Carries U g add s)
    (h : Encore U add s m)
    (θ : Θ) (he : ∀ᶠ i in U.f, age i = θ) :
    Echoes U age send s m where
  loss b X x y := by
    obtain ⟨i, ⟨p,hp⟩, q,hq⟩ :=
      ((eventually_shut r (x θ)).and (eventually_shut r (y θ))).exists
    have t := tendsto_const_nhds.sub (Gain.hot (h.gain b) i p q)
      (a := dist (shut g i (add p)) (shut g i (add q)))
    rw [sub_self] at t
    refine t.congr' ?_
    filter_upwards [he] with j hj
    rw [hj, ← hp, ← hq, map, map]
    rfl
  ep b hb X x := by
    obtain ⟨i,p,hp⟩ := (eventually_shut r (x θ)).exists
    refine ((h.hear b hb p).hot hc (j := i)).congr' ?_
    filter_upwards [he] with j hj
    rw [hj, ← hp, map]
    rfl

variable {I' : Type} {V : UFrame I'} {f : I' → I}

theorem Echoes.combine {pieces : I' → UFrame I}
    (hjoin : ∀ p : I → Prop,
      (∀ᶠ j in V.f, ∀ᶠ i in (pieces j).f, p i) → ∀ᶠ i in U.f, p i)
    (h : ∀ᶠ j in V.f, Echoes (pieces j) age inc s m) :
    Echoes U age inc s m where
  loss b _ x y _ ht :=
    hjoin _ (h.mono fun _ hj => hj.loss b x y ht)
  ep b hb _ x _ ht :=
    hjoin _ (h.mono fun _ hj => hj.ep b hb x ht)

theorem Echoes.comp (h : Echoes U age inc s m) (hf : Tendsto f V.f U.f) :
    Echoes V (age ∘ f) inc (fun j => s (f j)) (fun j => m (f j)) where
  loss b _ x y :=
    uniform_comp (f := fun i z => ((m i).test z).loss (inc (x (age i))) (inc (y (age i))))
      (fun c => h.loss c x y) hf b
  ep b hb _ x :=
    uniform_comp (f := fun i (z : Subtype (m i).ep) =>
        ((m i).test z).mismatch (s i) (inc (x (age i))))
      (fun c => h.ep _ (fun i => (c i).2) x) hf
      (fun j => ⟨b j,hb j⟩)

theorem QuoteOK.comp {p : P.Spec P} (h : QuoteOK U m p) (hf : Tendsto f V.f U.f) :
    QuoteOK V (fun j => m (f j)) p where
  quotes b _ x :=
    uniform_comp (f := fun i z =>
        let n := ((m i).test z).note
        dist (n.sp x) (n.sp (p.sp x)))
      (fun c => h.quotes c x) hf b

theorem QuoteOK.hot {p : P.Spec P} (t : A.sys.Spec A.sys)
    (map : ∀ i {X : K} (x : P.pred (M.bat i ⊗ₒ X)),
      t.sp (shut g i x) = shut g i (p.sp x))
    (h : QuoteOK U m p)
    (b : ∀ i, (m i).Arm) {X : K} (x : A.sys.pred X.op) :
    Tendsto (fun i =>
      let u := (m i).test (b i)
      dist (u.hot x) (u.hot (t.sp x))) U.f (𝓝 0) := by
  obtain ⟨j, y, rfl⟩ := (eventually_shut g x).exists
  simp only [map]
  exact (h.quotes b y).hot

/-- Gains preserved upon assigning a month-variable test pair, if
the distances themselves converge. -/
theorem Echoes.dist (h : Echoes U age inc s m)
    (b : ∀ i, (m i).Arm)
    {X : K} (x y : Θ → L.pred X.op)
    {c : ℝ} (hc : Tendsto (fun i => dist (x (age i)) (y (age i))) U.f (𝓝 c)) :
    Tendsto (fun i =>
      let test := (m i).test (b i)
      dist (test.hot (inc (x (age i)))) (test.hot (inc (y (age i)))))
      U.f (𝓝 c) := by
  simpa [Test.loss] using hc.sub (h.loss b x y)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

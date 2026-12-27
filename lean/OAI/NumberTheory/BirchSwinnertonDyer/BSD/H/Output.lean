module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Instance

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# BN output API

`z.alg F c`, `z.eval F c`, `z.mic F c s`, `z.probe w b`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

open MeasureTheory
open scoped RealInnerProductSpace

variable {ι κ K D L M : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]

/-- The factor for probing a word at a threshold. Center this with `Reel.attach`
at a symbol of a context. -/
def wordProbe (w : TestWord K D) (b : ℝ) (t : Temp) : Factor Point K D :=
  (bandKit K).val.probe w b t

lemma wordProbe_interp (w : TestWord K D) (t : Temp) {r b₁ b₂ b : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (e : b = (1-r)*b₁ + r*b₂) :
    Factor.Interp r (wordProbe w b₁ t) (wordProbe w b₂ t) (wordProbe w b t) :=
  (bandKit K).property.interp w t hr e

namespace Zoom

def probe (z : Zoom ι) (w : TestWord K D) (b : ℝ) : Reel ι K D :=
  fun i ↦ wordProbe w b (z.t i)

@[simp] lemma probe_apply (z : Zoom ι) (w : TestWord K D) (b : ℝ) (i : ι) :
    z.probe w b i = wordProbe w b (z.t i) := rfl

lemma Interp.probe (z : Zoom ι) (w : TestWord K D) {r b₁ b₂ b : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (e : b = (1-r)*b₁ + r*b₂) :
    z.Interp r (z.probe w b₁) (z.probe w b₂) (z.probe w b) :=
  .of_forall fun _ ↦ wordProbe_interp w _ hr e

variable [Finite L] [Nonempty L]

/-- The algebra attached to a (live) context and choice of centers. -/
def alg (z : Zoom ι) (F : Reel ι K L) (c : ι → Base) : BandAlg K :=
  (bandKit K).val.alg z F c

/-- A contractive evaluation with spectral guarantees for held symbols. -/
def eval (z : Zoom ι) (F : Reel ι K L) (c : ι → Base) : Listener L (z.alg F c) :=
  (bandKit K).val.eval z F c

/-- Listen to a (held) symbol. -/
def mic (z : Zoom ι) (F : Reel ι K L) (c : ι → Base) (s : L → D) :
    Listener D (z.alg F c) :=
  (z.eval F c).comp s

@[simp] lemma mic_id (z : Zoom ι) (F : Reel ι K L) (c) :
    z.mic F c id = z.eval F c := rfl

-- Not simp: avoid conflicting with Listener.comp_apply
lemma eval_comp (z : Zoom ι) (F : Reel ι K L) (c) (s : L → D) :
    (z.eval F c).comp s = z.mic F c s := rfl

@[simp] lemma mic_apply (z : Zoom ι) (F : Reel ι K L) (c) (s : L → D) (f) :
    z.mic F c s f = z.eval F c (fun l ↦ f (s l)) := rfl

@[simp] lemma mic_comp (z : Zoom ι) (F : Reel ι K L) (c)
    (s : L → D) (u : D → M) :
    (z.mic F c s).comp u = z.mic F c (fun l ↦ u (s l)) := rfl

variable {z : Zoom ι} {F : Reel ι K L} {c : ι → Base} {s : L → D}

lemma Live.displaced {x : L → K} {P : Page}
    {d : ι → Plane} {b b' : ℝ} {U : Cell}
    (v : z.Live F) (h : z.Holds F (locs c) x)
    (k : z.Holds F (fun i ↦ P.place (d i + (c i).plane)) x)
    (deep : ∀ l, Deep b (x l))
    (bound : ∀ᶠ i in z.ul, ∀ q ∈ U, b' ≤ b + ⟪d i,q⟫) :
    Deep b' ((z.alg F c).pr.proj P U (z.eval F c x)) :=
  (bandKit K).property.displaced v h k deep bound

lemma Live.displaced_base {x : L → K} (v : z.Live F) (P : Page)
    {d : ι → Base} {b b' : ℝ} {U : Cell}
    (h : z.Holds F (locs c) x)
    (k : z.Holds F (locs (c+d)) x)
    (deep : ∀ l, Deep b (x l))
    (bound : ∀ᶠ i in z.ul, ∀ q ∈ U, b' ≤ b + ⟪Base.plane (d i),q⟫) :
    Deep b' ((z.alg F c).pr.proj P U (z.eval F c x)) := by
  apply v.displaced (d := fun i ↦ Base.plane (d i)) h _ deep bound
  apply k.congr (by rfl)
  filter_upwards with i
  rw [add_comm (Base.plane _), ← map_add]
  exact (P.place_ofBase _).symm

lemma Live.shuttle {c' : ι → Base} {d : Base}
    (v : z.Live F) (e : ∀ᶠ i in z.ul, c' i = c i + d) :
    ∃ s : Shuttle (z.alg F c) (z.alg F c'),
      ∀ {x : L → K} (_ : z.Holds F (locs c) x) (_ : z.Holds F (locs c') x)
        (P : Page) {U : Cell} {h : ℝ} (_ : ∀ q ∈ U, ⟪Base.plane d,q⟫ ≤ h),
        s.Rel h
          ((z.alg F c).pr.proj P U (z.eval F c x))
          ((z.alg F c').pr.proj P U (z.eval F c' x)) :=
  (bandKit K).property.transport v e

lemma Live.force_probe {w : TestWord K D} {b : ℝ}
    (v : z.Live F) (h : z.Holds F (locs c) s)
    (dvd : ∀ᶠ i in z.ul, Reel.attach c s (z.probe w b) i ∣ F i) :
    Deep b ((z.mic F c s).hear w) :=
  (bandKit K).property.force v h dvd

end Zoom

lemma ClosedTest.standards {T : MicTest K D} (h : ClosedTest T) :
    ∃ S : Set (Standard K D),
      ∀ {ι L : Type} [Finite L] [Nonempty L]
        {z : Zoom ι} {F : Reel ι K L} {c} {s : L → D},
        z.Live F → z.Holds F (locs c) s →
        (T (z.mic F c s) ↔ ∀ p ∈ S, ∀ᶠ i in z.ul, p.accepts (z.t i) (F i) (c i) s) :=
  (bandKit K).val.closed_by_standards (bandKit K).property.atom h

namespace Standard

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma transport {p : Standard K D} {t : Temp} {F : Factor Point K L}
    {G : Factor Point K M} {c c' : Base} {s : L → D} {s' : M → D}
    (h : p.accepts t F c s)
    (r : ∃ f : M → L, s' = s ∘ f ∧
      Factor.map (Space.map (· + (c' - c))) (Factor.pull f F) ∣ G) :
    p.accepts t G c' s' := by
  obtain ⟨f,rfl,d⟩ := r
  simpa using p.dvd (p.shift (p.pull h f) (c' - c)) d

end Standard

namespace Zoom

variable [Finite L] [Nonempty L] [Finite M] [Nonempty M]
  {z : Zoom ι} {w : Zoom κ} {F : Reel ι K L} {c : ι → Base}
  {s : L → D} {s' : M → D}

/-- Closed tests transport to any enlargement, including simultaneous index,
ambient labels and center translation changes. -/
lemma Live.refines {r : κ → ι} {G : Reel κ K M} {c' : κ → Base}
    (v : z.Live F) (v' : w.Live G) (h : z.Holds F (locs c) s)
    (hr : Tendsto r w.ul z.ul)
    (t : ∀ᶠ j in w.ul, z.t (r j) = w.t j)
    (e : ∀ᶠ j in w.ul, ∃ f : M → L, s' = s ∘ f ∧
      Factor.map (Space.map (· + (c' j - c (r j)))) (Factor.pull f (F (r j))) ∣ G j) :
    (w.mic G c' s').Refines (z.mic F c s) := by
  have k : w.Holds G (locs c') s' := by
    filter_upwards [hr.eventually h, e] with j holds eq
    obtain ⟨f,rfl,d⟩ := eq
    have k := ((holds.pull f).map _).dvd d
    change (G j).Holds ((c (r j)) + (c' j - c (r j))).place (s ∘ f) at k
    simpa using k
  intro u b d
  obtain ⟨S,test⟩ := (ClosedTest.hear u b).standards
  refine (test v' k).mpr (fun p hp ↦ ?_)
  filter_upwards [hr.eventually ((test v h).mp d p hp), t, e] with j a ht he
  rw [← ht]
  exact Standard.transport a he

lemma Live.refines_reindex {r : κ → ι} {G : Reel κ K L}
    (v : z.Live F) (v' : w.Live G) (h : z.Holds F (locs c) s)
    (hr : Tendsto r w.ul z.ul)
    (t : ∀ᶠ j in w.ul, z.t (r j) = w.t j)
    (d : ∀ᶠ j in w.ul, F (r j) ∣ G j) :
    (w.mic G (c ∘ r) s).Refines (z.mic F c s) := by
  refine v.refines v' h hr t ?_
  filter_upwards [d] with j dvd
  refine ⟨id,rfl,?_⟩
  simpa [show (Space.map (fun x ↦ x) : Point → Point) = id from rfl] using dvd

lemma Live.refines_dvd {G : Reel ι K L}
    (v : z.Live F) (v' : z.Live G) (h : z.Holds F (locs c) s)
    (d : ∀ᶠ i in z.ul, F i ∣ G i) :
    (z.mic G c s).Refines (z.mic F c s) :=
  v.refines_reindex v' h tendsto_id (.of_forall fun _ ↦ rfl) d

lemma Live.refines_attach {G : Reel ι K M}
    (v : z.Live F) (v' : z.Live G) (h : z.Holds F (locs c) s)
    {d : ι → Base} {f : M → L}
    (dvd : ∀ᶠ i in z.ul, Reel.attach d f F i ∣ G i) :
    (z.mic G (c+d) (s ∘ f)).Refines (z.mic F c s) := by
  refine v.refines v' h tendsto_id (.of_forall fun _ ↦ rfl) ?_
  filter_upwards [dvd] with i e
  exact ⟨f,rfl,by simpa using e⟩

lemma Live.refines_pull {G : Reel ι K M}
    (v : z.Live F) (v' : z.Live G) (h : z.Holds F (locs c) s) {f : M → L}
    (dvd : ∀ᶠ i in z.ul, Reel.pull f F i ∣ G i) :
    (z.mic G c (s ∘ f)).Refines (z.mic F c s) := by
  have t := v.refines_attach v' h (d := 0) (f := f) (by rw [Reel.attach_zero]; exact dvd)
  rw [add_zero] at t
  exact t

end Zoom

lemma ClosedTest.product {T : MicTest K D} [Finite L] [Nonempty L] {s : L → D}
    {z : Zoom ι} {u : Ultrafilter κ} {F : κ → Reel ι K L} {c : κ → ι → Base}
    (test : ClosedTest T)
    (eventual : ∀ᶠ j in (u : Filter κ), z.Live (F j) ∧ z.Holds (F j) (locs (c j)) s ∧
      T (z.mic (F j) (c j) s)) :
    T ((z.product u).mic (fun p ↦ F p.1 p.2) (fun p ↦ c p.1 p.2) s) := by
  obtain ⟨_,t⟩ := test.standards
  have h : (z.product u).Holds (fun p ↦ F p.1 p.2) (locs (fun p ↦ c p.1 p.2)) s :=
    Zoom.eventually_product.mpr (eventual.mono fun _ e ↦ e.2.1)
  have v : (z.product u).Live (fun p ↦ F p.1 p.2) :=
    Zoom.eventually_product.mpr (eventual.mono fun _ e ↦ e.1)
  exact (t v h).mpr fun p hp ↦ Zoom.eventually_product.mpr
    (eventual.mono fun _ e ↦ (t e.1 e.2.1).mp e.2.2 p hp)

lemma Cell.Lam_finite {V : Cell} (h : 0 ∉ V) : Lam (V : Set Plane) < ⊤ :=
  BSD.H.Lam_finite (Cell.eventually_notMem h)

namespace Lens

variable [Finite L] [Nonempty L] {l : Lens ι K} {F : Reel ι K L}
  {c : ι → Base} {s : L → D} {w : TestWord K D} {b a : ℝ} {P : Page} {V : Cell}

lemma Good.probe_fee
    (hF : l.Good F) (h : l.Holds F (locs c) s)
    (hv : 0 ∉ V)
    {g : Plane → ℝ} (hg : Integrable g Lam)
    (bound : ∀ᵐ q ∂Lam, 0 ≤ g q ∧
      (q ∈ V → (l.alg F c).DeepAt P q (b - g q) ((l.mic F c s).hear w))) :
    l.Range F (Reel.attach c s (l.probe (.proj P V w) b)) 0 (∫ q, g q ∂Lam) :=
  (bandKit K).property.fee hF h hv hg bound

lemma Good.probe
    (hF : l.Good F) (h : l.Holds F (locs c) s)
    (hv : 0 ∉ V)
    (lo : Deep a ((l.mic F c s).hear (.proj P V w))) (b : ℝ) :
    l.Range F (Reel.attach c s (l.probe (.proj P V w) b)) 0
      (Lam.real (V : Set Plane) * max (b-a) 0) := by
  classical
  let g := (V : Set Plane).indicator (fun _ ↦ max (b-a) 0)
  have i : Integrable g Lam :=
    (integrable_indicator_iff V.measurableSet).mpr
      (integrableOn_const (Cell.Lam_finite hv).ne)
  have e : (∫ q, g q ∂Lam) = Lam.real (V : Set Plane) * max (b-a) 0 := by
    simp [g, integral_indicator V.measurableSet]
  rw [← e]
  refine hF.probe_fee h hv i (.of_forall fun q ↦ ⟨?_, fun m ↦ .of m ?_⟩)
  · exact Set.indicator_nonneg (fun _ _ ↦ le_max_right ..) _
  · apply lo.mono
    rw [show g q = max (b-a) 0 from Set.indicator_of_mem m _]
    linarith [le_max_left (b-a) 0]

lemma Good.probe_free
    (hF : l.Good F) (h : l.Holds F (locs c) s)
    (hv : 0 ∉ V)
    (lo : Deep b ((l.mic F c s).hear (.proj P V w))) :
    l.Range F (Reel.attach c s (l.probe (.proj P V w) b)) 0 0 := by
  simpa using hF.probe h hv lo b

end Lens

/-- Uniform bounded cost of a probe, when the alphabet is finite. -/
lemma probe_bounded [Finite D] (P : Page) {V : Cell} (hv : 0 ∉ V)
    (w : TestWord K D) (b : ℝ) :
    ∃ C : ℝ, ∀ {ι L : Type} [Finite L] [Nonempty L] {l : Lens ι K}
      {F : Reel ι K L} {c} {s : L → D},
      l.Good F → l.Holds F (locs c) s →
      l.Range F (Reel.attach c s (l.probe (.proj P V w) b)) 0 C := by
  obtain ⟨a,lo⟩ := Listener.exists_lower (.proj P V w)
  use Lam.real (V : Set Plane) * max (b-a) 0
  intro _ _ _ _ _ _ _ _ hf h
  exact hf.probe h hv (lo _) b

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer

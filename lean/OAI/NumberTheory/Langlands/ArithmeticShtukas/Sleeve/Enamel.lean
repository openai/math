module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Dispatch.Deliver
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Marked.Etching
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh.Catcher

/-! Panel facets. Depth-uniform braking is tested in full. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

abbrev line (A : ι → Cloud) (i) := (A i).center

namespace Dispatch

open Filter Topology

variable {x y : Auric K S A U} {X : x.Inertial} {Y : y.Inertial} {w : Width} {t : ℚ}

def Stop (p : Dispatch (X.davit w) (Y.davit w) t) (s : ℚ) (R : (U.brew (line A)).N) : Prop :=
  ∀ a, x.Post s a → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d : Width in comap Subtype.val (𝓝 0), d ≤ w →
    ∀ v, ((X.davit w).enter.obj v ≅ x.widen w d a) →
    ∀ e (h : e ≤ w), p.Covers (ε * d.val) (tip U (line A) w h R) v

variable {p : Dispatch (X.davit w) (Y.davit w) t} {μ : Mesh}

theorem Ride.teeth {s : ℚ} {R} (r : p.Ride) (stop : p.Stop s R)
    (thin : μ.Thin) (l : ℕ) {u} (mark : X.Marked μ s u) :
    r.winch.Finishes μ (μ.pin U (line A) w l R) u := by
  apply r.finishes
  intro ε h
  filter_upwards [mark.closing thin
    (fun v z => ∀ e (h : e ≤ w), p.Covers z (tip U (line A) w h R) v) stop ε h] with j brake
  exact brake _ (μ.stop w l j)

end Dispatch

variable [U.CI]

namespace Auric.Inertial

open DG UpperHalfPlane

variable {x : Auric K S A U} {X : x.Inertial} {w : Width}

/-- The readout panel admits catches. -/
structure Matte (Γ : (X.davit w).Act ⥤ (Eff U (line A) w).Obj) : Prop where
  layer (l : ℕ) : ∃ k : ℕ, ∃ c : ℝ, ∀ d v, (X.davit w).loom.Tight d l v →
    Cool U (line A) w c ((cmp U (line A) w).obj (Γ.obj v)) ∧
    Hot U (line A) w (k * (d:ℝ)) ((cmp U (line A) w).obj (Γ.obj v))
  wide {d : Width} (h : d < w) (v u) :
    ((X.davit w).enter.obj v ≅ (x.tack d w).obj ((X.davit d).enter.obj u)) →
    (effWide U (line A) h.le).h.essImage (Γ.obj v)

/-- The attachment panel preserves etchings and tightness. -/
structure Gloss (L : (Eff U (line A) w).Obj ⥤ (X.davit w).Act) (t : ℚ) : Prop where
  layer (R) (r : ℝ) : ∃ l, ∀ d e : Width, d.val ≤ r * e.val → ∀ h : d ≤ w,
    (X.davit w).loom.Tight e l (L.obj (tip U (line A) w h R))
  narrow : SendsNarrow (effPrice U (line A) w) ((X.davit w).P I) L (1/128)
  fixed (R) : ∃ a, x.Post t a ∧ ∀ d (h : d ≤ w),
    Nonempty ((X.davit w).enter.obj (L.obj (tip U (line A) w h R)) ≅ x.widen w d a)

end Auric.Inertial

namespace Dispatch

open Filter Auric.Inertial

variable {x y : Auric K S A U} {X : x.Inertial} {Y : y.Inertial} {w : Width} {t : ℚ}

structure Enamel (p : Dispatch (X.davit w) (Y.davit w) t) (s : ℚ) : Prop where
  matte : Matte (X := X) (w := w) (p.readX t)
  gloss : Gloss (X := Y) (w := w) p.L t
  stop (b : ℝ) : ∃ R, b ≤ (U.brew (line A)).W.rank R ∧ p.Stop s R

variable {p : Dispatch (X.davit w) (Y.davit w) t} {μ : Mesh} {s : ℚ}
  {Z : Davit} {θ : Z.Act ⥤ (X.davit w).Act}

theorem Ride.panels (r : p.Ride) (e : p.Enamel s)
    (thin : μ.Thin) (boost : X.Boosted θ) (k : ℕ) :
    ∃ P, r.winch.Serves μ k θ P ∧
      Y.Marked μ t (r.winch.cell P) ∧
      ∀ u, X.Marked μ s u → r.winch.Finishes μ P u := by
  obtain ⟨d, gap, wide⟩ := boost.wide
  obtain ⟨l, b, play⟩ := Mesh.catch_pin (U := U) (P := line A) thin gap
    (fun u => (p.readX t).obj (θ.obj u))
    (fun depth => Z.loom.Tight depth k)
    (by intro u; obtain ⟨v,⟨i⟩⟩ := wide u; exact e.matte.wide gap _ _ i) (by
      obtain ⟨n, pass⟩ := boost.passes k
      obtain ⟨m, c, ok⟩ := e.matte.layer n
      exact ⟨m,c, fun _ _ h => ok _ _ (pass h)⟩)
  obtain ⟨R, rank, stop⟩ := e.stop b
  obtain ⟨proto, cover⟩ := play R rank
  refine ⟨μ.pin U (line A) w l R, ?_, ?_, fun u => r.teeth stop thin l⟩
  · exact {
      spread := boost.spread
      proto := proto
      tight := μ.tight_pin U (line A) w l R p.L.obj (e.gloss.layer R)
      narrow := e.gloss.narrow
      cover := cover
    }
  · obtain ⟨a, post, iso⟩ := e.gloss.fixed R
    refine ⟨a, post, l + 1, by positivity, ?_⟩
    filter_upwards [thin.eventually w l 1 one_pos] with j h
    exact ⟨_, μ.stop w l j, h.2, iso _ (μ.stop w l j)⟩

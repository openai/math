module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-! Reindexing and external products for Archimedean categories. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Control

/-- A class testing definitional reduction of `strict`. -/
class BoolTrue (b : Bool) : Prop where
  isTrue : b = true

instance : BoolTrue true := ⟨rfl⟩

instance (priority := 10) {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]
    (C : Control R) [h : BoolTrue C.strict] : C.Exact where
  zero_of_small := C.zero_of_strict h.isTrue

end BSD.Log.Control

namespace BSD.P3.Vol
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {W : C}
variable {I J : Type*} {m n : I → Log.Shape}
variable {u u' T T' w : I → ℝ}

theorem ScaledMSize.rescale (h : ScaledMSize u T m) (hu : Poly u' u)
    (hT : Poly u' (fun i => scale (T i) / scale (T' i))) :
    ScaledMSize u' T' m := by
  apply ((hu.trans h).mul hT).of_le
  intro i
  rw [← mul_div_assoc, div_mul_cancel₀ _ (scale_pos _).ne']

theorem ScaledMWeight.rescale {a : MF (fun _ => End W) m n}
    (h : ScaledMWeight u T w a) (hu : Poly u' u)
    (hf : Poly u' (fun i => scale (T' i) / scale (T i)))
    (hb : Poly u' (fun i => scale (T i) / scale (T' i))) :
    ScaledMWeight u' T' w a :=
  ScaledWeight.rescale h (hu.comp Sigma.fst) (hf.comp Sigma.fst) (hb.comp Sigma.fst)

namespace Arch
variable (A : Arch W I)

/-- Reindexing by precomposition. Use `(A.rePull f).functor` for the functor. -/
theorem rePull (f : J → I) : Reindex A.ctrl f (A.pull f).ctrl := by
  have good {m n} {a : MF (fun _ => End W) m n} (h : A.Good a) :
      (A.pull f).Good (a.pull f) :=
    ⟨h.row.pull f, h.col.pull f, fun j => h.mem (f j), h.wt.pull f⟩
  refine ⟨good, fun h => ⟨good h.good, h.wt.pull f, fun hs => ?_⟩⟩
  rw [h.zero hs]
  rfl

/-- Change parameters and enlarge support. If `A` is exact, no
condition on the precision of `B` is needed. -/
theorem weakenScaled (B : Arch W I)
    (hu : Poly B.u A.u)
    (hf : Poly B.u (fun i => scale (B.T i) / scale (A.T i)))
    (hb : Poly B.u (fun i => scale (A.T i) / scale (B.T i)))
    (hS : ∀ i, A.S i ≤ B.S i)
    (hp : A.strict = false → B.strict = false ∧
      ∃ p, Poly B.u p ∧ ∀ i, B.prec i ≤ A.prec i + scale (B.T i) * p i) :
    Reindex A.ctrl (fun i => i) B.ctrl := by
  have good {m n} {a : MF (fun _ => End W) m n} (h : A.Good a) : B.Good a :=
    ⟨h.row.rescale hu hb, h.col.rescale hu hb,
     fun i x y => hS i (h.mem i x y), h.wt.rescale hu hf hb⟩
  refine ⟨good, ?_⟩
  intro m n a h
  change B.Small a
  cases hs : A.strict with
  | true =>
    exact ⟨good h.good, by rw [h.zero hs]; exact .zero, fun _ => h.zero hs⟩
  | false =>
    obtain ⟨hs', p, hp', hp''⟩ := hp hs
    refine ⟨good h.good, ?_, fun hf => by simp [hs'] at hf⟩
    apply ScaledWeight.of_le_scaled (h.wt.rescale hu hf hb) (hp'.comp Sigma.fst)
    rintro ⟨i,xy⟩
    dsimp only
    linarith [hp'' i]

/-- Simpler weakening with unchanged scale. -/
theorem weaken (B : Arch W I)
    (hu : Poly B.u A.u)
    (hS : ∀ i, A.S i ≤ B.S i)
    (hp : A.strict = false → B.strict = false ∧ ∀ i, B.prec i ≤ A.prec i)
    (hT : A.T = B.T := by rfl) :
    Reindex A.ctrl (fun i => i) B.ctrl := by
  have t : Poly B.u (fun i => scale (B.T i) / scale (B.T i)) := by
    simpa only [div_self (scale_pos _).ne'] using Poly.const B.u 1
  apply A.weakenScaled B hu (by rw [hT]; exact t) (by rw [hT]; exact t) hS
  intro hs
  exact ⟨(hp hs).1, _, Poly.const B.u 0, fun i => by simpa using (hp hs).2 i⟩

theorem fromExact : Reindex A.exact.ctrl (fun i => i) A.ctrl :=
  A.exact.weaken A (.refl _) (fun _ => le_rfl) (by simp)

end Arch

variable {m' n' : I → Log.Shape}

theorem ScaledMWeight.kron {a : MF (fun _ => End W) m n}
    {b : MF (fun _ => End W) m' n'} {w' : I → ℝ}
    (ha : ScaledMWeight u T w a) (hb : ScaledMWeight u T w' b) :
    ScaledMWeight u T (fun i => w i + w' i) (a.kron b) := by
  let K := Σ i, (m i × m' i) × (n i × n' i)
  have a' := ha.entryAt (fun k : K => k.1) (fun k => k.2.1.1) (fun k => k.2.2.1)
  have b' := hb.entryAt (fun k : K => k.1) (fun k => k.2.1.2) (fun k => k.2.2.2)
  exact ScaledWeight.mul a' b'

namespace Arch
variable {A : Arch W I} {a : MF (fun _ => End W) m n} {b : MF (fun _ => End W) m' n'}

theorem good_kron (ha : A.Good a) (hb : A.Good b) : A.Good (a.kron b) :=
  ⟨ha.row.mul hb.row, ha.col.mul hb.col,
   fun i x y => (A.S i).mul_mem (ha.mem i x.1 y.1) (hb.mem i x.2 y.2),
   by simpa only [add_zero] using ha.wt.kron hb.wt⟩

theorem small_kron (ha : A.Small a) (hb : A.Good b) : A.Small (a.kron b) :=
  ⟨good_kron ha.good hb, by simpa only [add_zero] using ha.wt.kron hb.wt,
   fun hs => by simp [ha.zero hs]⟩

theorem kron_small (ha : A.Good a) (hb : A.Small b) : A.Small (a.kron b) :=
  ⟨good_kron ha hb.good, by simpa only [zero_add] using ha.wt.kron hb.wt,
   fun hs => by simp [hb.zero hs]⟩

/-- External products with commuting supports. Pass weakening maps to the target category. -/
theorem kronecker (A B D : Arch W I) (r : Reindex A.ctrl (fun i => i) D.ctrl)
    (s : Reindex B.ctrl (fun i => i) D.ctrl)
    (h : ∀ i, ∀ a ∈ A.S i, ∀ b ∈ B.S i, Commute a b) :
    Kronecker A.ctrl B.ctrl D.ctrl where
  commute ha hb i x y x' y' := h i _ (ha.mem i x y) _ (hb.mem i x' y')
  good ha hb := good_kron (r.good ha) (s.good hb)
  small₁ ha hb := small_kron (r.small ha) (s.good hb)
  small₂ ha hb := kron_small (r.good ha) (s.small hb)

end Arch

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer

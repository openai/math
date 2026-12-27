module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Delivered


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ

open P2 Log BSD.Bound SharedCat

variable {α : Type} {u : α → ℝ}

/-- The short marker (duration `s`) reaches at most endpoint `lo`, the middle one
(duration `m`) reaches at least endpoint `hi`. All durations through the long marker
(`l`) are a bounded multiple of the physical scale. -/
structure Range (lo hi : ℝ) (c : α → ℝ) (h : Ctrl u ℝ) (s m l : Cut (Ctrl u ℝ)) :
    Prop where
  sm : s ≤ m
  ml : m ≤ l
  short : ∀ i, s.val i ≤ h i + lo * Real.exp (c i)
  detect : ∀ i, h i + hi * Real.exp (c i) ≤ m.val i
  bound : ∃ J, ∀ i, l.val i ≤ J * Real.exp (c i)

/-- General unary seed supply including the Tate pair with asymmetric endpoints.
Invoked on light plots, axis type `Unit`, log-cutoffs linear in size. Width is `h`,
a pure arch twist (positive sign means enlargement). -/
structure Supplies (R : Realization) [R.World] (U : AxBlock ℝ Unit → Prop)
    (w : ℝ → Wrd Unit) (δ : (c : ℝ) → Matrix (w c).ι (w c).ι ℤ) (lo hi : ℝ) : Prop where
  deliver : ∀ {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit},
    b.Light → (∀ i, U (B i)) →
    ∀ {c}, Lin b.u c →
      ∀ {h s m l}, Range (u := b.u) lo hi c h s m l →
        Delivered R b B (fun i => w (c i)) (fun i => δ (c i)) h s m l

/-- Seeds for a single letter at endpoints `[-g,g]`. `δ` is an integer matrix;
the compatibility requirement applies when its coefficient action is available
as a sensor wire operation. -/
def Offers (R : Realization) [R.World] (U : AxBlock ℝ Unit → Prop)
    (a : Letter) (δ : Matrix a.ι a.ι ℤ) (g : ℝ) : Prop :=
  Supplies R U (Wrd.ins a ()) (fun _ => δ) (-g) g

namespace Range

variable {lo hi lo' hi' : ℝ} {c : α → ℝ} {h : Ctrl u ℝ} {s m l : Cut (Ctrl u ℝ)}

theorem sl (r : Range lo hi c h s m l) : s ≤ l :=
  r.sm.trans r.ml

theorem mono (r : Range lo hi c h s m l) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    Range lo' hi' c h s m l :=
  ⟨r.sm, r.ml,
    fun i => (r.short i).trans (by gcongr),
    fun i => le_trans (by gcongr) (r.detect i), r.bound⟩

theorem lower (r : Range lo hi c h s m l) (i) :
    -lo * Real.exp (c i) ≤ h i := by
  have hn : 0 ≤ s.val i := s.2 i
  linarith [r.short i]

theorem lower_symm {g : ℝ} (r : Range (-g) g c h s m l) (i) :
    g * Real.exp (c i) ≤ h i := by
  simpa using r.lower i

theorem upper (r : Range lo hi c h s m l) :
    ∃ J, ∀ i, h i ≤ J * Real.exp (c i) := by
  obtain ⟨J, hJ⟩ := r.bound
  refine ⟨J - hi, fun i => ?_⟩
  have hml : m.val i ≤ l.val i := r.ml i
  linarith [hJ i, r.detect i]

end Range

variable {R : Realization} [R.World] {U U' : AxBlock ℝ Unit → Prop}

namespace Supplies

variable {w : ℝ → Wrd Unit} {δ : (c : ℝ) → Matrix (w c).ι (w c).ι ℤ} {lo hi lo' hi' : ℝ}

theorem mono (h : Supplies R U w δ lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    Supplies R U w δ lo' hi' :=
  ⟨fun hb hB _ hc _ _ _ _ r => h.deliver hb hB hc (r.mono hlo hhi)⟩

theorem restrict (h : Supplies R U w δ lo hi) (hU : ∀ Y, U' Y → U Y) :
    Supplies R U' w δ lo hi :=
  ⟨fun hb hB => h.deliver hb (fun i => hU _ (hB i))⟩

end Supplies

namespace Offers

variable {a : Letter} {δ : Matrix a.ι a.ι ℤ} {g g' : ℝ}

theorem mono (h : Offers R U a δ g) (hgg : g ≤ g') :
    Offers R U a δ g' :=
  Supplies.mono h (neg_le_neg hgg) hgg

theorem restrict (h : Offers R U a δ g) (hU : ∀ Y, U' Y → U Y) :
    Offers R U' a δ g :=
  Supplies.restrict h hU

end Offers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ

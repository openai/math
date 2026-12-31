module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Aria
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Mist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Focus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.BindingJacket
import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Mirror

/-!
# Ink transport

Conveniences for finite Cadre-to-signed calculations on pulse
rectangles. Ink carries sums of kernels, the tooth kernel,
and the ghost-block kernel. We use this at modulus-pair coefficients
in transporting bounds.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {J : Type}
variable {A : Aura K} {m : ℕ} [NeZero m]

variable (A m) in
abbrev leaves : Rectangular K A.E :=
  { t := A.D.weight (Coef.pair m)
    A := A.D.M (Coef.pair m)
    W := A.D.X (Coef.pair m) }

variable (A m) in
abbrev scroll : Signed A.P A.E :=
  { t := A.D.weight (Coef.pair m)
    A := A.fixed.M (Coef.pair m)
    W := A.fixed.X (Coef.pair m) }

variable (A m) in
abbrev daub (x : (leaves A m).A) : (scroll A m).A :=
  A.L.ink (Coef.pair m) x

variable (A m R) in
structure Parchment : Prop where
  jacket : (A.L.jacket (Coef.pair m)).OK R.catalog.pulse
  larger {d d'} : BoxHigh A.b d → d ≤ d' → ∀ {r}, 1 ≤ r →
    A.dye.low m d r ⊆ A.dye.low m d' r
  cost {d} : BoxHigh A.b d → Expense.Ball A.E (A.dye.low m d)
  room {d} : BoxHigh A.b d → ∀ {r}, 1 ≤ r →
    A.dye.low m d r ⊆ ((leaves A m).W d : Set _)

namespace Parchment

variable (p : Parchment R A m)
include p

theorem left : (leaves A m).OK R.catalog.pulse := p.jacket.rect

theorem right : (scroll A m).OK R.catalog.pulse := p.jacket.signed

theorem stain (d) : RR.Draw ((leaves A m).W d) ((scroll A m).W (rect d)) (daub A m) :=
  p.jacket.iso.draws d

variable {d : ℕ →₀ Pole K} {u : (leaves A m).A}

theorem zsmul (hu : u ∈ (leaves A m).W d) (z : ℤ) :
    daub A m (z • u) = z • daub A m u := by
  simpa only [Int.cast_smul_eq_zsmul] using (p.stain d).smul (z : A.E.R) hu

theorem daub_sup {e}
    (hu : u ∈ ((leaves A m).W d ⊔ (leaves A m).W e)) :
    daub A m u ∈ ((scroll A m).W (rect d) ⊔ (scroll A m).W (rect e)) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨_,j,k⟩ := p.left.toRect.mono.directed_le d e
  rw [(p.stain _).add (j hx) (k hy)]
  exact Submodule.add_mem_sup ((p.stain d).mem hx) ((p.stain e).mem hy)

theorem daub_cross {x y : ℕ} {a b}
    (hu : u ∈ ((leaves A m).W (d - Finsupp.single x a) ⊔
      (leaves A m).W (d - Finsupp.single y b))) :
    daub A m u ∈ ((scroll A m).W (rect d - mark x a) ⊔
      (scroll A m).W (rect d - mark y b)) := by
  have h := p.daub_sup hu
  rw [map_sub,map_sub] at h
  exact h

theorem daub_ker {x y} {F : Profile K} (hu : u ∈ (leaves A m).J x y (Reads F) d) :
    daub A m u ∈ Folio.ker (scroll A m) x y F (rect d) := by
  simp only [Folio.ker,Signed.J,Rectangular.J,Submodule.mem_inf,Submodule.mem_iInf] at hu ⊢
  exact ⟨(p.stain d).mem hu.1,fun _ _ h => p.daub_cross (hu.2 _ _ h)⟩

theorem daub_aria {c : Aria K J} (h : c.Wide R A.P A.b) {k}
    (hu : u ∈ ((leaves A m).film c.x c.y).block c.v c.a c.b c.t.1 c.e k) :
    daub A m u ∈ c.block (scroll A m) k := by
  refine Film.prints_block (p.left.litPulse h.xy) (p.right.bare.litPulse h.xy)
    ?_ (fun k => (h.chamber k).gentle) hu
  intro b
  exact p.stain _

theorem daub_match {t : Paint K} (rt : t.2 = 0) {x y} {F : Profile K} {z}
    {u v : (leaves A m).A}
    (hu : u ∈ (leaves A m).W t.1) (hv : v ∈ (leaves A m).W t.1)
    (match_ : v - (z : ℤ) • u ∈ (leaves A m).J x y (Reads F) t.1) :
    daub A m v - z • daub A m u ∈ Folio.ker (scroll A m) x y F t := by
  have k := p.daub_ker match_
  rwa [(p.stain _).sub hv (zsmul_mem hu _),p.zsmul hu,
    show rect t.1 = t from Prod.ext rfl rt.symm] at k

/-- Pull an entropy estimate to ink. -/
theorem daub_force {t : Paint K} {u} (hu : u ∈ (leaves A m).W t.1)
    {c r} (f : A.E.Force c (fun g => g • u ∈ A.dye.low m t.1 r)) :
    A.E.Force c (fun g => g • daub A m u ∈ A.mist m t r) :=
  f.imp fun _ h => ⟨_,h,(p.stain _).smul _ hu⟩

end Parchment

variable {x y : ℕ} {c : Comb K} {a b : Lace K} {t t' : Paint K} {r r' : ℝ}

variable (A m) in
/-- Each tooth looks low, through the binding. -/
def Remnants (x y : ℕ) (c : Comb K) (t : Paint K) (r : ℝ) (X : (scroll A m).A) : Prop :=
  ∀ i, ∃ u ∈ A.dye.low m t.1 r,
    X - daub A m u ∈ Folio.ker (scroll A m) x y (c.F i) t

namespace Parchment
variable (p : Parchment R A m) {X : (scroll A m).A}
include p

theorem remnants_mono (h : Remnants A m x y c t r X)
    (ht : Quarto A.P A.b t) (ht' : Quarto A.P A.b t') (le : t ≤ t') (hr : 1 ≤ r) :
    Remnants A m x y c t' r X := by
  intro i
  obtain ⟨u,low,k⟩ := h i
  exact ⟨u,p.larger ht.high le.1 hr low, Folio.ker_mono p.right ht.2.1 _ ht'.2.1 le k⟩

theorem spot (h : Remnants A m x y c t r X)
    (ht : Quarto A.P A.b t) (hr : 1 ≤ r) (f : Focused c a b) (j k) :
    ∃ u ∈ A.dye.low m t.1 r, ∀ i, Spots (a.cell j) (b.cell k) (c.F i) →
      X - daub A m u ∈ Folio.ker (scroll A m) x y (c.F i) t := by
  by_cases g : ∃ i, Spots (a.cell j) (b.cell k) (c.F i)
  · obtain ⟨i,g⟩ := g
    obtain ⟨u,low,k'⟩ := h i
    refine ⟨u,low,fun i' g' => ?_⟩
    obtain rfl : i = i' := f j k g g'
    exact k'
  exact ⟨0,(p.cost ht.high).zero hr,fun i h => False.elim (g ⟨i,h⟩)⟩

theorem low_mul (ht : Quarto A.P A.b t) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    {u : (leaves A m).A} (low : u ∈ A.dye.low m t.1 r)
    {z : ℤ} (h : 4 * |(z : ℝ)| * r ≤ r') :
    z • u ∈ A.dye.low m t.1 r' := by
  have b := p.cost ht.high
  obtain rfl|g := eq_or_ne z 0
  · rw [zero_smul]; exact b.zero hr'
  have h1 : 1 ≤ |(z : ℝ)| := by exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr g)
  have k := b.zsmul hr z low
  rw [max_eq_left h1] at k
  exact b.mono (one_le_mul_of_one_le_of_one_le (by linarith) hr) h k

theorem daub_sub (ht : Quarto A.P A.b t)
    {u v : (leaves A m).A} (hu : u ∈ (leaves A m).W t.1) (hv : v ∈ (leaves A m).W t.1)
    {F : Profile K} (ker : u-v ∈ (leaves A m).J x y (Reads F) t.1) :
    daub A m u - daub A m v ∈ Folio.ker (scroll A m) x y F t := by
  have k := p.daub_ker ker
  rwa [(p.stain t.1).sub hu hv, show rect t.1 = t from Prod.ext rfl ht.1.symm] at k

end Parchment
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL

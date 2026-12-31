module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Parcel

/-!
# Contracting for contact-operation earnings

Collect visibility and leading-fee laws at once for:
* a parcel
* real readings x and y depending on a weight
* `Terms` negotiated on weights, mask-dependent averaging, task domain, ...

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications.Sweep Detect.Signal

structure Terms (M V : Type) where
  grid : Detect.Signal.Grid
  deg : ℕ
  domain : Set (Task M)
  ok : Set V
  avg : M → V → V → Prop
  light : Set V

variable {M V : Type}

/-- Slice of the task domain for one mask and label, across apertures. -/
def Terms.slice (t : Terms M V) (Ω : M) (label : ℚ) : Set (Task M) :=
  {τ | τ ∈ t.domain ∧ τ.mask = Ω ∧ τ.label = label}

variable {X Y : Dial}

structure Cargo (u : Parcel M X Y) (t : Terms M V)
    (x : V → X.C.Obj → ℝ) (y : V → Y.C.Obj → ℝ) : Prop where
  xSpire (Ω label s) {v} : v ∈ t.ok →
    u.XSpire (t.slice Ω label) t.deg s (x v)
  ySpire (Ω label s) {v w} : v ∈ t.ok → w ∈ t.ok → t.avg Ω v w →
    u.YSpire (t.slice Ω label) t.deg s (y v) (x w)
  flare {τ} : τ ∈ t.domain → ∀ ⦃v⦄, v ∈ t.ok → v ∈ t.light →
    u.Flare t.grid τ (x v)

/-!
## Restricting terms
-/

variable {u : Parcel M X Y}

namespace Parcel

variable {d : ℕ} {s : ℚ} {D D' : Set (Task M)}

lemma plot_mono {X Y : DG.DGCat.{0}} {r active} {w} {v} {a val}
    (h : plot (X := X) (Y := Y) D' r active w v a val) (sub : D' ⊆ D) :
    plot (X := X) (Y := Y) D r active w v a val :=
  let ⟨τ, hτ, rest⟩ := h
  ⟨τ, sub hτ, rest⟩

lemma XSpire.restrict {w} (h : u.XSpire D d s w) (sub : D' ⊆ D) :
    u.XSpire D' d s w :=
  fun v => (h v).restrict fun _ _ e => plot_mono e sub

lemma YSpire.restrict {w av} (h : u.YSpire D d s w av) (sub : D' ⊆ D) :
    u.YSpire D' d s w av :=
  fun v => (h v).restrict fun _ _ e => plot_mono e sub

end Parcel

namespace Cargo

variable {t : Terms M V} {x x' : V → X.C.Obj → ℝ} {y y' : V → Y.C.Obj → ℝ}

lemma congr (h : Cargo u t x y) (hx : ∀ v ∈ t.ok, x v = x' v) (hy : ∀ v ∈ t.ok, y v = y' v) :
    Cargo u t x' y' where
  xSpire Ω label s v hv := (hx _ hv) ▸ h.xSpire Ω label s hv
  ySpire Ω label s v w hv hw av := by
    rw [← hy _ hv, ← hx _ hw]
    exact h.ySpire Ω label s hv hw av
  flare hτ v hv hl := (hx _ hv) ▸ h.flare hτ hv hl

/-- Shrink task domain. -/
lemma restrict (h : Cargo u t x y) {D} (sub : D ⊆ t.domain) :
    Cargo u {t with domain := D} x y where
  xSpire Ω l s _ hv := (h.xSpire Ω l s hv).restrict (fun _ e => ⟨sub e.1, e.2⟩)
  ySpire Ω l s _ _ hv hw av := (h.ySpire Ω l s hv hw av).restrict (fun _ e => ⟨sub e.1, e.2⟩)
  flare hτ := h.flare (sub hτ)

/-- Restate terms with possibly different weight type, using a projection. -/
lemma via (h : Cargo u t x y) {V' : Type} {t' : Terms M V'} (p : V' → V)
    (g : t'.grid = t.grid) (b : t.deg ≤ t'.deg) (sub : t'.domain ⊆ t.domain)
    (ok : ∀ v ∈ t'.ok, p v ∈ t.ok)
    (avg : ∀ Ω, ∀ v ∈ t'.ok, ∀ w ∈ t'.ok,
      t'.avg Ω v w → t.avg Ω (p v) (p w))
    (light : ∀ v ∈ t'.ok, v ∈ t'.light → p v ∈ t.light) :
    Cargo u t' (x ∘ p) (y ∘ p) where
  xSpire Ω l s _ hv z := (h.restrict sub |>.xSpire Ω l s (ok _ hv) z).widen b
  ySpire Ω l s _ _ hv hw av z :=
    (h.restrict sub |>.ySpire Ω l s (ok _ hv) (ok _ hw) (avg _ _ hv _ hw av) z).widen b
  flare hτ _ hv hl := by
    rw [g]
    exact h.flare (sub hτ) (ok _ hv) (light _ hv hl)

end Cargo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

module
public import OAI.NumberTheory.BSD.C02.Sync.Result
public import OAI.NumberTheory.BSD.C02.Sync.Emp
public import OAI.NumberTheory.HeckeWeil.G.Scaled
public import OAI.NumberTheory.HeckeWeil.G.UBlocks
public import OAI.NumberTheory.HeckeWeil.G.Diagonal

/-!
# Plates by ultralimiting empirical products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Sync.View

open HeckeWeil.AR HeckeWeil.G Filter
open Transcendence.Schanuel.CAT UL
open scoped Topology BigOperators

variable {P : Type} {ν : P → ℝ} {M : Mesh ν} {v : P} {s : ℕ → ℝ}
  {F : Frame} [Copies F] (V : View M v s) (D : Persona M F)

section
variable {A : F}

instance : Free V.uf := ⟨⟨_, V.large⟩⟩

/-- Row web. -/
abbrev rowWeb (i) :=
  Emp.prod (fun j => (D.W (V.obs i j)).scaled (V.unit i)⁻¹)

/-- Ultralimit of the row webs restricted back to our fixed frame. -/
abbrev web :=
  Ultra.back (Ultra.web V.uf (V.rowWeb D))

variable {D}

/-- Row as input to the ultralimit. -/
def feed (f : V.Row D A) (i) : V.rowWeb D i A :=
  Emp.put (fun j => scalePt _ (f i j))

lemma factor (i) : Rescale.factor (V.unit i)⁻¹ = (V.unit i)⁻¹ :=
  Rescale.factor_eq (inv_pos.mpr (V.pos i))

lemma dist_feed (f g : V.Row D A) (i) :
    dist (V.feed f i) (V.feed g i)^2 = 𝔼 j, (dist (f i j) (g i j) / V.unit i)^2 := by
  simp only [feed, Emp.dist_sq, Emp.pr_put, Scaled.dist_eq, val_scalePt,
    V.factor, inv_mul_eq_div]

lemma len_feed (f : V.Row D A) (i) :
    len (V.feed f i) = 𝔼 j, len (f i j) / V.unit i := by
  simp only [feed, Emp.len_eq, Emp.pr_put, Scaled.len_eq, val_scalePt,
    V.factor, inv_mul_eq_div]

lemma shift_feed (f : V.Row D A) (a : ℝ) (i) :
    V.feed (fun i j => shift (f i j) (V.unit i * a)) i = shift (V.feed f i) a := by
  apply Emp.ext
  intro j
  apply Rescale.ext
  simp [feed, Scaled.val_shift, V.factor, mul_comm]

lemma near (f : V.Row D A) (h : ∃ K : ℝ, ∀ᶠ i in V.uf,
    (𝔼 j, (size (f i j) / V.unit i)^2) ≤ K) : Near V.uf (V.feed f) 0 := by
  obtain ⟨K,h⟩ := h
  exact ⟨√K, h.mono fun i hi => Real.le_sqrt_of_sq_le
    ((V.dist_feed f (fun _ _ => 0) i).trans_le hi)⟩

end


section

variable {ι : Type 1} (U : Ultrafilter ι) [Free U] (W : ι → Web F)
  [∀ i, Lat (W i)] [∀ i, Blocks (W i)]
  (Y : Web F) [Lat Y] [Blocks Y]

/-- Interface for a fixed-frame ultralimit. -/
structure Kit where
  lim : ∀ {A}, (∀ i, W i A) → Y A → Prop
  repr {A} (x : Y A) : ∃ f, lim f x
  lift {A} (f : ∀ i, W i A) (h : Near U f 0) : ∃ x, lim f x
  tendsto_dist {A} {f g} {x y : Y A} (hx : lim f x) (hy : lim g y) :
    Tendsto (fun i => dist (f i) (g i)) U (𝓝 (dist x y))
  closed {A} {f g} {x : Y A} (hx : lim f x)
    (h : Tendsto (fun i => dist (f i) (g i)) U (𝓝 0)) : lim g x
  zero (A) : lim 0 (0 : Y A)
  act {A B} {f} {x : Y A} (e : A ⟶ᵍ B) (hx : lim f x) :
    lim (fun i => e ▷ᵍ f i) (e ▷ᵍ x)
  ten {A B} {f g} {x : Y A} {y : Y B} (hx : lim f x) (hy : lim g y) :
    lim (fun i => f i ⊗ᵍ g i) (x ⊗ᵍ y)
  stack {A} (I : Slots) {f : I → ∀ i, W i A} {x} (h : ∀ k, lim (f k) (x k)) :
    lim (fun i => stack I (fun k => f k i)) (stack I x)
  mix {A} (I : Slots) (e : I.GLQ) {f} {x : Y (F.copy I ▣ A)} (hx : lim f x) :
    lim (fun i => mix I e (f i)) (mix I e x)
  inf {A} {f g} {x y : Y A} (hx : lim f x) (hy : lim g y) :
    lim (fun i => f i ⊓ g i) (x ⊓ y)
  sup {A} {f g} {x y : Y A} (hx : lim f x) (hy : lim g y) :
    lim (fun i => f i ⊔ g i) (x ⊔ y)
  shift {A} {f} {x : Y A} (hx : lim f x) (a : ℝ) :
    lim (fun i => shift (f i) a) (shift x a)
  tendsto_len {A} {f} {x : Y A} (hx : lim f x) :
    Tendsto (fun i => len (f i)) U (𝓝 (len x))

def kit : Kit U W (Ultra.back (Ultra.web U W)) where
  lim f x := Lim f x
  repr x := ⟨_, x.lim_rep⟩
  lift _ h := ⟨_, h.lim_point⟩
  tendsto_dist hx hy := hx.dist hy
  closed hx h := hx.congr_dist h
  zero _ := lim_zero
  act {A B} _ _ e hx := hx.gact (A := Ultra.constReg U A)
    (B := Ultra.constReg U B) (W := W) (fun _ => e)
  ten {A B} _ _ _ _ hx hy := hx.gten (A := Ultra.constReg U A)
    (B := Ultra.constReg U B) (W := W) hy
  stack {A} I {f} _ h := Ultra.lim_stack (A := Ultra.constReg U A)
    (W := W) I (x := fun i k => f k i) h
  mix {A} I e _ _ hx := hx.gmix (A := Ultra.constReg U A) (W := W) I e
  inf hx hy := hx.inf hy
  sup hx hy := hx.sup hy
  shift hx a := hx.shiftConst a
  tendsto_len hx := hx.len

end

def viaKit {Y : Web F} [Lat Y] [Blocks Y]
    (k : Kit V.uf (V.rowWeb D) Y) : Plate D V Y where
  Lim f x := k.lim (V.feed f) x
  repr x := by
    obtain ⟨f,h⟩ := k.repr x
    exact ⟨fun i j => (Emp.pr j (f i)).val, h⟩
  lift f h := k.lift _ (V.near f h)
  dist_sq hx hy := ((k.tendsto_dist hx hy).pow 2).congr (V.dist_feed _ _)
  closed hx h := k.closed hx (by
    simp_rw [← V.dist_feed] at h
    simpa [Real.sqrt_sq dist_nonneg] using h.sqrt)
  zero _ := k.zero _
  act e hx := k.act e hx
  ten hx hy := k.ten hx hy
  stack I _ _ h := k.stack I h
  mix I e _ _ hx := k.mix I e hx
  inf hx hy := k.inf hx hy
  sup hx hy := k.sup hx hy
  shift {_} {f} _ hx a := by
    rw [funext (V.shift_feed f a)]
    exact k.shift hx a
  tendsto_len hx := (k.tendsto_len hx).congr (V.len_feed _)

/-- Plate by empirical ultralimit. -/
def plate : Plate D V (V.web D) := V.viaKit D (kit V.uf (V.rowWeb D))

lemma trivial [∀ i, Subsingleton (V.J i)] : TrivialCenter (V.web D) :=
  inferInstance

end OAI.NumberTheory.BSD.C02.Sync.View

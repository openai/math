module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Transport

/-!
# Operations on stable stacks

Push, repart, sigma, plus, tensor.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Ob}
variable {ι κ : Type*}

/-! ## Changing by isomorphisms -/

namespace Stable
variable [Finite ι]
variable {s t : W.G.Stack ι} {a b : ι → W.C.Ob}

theorem transfer (h : W.Stable s a A)
    {e : W.G.Arr} {p : ι → W.G.Arr}
    (ht : e.tgt = t.total) (hp : ∀ i, (p i).tgt = t.part i)
    (k : W.Isom A B e) (l : ∀ i, W.Isom (a i) (b i) (p i))
    (hi : ∀ i, t.inc i ⊚ p i = e ⊚ s.inc i) (hj : ∀ i, t.pr i ⊚ e = p i ⊚ s.pr i) :
    W.Stable t b B where
  toForm := k.form_right ht
  part i := (l i).form_right (hp i)
  inc i := by
    have v := (k.toIntegral.comp (h.inc i)).comp (l i).inv.toIntegral
    rwa [← hi i, Arr.comp_assoc, (l i).iso.comp_inv, hp i, Arr.comp_id (by wt)] at v
  pr i := by
    have v := ((l i).toIntegral.comp (h.pr i)).comp k.inv.toIntegral
    rwa [← hj i, Arr.comp_assoc, k.iso.comp_inv, ht, Arr.comp_id (by wt)] at v

theorem push (h : W.Stable s a A)
    {e : W.G.Arr} {he : e :ₒ s.total ⟶ Y} {hi : e.Iso}
    (k : W.Isom A B e) :
    W.Stable (s.push Y e he hi) a B where
  toForm := k.form_right he.tgt
  part := h.part
  inc i := k.toIntegral.comp (h.inc i)
  pr i := (h.pr i).comp k.inv.toIntegral

theorem repart (h : W.Stable s a A)
    {p : ι → W.G.Ob} {e : ι → W.G.Arr}
    {he : ∀ i, e i :ₒ p i ⟶ s.part i}
    {hi : ∀ i, (e i).Iso}
    (l : ∀ i, W.Isom (b i) (a i) (e i)) :
    W.Stable (s.repart p e he hi) b A where
  toForm := h.toForm
  part i := (l i).form_left (he i).src
  inc i := (h.inc i).comp (l i).toIntegral
  pr i := (l i).inv.toIntegral.comp (h.pr i)

end Stable

/-! ## Flatten -/

section Flatten
variable [Finite ι] {s : W.G.Stack ι} {a : ι → W.C.Ob}

section Sigma
variable {J : ι → Type*} [∀ i, Finite (J i)]
variable {t : ∀ i, W.G.Stack (J i)} {b : ∀ i, J i → W.C.Ob}
variable {e : ∀ i, s.part i = (t i).total}

theorem Stable.sigma (h : W.Stable s a A)
    (k : ∀ i, W.Stable (t i) (b i) (a i)) :
    W.Stable (s.sigma t e) (fun p => b p.1 p.2) A where
  toForm := h.toForm
  part p := (k p.1).part p.2
  inc p := (h.inc p.1).comp ((k p.1).inc p.2)
  pr p := ((k p.1).pr p.2).comp (h.pr p.1)

theorem Stable.of_sigma [W.Strict]
    (h : W.Stable (s.sigma t e) (fun p => b p.1 p.2) A)
    (k : ∀ i, W.Stable (t i) (b i) (a i)) :
    W.Stable s a A := by
  have k' : ∀ i, W.Form (a i) (s.part i) := fun i => (e i).symm ▸ (k i).toForm
  have l := W.stable_total s k'
  rw [h.unique (l.sigma k)]
  exact l

end Sigma

variable [Finite κ]
variable {t : ι → W.G.Stack κ} {b : ι → κ → W.C.Ob}
variable {e : ∀ i, s.part i = (t i).total}

theorem Stable.prod (h : W.Stable s a A)
    (k : ∀ i, W.Stable (t i) (b i) (a i)) :
    W.Stable (s.prod t e) (fun p => b p.1 p.2) A :=
  (h.sigma (e := e) k).reindex (Equiv.sigmaEquivProd _ _).symm

theorem Stable.of_prod [W.Strict]
    (h : W.Stable (s.prod t e) (fun p => b p.1 p.2) A)
    (k : ∀ i, W.Stable (t i) (b i) (a i)) :
    W.Stable s a A := by
  have k' : ∀ i, W.Form (a i) (s.part i) := fun i => (e i).symm ▸ (k i).toForm
  have l := W.stable_total s k'
  rw [h.unique (l.prod k)]
  exact l

end Flatten

/-! ## Basic stacks and direct sums -/

theorem stable_zero (W : Coh) (a : Empty → W.C.Ob) :
    W.Stable (Stack.zero W.G) a 0 where
  toForm := W.form_zero
  part i := nomatch i
  inc i := nomatch i
  pr i := nomatch i

theorem Form.stable_unique (ι : Type*) [Unique ι] (h : W.Form A X) :
    W.Stable (Stack.unique ι X) (fun _ => A) A where
  toForm := h
  part _ := h
  inc _ := h.integral_id
  pr _ := h.integral_id

theorem Form.stable_single (h : W.Form A X) :
    W.Stable (Stack.single X) (fun _ => A) A :=
  h.stable_unique _

variable [W.Strict]

namespace Form

theorem integral_inl (h : W.Form A X) (k : W.Form B Y) :
    W.Integral A (A ⊞ B) (X.inl Y) := by
  rw [← h.eta, ← k.eta]
  exact W.integral_inl h.bundle k.bundle

theorem integral_inr (h : W.Form A X) (k : W.Form B Y) :
    W.Integral B (A ⊞ B) (X.inr Y) := by
  rw [← h.eta, ← k.eta]
  exact W.integral_inr h.bundle k.bundle

theorem integral_fst (h : W.Form A X) (k : W.Form B Y) :
    W.Integral (A ⊞ B) A (X.fst Y) := by
  rw [← h.eta, ← k.eta]
  exact W.integral_fst h.bundle k.bundle

theorem integral_snd (h : W.Form A X) (k : W.Form B Y) :
    W.Integral (A ⊞ B) B (X.snd Y) := by
  rw [← h.eta, ← k.eta]
  exact W.integral_snd h.bundle k.bundle

theorem stable_pair (h : W.Form A X) (k : W.Form B Y) :
    W.Stable (Stack.pair X Y) (fun i => cond i B A) (A ⊞ B) where
  toForm := h.plus k
  part i := by
    cases i
    · exact h
    · exact k
  inc i := by
    cases i
    · exact h.integral_inl k
    · exact h.integral_inr k
  pr i := by
    cases i
    · exact h.integral_fst k
    · exact h.integral_snd k

theorem isom_swap (h : W.Form A X) (k : W.Form B Y) :
    W.Isom (A * B) (B * A) (X.swap Y) := by
  rw [← h.eta, ← k.eta]
  exact W.isom_swap h.bundle k.bundle

end Form

namespace Stable

variable [Finite ι] [Finite κ]
variable {s : W.G.Stack ι} {t : W.G.Stack κ}
variable {a : ι → W.C.Ob} {b : κ → W.C.Ob}

theorem plus (h : W.Stable s a A) (k : W.Stable t b B) :
    W.Stable (s.plus t) (Sum.elim a b) (A ⊞ B) where
  toForm := h.toForm.plus k.toForm
  part u := by
    cases u with
    | inl i => exact h.part i
    | inr j => exact k.part j
  inc u := by
    cases u with
    | inl i => exact (h.integral_inl k.toForm).comp (h.inc i)
    | inr j => exact (h.integral_inr k.toForm).comp (k.inc j)
  pr u := by
    cases u with
    | inl i => exact (h.pr i).comp (h.integral_fst k.toForm)
    | inr j => exact (k.pr j).comp (h.integral_snd k.toForm)

/-! ## Tensor -/

theorem tensorRight (h : W.Stable s a A) (k : W.Form B Y) :
    W.Stable (s.tensorRight Y) (fun i => a i * B) (A * B) where
  toForm := h.toForm.mul k
  part i := (h.part i).mul k
  inc i := (h.inc i).mul k.integral_id
  pr i := (h.pr i).mul k.integral_id

theorem tensorLeft (h : W.Stable s a A) (k : W.Form B Y) :
    W.Stable (s.tensorLeft Y) (fun i => B * a i) (B * A) where
  toForm := k.mul h.toForm
  part i := k.mul (h.part i)
  inc i := k.integral_id.mul (h.inc i)
  pr i := k.integral_id.mul (h.pr i)

theorem tensor (h : W.Stable s a A) (k : W.Stable t b B) :
    W.Stable (s.tensor t) (fun p => a p.1 * b p.2) (A * B) where
  toForm := h.toForm.mul k.toForm
  part p := (h.part p.1).mul (k.part p.2)
  inc p := (h.inc p.1).mul (k.inc p.2)
  pr p := (h.pr p.1).mul (k.pr p.2)

end Stable

end OAI.NumberTheory.BSD.RADCOM.Coh

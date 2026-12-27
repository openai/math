module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Size
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondControl

/-!
# Removal labels for the arithmetic ponds

A `Paddle b` indicates a covered branch, with spoke window of mass > b;
it induces a retraction at nominal leaf width b.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P3.Stars _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

@[ext] structure Paddle (b : ℝ) where
  w : Window
  place : Place ℚ
  gap : b < w.mass

namespace Paddle

variable {b : ℝ} {I J : Type} {v : I → ℝ} {m n : I → Paddle b}

/-- Geometric control on removal labels. -/
structure Control (v : I → ℝ) (m : I → Paddle b) : Prop where
  window : Window.Control v (fun i => (m i).w)
  size : ExpLin v (fun i => (m i).place.size)
  gap : ExpLin v (fun i => ((m i).w.mass - b)⁻¹)

namespace Control

lemma comp (h : Control v m) (f : J → I) : Control (v ∘ f) (fun j => m (f j)) :=
  ⟨h.window.comp f,h.size.comp f,h.gap.comp f⟩

lemma mono (h : Control v m) {v' : I → ℝ} (hv : Lin v' v) : Control v' m :=
  ⟨h.window.mono hv,h.size.mono hv,h.gap.mono hv⟩

lemma const (v : I → ℝ) (p : Paddle b) : Control v (fun _ => p) :=
  ⟨.const ..,.const ..,.const ..⟩

lemma congr (h : Control v m) (e : ∀ i, m i = n i) : Control v n :=
  funext e ▸ h


lemma ite (h : Control v m) (k : Control v n)
    (d : I → Prop) [DecidablePred d] :
    Control v (fun i => if d i then m i else n i) where
  window := (h.window.ite k.window d).congr fun _ => by split <;> rfl
  size := (h.size.ite d k.size).congr fun _ => by split <;> rfl
  gap := (h.gap.ite d k.gap).congr fun _ => by split <;> rfl

end Control

instance : Nonempty (Paddle b) :=
  let ⟨w,hw,_⟩ := Window.exists_mass_large (a := 0) (b := 1) zero_lt_one b
  ⟨⟨w,.infinite ratInf,hw⟩⟩

/-- Control as applicable. Use with `fun i => (e i).feeTag` in a
family of steps with labels `Paddle b`. -/
def Priced (v : I → ℝ) (p : I → Option (Paddle b)) : Prop :=
  ∀ ⦃J : Type⦄ (f : J → I) (k : J → Paddle b), (∀ j, p (f j) = some (k j)) →
    Control (v ∘ f) k

namespace Priced
variable {p q : I → Option (Paddle b)}

lemma comp (h : Priced v p) (f : J → I) :
    Priced (v ∘ f) (fun j => p (f j)) :=
  fun _ g => h (f ∘ g)

lemma mono (h : Priced v p) {v' : I → ℝ} (hv : Lin v' v) : Priced v' p :=
  fun _ f k h' => (h f k h').mono (hv.comp f)

lemma congr (h : Priced v p) (e : ∀ i, p i = q i) : Priced v q :=
  funext e ▸ h


lemma of_control (hm : Control v m) (h : ∀ i, ∀ x ∈ p i, m i = x) :
    Priced v p :=
  fun _ f _ hk => (hm.comp f).congr fun j => h _ _ (hk j)

@[simp] lemma some_iff : Priced v (fun i => some (m i)) ↔ Control v m :=
  ⟨fun h => h id m (fun _ => rfl), fun hm => of_control hm (by simp)⟩

@[simp] lemma empty : Priced v (fun _ => (none : Option (Paddle b))) :=
  of_control (.const _ (Classical.ofNonempty)) (by simp)

end Priced

/-- Puncture condition. The archimedean place is always allowed. -/
def Allowed (S : Set Nat.Primes) (p : Paddle b) : Prop :=
  ∀ q : Nat.Primes, p.place = .finite q → q ∈ S

lemma Allowed.subset {S T : Set Nat.Primes} {p : Paddle b} (h : Allowed S p) (s : S ⊆ T) :
    Allowed T p :=
  fun _ e => s (h _ e)

lemma allowed_univ (p : Paddle b) : Allowed Set.univ p :=
  fun _ _ => Set.mem_univ _

end Paddle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

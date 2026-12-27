module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Product

/-! Internal profiles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open Ink P2 Count Filter

variable {σ : Scale} {p : Nat.Primes} {D E : CountCat σ}

/-- Internal profile with uniformly bounded duration on an internal finite p-group. -/
structure Trace (p : Nat.Primes) (D : CountCat σ) where
  val : ∀ n, Profile p (D n)
  dies : ∀ n, Dies p (D n)
  bounded : ∃ t, ∀ᶠ n in σ.f, (val n).Cap t

namespace Trace

variable (f g : Trace p D)

def Cap (t : ℝ) : Prop := ∀ᶠ n in σ.f, (f.val n).Cap t
variable {f} in
lemma Cap.mono {s t : ℝ} (h : f.Cap s) (hst : s ≤ t) : f.Cap t :=
  Eventually.mono h fun _ hn => hn.mono hst

lemma exists_cap : ∃ t, 0 ≤ t ∧ f.Cap t := by
  obtain ⟨t,h⟩ := f.bounded
  exact ⟨_,posPart_nonneg t,Cap.mono h (le_posPart t)⟩

/-- Kernel at index and frequency. -/
def ker (n) := (f.val n).ker (σ.k n)

def empty (h : ∀ n, Dies p (D n)) : Trace p D :=
  ⟨fun _ => .empty,h,0, Eventually.of_forall fun _ => Profile.cap_empty _⟩

@[simp] lemma ker_empty (h : ∀ n, Dies p (D n)) (n) (r : ℝ) :
    (empty h).ker n r = ⊤ := Profile.ker_empty _ _
@[simp] lemma cap_empty (h : ∀ n, Dies p (D n)) (t : ℝ) :
    (empty h).Cap t := Eventually.of_forall fun _ => Profile.cap_empty _

def concat : Trace p D where
  val n := (f.val n).concat (g.val n)
  dies := f.dies
  bounded := by
    obtain ⟨s,hs⟩ := f.bounded
    obtain ⟨t,ht⟩ := g.bounded
    refine ⟨max s t, ?_⟩
    filter_upwards [hs,ht] with n h k
    rw [Profile.cap_concat]
    exact ⟨h.mono (le_max_left ..), k.mono (le_max_right ..)⟩

@[simp] lemma ker_concat (n) (r : ℝ) :
    (f.concat g).ker n r = f.ker n r ⊓ g.ker n r := Profile.ker_concat ..
@[simp] lemma cap_concat (t : ℝ) : (f.concat g).Cap t ↔ f.Cap t ∧ g.Cap t := by
  simp [concat, Cap, eventually_and]

def comp (h : ∀ n, Dies p (E n)) (e : ∀ n, E n →+ D n) : Trace p E where
  val n := (f.val n).comp (e n)
  dies := h
  bounded := f.bounded

@[simp] lemma ker_comp (h : ∀ n, Dies p (E n)) (e : ∀ n, E n →+ D n) (n) (r : ℝ) :
    (f.comp h e).ker n r = (f.ker n r).comap (Bits.map p (e n)) := Profile.ker_comp ..
@[simp] lemma cap_comp (h : ∀ n, Dies p (E n)) (e : ∀ n, E n →+ D n) (t : ℝ) :
    (f.comp h e).Cap t ↔ f.Cap t := Iff.rfl

def prod (g : Trace p E) : Trace p (D.prod E) :=
  let h : ∀ n, Dies p ((D.prod E) n) := fun n => (f.dies n).prod (g.dies n)
  (f.comp h fun _ => .fst ..).concat (g.comp h fun _ => .snd ..)

@[simp] lemma cap_prod (g : Trace p E) (t : ℝ) :
    (f.prod g).Cap t ↔ f.Cap t ∧ g.Cap t := by simp [prod]

def full (h : ∀ n, Dies p (D n)) (t : ℝ) : Trace p D :=
  ⟨fun _ => .full p _ t,h,t, Eventually.of_forall fun _ => Profile.cap_full t⟩

lemma ker_full (h : ∀ n, Dies p (D n)) (t : ℝ) (n) {r} (hr : r ∈ belt p) :
    (full h t).ker n r = slide (σ.k n * r * t) ⊤ := Profile.ker_full (h n) hr ..
@[simp] lemma cap_full (h : ∀ n, Dies p (D n)) (t : ℝ) :
    (full h t).Cap t := Eventually.of_forall fun _ => Profile.cap_full _

def shift (t : ℝ) : Trace p D where
  val n := (f.val n).shift t
  dies := f.dies
  bounded := by
    obtain ⟨s,hs,h⟩ := f.exists_cap
    exact ⟨_,Eventually.mono h fun _ hn => hn.shift hs t⟩

lemma ker_shift (t : ℝ) (n) {r} (hr : r ∈ belt p) :
    (f.shift t).ker n r = slide (σ.k n * r * t) (f.ker n r) :=
  Profile.ker_shift _ (f.dies n) (Nat.cast_nonneg _) hr _

variable {f} in
lemma Cap.shift {s} (h : f.Cap s) (hs : 0 ≤ s) (t : ℝ) :
    (f.shift t).Cap (s+t⁺) := Eventually.mono h fun _ hn => hn.shift hs t

end Trace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

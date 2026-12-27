module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BandAlg

/-!
# Generic realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι}

section Local

variable {v : View K z} {α : Type}

/-- Intensional interpretation of a word in a possible world.
Projection is interpreted by *any* part; uniqueness is up to physical equality. -/
def Render (w : World v) (c : ι → Base) (u : α → Run v) :
    Word K α → Run v → Prop
  | .const k, x => Like w c x (algebraMap K (Run v) k)
  | .atom i, x => Like w c x (u i)
  | .add t s, x => ∃ y z, Render w c u t y ∧ Render w c u s z ∧ x = y+z
  | .mul t s, x => ∃ y z, Render w c u t y ∧ Render w c u s z ∧ x = y*z
  | .proj P U t, x => ∃ y, Render w c u t y ∧ Part w c P U y x

namespace Render

variable {w r : World v} {c : ι → Base} {u : α → Run v}
  {x y : Run v} {t s : Word K α}

lemma atom (i : α) : Render w c u (.atom i) (u i) := by
  rw [Render]; exact Like.refl

lemma scalar (k : K) : Render w c u (.const k) (algebraMap K (Run v) k) := by
  rw [Render]; exact Like.refl

lemma add (h : Render w c u t x) (l : Render w c u s y) :
    Render w c u (.add t s) (x+y) := by rw [Render]; exact ⟨_,_,h,l,rfl⟩

lemma mul (h : Render w c u t x) (l : Render w c u s y) :
    Render w c u (.mul t s) (x*y) := by rw [Render]; exact ⟨_,_,h,l,rfl⟩

lemma proj {P : Page} {U : Cell} (h : Render w c u t x) (p : Part w c P U x y) :
    Render w c u (.proj P U t) y := by rw [Render]; exact ⟨_,h,p⟩

lemma mono (h : Render w c u t x) (le : w ≤ r) : Render r c u t x := by
  induction t generalizing x with
  | atom | const =>
    rw [Render] at h ⊢; exact h.mono le
  | add _ _ a b =>
    rw [Render] at h
    rcases h with ⟨_,_,h,l,rfl⟩
    exact (a h).add (b l)
  | mul _ _ a b =>
    rw [Render] at h
    rcases h with ⟨_,_,h,l,rfl⟩
    exact (a h).mul (b l)
  | proj _ _ _ ih =>
    rw [Render] at h
    obtain ⟨_,h,p⟩ := h
    exact (ih h).proj (p.mono le)

lemma lower (h : Render w c u t x) (d : α → ℝ) (hu : ∀ i, Val w c (d i) (u i)) :
    Val w c (t.lower d) x := by
  induction t generalizing x with
  | atom =>
    rw [Render] at h; rw [Word.lower]; exact h.symm.val (hu _)
  | const =>
    rw [Render] at h; rw [Word.lower]; exact h.symm.val (.scalar (.of_log _))
  | add _ _ a b =>
    rw [Render] at h
    rcases h with ⟨_,_,h,l,rfl⟩
    rw [Word.lower]
    exact ((a h).lower (min_le_left ..)).add ((b l).lower (min_le_right ..))
  | mul _ _ a b =>
    rw [Render] at h
    rcases h with ⟨_,_,h,l,rfl⟩
    rw [Word.lower]
    exact (a h).mul (b l)
  | proj _ _ _ ih =>
    rw [Render] at h
    obtain ⟨_,h,p⟩ := h
    rw [Word.lower]
    exact p.val (ih h)

lemma bounded (h : Render w c u t x) (hu : ∀ i, Bounded w c (u i)) :
    Bounded w c x := by
  choose d hd using hu
  exact (h.lower d hd).bounded

lemma like (h : Render w c u t x) (k : Render w c u t y)
    (hu : ∀ i, Bounded w c (u i)) : Like w c x y := by
  induction t generalizing x y with
  | atom | const =>
    rw [Render] at h k; exact h.trans k.symm
  | add _ _ a b =>
    rw [Render] at h k
    rcases h with ⟨_,_,h,l,rfl⟩
    rcases k with ⟨_,_,k,m,rfl⟩
    exact (a h k).add (b l m)
  | mul _ _ a b =>
    rw [Render] at h k
    rcases h with ⟨_,_,h,l,rfl⟩
    rcases k with ⟨_,_,k,m,rfl⟩
    exact (a h k).mul (b l m) (h.bounded hu) (l.bounded hu)
  | proj _ _ _ ih =>
    rw [Render] at h k
    obtain ⟨_,h,p⟩ := h
    obtain ⟨_,k,g⟩ := k
    exact p.like g (ih h k)

lemma exists_peel {S : ι → Set Row} (f : ∀ i, (S i).Finite)
    (hu : ∀ i, Bounded w c (u i)) (t : Word K α) :
    ∃ r, Peel S w r ∧ ∃ x, Render r c u t x := by
  induction t generalizing w with
  | atom => exact ⟨_,.refl,_,.atom _⟩
  | const => exact ⟨_,.refl,_,.scalar _⟩
  | add _ _ a b =>
    obtain ⟨_,p,_,h⟩ := a hu
    obtain ⟨_,q,_,k⟩ := b fun i => (hu i).mono p.le
    exact ⟨_,p.trans q,_,(h.mono q.le).add k⟩
  | mul _ _ a b =>
    obtain ⟨_,p,_,h⟩ := a hu
    obtain ⟨_,q,_,k⟩ := b fun i => (hu i).mono p.le
    exact ⟨_,p.trans q,_,(h.mono q.le).mul k⟩
  | proj P U _ ih =>
    obtain ⟨_,p,_,h⟩ := ih hu
    obtain ⟨_,_,q,k⟩ := split P U f (h.bounded fun i => (hu i).mono p.le)
    exact ⟨_,p.trans q,_,(h.mono q.le).proj k.part⟩

end Render
end Local

/-- A family of settings for developing semantics uniformly. -/
structure Arena (K : Type) [NontriviallyNormedField K] (z : Zoom ι) where
  J : Type 1
  view : J → View K z
  seed (j : J) : World (view j)
  anchor : ∃ j, (seed j).Sound

namespace Arena

structure State (A : Arena K z) where
  j : A.J
  w : World (A.view j)
  ok : A.seed j ≤ w

variable {A : Arena K z}

abbrev State.R (s : A.State) := Run (A.view s.j)

def State.up (s : A.State) {w : World (A.view s.j)} (l : s.w ≤ w) : A.State :=
  ⟨_,w,s.ok.trans l⟩

/-- Generic states: wherever we start, we can reach them persistently by peelable
extensions. This lets us build with all projections, yet descend inequalities on finite
expressions back to individual states. -/
def gen (A : Arena K z) : Filter A.State where
  sets := {P | ∀ (s : A.State) {S : ι → Set Row}, (∀ i, (S i).Finite) →
    ∃ w, ∃ p : Peel S s.w w, ∀ ⦃r⦄ (l : w ≤ r), s.up (p.le.trans l) ∈ P}
  univ_sets := fun s _ _ => ⟨_,.refl, fun _ _ => trivial⟩
  sets_of_superset := by
    intro _ _ h l s _ f
    obtain ⟨_,p,g⟩ := h s f
    exact ⟨_,p,fun _ m => l (g m)⟩
  inter_sets := by
    intro _ _ h k s _ f
    obtain ⟨_,p,g⟩ := h s f
    obtain ⟨_,q,l⟩ := k (s.up p.le) f
    exact ⟨_,p.trans q,fun _ m => ⟨g (q.le.trans m),l m⟩⟩

lemma peel {P : A.State → Prop} (h : ∀ᶠ s in A.gen, P s) (s : A.State)
    {S : ι → Set Row} (f : ∀ i, (S i).Finite) :
    ∃ w, ∃ p : Peel S s.w w, P (s.up p.le) := by
  obtain ⟨_,p,g⟩ := h s f
  exact ⟨_,p,g le_rfl⟩

instance (A : Arena K z) : A.gen.NeBot := by
  obtain ⟨j,_⟩ := A.anchor
  refine ⟨fun e => ?_⟩
  have h : ∀ᶠ s in A.gen, False := by simp [e]
  obtain ⟨_,_,no⟩ := peel h ⟨j,_,le_rfl⟩ (fun _ => Set.finite_empty)
  exact no

/-- Descend generic valuation. -/
lemma val {c : ι → Base} {b : ℝ} {P : A.State → Prop}
    (h : ∀ᶠ s in A.gen, P s) (s : A.State) (x : s.R)
    (k : ∀ ⦃w⦄ (l : s.w ≤ w), P (s.up l) → Val w c b x) :
    Val s.w c b x := by
  intro a ha r l
  obtain ⟨_,p,g⟩ := peel h (s.up l) (fun i => Signal.finite_vars (x i))
  exact p.tap (Free.toll (k (l.trans p.le) g a ha))

lemma scalar {c : ι → Base} {b : ℝ} {t : K}
    (h : ∀ᶠ s in A.gen, Val s.w c b (algebraMap K s.R t)) :
    Deep b t := by
  obtain ⟨j,hj⟩ := A.anchor
  exact (val h ⟨j,_,le_rfl⟩ (c := c) (b := b)
    (algebraMap K _ t) (fun _ _ g => g)).deep hj

end Arena

/-- A small family of uniformly bounded signals; initial atoms. -/
structure Focus (A : Arena K z) (c : ι → Base) (α : Type) where
  atom (j : A.J) : α → Run (A.view j)
  bound (a : α) : ∃ b, ∀ j, Val (A.seed j) c b (atom j a)

namespace Focus

variable {A : Arena K z} {c : ι → Base} {α : Type} (F : Focus A c α)

abbrev In (s : A.State) (t : Word K α) (x : s.R) : Prop :=
  Render s.w c (F.atom s.j) t x

lemma bounded (s : A.State) (i) : Bounded s.w c (F.atom s.j i) := by
  obtain ⟨_,h⟩ := F.bound i
  exact ((h s.j).mono s.ok).bounded

lemma floor (t : Word K α) :
    ∃ b, ∀ s x, F.In s t x → Val s.w c b x := by
  choose d h using F.bound
  exact ⟨t.lower d, fun s x g => g.lower d fun i => (h i _).mono s.ok⟩

lemma realized (t : Word K α) :
    ∀ᶠ s in A.gen, ∃ x, F.In s t x := by
  intro s S f
  obtain ⟨_,p,_,h⟩ := Render.exists_peel f (F.bounded s) t
  exact ⟨_,p,fun _ l => ⟨_,h.mono l⟩⟩

lemma uniq {s : A.State} {x y t} (h : F.In s t x) (k : F.In s t y) :
    Like s.w c x y :=
  h.like k (F.bounded s)

def Level (b : ℝ) (t : Word K α) : Prop :=
  ∀ s x, F.In s t x → Val s.w c b x

lemma level_iff (t : Word K α) (b : ℝ) :
    F.Level b t ↔ ∀ᶠ s in A.gen, ∃ x, F.In s t x ∧ Val s.w c b x := by
  constructor
  · intro h
    filter_upwards [F.realized t] with s ⟨x,k⟩
    exact ⟨x,k,h s x k⟩
  · intro h s x k
    refine Arena.val h s x ?_
    rintro w l ⟨y,g,v⟩
    exact (F.uniq g (k.mono l)).val v

end Focus

abbrev Wpoly (K : Type) [NontriviallyNormedField K] (α : Type) :=
  MvPolynomial (Word K α) K

def letter {α : Type} (t : Word K α) : Wpoly K α := MvPolynomial.X t

namespace Focus

variable {A : Arena K z} {c : ι → Base} {α : Type} (F : Focus A c α)

open Classical in
def rep (s : A.State) (t : Word K α) : s.R :=
  if h : ∃ x, F.In s t x then h.choose else 0

def poly (s : A.State) : Wpoly K α →ₐ[K] s.R :=
  MvPolynomial.aeval (F.rep s)

lemma letter_ok (t : Word K α) :
    ∀ᶠ s in A.gen, F.In s t (F.poly s (letter t)) := by
  filter_upwards [F.realized t] with s h
  simpa [poly,letter,rep,h] using h.choose_spec

lemma poly_ok (p : Wpoly K α) :
    ∃ t, ∀ᶠ s in A.gen, F.In s t (F.poly s p) := by
  induction p using MvPolynomial.induction_on with
  | C k =>
    refine ⟨.const k,.of_forall fun s => ?_⟩
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact .scalar _
  | add _ _ hp hq =>
    obtain ⟨t,hp⟩ := hp
    obtain ⟨u,hq⟩ := hq
    refine ⟨.add t u,?_⟩
    filter_upwards [hp,hq] with _ h k; rw [map_add]; exact h.add k
  | mul_X _ u ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨.mul t u,?_⟩
    filter_upwards [h,F.letter_ok u] with _ h k; rw [map_mul]; exact h.mul k

def High (b : ℝ) (p : Wpoly K α) : Prop :=
  ∀ᶠ s in A.gen, Val s.w c b (F.poly s p)

lemma high_iff {p : Wpoly K α} {t} (h : ∀ᶠ s in A.gen, F.In s t (F.poly s p))
    (b) : F.High b p ↔ F.Level b t := by
  constructor
  · intro l; rw [F.level_iff]
    filter_upwards [l,h] with _ g k using ⟨_,k,g⟩
  · intro l
    filter_upwards [h] with s k using l s _ k

lemma high_letter (t : Word K α) (b) : F.High b (letter t) ↔ F.Level b t :=
  F.high_iff (F.letter_ok t) _

lemma exists_high (p : Wpoly K α) : ∃ b, F.High b p := by
  obtain ⟨t,h⟩ := F.poly_ok p
  obtain ⟨b,k⟩ := F.floor t
  exact ⟨b,(F.high_iff h _).mpr k⟩

lemma high_of_lt {p : Wpoly K α} {b} (l : ∀ a < b, F.High a p) : F.High b p := by
  obtain ⟨t,h⟩ := F.poly_ok p
  exact (F.high_iff h _).mpr fun s x k =>
    Val.of_lt fun a e => (F.high_iff h a).mp (l a e) s x k

end Focus

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer

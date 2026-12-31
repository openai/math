module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.API

/-!
# The Laurent ring map from action on a single cell

Given commuting actors including step translations, expand the action on
a cell as a finite sum of translated cell endomorphisms. When unique,
these expansions give a ring map. Here we wrap into a criterion for Mesh.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

open AddMonoidAlgebra

public structure Mic (ι R A V Space : Type)
    [CommRing R] [Ring A] [AddCommGroup V] [AddCommGroup Space] where
  act : R →+* AddMonoid.End Space
  move : (ι → ℤ) → R
  coeff : A →+* AddMonoid.End V
  inc : V →+ Space

namespace Mic

noncomputable section

variable {ι R A V Space : Type} [CommRing R] [Ring A]
  [AddCommGroup V] [AddCommGroup Space] (m : Mic ι R A V Space)

@[expose] public def tile (z : ι → ℤ) : V →+ Space :=
  (m.act (m.move z)).comp m.inc

public structure Ready (shift : R → Box ι → Prop) (N : ℕ) : Prop where
  zero : m.move 0 = 1
  add : ∀ z z', m.move (z+z') = m.move z * m.move z'
  shifts : ∀ z, shift (m.move z) (post N z)
  faithful : Function.Injective m.coeff
  bounded : ∀ x, ∃ b, shift x b
  independent : ∀ (s : Finset (ι → ℤ)) (w : (ι → ℤ) → V),
    (∑ z ∈ s, m.tile z (w z)) = 0 → ∀ z ∈ s, w z = 0
  expand : ∀ x b, shift x b →
    ∃ (s : Finset (ι → ℤ)) (a : s → A),
      (∀ z ∈ s, post N z ≤ b + pad (1/N)) ∧
      ∀ v, m.act x (m.inc v) = ∑ z : s, m.tile z (m.coeff (a z) v)

def tone (z : ι → ℤ) : A →+ (V →+ Space) where
  toFun a := (m.tile z).comp (m.coeff a)
  map_zero' := by ext; rw [map_zero]; exact map_zero (m.tile z)
  map_add' a b := by
    ext v
    rw [map_add]
    exact map_add (m.tile z) (m.coeff a v) (m.coeff b v)

abbrev Row (ι A : Type) [Ring A] := AddMonoidAlgebra A (ι → ℤ)

def play : Row ι A →+ (V →+ Space) :=
  (Finsupp.liftAddHom m.tone).comp coeffAddEquiv.toAddMonoidHom

lemma play_apply (f : Row ι A) (v : V) :
    m.play f v = ∑ z ∈ f.coeff.support, m.tile z (m.coeff (f.coeff z) v) := by
  change (∑ z ∈ f.coeff.support, m.tone z (f.coeff z)) v = _
  rw [AddMonoidHom.finsetSum_apply]
  rfl

lemma play_single (z : ι → ℤ) (a : A) (v : V) :
    m.play (single z a) v = m.tile z (m.coeff a v) := by
  change Finsupp.liftAddHom m.tone (Finsupp.single z a) v = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

def Reads (x : R) (f : Row ι A) : Prop :=
  ∀ v, m.act x (m.inc v) = m.play f v

lemma reads_move (z : ι → ℤ) :
    m.Reads (m.move z) (single z 1) :=
  fun v => by rw [play_single, map_one]; rfl

lemma reads_zero : m.Reads 0 0 :=
  fun _ => by rw [map_zero, map_zero]; rfl

variable {m} {x y : R} {f g : Row ι A}

lemma Reads.add (hx : m.Reads x f) (hy : m.Reads y g) : m.Reads (x+y) (f+g) :=
  fun v => by rw [map_add, map_add]; exact congrArg₂ (·+·) (hx v) (hy v)

namespace Ready

variable {shift : R → Box ι → Prop} {N : ℕ} (h : m.Ready shift N)

include h

lemma play_injective : Function.Injective m.play := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hz (v : V) : m.play f v = 0 := by rw [hf]; rfl
  simp_rw [play_apply] at hz
  suffices f.coeff = 0 from coeff_inj.mp this
  ext z
  by_contra hne
  apply hne
  change f.coeff z = 0
  apply h.faithful
  rw [map_zero]
  ext v
  exact h.independent f.coeff.support (fun z => m.coeff (f.coeff z) v)
    (hz v) z (Finsupp.mem_support_iff.mpr hne)

lemma unique (hf : m.Reads x f) (hg : m.Reads x g) : f = g :=
  h.play_injective (AddMonoidHom.ext fun v => (hf v).symm.trans (hg v))

lemma reads_one : m.Reads 1 1 :=
  show m.Reads 1 (single 0 1) from h.zero ▸ m.reads_move 0

lemma play_right (f : Row ι A) (z : ι → ℤ) (a : A) (v : V) :
    m.play (f * single z a) v = m.act (m.move z) (m.play f (m.coeff a v)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [add_mul, map_add, AddMonoidHom.add_apply, hf, hg]
  | single y b =>
    rw [single_mul_single, play_single, play_single,
      tile, h.add, mul_comm (m.move y), map_mul, map_mul]
    rfl

lemma play_left (hx : m.Reads x f) (g : Row ι A) (v : V) :
    m.play (f * g) v = m.act x (m.play g v) := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g g' hg hg' =>
    simp only [mul_add, map_add, AddMonoidHom.add_apply, hg, hg']
  | single z a =>
    rw [h.play_right, ← hx, play_single]
    change (m.act (m.move z) * m.act x) _ = _
    rw [← map_mul, mul_comm, map_mul]
    rfl

lemma reads_mul (hx : m.Reads x f) (hy : m.Reads y g) :
    m.Reads (x*y) (f*g) :=
  fun v => by rw [h.play_left hx, ← hy, map_mul]; rfl

lemma reads_bounded (x : R) (b : Box ι) (hx : shift x b) :
    ∃ f, m.Reads x f ∧ ∀ z ∈ f.coeff.support, post N z ≤ b + pad (1/N) := by
  obtain ⟨s,a,hs,ha⟩ := h.expand x b hx
  refine ⟨∑ z : s, single z (a z), ?_, ?_⟩
  · intro v
    rw [ha, map_sum, AddMonoidHom.finsetSum_apply]
    simp only [play_single]
  intro z hz
  rw [Finsupp.mem_support_iff, coeff_sum, Finsupp.finsetSum_apply] at hz
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hzw : z = w := by
    by_contra hne
    exact hw (Finsupp.single_eq_of_ne hne)
  rw [hzw]
  exact hs _ w.2

public theorem mesh {Good : (A : Type) → [Ring A] → Prop} (hg : Good A) :
    Mesh Good shift N := by
  have hr (x : R) : ∃ f, m.Reads x f := by
    obtain ⟨b,hb⟩ := h.bounded x
    obtain ⟨f,hf,_⟩ := h.reads_bounded x b hb
    exact ⟨f,hf⟩
  choose f hf using hr
  let φ : R →+* Row ι A := {
    toFun := f
    map_zero' := h.unique (hf _) m.reads_zero
    map_one' := h.unique (hf _) h.reads_one
    map_add' := fun x y => h.unique (hf _) ((hf x).add (hf y))
    map_mul' := fun x y => h.unique (hf _) (h.reads_mul (hf x) (hf y)) }
  refine ⟨_, h.zero, h.add, h.shifts, A, inferInstance, hg,
    φ, fun z => h.unique (hf _) (m.reads_move z), ?_⟩
  intro x b hx
  obtain ⟨g,hg,hb⟩ := h.reads_bounded x b hx
  have : φ x = g := h.unique (hf x) hg
  rwa [this]

end Ready
end
end Mic

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

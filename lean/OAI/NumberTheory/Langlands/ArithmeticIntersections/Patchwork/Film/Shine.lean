module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Apron
public import OAI.NumberTheory.Langlands.Charts.Price.FleckOps

/-! # Shining families of lower aprons

At each finite stage we allow lower panel choices at classical parameters.
We say these shine if along all classical parameter sequences, every choice
at each stage comes from (matches) a chart of a light fleck. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film

open scoped Ac
open Filter Topology Set BLine Charts.Price

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors} [L.Law] {A B : Row L.cat}
variable {F : Film L} {R : F.price.Recovery}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}

/-- Palette of aprons available at each stage. -/
abbrev Ink (F : Film L) (K : Type*) (A : Row L.cat) := ∀ i, K → Set (F.Sleeve A i)

variable (R U)

/-- Shining via a specified light fleck. -/
structure Shines (a : F.Ink K A) (l : Fleck I K F.charts A) : Prop where
  light : l.Light R F.U.ultra U
  realize (v : I → K) (c : F.Array A) :
    (∀ᶠ i in F.U.f, pt (v i) ∈ U ∧ c i ∈ a i (v i)) → ∃ x ∈ l.over v, Matches x c

variable {R U}
variable {a : F.Ink K A} {b : F.Ink K B} {l : Fleck I K F.charts A} {k : Fleck I K F.charts B}

instance (F : Film L) (A : Row L.cat) (i : I) : Nonempty (F.Sleeve A i) :=
  ⟨((F.origin A).patch i).apron⟩

lemma Shines.mono (h : Shines R U a l) {V : Set (BLine K)} (i : V ⊆ U) :
    Shines R V a l := ⟨h.light.mono i,
  fun v c hc => h.realize v c (hc.mono fun _ w => ⟨i w.1, w.2⟩)⟩

lemma Shines.sub (h : Shines R U a l) {a' : F.Ink K A}
    (i : ∀ᶠ i in F.U.f, ∀ z : K, pt z ∈ U → a' i z ⊆ a i z) :
    Shines R U a' l := ⟨h.light,
  fun v c hc => h.realize v c ((i.and hc).mono fun _ w => ⟨w.2.1, w.1 _ w.2.1 w.2.2⟩)⟩

lemma Shines.constant (r : F.Results) {x : F.charts A} {c : F.Array A} (h : Matches x c) :
    Shines R U (fun i _ => {c i}) (.constant x) := ⟨.constant r.good x,
  fun _ _ hc => ⟨x,rfl,h.congr (hc.mono fun _ w => Eq.symm w.2)⟩⟩

lemma evChoice {I : Type*} {α : I → Type*} [∀ i, Nonempty (α i)] {f : Filter I}
    {p : ∀ i, α i → Prop} (h : ∀ᶠ i in f, ∃ x, p i x) :
    ∃ g : ∀ i, α i, ∀ᶠ i in f, p i (g i) := by
  choose! g hg using (show ∀ i, (∃ x, p i x) → ∃ x, p i x from fun _ => id)
  exact ⟨g, h.mono (fun i => hg i)⟩

lemma Shines.act (r : F.Results) (e : A.Iso B) (h : Shines R U a l) :
    Shines R U (fun i z => F.actSleeve i e '' a i z) (l.act e) where
  light := .act r.good e h.light
  realize v c hc := by
    obtain ⟨d, hd⟩ : ∃ d : F.Array A, ∀ᶠ i in F.U.f,
        d i ∈ a i (v i) ∧ F.actSleeve i e (d i) = c i :=
      evChoice (hc.mono fun _ w => w.2)
    obtain ⟨x,hx,xd⟩ := h.realize v d ((hc.and hd).mono fun _ w => ⟨w.1.1,w.2.1⟩)
    exact ⟨_, ⟨x,hx,rfl⟩, (xd.act e).congr (hd.mono fun _ w => w.2)⟩

lemma Shines.mul (r : F.Results)
    (h : Shines R U a l) (j : Shines R U b k) :
    Shines R U (fun i z => image2 (F.mulSleeve i) (a i z) (b i z)) (l.mul k) where
  light := .mul r.good h.light j.light
  realize v c hc := by
    obtain ⟨d, hd⟩ := evChoice
      (p := fun i (s : F.Sleeve A i × F.Sleeve B i) =>
        s.1 ∈ a i (v i) ∧ s.2 ∈ b i (v i) ∧
        F.mulSleeve i s.1 s.2 = c i) (hc.mono fun i w => by
          obtain ⟨-,x,hx,y,hy,m⟩ := w
          exact ⟨(x,y),hx,hy,m⟩)
    obtain ⟨x,hx,xd⟩ := h.realize v _ ((hc.and hd).mono fun _ w => ⟨w.1.1,w.2.1⟩)
    obtain ⟨y,hy,yd⟩ := j.realize v _ ((hc.and hd).mono fun _ w => ⟨w.1.1,w.2.2.1⟩)
    exact ⟨_, ⟨x,hx,y,hy,rfl⟩, (xd.mul yd).congr (hd.mono fun _ w => w.2.2)⟩

lemma Shines.sum (r : F.Results) (e : A.Same B)
    (h : Shines R U a l) (j : Shines R U b k) :
    Shines R U (fun i z => image2 (F.sumSleeve i e) (a i z) (b i z)) (l.sum e k) where
  light := .sum r.good e h.light j.light
  realize v c hc := by
    obtain ⟨d, hd⟩ := evChoice
      (p := fun i (s : F.Sleeve A i × F.Sleeve B i) =>
        s.1 ∈ a i (v i) ∧ s.2 ∈ b i (v i) ∧
        F.sumSleeve i e s.1 s.2 = c i) (hc.mono fun i w => by
          obtain ⟨-,x,hx,y,hy,m⟩ := w
          exact ⟨(x,y),hx,hy,m⟩)
    obtain ⟨x,hx,xd⟩ := h.realize v _ ((hc.and hd).mono fun _ w => ⟨w.1.1,w.2.1⟩)
    obtain ⟨y,hy,yd⟩ := j.realize v _ ((hc.and hd).mono fun _ w => ⟨w.1.1,w.2.2.1⟩)
    exact ⟨_, ⟨x,hx,y,hy,rfl⟩, (xd.sum e yd).congr (hd.mono fun _ w => w.2.2)⟩

lemma Shines.shift [IsAlgClosed K] [CompleteSpace K] (p : F.Lawful) (r : F.Results)
    {g : K → ℝ} (hg : HarmOn U g) {M : ℝ} (bd : ∀ z, pt z ∈ U → |g z| ≤ M)
    (h : Shines R U a l) :
    Shines R U (fun i z => (fun s => F.shiftSleeve i s (g z)) '' a i z)
      (l.shift F.U.ultra g) where
  light := .shift r.good h.light hg bd
  realize v c hc := by
    obtain ⟨d, hd⟩ : ∃ d : F.Array A, ∀ᶠ i in F.U.f,
        d i ∈ a i (v i) ∧ F.shiftSleeve i (d i) (g (v i)) = c i :=
      evChoice (hc.mono fun _ w => w.2)
    obtain ⟨x,hx,xd⟩ := h.realize v d ((hc.and hd).mono fun _ w => ⟨w.1.1,w.2.1⟩)
    have lim : ∃ t ∈ Icc (-M) M, Tendsto (fun i => g (v i)) F.U.f (𝓝 t) :=
      isCompact_Icc.ultrafilter_le_nhds' (F.U.ultra.map fun i => g (v i))
        (hc.mono fun _ w => abs_le.mp (bd _ w.1))
    obtain ⟨t,-,ht⟩ := lim
    exact ⟨_, ⟨x,hx,t,ht,rfl⟩, (xd.shift p ht).congr (hd.mono fun _ w => w.2)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Approx


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding

structure Setup (d : ℕ) where
  c : ℕ
  h : ℕ
  l : ℕ
  N : ℕ
  b : ℕ
  two_le : 2 ≤ d
  h_pos : 0 < h
  l_ge : d * (h+6) ≤ l
  N_pos : 0 < N
  b_ge : (2 * c * h + 2) * (1 + d * h * l) * N ≤ b

variable {d : ℕ}

def Setup.P (q : Setup d) := q.b ^ 2
def Setup.m (q : Setup d) := q.h * q.P
def Setup.B (q : Setup d) := q.l * q.P
def Setup.s (q : Setup d) := (q.h+6) * q.P
abbrev Setup.Λ (q : Setup d) := Fin d × Fin q.h × Fin q.l

abbrev Site (d : ℕ) := Bool × Fin d
abbrev Y (i : Fin d) : Site d := (false, i)
abbrev W (i : Fin d) : Site d := (true, i)

structure Corner (k : Type) [Field k] where
  J : Type
  [add : AddCommGroup J]
  [mod : Module k J]
  x : Module.End k J
  t : Module.End k J

attribute [instance] Corner.add Corner.mod

structure Code (k : Type) [Field k] (d : ℕ) where
  corner : Site d → Corner k
  S : Type
  [add : AddCommGroup S]
  [mod : Module k S]
  ev (i : Site d) : S →ₗ[k] (corner i).J

attribute [instance] Code.add Code.mod

variable {k : Type} [Field k]

namespace Corner

variable (A : Corner k)

/-- Monomial action. -/
def mon (i j : ℕ) : Module.End k A.J := A.x^i * A.t^j

def tail (n : ℕ) : Submodule k A.J :=
  LinearMap.range (A.x^n) ⊔ LinearMap.range (A.t^n)

/-- Projection to the small square. -/
def square (n : ℕ) : A.J →ₗ[k] A.J ⧸ (A.tail n) := (A.tail n).mkQ

/-- Staircase ideals. -/
def stair {m : ℕ} (l : Fin m → ℕ) : Submodule k A.J :=
  ⨆ j, LinearMap.range (A.mon j.val (l j))

structure Laws (m B : ℕ) : Prop where
  commute : Commute A.x A.t
  x_nil : A.x^m = 0
  t_nil : A.t^B = 0

/-- Flatness input via dimension and number of generators. -/
structure Size (m B r : ℕ) : Prop where
  finite : Module.Finite k A.J
  dim : Module.finrank k A.J = r * m * B
  generators :
    Module.finrank k (A.J ⧸ (LinearMap.range A.x ⊔ LinearMap.range A.t)) ≤ r

structure Hom (D : Corner k) where
  f : A.J →ₗ[k] D.J
  x : ∀ v, f (A.x v) = D.x (f v)
  t : ∀ v, f (A.t v) = D.t (f v)

end Corner

namespace Setup

variable (q : Setup d)

/-- Cutoffs admissible for interpolation. -/
structure Allowed (l : Site d → Fin q.m → ℕ) : Prop where
  anti : ∀ i, Antitone (l i)
  fits : ∀ j, (∑ i, l i j) ≤ d * (q.s - j.val) - q.c

end Setup

namespace Code

abbrev J (A : Code k d) (i : Site d) := (A.corner i).J

variable (A : Code k d) (q : Setup d)

def Laws : Prop :=
  ∀ i, (A.corner i).Laws q.m q.B

structure Size (r : ℕ) : Prop where
  laws : A.Laws q
  corner : ∀ i, (A.corner i).Size q.m q.B r
  finite : Module.Finite k A.S
  dim : Module.finrank k A.S ≤ r * ∑ j ∈ Finset.range q.m, (d * (q.s - j) + q.c)

/-- Sufficient condition for stair interpolation, layer by layer. -/
def Layer : Prop :=
  ∀ j < q.m, ∀ l : Site d → ℕ, (∑ i, l i) ≤ d * (q.s - j) - q.c →
    ∀ v : ∀ i, A.J i, ∃ s, ∀ i,
    A.ev i s - ((A.corner i).x ^ j) (v i) ∈
      LinearMap.range ((A.corner i).x ^ (j+1)) ⊔
      LinearMap.range ((A.corner i).mon j (l i))

/-- Corner and section conditions, with common rank `r`. -/
structure Good (r : ℕ) : Prop extends A.Size q r where
  lifts (l) (h : q.Allowed l) (v : ∀ i, A.J i) :
    ∃ s, ∀ i, A.ev i s - v i ∈ (A.corner i).stair (l i)

structure Hom (D : Code k d) where
  s : A.S →ₗ[k] D.S
  cor (i : Site d) : (A.corner i).Hom (D.corner i)
  ev (i : Site d) : ∀ v, (cor i).f (A.ev i v) = D.ev i (s v)

variable {A} {D : Code k d}

def Hom.SiteInjective (φ : A.Hom D) : Prop :=
  ∀ i, Function.Injective (φ.cor i).f

def Hom.Iso (φ : A.Hom D) : Prop :=
  Function.Bijective φ.s ∧ ∀ i, Function.Bijective (φ.cor i).f

variable (A)

/-- Piecewise short exact. -/
def Short {X Y Z : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ LinearMap.ker g = LinearMap.range f

/-- Vertexwise short exact. -/
def Ext (D E : Code k d) : Prop :=
  ∃ (f : A.Hom D) (g : D.Hom E),
    Short f.s g.s ∧ ∀ i, Short (f.cor i).f (g.cor i).f

/-- `A.Iter q n D`: D filtered by n copies of A, obeying the corner laws
(x,t commute, truncation to the common window). -/
inductive Iter (A : Code k d) (q : Setup d) : ℕ → Code k d → Prop where
  | one {D : Code k d} (f : A.Hom D) (hf : f.Iso) : Iter A q 1 D
  | add {n m} {L D R : Code k d} (l : Iter A q n L) (r : Iter A q m R)
      (h : Code.Ext L D R) (laws : D.Laws q) : Iter A q (n+m) D

/-- Componentwise product. -/
def pi {I : Type} (A : I → Code k d) : Code k d where
  corner j := {
    J := ∀ i, (A i).J j
    x := LinearMap.pi fun i => ((A i).corner j).x ∘ₗ LinearMap.proj i
    t := LinearMap.pi fun i => ((A i).corner j).t ∘ₗ LinearMap.proj i
  }
  S := ∀ i, (A i).S
  ev j := LinearMap.pi fun i => (A i).ev j ∘ₗ LinearMap.proj i

abbrev copies (I : Type) := pi (fun _ : I => A)

/-- The frames realizing a tuple. -/
def Frames (τ : Tuple k q.Λ) : Prop :=
  ∃ H V : τ.V →ₗ[k] A.S,
    (∀ i, Function.Bijective ((A.corner (W i)).square q.P ∘ₗ A.ev (W i) ∘ₗ H)) ∧
    (∀ i, Function.Bijective ((A.corner (Y i)).square q.P ∘ₗ A.ev (Y i) ∘ₗ V)) ∧
    (∀ i v, A.ev (Y i) (H v) = ∑ a, ∑ b,
      (A.corner (Y i)).mon ((a : Fin q.h).val * q.P) ((b : Fin q.l).val * q.P)
        (A.ev (Y i) (V (τ.op (i,a,b) v)))) ∧
    (∀ i (a : Fin q.h) (b : Fin q.l), a.val + b.val < q.h → τ.op (i,a,b) = 0)

/-- Comparison via common sections whose polynomial evaluation relations agree,
with a codimension condition on *one* side. -/
def Agrees (r : ℕ) (D : Code k d) : Prop :=
  ∃ (S : Type) (_ : AddCommGroup S) (_ : Module k S) (f : S →ₗ[k] A.S) (g : S →ₗ[k] D.S),
    Module.finrank k A.S ≤ Module.finrank k (LinearMap.range f) + r ∧
    ∀ i (v : Fin q.m → Fin q.B → S),
      ((∑ a, ∑ b, (A.corner i).mon a.val b.val (A.ev i (f (v a b)))) = 0 ↔
       (∑ a, ∑ b, (D.corner i).mon a.val b.val (D.ev i (g (v a b)))) = 0)

end Code

/-- Chosen extraction and transfer principles. -/
structure Extractor (k : Type) [Field k] (q : Setup d) where
  out : Code k d → Tuple k q.Λ
  dim {A : Code k d} {r} : A.Good q r → Module.finrank k (out A).V = r * q.P ^ 2
  frames {A : Code k d} {r} : A.Good q r → A.Frames q (out A)
  agrees {A D : Code k d} {r} : A.Good q r → D.Good q r → A.Agrees q r D →
    (out A).Near (out D) (1/q.N)
  pi {I : Type} [Fintype I] {A : I → Code k d} {r : I → ℕ} :
    (∀ i, (A i).Good q (r i)) →
    (Tuple.pi fun i => out (A i)).Near (out (Code.pi A)) (1/q.N)
  iter {A D : Code k d} {r n} {C : Catalog k q.Λ} {e : ℝ} :
    A.Good q r → A.Iter q n D → App C e (out D) → App C (e + 1/q.N) (out A)

class Extraction : Prop where
  of_layer {k : Type} [Field k] {d} {q : Setup d} {r} {A : Code k d} :
    A.Size q r → A.Layer q → A.Good q r
  ext {k : Type} [Field k] {d} {q : Setup d} {r t} {A D E : Code k d} :
    A.Good q r → E.Good q t → A.Ext D E → D.Laws q → D.Good q (r+t)
  iter {k : Type} [Field k] {d} {q : Setup d} {r n} {A D : Code k d} :
    A.Good q r → A.Iter q n D → D.Good q (n*r)
  pi {k : Type} [Field k] {d} {q : Setup d} {I : Type} [Fintype I]
      {A : I → Code k d} {r : I → ℕ} :
    (∀ i, (A i).Good q (r i)) → (Code.pi A).Good q (∑ i, r i)
  extractor (k : Type) [Field k] [Infinite k] {d} (q : Setup d) :
    Nonempty (Extractor k q)

section convenience

theorem Tuple.Near.symm {Λ : Type} {t u : Tuple k Λ} {δ} (h : t.Near u δ) :
    u.Near t δ := by
  obtain ⟨f, S, hop, herr⟩ := h
  refine ⟨f.symm, S.map f.toLinearMap, ?_, ?_⟩
  · rintro a v ⟨v, hv, rfl⟩
    simp [← hop a v hv]
  · rw [f.finrank_map_eq, ← f.finrank_eq]
    exact herr

theorem Corner.Hom.mon {A D : Corner k} (f : A.Hom D) (a b v) :
    f.f (A.mon a b v) = D.mon a b (f.f v) := by
  induction a with
  | zero =>
    simpa [Corner.mon] using show f.f ((A.t ^ b) v) = (D.t ^ b) (f.f v) from by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ', pow_succ', Module.End.mul_apply, f.t, ih]; rfl
  | succ a ih =>
    unfold Corner.mon
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, Module.End.mul_apply, f.x]
    exact congrArg D.x ih

variable {q : Setup d} {r : ℕ} {A D : Code k d} {C : Catalog k q.Λ} {e : ℝ}

theorem Code.Hom.agrees (f : A.Hom D) (hf : f.SiteInjective) (q : Setup d) (r : ℕ) :
    A.Agrees q r D := by
  refine ⟨_, _, _, LinearMap.id, f.s, by rw [LinearMap.range_id]; simp, fun i v => ?_⟩
  rw [← (hf i).eq_iff, map_zero, map_sum]
  simp only [map_sum, LinearMap.id_apply, Corner.Hom.mon, f.ev]

theorem Extractor.hom (e : Extractor k q) (a : A.Good q r) (b : D.Good q r)
    (f : A.Hom D) (hf : f.SiteInjective) :
    (e.out A).Near (e.out D) (1/q.N) :=
  e.agrees a b (f.agrees hf q r)

theorem Extractor.app_pi (x : Extractor k q) {I : Type} [Fintype I]
    {A : I → Code k d} {r : I → ℕ}
    (good : ∀ i, (A i).Good q (r i)) (h : ∀ i, App C e (x.out (A i))) :
    App C (e + 1/q.N) (x.out (Code.pi A)) :=
  (App.pi h).near (x.pi good) le_rfl

theorem Extractor.app_copies (x : Extractor k q)
    (a : A.Good q r) (h : App C e (x.out A)) (I : Type) [Fintype I] :
    App C (e + 1/q.N) (x.out (A.copies I)) :=
  x.app_pi (fun _ => a) (fun _ => h)

theorem Extractor.app_of_copies (x : Extractor k q)
    (a : A.Good q r) {I : Type} [Fintype I] [Nonempty I]
    (h : App C e (x.out (A.copies I))) :
    App C (e + 1/q.N) (x.out A) :=
  App.of_copies (I := I) (h.near (x.pi (fun _ => a)).symm le_rfl)

theorem Code.Good.copies [Extraction] (a : A.Good q r) (I : Type) [Fintype I] :
    (A.copies I).Good q (Fintype.card I * r) := by
  simpa using Extraction.pi (fun _ : I => a)

theorem Code.Good.iso [Extraction] (a : A.Good q r) (f : A.Hom D) (hf : f.Iso) :
    D.Good q r := by
  simpa using Extraction.iter a (.one f hf)

end convenience

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding

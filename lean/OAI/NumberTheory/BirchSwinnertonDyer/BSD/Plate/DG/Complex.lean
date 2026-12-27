module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Decal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub.Knots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBasic

/-!
# Mixed Hodge complexes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

variable {A B C : DG} {i j k : ℤ}

/-- Filtration data on a complex. -/
@[ext]
structure MH (A : DG) [Module ℂ A] [A.Linear ℂ] where
  W : ℤ → A.Sub
  F : ℤ → A.Sub
  G : ℤ → A.Sub
  [linear_w : ∀ n, (W n).Linear ℂ]
  [linear_f : ∀ n, (F n).Linear ℂ]
  [linear_g : ∀ n, (G n).Linear ℂ]

namespace MH

attribute [instance] linear_w linear_f linear_g

variable [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
  [Module ℂ C] [C.Linear ℂ]

def hodge (M : A.MH) : Hodge A where
  W n := (M.W n).toSubmodule ℂ
  F n := (M.F n).toSubmodule ℂ
  G n := (M.G n).toSubmodule ℂ

/-- Mixed Hodge structure on underlying total space. -/
abbrev Good (M : A.MH) := M.hodge.Good

abbrev Into (M : A.MH) (N : B.MH) (u : A → B) := M.hodge.Into N.hodge u

abbrev Cup (M : A.MH) (N : B.MH) (O : C.MH) (p : A → B → C) :=
  M.hodge.Cup N.hodge O.hodge p

@[simp] theorem mem_hodge_w (M : A.MH) {x} :
    x ∈ M.hodge.W i ↔ x ∈ M.W i := Iff.rfl

@[simp] theorem mem_hodge_f (M : A.MH) {x} :
    x ∈ M.hodge.F i ↔ x ∈ M.F i := Iff.rfl

@[simp] theorem mem_hodge_g (M : A.MH) {x} :
    x ∈ M.hodge.G i ↔ x ∈ M.G i := Iff.rfl

abbrev Product (M : A.MH) (N : B.MH) (O : C.MH) (p : A.Pair B C) :=
  M.Cup N O (fun x y ↦ p x y)

theorem hodge_injective : Injective (hodge (A := A)) := by
  intro M N e
  exact MH.ext
    (funext fun i ↦ Sub.ext fun _ ↦ by rw [← mem_hodge_w, ← mem_hodge_w, e])
    (funext fun i ↦ Sub.ext fun _ ↦ by rw [← mem_hodge_f, ← mem_hodge_f, e])
    (funext fun i ↦ Sub.ext fun _ ↦ by rw [← mem_hodge_g, ← mem_hodge_g, e])

/-- Associated graded complex. -/
abbrev gr (M : A.MH) (r : ℤ) : DG := (M.W r).layer (M.W (r-1))

abbrev grSub (M : A.MH) (r : ℤ) (s : A.Sub) : (M.gr r).Sub :=
  (M.W r).layerSub (M.W (r-1)) s

abbrev grF (M : A.MH) (r p : ℤ) : (M.gr r).Sub := M.grSub r (M.F p)
abbrev grG (M : A.MH) (r p : ℤ) : (M.gr r).Sub := M.grSub r (M.G p)

structure IsMHC (M : A.MH) : Prop where
  w_mono : Monotone M.W
  f_anti : Antitone M.F
  g_anti : Antitone M.G
  w_bot : ∃ n, M.W n = ⊥
  w_top : ∃ n, M.W n = ⊤
  f_bot : ∃ n, M.F n = ⊥
  f_top : ∃ n, M.F n = ⊤
  g_bot : ∃ n, M.G n = ⊥
  g_top : ∃ n, M.G n = ⊤
  pure (r : ℤ) : (M.gr r).Pure r (M.grF r) (M.grG r)

/-- Candidate structure on cohomology. -/
def coh (M : A.MH) : A.H.MH where
  W := A.decal M.W
  F p := (M.F p).hIm
  G q := (M.G q).hIm

abbrev Node (M : A.MH) (r i : ℤ) (x : A) : Prop := (M.W r).Node (M.W (r-1)) i x
abbrev Thin (M : A.MH) (r : ℤ) (x : A) : Prop := (M.W r).Thin (M.W (r-1)) x

abbrev Knots (M : A.MH) (r : ℤ) := (M.W r).Knots (M.W (r-1)) r M.F M.G

theorem pure_iff_knots (M : A.MH) (r) :
    (M.gr r).Pure r (M.grF r) (M.grG r) ↔ M.Knots r :=
  Sub.pure_iff_knots

variable {M : A.MH} {N : B.MH} {O : C.MH}

theorem IsMHC.knots (h : M.IsMHC) (r) : M.Knots r :=
  (M.pure_iff_knots r).mp (h.pure r)

/-! ## Functoriality -/

theorem coh_w (M : A.MH) : M.coh.W = A.decal M.W := rfl
theorem coh_f (M : A.MH) (p) : M.coh.F p = (M.F p).hIm := rfl
theorem coh_g (M : A.MH) (q) : M.coh.G q = (M.G q).hIm := rfl

theorem Into.coh {f : A.Hom B} (hf : M.Into N f) :
    M.coh.Into N.coh f.H where
  w _ _ := f.decal (W := M.W) (X := N.W) fun n _ hx ↦ hf.w n hx
  f p _ := f.hIm (s := M.F p) (t := N.F p) fun _ hx ↦ hf.f p hx
  g q _ := f.hIm (s := M.G q) (t := N.G q) fun _ hx ↦ hf.g q hx

theorem Product.coh {p : A.Pair B C} (hp : M.Product N O p) :
    M.coh.Product N.coh O.coh p.H where
  w _ _ _ hx _ hy := p.decal (W := M.W) (X := N.W) (Y := O.W) hp.w hx hy
  f i j _ hx _ hy := p.hIm (s := M.F i) (t := N.F j) (u := O.F _) (hp.f i j) hx hy
  g i j _ hx _ hy := p.hIm (s := M.G i) (t := N.G j) (u := O.G _) (hp.g i j) hx hy

/-! ## Base operations -/

def swap (M : A.MH) : A.MH where
  W := M.W
  F := M.G
  G := M.F

theorem IsMHC.swap (h : M.IsMHC) : M.swap.IsMHC :=
  ⟨h.w_mono,h.g_anti,h.f_anti,h.w_bot,h.w_top,h.g_bot,h.g_top,h.f_bot,h.f_top,
    fun r ↦ (h.pure r).swap⟩

variable {σ : ℂ →+* ℂ}

def comap (N : B.MH) (f : A.Hom B k) (hf : f.Semilinear σ) : A.MH where
  W n := (N.W n).comap f
  F n := (N.F n).comap f
  G n := (N.G n).comap f
  linear_w _ := Sub.linear_comap hf
  linear_f _ := Sub.linear_comap hf
  linear_g _ := Sub.linear_comap hf

def map (M : A.MH) (f : A.Hom B k) [RingHomSurjective σ] (hf : f.Semilinear σ) : B.MH where
  W n := (M.W n).map f
  F n := (M.F n).map f
  G n := (M.G n).map f
  linear_w _ := Sub.semilinear_map hf RingHomSurjective.is_surjective
  linear_f _ := Sub.semilinear_map hf RingHomSurjective.is_surjective
  linear_g _ := Sub.semilinear_map hf RingHomSurjective.is_surjective

theorem hodge_comap (N : B.MH) (f : A.Hom B k) (hf : f.Semilinear σ) :
    (N.comap f hf).hodge = N.hodge.comap hf.map := rfl

theorem hodge_map (M : A.MH) (f : A.Hom B k) [RingHomSurjective σ] (hf : f.Semilinear σ) :
    (M.map f hf).hodge = M.hodge.map hf.map := rfl

theorem hodge_swap (M : A.MH) :
    M.swap.hodge = M.hodge.swap := rfl

def sub (M : A.MH) (s : A.Sub) [s.Linear ℂ] : s.dg.MH :=
  M.comap s.ι (s.ι_linear ℂ)

def quot (M : A.MH) (s : A.Sub) [s.Linear ℂ] : s.Quot.MH :=
  M.map s.mkQ (s.mkQ_linear ℂ)

theorem into_part (M : A.MH) (i) : M.Into M (A.part i) where
  w n _ hx := (M.W n).part_mem hx i
  f n _ hx := (M.F n).part_mem hx i
  g n _ hx := (M.G n).part_mem hx i

theorem into_d (M : A.MH) : M.Into M A.d where
  w n _ hx := (M.W n).d_mem hx
  f n _ hx := (M.F n).d_mem hx
  g n _ hx := (M.G n).d_mem hx

def slice (M : A.MH) (i : ℤ) : Hodge (A.slice i) :=
  M.hodge.sub (A.sliceSubmodule ℂ i)

end MH
end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer

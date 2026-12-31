module

public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tuples and alternating coboundary

We write homogeneous cochains on tuples `Row X n`. Define alternating
coboundary by recursion, which makes the first-face identity definitional.
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC

/-- Ordered row of `n` vertices. -/
abbrev Row (X : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => X × Row X n

namespace Row

variable {X Y Z : Type} {n : ℕ}

instance instTopology [TopologicalSpace X] : ∀ n, TopologicalSpace (Row X n)
  | 0 => inferInstanceAs (TopologicalSpace Unit)
  | n+1 =>
    letI : TopologicalSpace (Row X n) := instTopology n
    inferInstanceAs (TopologicalSpace (X × Row X n))

def map (u : X → Y) : {n : ℕ} → Row X n → Row Y n
  | 0, x => x
  | _+1, x => (u x.1, map u x.2)

theorem map_cons (u : X → Y) (x) (xs : Row X n) :
    map u (n := n+1) (x,xs) = (u x,map u xs) := rfl

theorem map_id (x : Row X n) : map (fun a ↦ a) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih x.2)

theorem map_map (u : X → Y) (v : Y → Z) (x : Row X n) :
    map v (map u x) = map (fun a ↦ v (u a)) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih x.2)

theorem map_congr {u u' : X → Y} (h : ∀ x, u x = u' x) (t : Row X n) :
    map u t = map u' t := by rw [funext h]

theorem continuous_family_map [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {u : Z → X → Y} (hu : Continuous (Function.uncurry u)) :
    Continuous (fun t : Z × Row X n ↦ map (u t.1) t.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have h1 : Continuous (fun t : Z × Row X (n+1) ↦ (t.1,t.2.1)) :=
      continuous_fst.prodMk continuous_snd.fst
    have h2 : Continuous (fun t : Z × Row X (n+1) ↦ (t.1,t.2.2)) :=
      continuous_fst.prodMk continuous_snd.snd
    exact (hu.comp h1).prodMk (ih.comp h2)

theorem continuous_map [TopologicalSpace X] [TopologicalSpace Y]
    {u : X → Y} (hu : Continuous u) :
    Continuous (map (n := n) u) :=
  (continuous_family_map (n := n) (u := fun _ : Unit ↦ u)
    (hu.comp continuous_snd)).comp ((continuous_const (y := ())).prodMk continuous_id)

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- Alternating sum of pullbacks along single deletions. -/
def cob : ∀ {n : ℕ}, (Row X n → M) → Row X (n+1) → M
  | 0, f, t => f t.2
  | _+1, f, t => f t.2 - cob (fun z ↦ f (t.1,z)) t.2

theorem cob_succ (f : Row X (n+1) → M) (x) (xs : Row X (n+1)) :
    cob f (x,xs) = f xs - cob (fun z ↦ f (x,z)) xs := rfl

theorem cob_add (f g : Row X n → M) :
    cob (fun z ↦ f z + g z) = fun z ↦ cob f z + cob g z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    obtain ⟨x,xs⟩ := t
    rw [cob_succ, cob_succ, cob_succ, ih (fun z ↦ f (x,z)) (fun z ↦ g (x,z))]
    exact add_sub_add_comm ..

theorem cob_sub (f g : Row X n → M) :
    cob (fun z ↦ f z - g z) = fun z ↦ cob f z - cob g z := by
  funext t
  apply eq_sub_iff_add_eq.mpr
  have h := congrFun (cob_add (fun z ↦ f z - g z) g) t
  simpa only [sub_add_cancel] using h.symm

theorem cob_cob (f : Row X n → M) :
    cob (cob f) = fun _ ↦ 0 := by
  induction n with
  | zero =>
    funext t
    obtain ⟨x,y,_⟩ := t
    exact sub_self (f ())
  | succ n ih =>
    funext t
    obtain ⟨x,xs⟩ := t
    rw [cob_succ]
    change cob f xs - cob (fun z ↦ f z - cob (fun s ↦ f (x,s)) z) xs = 0
    rw [cob_sub f (cob (n := n) _), ih]
    simp

/-- Compatibility of coboundary with changes of vertices and coefficients. -/
theorem cob_nat (u : X → Y) (v : M →+ N)
    (f : Row X n → M) (g : Row Y n → N)
    (h : ∀ z, g (map u z) = v (f z)) :
    ∀ z, cob g (map u z) = v (cob f z) := by
  induction n with
  | zero => exact fun z ↦ h z.2
  | succ n ih =>
    rintro ⟨x,xs⟩
    rw [map_cons, cob_succ, cob_succ, map_sub, h]
    rw [ih (fun z ↦ f (x,z)) (fun z ↦ g (u x,z)) (fun z ↦ h (x,z))]

theorem cob_map (u : X → Y) (g : Row Y n → M) (t : Row X (n+1)) :
    cob (fun z ↦ g (map u z)) t = cob g (map u t) :=
  (cob_nat u (AddMonoidHom.id M) (fun z ↦ g (map u z)) g (fun _ ↦ rfl) t).symm

theorem cob_val (v : M →+ N) (f : Row X n → M) (t) :
    cob (fun z ↦ v (f z)) t = v (cob f t) := by
  have h := cob_nat (fun x ↦ x) v f (fun z ↦ v (f z)) (by intro z; rw [map_id]) t
  rw [map_id] at h
  exact h

variable [TopologicalSpace X] [TopologicalSpace M] [IsTopologicalAddGroup M]

theorem continuous_family_cob [TopologicalSpace Z]
    (f : Z → Row X n → M) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t : Z × Row X (n+1) ↦ cob (f t.1) t.2) := by
  induction n generalizing Z with
  | zero =>
    have h : Continuous (fun t : Z × Row X 1 ↦ (t.1,t.2.2)) :=
      continuous_fst.prodMk continuous_snd.snd
    exact hf.comp h
  | succ n ih =>
    have h1 : Continuous (fun t : Z × Row X (n+2) ↦ (t.1,t.2.2)) :=
      continuous_fst.prodMk continuous_snd.snd
    have h2 : Continuous (fun t : Z × Row X (n+2) ↦ ((t.1,t.2.1),t.2.2)) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    have h3 : Continuous (fun t : (Z × X) × Row X n ↦
        (t.1.1, ((t.1.2,t.2) : Row X (n+1)))) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
    exact (hf.comp h1).sub
      ((ih (fun (z : Z × X) t ↦ f z.1 (z.2,t)) (hf.comp h3)).comp h2)

theorem continuous_cob {f : Row X n → M} (hf : Continuous f) :
    Continuous (cob f) :=
  (continuous_family_cob (fun _ : Unit ↦ f) (hf.comp continuous_snd)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

end Row
end OAI.GroupTheory.Langlands.GC

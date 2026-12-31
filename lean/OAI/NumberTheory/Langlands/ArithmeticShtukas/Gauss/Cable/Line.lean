module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cable

/-!
Digit cable: graph predicates for integral matrices.
Static step matrices. Band-partition rule.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Digit
open AddMonoidHom (fst snd inl inr)

variable {p : ℕ} [Fact p.Prime] {Z : Type*} {T : ℝ}
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

namespace Cable

/-- Defect y − f(x). -/
def defect (f : Mat p D E) : Mat p (D × E) E :=
  two - f ∘ₗ one

/-- Graph modulo the thermal floor. -/
def line (T u : ℝ) (f : Mat p D E) : DRaw p (D × E) :=
  (dprod (base p D) (deep p E T u)).comap (join one (defect f))

def cableLine (T : ℝ) (f : Z → ℝ → Mat p D E) : Z → DShell p (D × E) :=
  fun z u => line T u (f z u)

lemma mem_line {u : ℝ} {f : Mat p D E} {z : DLoc p (D × E)} :
    z ∈ line T u f ↔ one z ∈ base p D ∧ two z - f (one z) ∈ deep p E T u :=
  duo_dprod

lemma duo_line {u : ℝ} {f : Mat p D E} {x y} :
    duo x y ∈ line T u f ↔ x ∈ base p D ∧ y - f x ∈ deep p E T u := by
  rw [mem_line, one_duo, two_duo]

lemma graph_mem {u : ℝ} {f : Mat p D E} {x} (hx : x ∈ base p D) :
    duo x (f x) ∈ line T u f := by
  rw [duo_line,sub_self]
  exact ⟨hx,Submodule.zero_mem _⟩

lemma defect_base {f : Mat p D E} (h : Whole f) :
    (base p _).comap (join one (defect f)) = base p _ := by
  ext z
  rw [Submodule.mem_comap, join_apply, duo_base, base_pair (z := z)]
  apply and_congr_right
  intro hx
  change two z - f (one z) ∈ base p E ↔ _
  constructor
  · intro e
    rw [← sub_add_cancel (two z) (f (one z))]
    exact Submodule.add_mem _ e (h hx)
  · intro e; exact Submodule.sub_mem _ e (h hx)

lemma line_upper (ht : 0 ≤ T) {f : Mat p D E} (h : Whole f) {u} :
    line T u f ≤ base p _ := by
  calc
    _ ≤ (dprod (base p D) (base p E)).comap (join one (defect f)) :=
      Submodule.comap_mono (dprod_mono le_rfl (deep_le ht))
    _ = _ := by
      unfold base
      rw [dprod_std]
      exact defect_base h

lemma line_box (ht : 0 ≤ T) {f : ℝ → Mat p D E} (h : ∀ u ∈ slit p, Whole (f u)) :
    Box T (fun u => line T u (f u)) := by
  intro u hu
  rw [zero_mul]
  constructor
  · intro z hz
    obtain ⟨hx,hy⟩ := deep_pair.mp hz
    exact mem_line.mpr ⟨deep_le ht hx, Submodule.sub_mem _ hy ((h u hu).deeply hx)⟩
  · rw [shift_zero]; exact line_upper ht (h u hu)

lemma line_kernel (f : Mat p D E) (u) :
    (line T u f).comap (DA.loc p (inr _ _)) = deep p E T u := by
  ext y
  have e : DA.loc p (inr D E) y = duo 0 y := by simp [duo]
  rw [Submodule.mem_comap, e, duo_line]
  simp

lemma line_first (f : Mat p D E) (u) :
    (line T u f).map (DA.loc p (fst _ _)) = base p D := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (mem_line.mp hz).1
  · intro x hx
    exact ⟨duo x (f x),graph_mem hx,one_duo ..⟩

private lemma exact_seq : Function.Exact (inr D E) (fst D E) := by
  rintro ⟨x,y⟩
  change x = 0 ↔ _
  constructor
  · rintro rfl; exact ⟨y,rfl⟩
  · rintro ⟨z,h⟩; exact congrArg Prod.fst h.symm

variable [Finite D] [PPower p D] [Finite E] [PPower p E] {C : Cable p Z T}

lemma line_cost [ShellAPI] (f : ℝ → Mat p D E) (h : IsShell (fun u => line T u (f u))) :
    (physical p _).cost (fun u => line T u (f u)) =
      (physical p E).cost (deep p E T) + (physical p D).cost (fun _ => base p D) := by
  have hi : Function.Injective (inr D E) := fun _ _ e => congrArg Prod.snd e
  have hs : Function.Surjective (fst D E) := fun x => ⟨(x,0),rfl⟩
  refine (cost_exact hi exact_seq hs h).trans ?_
  exact congrArg₂ (· + ·)
    (cost_agree fun u _ => line_kernel ..)
    (cost_agree fun u _ => line_first ..)

lemma line_shared [ShellAPI] {f : Z → ℝ → Mat p D E}
    (h : ∀ z, IsShell (cableLine T f z)) : Shared (cableLine T f) :=
  fun z z' => (line_cost (f z) (h z)).trans (line_cost (f z') (h z')).symm

variable (C) in
def Linked (f : Z → ℝ → Mat p D E) : Prop :=
  C.Good (cableLine T f)

lemma Linked.whole {f : Z → ℝ → Mat p D E} (hf : C.Linked f) (z : Z) {u} (hu : u ∈ slit p) :
    Whole (f z u) := by
  intro x hx
  have h : duo x (f z u x) ∈ cableLine T f z u := graph_mem hx
  exact (duo_base.mp (ceiling hf z hu h)).2

lemma Linked.congr {f g : Z → ℝ → Mat p D E} (hf : C.Linked f)
    (h : ∀ z, Set.EqOn (f z) (g z) (slit p)) : C.Linked g :=
  C.congr hf fun z u hu => congrArg (line T u) (h z hu)

variable (C) in
lemma fixed [ShellAPI] {f : ℝ → Mat p D E}
    (hs : StepOn f (slit p)) (h : ∀ u ∈ slit p, Whole (f u)) : C.Linked (fun _ => f) := by
  apply C.fix _ (line_box C.time h)
  have a : IsShell (fun _ => base p D) := isShellOn_std
  have b : IsShell (deep p E T) := IsShellOn.delta isShellOn_std T
  exact (a.direct b).comap_var (hs.map fun v => join one (defect v))
    (fun u hu => defect_base (h u hu))

variable (C) in
lemma const [ShellAPI] {f : Mat p D E} (h : Whole f) : C.Linked (fun _ _ => f) :=
  C.fixed (StepOn.const f) (fun _ _ => h)

section Band

open scoped Classical

/-- Graph on (a,b]; full standard lattice off this band. -/
def band (T : ℝ) (f : Z → ℝ → Mat p D E) (a b : ℝ) : Z → DShell p (D × E) :=
  fun z u => if u ∈ Set.Ioc a b then line T u (f z u) else base p _

lemma glue_band {f : Z → ℝ → Mat p D E} {a b c} (h : a ≤ b) (h' : b ≤ c)
    (hf : C.Good (band T f a b)) (hg : C.Good (band T f b c)) :
    C.Good (band T f a c) := by
  apply C.congr (meet hf hg ?_)
  · intro z u hu
    rcases le_or_gt u b with l|r
    · have h1 : u ∉ Set.Ioc b c := fun e => not_lt_of_ge l e.1
      have h2 : (u ∈ Set.Ioc a c) = (u ∈ Set.Ioc a b) := by simp [l,l.trans h']
      have hx := ceiling hf z hu
      unfold band at *
      simpa only [ite_eq_right h1,h2] using inf_eq_left.mpr hx
    · have h1 : u ∉ Set.Ioc a b := fun e => r.not_ge e.2
      have h2 : (u ∈ Set.Ioc a c) = (u ∈ Set.Ioc b c) := by simp [r,h.trans_lt r]
      have hx := ceiling hg z hu
      unfold band at *
      simpa only [ite_eq_right h1,h2] using inf_eq_right.mpr hx
  · intro z u hu
    rcases le_or_gt u b with l|r
    · apply le_sup_of_le_right
      simp [band,l.not_gt]
    · apply le_sup_of_le_left
      simp [band,r.not_ge]

lemma of_band {f : Z → ℝ → Mat p D E} (h : C.Good (band T f (-logP p) 0)) :
    C.Linked f := C.congr h fun _ _ hu => ite_eq_left hu

lemma of_short {f : Z → ℝ → Mat p D E} {d : ℝ} (hd : 0 < d)
    (h : ∀ a b, -logP p ≤ a → a < b → b ≤ 0 → b - a ≤ d → C.Good (band T f a b)) :
    C.Linked f := by
  have all (n : ℕ) (a b : ℝ) (ha : -logP p ≤ a) (hab : a < b) (hb : b ≤ 0)
      (hle : b - a ≤ n * d) : C.Good (band T f a b) := by
    induction n generalizing a with
    | zero => simp only [Nat.cast_zero, zero_mul] at hle; linarith
    | succ n ih =>
      rcases le_or_gt (b - a) d with l|l
      · exact h a b ha hab hb l
      have ac : a < a + d := by linarith
      have cb : a + d < b := by linarith
      rw [Nat.cast_succ, add_mul] at hle
      exact glue_band ac.le cb.le (h _ _ ha ac (cb.le.trans hb) (by linarith))
        (ih _ (ha.trans ac.le) cb (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (logP p / d)
  rw [div_lt_iff₀ hd] at hn
  apply of_band (all n _ _ le_rfl (neg_neg_of_pos (logP_pos p)) le_rfl _)
  simpa using hn.le

end Band

section Impose

/-!
To impose a cable-line test on selected coordinates of a system,
it suffices to have a free output register.
-/

variable [Finite F] [PPower p F]

variable (T) in
def test (a : D →+ E) (b : D →+ F) (f : Z → ℝ → Mat p E F) (X : Z → DShell p D) :
    Z → DShell p D :=
  fun z u => X z u ⊓ (deep p F T u).comap (DA.loc p b - f z u ∘ₗ DA.loc p a)

omit [Finite D] [Finite E] [Finite F] [PPower p D] [PPower p E] [PPower p F] in
lemma mem_test {a : D →+ E} {b : D →+ F} {f : Z → ℝ → Mat p E F}
    {X : Z → DShell p D} {z u x} :
    x ∈ test T a b f X z u ↔ x ∈ X z u ∧
      DA.loc p b x - f z u (DA.loc p a x) ∈ deep p F T u := Iff.rfl

lemma impose (a : D →+ E) (b : D →+ F) {f : Z → ℝ → Mat p E F} (hf : C.Linked f)
    {X : Z → DShell p D} (hX : C.Good X)
    (free : ∀ z u, u ∈ slit p → ∀ y ∈ base p F,
      ∃ x ∈ X z u, DA.loc p a x = 0 ∧ DA.loc p b x = y) :
    C.Good (test T a b f X) := by
  refine C.congr (plug (a.prod b) hX hf ?_) ?_

  · intro z u hu t ht
    obtain ⟨h1,h2⟩ := base_pair.mp ht
    obtain ⟨x,hx,ha,hb⟩ := free z u hu _ (Submodule.sub_mem _ h2 (hf.whole z hu h1))
    refine ⟨x,hx,mem_line.mpr ?_⟩
    rw [loc_prod, ha, hb, map_sub, map_sub, one_duo, two_duo, sub_zero,
      sub_sub_cancel, sub_self]
    exact ⟨h1,Submodule.zero_mem _⟩
  · intro z u hu
    ext x
    rw [Submodule.mem_inf, Submodule.mem_comap, mem_test]
    apply and_congr_right
    intro hx
    rw [loc_prod, cableLine, duo_line]
    exact and_iff_right (whole_loc p a (ceiling hX z hu hx))

end Impose
end Cable
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

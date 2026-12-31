module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
# Simultaneous bounded changes at coprime places

Modify an arithmetic bundle by prescribed lattice changes at finitely
many pairwise coprime places. We construct a hypercube of forms with edge
differences supported at the respective places. It is unique given the
edges at the origin (Chinese remainder argument at a pair); thus functorial,
including for tensor products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {v w : R.Place} {P Q : R.G} {L L' : Form P} {M M' : Form Q}

namespace Bundle

variable (A : R.Bundle) {L : Form A.gen}

/-- Quotient by a nearby smaller form is local. -/
theorem isLocal_shadow (hl : L ≤ A.form) (hv : v.Near A.form L)
    {Y : R.C} {p : Mor A.obj Y} (hp : p.Epic) (h : A.shadow L ≤ p.ker) :
    v.IsLocal Y := by
  obtain ⟨a, _, ha, _⟩ := hv
  let t := min a 0
  have hle : (A.shift v t).form ≤ (L.rep.shift v 0).form := by
    rw [← shift_form, ← shift_form, Form.shift_zero, Form.form_rep]
    exact (Form.shift_mono v le_rfl (min_le_left ..)).trans ha
  rw [Form.le_iff, integral_form] at hle
  obtain ⟨f, hf⟩ := hle

  have ht : t ≤ 0 := min_le_right ..
  have fac : v.trans t 0 A.obj = f ≫ₐ (v.shift 0).map (A.fromForm hl) := by
    apply (A.shift v t).map_injective (A.shift v 0)
    rw [map_seq _ (L.rep.shift v 0), hf, v.map_shift_map, A.map_fromForm, v.map_trans ht]
    exact (Mor.seq_aid (aid A.gen)).symm
  have hz : A.fromForm hl ≫ₐ p = 0 :=
    Mor.range_le_ker_iff.mp (by rwa [range_fromForm])
  refine ⟨_, (v.killed_diff_iff ht).mpr (((v.shift_exact t).map_epic hp).cancel.mp ?_)⟩
  rw [v.trans_nat, fac, Mor.seq_assoc, ← AF.map_seq, hz, AF.map_zero, Mor.seq_zero,
    Mor.seq_zero]

variable {L' : Form A.gen}

theorem shadow_sup_coprime (hc : v.Coprime w)
    (hl : L ≤ A.form) (hv : v.Near A.form L)
    (hl' : L' ≤ A.form) (hw : w.Near A.form L') :
    A.shadow L ⊔ A.shadow L' = ⊤ := by
  let U := A.shadow L ⊔ A.shadow L'
  have hz := hc.isZero
    (A.isLocal_shadow hl hv U.proj_epic (by rw [Sb.ker_proj]; exact le_sup_left))
    (A.isLocal_shadow hl' hw U.proj_epic (by rw [Sb.ker_proj]; exact le_sup_right))
  change U = _
  rw [← U.ker_proj, hz.eq_to U.proj]
  simp

end Bundle


namespace Form.Integral

variable {f : Mor P Q}

private theorem weakenAux (h : L.Integral M f) (hl : L' ≤ L) (hm : M ≤ M') :
    L'.Integral M' f := by
  rw [le_iff] at hl hm
  simpa using (hl.seq h).seq hm

theorem after_shift (h : L.Integral M f)
    (hl : v.Near L L') (hm : v.Near M M') :
    ∃ a, (L'.shift v a).Integral M' f := by
  obtain ⟨a, _, ha, _⟩ := hl.symm
  obtain ⟨b, _, hb, _⟩ := hm
  refine ⟨a + b, ?_⟩
  rw [← Form.shift_shift]
  exact ((h.weakenAux ha le_rfl).shift v le_rfl).weakenAux le_rfl hb

private theorem aux (hv : ∃ a, (L.shift v a).Integral M f) :
    ∃ S ≤ L.rep.form, v.Near L.rep.form S ∧ S.Integral M f := by
  obtain ⟨a, ha⟩ := hv
  rw [form_rep]
  exact ⟨_, by simpa using shift_mono v (le_refl L) (min_le_right a 0),
    .shiftRight v L (min a 0), ha.weakenAux (shift_mono v le_rfl (min_le_left ..)) le_rfl⟩

theorem of_coprime (hc : v.Coprime w)
    (hv : ∃ a, (L.shift v a).Integral M f)
    (hw : ∃ b, (L.shift w b).Integral M f) :
    L.Integral M f := by
  obtain ⟨_, ha, va, ia⟩ := aux hv
  obtain ⟨_, hb, vb, ib⟩ := aux hw
  exact L.rep.integral_of_shadow_sup M.rep ha hb
    (L.rep.shadow_sup_coprime hc ha va hb vb) f ia ib

end Form.Integral

theorem Place.Coprime.le_of_shift (hc : v.Coprime w)
    (hv : ∃ a, L.shift v a ≤ L') (hw : ∃ b, L.shift w b ≤ L') : L ≤ L' := by
  simp_rw [Form.le_iff] at hv hw ⊢
  exact .of_coprime hc hv hw

variable {ι : Type*} (p : ι → R.Place)

open scoped Classical

def PatchEdges (Y : Finset ι → Form P) : Prop :=
  ∀ (S : Finset ι) (i : ι), (p i).Near (Y S) (Y (insert i S))

theorem Place.Near.vadd (h : v.Near L L') (c : R.UnitForm) :
    v.Near (c +ᵥ L) (c +ᵥ L') := by
  have e (a) : (c +ᵥ L).shift v a = c +ᵥ (L.shift v a) := by
    unfold Form.shift
    rw [← add_vadd, add_comm, add_vadd]
  obtain ⟨a, b, ha, hb⟩ := h
  exact ⟨a, b, by rw [e]; exact Form.vadd_mono le_rfl ha,
    by rw [e]; exact Form.vadd_mono le_rfl hb⟩


namespace PatchEdges

variable {p}

theorem edge [d : DecidableEq ι] {Y : Finset ι → Form P}
    (h : PatchEdges p Y) (S : Finset ι) (i : ι) :
    (p i).Near (Y S) (Y (insert i S)) := by
  have : d = Classical.decEq _ := Subsingleton.elim ..
  subst d
  exact h S i

private def slice (L : Form P) (x : ι → Form P) (S : Finset ι) : Set (Form P) :=
  insert L (x '' (S : Set ι))

private theorem upAux (S : Finset ι) (i : ι) {x : ι → Form P}
    {Y : Form P} (hy : IsLUB (slice L x S) Y)
    (hi : (p i).Near L (x i)) :
    ∃ Z, IsLUB (slice L x (insert i S)) Z ∧ (p i).Near Y Z := by
  obtain ⟨_, b, _, hb⟩ := hi
  have hu : Y ≤ Y.shift (p i) (max b 0) := by
    simpa using Form.shift_mono (p i) (le_refl Y) (le_max_right b 0)
  have hx := hb.trans (Form.shift_mono (p i)
    (show L ≤ Y from hy.1 (Set.mem_insert ..)) (le_max_left b 0))
  obtain ⟨Z, hz⟩ := Form.exists_lub hu hx
  have hyz : Y ≤ Z := hz.1 (by simp)
  refine ⟨Z, ?_, 0, max b 0, by simpa, hz.2 (by simpa using And.intro hu hx)⟩
  have e : slice L x (insert i S) = insert (x i) (slice L x S) := by
    rw [slice, slice, Finset.coe_insert, Set.image_insert_eq, Set.insert_comm]
  rw [e]

  constructor
  · rintro _ (rfl | hw)
    · exact hz.1 (by simp)
    · exact (hy.1 hw).trans hyz
  · intro _ h
    refine hz.2 ?_
    rintro _ (rfl | rfl)
    · exact hy.2 (fun _ hw => h (.inr hw))
    · exact h (Set.mem_insert ..)

private theorem upward {x : ι → Form P} (hle : ∀ i, L ≤ x i)
    (hx : ∀ i, (p i).Near L (x i)) :
    ∃ Y, PatchEdges p Y ∧ Y ∅ = L ∧ ∀ i, Y {i} = x i := by
  have lem (S : Finset ι) : ∃ Z, IsLUB (slice L x S) Z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨L, by simp [slice]⟩
    | @insert i S _ ih =>
      obtain ⟨_, hy⟩ := ih
      obtain ⟨_, hz, _⟩ := upAux S i hy (hx i)
      exact ⟨_, hz⟩
  choose Y h using lem
  refine ⟨Y, ?_, (h ∅).unique (by simp [slice]), fun i => (h _).unique ?_⟩
  · intro S i
    obtain ⟨Z, hz, k⟩ := upAux S i (h S) (hx i)
    rwa [(h _).unique hz]
  · simpa only [slice, Finset.coe_singleton, Set.image_singleton] using
      (show IsLUB {L, x i} (x i) from
        ⟨by simpa using hle i, fun _ hu => hu (by simp)⟩)


theorem exists_cube {x : ι → Form P}
    (hx : ∀ i, (p i).Near L (x i)) :
    ∃ Y, PatchEdges p Y ∧ Y ∅ = L ∧ ∀ i, Y {i} = x i := by
  have ex (i) : ∃ t, L ≤ (x i).shift (p i) t := by
    obtain ⟨_, t, _, ht⟩ := (hx i).symm
    exact ⟨t, ht⟩
  choose t ht using ex
  obtain ⟨Y, h, h₀, h₁⟩ := upward ht fun i => (hx i).trans (.shiftRight ..)
  let c (i) : R.UnitForm := (p i).path (-t i)
  refine ⟨fun S => (∑ i ∈ S, c i) +ᵥ Y S, ?_, by simp [h₀], fun i => ?_⟩
  · intro S i
    dsimp only
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi]
      exact .refl ..
    rw [Finset.sum_insert hi, add_vadd]
    exact ((h S i).vadd _).trans (Place.Near.shiftRight ..)
  · dsimp only
    rw [Finset.sum_singleton, h₁]
    change ((x i).shift (p i) _).shift (p i) (-t i) = _
    simp

variable {X : Finset ι → Form P} {Y : Finset ι → Form Q}


theorem integral (hx : PatchEdges p X) (hy : PatchEdges p Y)
    {S : Finset ι} (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))
    {f : Mor P Q} (h₀ : (X ∅).Integral (Y ∅) f)
    (h₁ : ∀ i ∈ S, (X {i}).Integral (Y {i}) f) : (X S).Integral (Y S) f := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases lt_or_ge 1 S.card with hs | hs
    · have step (i) (hi : i ∈ S) : ∃ a, ((X S).shift (p i) a).Integral (Y S) f := by
        have h := ih (S.erase i) (Finset.erase_ssubset hi) (hc.mono (S.erase_subset i))
          (fun _ hj => h₁ _ (Finset.mem_of_mem_erase hj))
        simpa only [Finset.insert_erase hi] using h.after_shift (hx _ i) (hy _ i)
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hs
      exact .of_coprime (hc hi hj hne) (step i hi) (step j hj)
    · rcases hs.eq_or_lt with h | h
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        exact h₁ i (by simp)
      · have : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h)
        rwa [this]


variable {X' : Finset ι → Form P} {S : Finset ι}

theorem le (hx : PatchEdges p X) (hy : PatchEdges p X')
    (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))
    (h₀ : X ∅ ≤ X' ∅) (h₁ : ∀ i ∈ S, X {i} ≤ X' {i}) :
    X S ≤ X' S := by
  simp_rw [Form.le_iff] at h₀ h₁ ⊢
  exact hx.integral hy hc h₀ h₁

theorem unique (hx : PatchEdges p X) (hy : PatchEdges p X')
    (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))
    (h₀ : X ∅ = X' ∅) (h₁ : ∀ i ∈ S, X {i} = X' {i}) :
    X S = X' S :=
  le_antisymm (hx.le hy hc h₀.le fun i hi => (h₁ i hi).le)
    (hy.le hx hc h₀.ge fun i hi => (h₁ i hi).ge)

end PatchEdges

namespace Bundle

variable (A : R.Bundle) (x : ∀ i, (p i).Lat A)

/-- Simultaneous finite modification. -/
def patch : Finset ι → Form A.gen :=
  (PatchEdges.exists_cube fun i => (x i).near).choose

theorem patch_edges : PatchEdges p (patch p A x) :=
  (PatchEdges.exists_cube fun i => (x i).near).choose_spec.1


@[simp] theorem patch_empty : A.patch p x ∅ = A.form :=
  (PatchEdges.exists_cube fun i => (x i).near).choose_spec.2.1

@[simp] theorem patch_singleton (i : ι) : A.patch p x {i} = (x i).form :=
  (PatchEdges.exists_cube fun i => (x i).near).choose_spec.2.2 _

theorem patch_insert [DecidableEq ι] (S : Finset ι) (i : ι) :
    (p i).Near (A.patch p x S) (A.patch p x (insert i S)) :=
  (A.patch_edges p x).edge S i

variable {p x} {S : Finset ι}
  (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))

include hc

theorem patch_integral (B : R.Bundle) {y : ∀ i, (p i).Lat B} {f : Mor A.gen B.gen}
    (h₀ : A.Integral B f) (h : ∀ i ∈ S, (x i).form.Integral (y i).form f) :
    (A.patch p x S).Integral (B.patch p y S) f := by
  apply (A.patch_edges p x).integral (B.patch_edges p y) hc
  · rwa [patch_empty, patch_empty, integral_form]
  · simpa only [patch_singleton] using h

theorem patch_eq {Y : Finset ι → Form A.gen}
    (hy : PatchEdges p Y) (h₀ : A.form = Y ∅) (h : ∀ i ∈ S, (x i).form = Y {i}) :
    A.patch p x S = Y S :=
  (A.patch_edges p x).unique hy hc (by rwa [patch_empty]) (by simpa)


theorem patch_zero : A.patch p (fun _ => 0) S = A.form :=
  A.patch_eq hc (Y := fun _ => _) (fun _ _ => .refl ..) rfl (fun _ _ => rfl)

variable (B : R.Bundle) (x : ∀ i, (p i).Lat A) (y : ∀ i, (p i).Lat B)

theorem patch_tensor :
    (A.tensor B).patch p (fun i => (x i).tensor (y i)) S =
    (A.patch p x S).tensor (B.patch p y S) :=
  (A.tensor B).patch_eq hc
    (Y := fun S => (A.patch p x S).tensor (B.patch p y S))
    (fun T i => (A.patch_edges p x T i).tensor (B.patch_edges p y T i))
    (by rw [patch_empty, patch_empty, tensor_form])
    (fun _ _ => by rw [patch_singleton, patch_singleton]; rfl)

theorem patch_bip :
    (A.bip B).patch p (fun i => (x i).bip (y i)) S =
    (A.patch p x S).bip (B.patch p y S) :=
  (A.bip B).patch_eq hc
    (Y := fun S => (A.patch p x S).bip (B.patch p y S))
    (fun T i => (A.patch_edges p x T i).bip (B.patch_edges p y T i))
    (by rw [patch_empty, patch_empty, bip_form])
    (fun _ _ => by rw [patch_singleton, patch_singleton]; rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

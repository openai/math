module

public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P6

open SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C]
variable {W W' X X' Y Y' : C}

/-- Inputs w for which ax=hw can be solved. -/
def solutions (a : X ⟶ Y) (h : W ⟶ Y) : Subobject W :=
  kernelSubobject (h ≫ cokernel.π a)

theorem mem_solutions (a : X ⟶ Y) (h : W ⟶ Y) (w : El W) :
    w ∈ solutions a h ↔ ∃ x, ap a x = ap h w := by
  simp [solutions, cokernel_iff]

namespace Solutions

theorem le_pull {a : X ⟶ Y} {h : W ⟶ Y} {a' : X' ⟶ Y'} {h' : W' ⟶ Y'}
    {u : W ⟶ W'} (f : X ⟶ X') (g : Y ⟶ Y')
    (ha : a ≫ g = f ≫ a') (hh : h ≫ g = u ≫ h') :
    solutions a h ≤ (solutions a' h').pull u := by
  rw [FM.le_iff]
  intro w hw
  obtain ⟨x,hx⟩ := (mem_solutions ..).mp hw
  rw [mem_pull, mem_solutions]
  refine ⟨ap f x, ?_⟩
  rw [← ap_comp, ← ha, ap_comp, hx, ← ap_comp, hh, ap_comp]

theorem le {a : X ⟶ Y} {h : W ⟶ Y} {a' : X' ⟶ Y'} {h' : W ⟶ Y'}
    (f : X ⟶ X') (g : Y ⟶ Y')
    (ha : a ≫ g = f ≫ a') (hh : h ≫ g = h') :
    solutions a h ≤ solutions a' h' := by
  rw [FM.le_iff]
  intro w hw
  obtain ⟨x,hx⟩ := (mem_solutions ..).mp hw
  refine (mem_solutions ..).mpr ⟨ap f x, ?_⟩
  rw [← ap_comp, ← ha, ap_comp, hx, ← ap_comp, hh]

/-- A system in block format: equations aw=0 and bx=hw on P=W⊕X. -/
theorem system {P : C} {p : P ⟶ W} (q : P ⟶ X) (u : W ⟶ P) (v : X ⟶ P)
    (h₁ : u ≫ p = 𝟙 _) (h₂ : v ≫ p = 0) (h₃ : u ≫ q = 0) (h₄ : v ≫ q = 𝟙 _)
    (sum : p ≫ u + q ≫ v = 𝟙 _)
    {F : P ⟶ P} {a : W ⟶ W} {b : X ⟶ X} {h : W ⟶ X}
    (hFp : F ≫ p = p ≫ a) (hFq : F ≫ q = q ≫ b - p ≫ h) :
    (kernelSubobject F).push p = kernelSubobject a ⊓ solutions b h := by
  have hz (z : El P) : z ∈ kernelSubobject F ↔
      ap a (ap p z) = 0 ∧ ap b (ap q z) = ap h (ap p z) := by
    have aux : ap F z = 0 ↔ ap p (ap F z) = 0 ∧ ap q (ap F z) = 0 := by
      refine ⟨fun h => by simp [h], fun ⟨h,h'⟩ => ?_⟩
      simpa [h,h'] using ap_congr sum.symm (ap F z)
    rw [mem_kernelSubobject, aux, ← ap_comp, ← ap_comp F q, hFp, hFq]
    simp [sub_eq_zero]
  rw [FM.ext_iff]
  intro w
  rw [mem_push, mem_inf, mem_kernelSubobject, mem_solutions]
  constructor
  · rintro ⟨z,hz',rfl⟩
    exact ⟨((hz z).mp hz').1, _, ((hz z).mp hz').2⟩
  · rintro ⟨ha,x,hx⟩
    let z := ap u w + ap v x
    have hp : ap p z = w := by simp only [z, map_add, ← ap_comp, h₁, h₂]; simp
    have hq : ap q z = x := by simp only [z, map_add, ← ap_comp, h₃, h₄]; simp
    exact ⟨z, (hz z).mpr (by rw [hp, hq]; exact ⟨ha,hx⟩), hp⟩

/-- Triangular compression. The two tail blocks are given by masks m, l.
Arrows of T are triangular in this order:

1. input-tail m (no input from retained block or l)
2. retained block
3. output-tail l (no output to retained block or m)

The forcing has no m component, and identity minus each tail operator
is invertible (we use only half of each invertibility). Thus solutions
have zero m component; and l imposes no condition as we can correct a
residual supported there. Hence the full equation can be replaced by the
compression to the retained block.

The retained block may be written in different coordinates via i and p. -/
theorem compress {T : X ⟶ X} {h : W ⟶ X}
    {i : Y ⟶ X} {p : X ⟶ Y} (m l : X ⟶ X)
    (ip : i ≫ p = 𝟙 _)
    (im : i ≫ m = 0)
    (lp : l ≫ p = 0)
    (sum : p ≫ i + m + l = 𝟙 _)
    (row : T ≫ m = m ≫ T ≫ m)
    (col : l ≫ T = l ≫ T ≫ l)
    (hm : h ≫ m = 0)
    (smallM : Mono (𝟙 _ - T ≫ m))
    (smallL : Epi (𝟙 _ - l ≫ T)) :
    solutions (𝟙 _ - T) h =
      solutions (𝟙 _ - i ≫ T ≫ p) (h ≫ p) := by
  have decomp (x : El X) : x = ap i (ap p x) + ap m x + ap l x := by
    simpa using ap_congr sum.symm x
  have hm' (w : El W) : ap m (ap h w) = 0 := by rw [← ap_comp, hm]; simp
  rw [FM.ext_iff]
  intro w
  simp only [mem_solutions]
  constructor
  · rintro ⟨x,hx⟩
    have hx' : x - ap T x = ap h w := by simpa using hx
    have xm : ap m x = 0 := by
      apply injective_ap (𝟙 _ - T ≫ m)
      have e : ap m (ap T x) = ap m (ap T (ap m x)) := by
        simpa using ap_congr row x
      simp only [map_zero]
      have : ap m x - ap m (ap T (ap m x)) = 0 := by
        rw [← e, ← map_sub, hx', hm']
      simpa using this
    have elim : ap p (ap T (ap l x)) = 0 := by
      rw [← ap_comp l, col, ap_comp, ap_comp, ← ap_comp, lp]; simp
    have proj : ap p (ap T x) = ap p (ap T (ap i (ap p x))) := by
      nth_rw 1 [decomp x]
      simp [xm, elim]
    refine ⟨ap p x, ?_⟩
    simpa [proj] using congrArg (ap p) hx'
  · rintro ⟨y,hy⟩
    let z := ap h w - ap (𝟙 _ - T) (ap i y)
    have ip' : ap p (ap i y) = y := by simpa using ap_congr ip y
    have im' : ap m (ap i y) = 0 := by simpa using ap_congr im y
    have zp : ap p z = 0 := by
      rw [show ap p z = ap p (ap h w) - ap p (ap (𝟙 _ - T) (ap i y)) from map_sub ..,
        ← ap_comp h, ← hy]
      simp [ip']
    have zm : ap m z = 0 := by
      have : ap m (ap T (ap i y)) = 0 := by
        rw [← ap_comp T, row, ap_comp, im', map_zero]
      simp [z, im', this, hm']
    have zl : ap l z = z := by simpa [zp, zm] using (decomp z).symm
    obtain ⟨v,hv⟩ := surjective_ap (𝟙 _ - l ≫ T) z
    have gap : l ≫ (𝟙 _ - T) = (𝟙 _ - l ≫ T) ≫ l := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp, Category.comp_id,
        Category.assoc, ← col]
    refine ⟨ap i y + ap l v, ?_⟩
    rw [map_add, ← ap_comp l, gap, ap_comp, hv, zl]
    exact add_sub_cancel ..

end Solutions

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer

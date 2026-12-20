module
public import OAI.NumberTheory.BSD.AG.Rel.Forms

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

/-- Line of a point divisor. -/
@[implicit_reducible] def pointD (x : M.K) : Line M.sp :=
  θ (Map.id - .const x)

/-- Section of a point divisor (on k-points). -/
def pointS (x y : M.K) : k := zeta (y - x)

/-- Section of a torsion point divisor (on torsion). -/
def torsS (x y : Tors) : k := pointS x.pt y.pt

theorem pointD_eq (x : M.K) :
    pointD x = θ .id + P .id (.const (-x)) := by
  rw [P, θ_const, sub_zero, add_sub_cancel, Map.const_neg, ← sub_eq_add_neg]
  rfl

@[simp] theorem pointD_zero : pointD 0 = θ .id := by simp [pointD]

theorem DegWith.point {U : AddSubgroup M.K} {x} (hx : x ∈ U) :
    DegWith U (pointD x) 1 :=
  ⟨rigid_θ _, -x, U.neg_mem hx, by rw [pointD_eq, one_smul]⟩

theorem Deg.pt (x : Tors) :
    Deg (pointD x.pt) 1 :=
  .point ⟨x,rfl⟩

theorem Deg'.pt (x : M.K) :
    Deg' (pointD x) 1 := .point trivial

theorem pointS_mem [Curve.ThetaAPI] (x : M.K) :
    pointS x ∈ Γ' (pointD x) := by
  unfold pointD
  have he : pointS x = fun y => zeta ((Map.id - Map.const x : Map M M) y) := by
    funext y
    rw [Map.sub_apply, Map.id_apply, Map.const_apply]
    rfl
  simp only [he]
  have h := zeta_mem' (X := M) (Map.id - .const x)
  exact h

theorem torsS_mem [Curve.ThetaAPI] (x : Tors) :
    torsS x ∈ Γ (pointD x.pt) :=
  Γ.restrict (pointS_mem x.pt)

section
variable [Curve.CoordAPI] {x y : M.K}

@[simp] theorem pointS_eq_zero : pointS x y = 0 ↔ y = x := by
  rw [pointS,zeta_eq_zero,sub_eq_zero]

@[simp] theorem pointS_self : pointS x x = 0 := pointS_eq_zero.mpr rfl

theorem pointS_one (h : y ≠ x) : pointS x y = 1 := zeta_one (sub_ne_zero.mpr h)

@[simp] theorem torsS_self (t : Tors) : torsS t t = 0 := pointS_self

variable [Basic] {s t : Tors}

@[simp] theorem torsS_eq_zero : torsS s t = 0 ↔ t = s :=
  pointS_eq_zero.trans M.pt_injective.eq_iff

theorem torsS_one (h : t ≠ s) : torsS s t = 1 := pointS_one (M.pt_injective.ne h)

end

class CurveRR : Prop where
  /-- Division by a point. -/
  divide' {L : Line M.sp} {f} (hf : f ∈ Γ' L) {x} (hz : f x = 0) :
    ∃ g ∈ Γ' (L - pointD x), f = pointS x * g
  /-- Division by a section cutting a reduced divisor. -/
  divide_by' {L N : Line M.sp} {d} (hN : Deg' N d) {s} (hs : s ∈ Γ' N) (hs0 : s ≠ 0)
    (A : Finset M.K) (hA : (A.card : ℤ) = d) (hz : ∀ x ∈ A, s x = 0)
    {f} (hf : f ∈ Γ' L) (h : ∀ x ∈ A, f x = 0) :
    ∃ g ∈ Γ' (L - N), f = s * g
  /-- Riemann–Roch at positive degree. -/
  finrank' {L : Line M.sp} {d} (h : Deg' L d) (hd : 0 < d) :
    (Module.finrank k (Γ' L) : ℤ) = d
  /-- Section of a degree zero line is a unit, unless zero. -/
  unit' {L : Line M.sp} (h : Deg' L 0) {f} (hf : f ∈ Γ' L) (hf0 : f ≠ 0) :
    ∃ e : (0 : Line M.sp).Iso L, values id e.val = f
  poincare_zero (x : M.K) : Pic.cl (P .id (.const x)) = 0 ↔ x = 0
  /-- Evaluations injective. With no samples: vanishing at negative degree. -/
  detect' {L : Line M.sp} {d} (h : Deg' L d) (A : Finset M.K) (hA : d < A.card)
    {f} (hf : f ∈ Γ' L) (hz : ∀ x ∈ A, f x = 0) : f = 0
  interpolate' {L : Line M.sp} {d} (h : Deg' L d) (A : Finset M.K) (hA : A.card < d)
    (v : A → k) : ∃ f ∈ Γ' L, ∀ x : A, f x = v x
  exists_zero {L : Line M.sp} {d} (h : Deg' L d) (hd : 0 < d)
    {f} (hf : f ∈ Γ' L) : ∃ x, f x = 0
  /-- A reduced torsion divisor, optionally avoiding A. -/
  reduced {L : Line M.sp} {d} (h : Deg L d) (hd : 0 < d) (A : Finset Tors)
    (hA : A = ∅ ∨ 1 < d) :
    ∃ B : Finset Tors, (B.card : ℤ) = d ∧ Disjoint A B ∧
      Nonempty (L.Iso (∑ t ∈ B, pointD t.pt))
  /-- Fibers of nonzero multiplication. -/
  roots {n : ℤ} (hn : n ≠ 0) (y : M.K) :
    ∃ A : Finset M.K, (A.card : ℤ) = n^2 ∧ ∀ x, x ∈ A ↔ n • x = y

namespace CurveRR

variable [CurveRR] {L : Line M.sp} {d : ℤ}

theorem negative' (h : Deg' L d) (hd : d < 0) {f} (hf : f ∈ Γ' L) : f = 0 :=
  detect' h ∅ (by simpa) hf (by simp)

theorem eval' (h : Deg' L d) (hd : 1 < d) (x : M.K) (a : k) :
    ∃ f ∈ Γ' L, f x = a := by
  obtain ⟨f,hf,e⟩ := interpolate' h {x} (by simpa) (fun _ => a)
  exact ⟨f,hf,e ⟨_, by simp⟩⟩

theorem divide {f} (hf : f ∈ Γ L) {x : Tors} (hz : f x = 0) :
    ∃ g ∈ Γ (L - pointD x.pt), f = torsS x * g := by
  rw [mem_Γ_iff] at hf; obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨g,hg,rfl⟩ := divide' hf hz
  exact ⟨_, Γ.restrict hg, rfl⟩

theorem unit (h : Deg' L 0) {f} (hf : f ∈ Γ L) (hf0 : f ≠ 0) :
    ∃ e : (0 : Line M.sp).Iso L, values M.pt e.val = f := by
  rw [mem_Γ_iff] at hf; obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨e,rfl⟩ := unit' h hf (by rintro rfl; exact hf0 rfl)
  exact ⟨e,rfl⟩

theorem negative (h : Deg' L d) (hd : d < 0) {f} (hf : f ∈ Γ L) : f = 0 := by
  rw [mem_Γ_iff] at hf; obtain ⟨f,hf,rfl⟩ := hf
  rw [negative' h hd hf]; rfl

variable [Basic]

theorem finrank (h : Deg' L d) (hd : 0 < d) :
    (Module.finrank k (Γ L) : ℤ) = d := by
  rw [← (restrictΓ L).finrank_eq]; exact finrank' h hd

theorem detect (h : Deg' L d) (A : Finset Tors) (hA : d < A.card)
    {f} (hf : f ∈ Γ L) (hz : ∀ t ∈ A, f t = 0) : f = 0 := by
  rw [mem_Γ_iff] at hf; obtain ⟨f,hf,rfl⟩ := hf
  have : f = 0 := by
    apply detect' h (A.map ⟨M.pt,M.pt_injective⟩) (by simpa) hf
    intro _ hx; obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx; exact hz t ht
  rw [this]; rfl

theorem interpolate (h : Deg' L d) (A : Finset Tors) (hA : A.card < d)
    (v : A → k) : ∃ f ∈ Γ L, ∀ t : A, f t = v t := by
  let p : Tors ↪ M.K := ⟨M.pt,M.pt_injective⟩
  have (x : A.map p) : ∃ t : A, p t = x := by
    obtain ⟨t,ht,e⟩ := Finset.mem_map.mp x.property; exact ⟨⟨t,ht⟩,e⟩
  choose t ht using this
  obtain ⟨f,hf,e⟩ := interpolate' h (A.map p) (by simpa) (fun x => v (t x))
  refine ⟨_, Γ.restrict hf, fun i => ?_⟩
  let x : A.map p := ⟨p i,Finset.mem_map.mpr ⟨i,i.property,rfl⟩⟩
  exact (e x).trans (congrArg v (Subtype.ext (p.injective (ht x))))

end CurveRR
end OAI.NumberTheory.BSD.C11.AuxGeom

module

public import OAI.NumberTheory.EllipticRank.Geo.Window

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

variable {P Q : Window p} {u v : Chips p} {f g : GatesH p}

theorem swap
    (h : ★(Gate p.stock f ∧ Gate p.stock g ∧ Scalar p.stock u ∧ Scalar p.stock v ∧
      p.stock.pre f u = p.stock.post v g)) :
    (a.play f).comp (a.chip u) = (a.chip v).comp (a.play g) := by
  rw [← a.pre (g:=★(p.stock.pre f u)) (by
    standardize with h; exact ⟨h.1,h.2.2.1,rfl⟩)]
  exact a.post (by standardize with h; exact ⟨h.2.1,h.2.2.2⟩)

theorem sandwich
    (h : ★(Gate p.stock f ∧ Scalar p.stock u ∧ Scalar p.stock v ∧
      g = p.stock.post v (p.stock.pre f u))) :
    a.play g = (a.chip v).comp ((a.play f).comp (a.chip u)) := by
  rw [← a.pre (g:=★(p.stock.pre f u)) (by
    standardize with h; exact ⟨h.1,h.2.1,rfl⟩)]
  exact a.post (by standardize with h; exact ⟨h.1.pre h.2.1,h.2.2⟩)

theorem corner (h : ★(Gate p.stock f ∧ g = onGate Q f P)) :
    a.play g = (a.proj Q).comp ((a.play f).comp (a.proj P)) := by
  unfold proj
  apply a.sandwich
  standardize with h
  exact ⟨h.1,diag.scalar _,diag.scalar _,h.2⟩

private theorem sends {w : V ⟶ₕ V}
    (h : (a.proj ★(fun i => ¬ Q i)).comp (w.comp (a.proj P)) = 0) :
    w.image (a.view P) ≤ a.view Q := by
  rw [Hom.image_le_iff]
  intro x hx
  rw [a.mem_not (P:=★(fun i => ¬ Q i)) (by standardize; simp)]
  simpa [a.mem_view.mp hx] using Hom.congr h x

/-- A support law from momentum. -/
theorem play_missing (h : ★(Gate p.stock g ∧
      Missing p.e p.stock (onGate (fun i => ¬ Q i) g P))) :
    (a.play g).image (a.view P) ≤ a.view Q := by
  apply a.sends
  rw [← a.corner (g:=★(onGate (fun i => ¬ Q i) g P)) (by
    standardize with h; exact ⟨h.1,rfl⟩)]
  apply a.silent
  standardize with h
  exact ⟨(h.1.pre (diag.scalar _)).post (diag.scalar _),h.2⟩

theorem play_sends
    (h : ★(Gate p.stock g ∧ ∀ j i y, g j i y ≠ 0 → P i → Q j)) :
    (a.play g).image (a.view P) ≤ a.view Q := by
  apply a.play_missing
  standardize with h
  refine ⟨h.1,?_⟩
  intro z x y _ _ _ _ _ _ _ _
  rw [onGate_eval]
  split
  · rename_i e; by_contra k
    exact e.2 (h.2 _ _ _ k e.1)
  rfl

theorem chip_sends
    (h : ★(Scalar p.stock u ∧ ∀ j i, u j i ≠ 0 → P i → Q j)) :
    (a.chip u).image (a.view P) ≤ a.view Q := by
  apply a.sends
  unfold proj
  rw [← a.chip_mul (w:=★(p.stock.mul u (diag P))) (by
    standardize with h; exact ⟨h.1,diag.scalar _,rfl⟩)]
  rw [← a.chip_zero (u:=★(0)) (by standardize; rfl)]
  symm
  apply a.chip_mul
  standardize with h
  refine ⟨diag.scalar _,h.1.mul (diag.scalar _),?_⟩
  funext z x
  rw [diag.left,diag.right]
  split_ifs with hz hx <;> try rfl
  symm
  change u z x = 0
  by_contra k
  exact hz (h.2 _ _ k hx)

/-- If f, projected to a mask at output, agrees on P with some
ready gate, then f acts monically on P. -/
theorem test_ready (P : Window p) (f : GatesH p)
    (h : ★(Gate p.stock f ∧ ∃ g Q, Ready p.e p.stock p.L⁻¹ g ∧
      onGate Q f P = p.stock.pre g (diag P))) :
    a.view P ⊓ (a.play f).ker = ⊥ := by
  obtain ⟨g,Q,e⟩ : ∃ (g : GatesH p) (Q : Window p),
      ★(Ready p.e p.stock p.L⁻¹ g ∧ onGate Q f P = p.stock.pre g (diag P)) := by
    standardize with h; exact h.2
  have eq : (a.proj Q).comp ((a.play f).comp (a.proj P)) = (a.play g).comp (a.proj P) := by
    rw [← a.corner (g:=★(onGate Q f P)) (by standardize with h; exact ⟨h.1,rfl⟩)]
    apply a.pre
    standardize with e; exact ⟨e.1.gate,diag.scalar _,e.2⟩
  refine bot_unique (Sub.le_iff.mpr ?_)
  intro x hx
  rw [Sub.mem_inf,a.mem_view,Hom.mem_ker] at hx
  rw [← a.ready g (by standardize with e; exact e.1),Hom.mem_ker]
  simpa [hx.1,hx.2] using Hom.congr eq.symm x

end Console
end OAI.NumberTheory.EllipticRank.Geo

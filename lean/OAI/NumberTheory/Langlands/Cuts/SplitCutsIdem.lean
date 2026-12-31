module

public import OAI.NumberTheory.Langlands.PriceDefs
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Bounded cuts imply idempotent completeness

Given idempotent e on X, factor it through another object Y.
Arrange that the complementary idempotent there factors through
an object A of arbitrarily high phase. For one step of improvement
cone off the map A → Y: one can still factor e through this cone,
with complementary idempotent vanishing when restricted along Y,
thus factoring through a suspension of A.

Then cutting away high phases, the complementary idempotent vanishes.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Limits

variable {C : TriCat.{0}} (P : Cuts C) {X : C} {e : X ⟶ X}

private lemma open_gap (h : e ≫ e = e) {p} (x : P.High p X) (n : ℕ) :
    ∃ (Y A : C) (b : X ⟶ Y) (c : Y ⟶ X) (u : Y ⟶ A) (v : A ⟶ Y),
      b ≫ c = e ∧ c ≫ e = c ∧ u ≫ v = 𝟙 Y - c ≫ b ∧ P.High (p+n) A := by
  induction n with
  | zero =>
    exact ⟨X,X,e,e,𝟙 X,_,h,h,Category.id_comp _,by simpa⟩
  | succ n ih =>
    obtain ⟨Y,A,b,c,u,v,bc,ce,uv,a⟩ := ih
    let q := 𝟙 Y - c ≫ b
    have qc : q ≫ c = 0 := by
      unfold q; rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, bc, ce, sub_self]
    have qq : q ≫ q = q := by
      conv => lhs; rhs; unfold q
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, qc, zero_comp, sub_zero]

    obtain ⟨Z,f,t⟩ := C.cone (v ≫ q)
    obtain ⟨g,fg⟩ := t.desc (k := c) (by rw [Category.assoc,qc,comp_zero])
    have qf : q ≫ f = 0 := by
      have l : u ≫ v ≫ q = q := by rw [← Category.assoc,uv]; exact qq
      rw [← l, Category.assoc, t.comp, comp_zero]
    have z : f ≫ (𝟙 Z - (g ≫ e) ≫ (b ≫ f)) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
        ← Category.assoc f, fg, ce, ← Category.assoc]
      simpa only [q,Preadditive.sub_comp,Category.id_comp] using qf
    obtain ⟨_,s⟩ := C.exists_susp A
    obtain ⟨_,r⟩ := t.rot s
    obtain ⟨_,w⟩ := r.desc z
    exact ⟨_,_,_,_,_,_,by rw [Category.assoc,← Category.assoc f,fg,ce,bc],
      by rw [Category.assoc,h],w,by simpa [← add_assoc] using (P.high_susp s).mpr a⟩

include P
theorem idempotent (h : e ≫ e = e) :
    ∃ (Y : C) (i : Y ⟶ X) (p : X ⟶ Y), p ≫ i = e ∧ i ≫ p = 𝟙 Y := by
  obtain ⟨p,t,x,l⟩ := P.bounded X
  obtain ⟨n,lt⟩ := exists_nat_gt (t-p)
  obtain ⟨Y,A,b,c,u,v,bc,_,uv,a⟩ := P.open_gap h x n

  obtain ⟨H,L,hH,hL,_,f,r⟩ := P.exists_cut t Y
  obtain ⟨i,g⟩ := P.desc r hH l c
  refine ⟨L,i,b ≫ f,by rw [Category.assoc,g,bc],?_⟩
  have z : (u ≫ v) ≫ f = 0 := by
    rw [Category.assoc,P.orth (P.high_mono a (by linarith)) hL (v ≫ f),comp_zero]
  rw [uv,Preadditive.sub_comp,Category.id_comp,Category.assoc,sub_eq_zero] at z
  exact P.desc_ext r hH (P.low_mono hL (by linarith)) (by
    rw [← Category.assoc,g,Category.comp_id]; exact z.symm)

end OAI.NumberTheory.Langlands.Cuts

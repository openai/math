module

public import OAI.NumberTheory.Langlands.DG.Bar
public import OAI.NumberTheory.Langlands.DG.DegInd
public import OAI.NumberTheory.Langlands.DG.Horizon

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


theorem OfDeg.project {G H : Gr} {k} {f : G →ₗ[ℚ] H} (hf : OfDeg k f)
    (x) {m n} (e : k+n=m) :
    H.project m (f x) = f (G.project n x) := by
  subst m
  induction x using Gr.induction with
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | pure i x hx =>
    obtain rfl | h := eq_or_ne n i
    · rw [Gr.project_eq hx,Gr.project_eq (hf hx)]
    · rw [Gr.project_zero hx h,Gr.project_zero (hf hx) (by omega),map_zero]

namespace DGCat

variable {C : DGCat.{0}}

theorem barInd
    (P : ∀ X Y d (a : C.bar.edge X Y), Deg d a → Prop)
    (zero : ∀ X Y d, P X Y d 0 (Deg.zero _ _))
    (add : ∀ X Y d a b ha hb, P X Y d a ha → P X Y d b hb → P X Y d (a+b) (ha.add hb))
    (point : ∀ X q, P X X 0 (q • C.bar.point X) ((C.bar.deg_point _).smul q))
    (cons : ∀ X Y Z i j (f : C.hom Y Z) a (hf : Deg i f) ha,
      P X Y j a ha → P X Z (i-1+j) (C.cons f a) (C.bar_laws.cons_deg hf ha))
    (X Y d a ha) :
    P X Y d a ha := by
  suffices t : ∀ X Y (a : C.bar.edge X Y) d, ∃ h, P X Y d ((C.bar.edge X Y).project d a) h by
    have k := t X Y a d
    rw [Gr.project_eq ha] at k
    exact k.choose_spec

  apply C.bar_laws.ind
  · intro X q d
    have hx := (C.bar.deg_point X).smul q
    obtain rfl | ne := eq_or_ne d 0
    · rw [Gr.project_eq hx]
      exact ⟨_,point X q⟩
    · rw [Gr.project_zero hx ne]
      exact ⟨_,zero X X d⟩
  · intro X Y a b ha hb d
    rw [map_add]
    exact ⟨_,add X Y d _ _ _ _ (ha d).choose_spec (hb d).choose_spec⟩
  · intro X Y Z i f a hf ha d
    obtain ⟨j,rfl⟩ : ∃ j, d = i-1+j := ⟨d-i+1, by omega⟩
    have s : OfDeg (i-1) (C.cons (X := X) f) := fun {_ _} => C.bar_laws.cons_deg hf
    erw [s.project a rfl]
    exact ⟨_,cons X Y Z i j f _ hf _ (ha j).choose_spec⟩

theorem bar_negative (h : ∀ (X Y : C.Obj) (n : ℤ), 0 < n → ∀ x : C.hom X Y, Deg n x → x = 0) :
    C.bar.Negative := by
  classical
  let v : ∀ X Y, C.bar.edge X Y := fun X Y => if e : X = Y then e ▸ C.bar.point X else 0
  suffices t : ∀ X Y d (a : C.bar.edge X Y), Deg d a → 0 ≤ d → a = C.bar.eps a • v X Y by
    intro i j d a ha e nz
    by_contra! hd
    exact nz ((t i j d a ha hd).trans (by rw [e,zero_smul]))
  apply barInd
  · simp
  · intro X Y d a b _ _ x y z
    rw [map_add,add_smul,← x z,← y z]
  · intro X q _
    rw [map_smul,C.bar.eps_point,smul_eq_mul,mul_one]
    dsimp only [v]
    rw [dite_eq_left rfl]
  · intro X Y Z i j f a hf ha xa z
    have e : C.cons (X := X) f a = 0 := by
      by_cases hi : 0 < i
      · simp [h Y Z i hi f hf]
      have t : a = 0 :=
        (xa (by omega)).trans (by rw [C.bar.eps_deg (by omega) ha,zero_smul])
      rw [t,map_zero]
    rw [e,map_zero,zero_smul]

end DGCat
end OAI.NumberTheory.Langlands.DG

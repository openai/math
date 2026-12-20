module
public import OAI.NumberTheory.EllipticRank.Oscillator.Molt

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} (p : z.Scope)

open HFinset

variable {p} {s : IPred z.coords}

theorem solid_of_share {s : HFinset z.coords} (h : share s =ₐ[z.G.v] 1) :
    p.Solid (onSet s) := by
  let e := p.shade (onSet s)
  have h1 : z.G.res (share s) = 1 := by rtrop
  have hr : e.range = ⊤ := Sub.eq_of_le_of_dim_ge le_top (by
    change _ ≤ (p.shade _).rank
    rw [Sub.dim_top,p.shade_rank,h1,one_mul])
  change e = 1
  ext x
  rw [Hom.one_apply]
  apply (p.shade_proj _).mem_range.mp
  change x ∈ₕ e.range
  rw [hr]
  simp

theorem Solid.inter (g : p.Solid s) {t} (h : p.Solid t) {u}
    (e : ∀ i, i ∈ u ↔ i ∈ s ∧ i ∈ t) : p.Solid u := by
  unfold Solid at *
  rw [← p.shade_mul _ _ _ e,g,h,one_mul]

theorem Solid.pull (g : p.Solid s) (σ : HPerm z.coords) {t}
    (e : ∀ i, i ∈ t ↔ σ i ∈ s) : p.Solid t := by
  have v := congrArg ((p.tint σ⁻¹).hom * ·) (p.slide _ _ _ e)
  unfold Solid at *
  rwa [g,one_mul, ← mul_assoc, ← Iso.hom_mul, ← tint_mul,inv_mul_cancel,tint_one,
    Iso.hom_one,one_mul] at v

variable {A B D : NSA.Obj.{0}}

/-- Build a solid set via a product decomposition. -/
theorem solid_chunk [a : HFinite A] [b : HFinite B] [d : HFinite D]
    (e : HEquiv z.coords (A ×ᵢ B)) (u : D ⟶ᵢ A)
    (inj : Function.Injective u)
    (dense : (hcard D : ℝˢ) / (hcard A : ℝˢ) =ₐ[z.G.v] 1)
    (hits : ∀ i, (∃ x, u x = ifst (e i)) → i ∈ s) :
    p.Solid s := by
  obtain ⟨t,g,h⟩ : ∃ t : HFinset z.coords, (∀ i, i ∈ onSet t → i ∈ s) ∧
      share t = (hcard D : ℝˢ) / (hcard A : ℝˢ) := by
    have ne := z.coords_nonempty
    unfold Function.Injective at inj
    standardize with ne a b d inj hits
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    let := Fintype.ofFinite D
    have : Nonempty B := ⟨(e (Classical.choice ne)).2⟩
    let emb := (Function.Embedding.prodMap (⟨u,inj⟩ : D ↪ A)
        (Function.Embedding.refl B)).trans e.symm.toEmbedding
    refine ⟨Finset.univ.map emb, ?_, ?_⟩
    · intro i hi
      obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_map.mp hi
      apply hits
      exact ⟨x,by change u x = (e (e.symm _)).1; simp⟩
    · rw [Nat.card_congr e]
      simp [Nat.card_eq_fintype_card,mul_div_mul_right _ _
        (by positivity : ((Fintype.card B : ℕ) : ℝ) ≠ 0)]
  have v : p.Solid (onSet t) := solid_of_share (by rwa [h])
  exact (v.shade_eq (u:=s) (v:=onSet t) (fun i r => by simp only [r,g i r])).trans v

end OAI.NumberTheory.RankCircuits.Square.Station.Scope

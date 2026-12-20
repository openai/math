module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Orthogonal

/-! Averaging to lift on sections. -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F] {X : Space F} [X.Group] {r : ℕ} {n : ℤ}
variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

omit [X.Group] in
private lemma bundle_pull_comp (V : Bundle X m) (f g : X ⟶ X) :
    (V.pull g).pull f = V.pull (f ≫ g) := rfl

private lemma deck_translate_mem {V : Bundle X m} {s}
    (hs : s ∈ (V.pull (n • 𝟙 X)).sects)
    (a : X (.self F)) (ha : n • a = 0) :
    s.map (translate (ofValue a)).comap ∈ (V.pull (n • 𝟙 X)).sects := by
  let f := translate (ofValue a)
  have h₀ := Bundle.comap_mem f hs
  rw [Bundle.pull_free] at h₀
  have h : s.map f.comap ∈ ((V.pull (n • 𝟙 X)).pull f).sects := h₀
  have eq : (V.pull (n • 𝟙 X)).pull f = V.pull (translate (ofValue a) ≫ (n • 𝟙 X)) :=
    bundle_pull_comp ..
  rw [eq] at h
  rw [deck_translate_comp a ha] at h
  exact h

omit [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] in
private lemma deck_translate_fixed (g : Matrix m m' X.Fn)
    (a : X (.self F)) (ha : n • a = 0) :
    (g.map (n • 𝟙 X).comap).map (translate (ofValue a)).comap =
      g.map (n • 𝟙 X).comap :=
  congrArg (fun v : X ⟶ X => g.map v.comap) (deck_translate_comp a ha)

private lemma sum_translate_invariant (s : X.Fn) [Fintype {a : X (.self F) // n • a = 0}]
    (x y : X (.self F)) (h : n • x = n • y) :
    ∑ a : {a : X (.self F) // n • a = 0}, s (x + a.val) =
      ∑ a : {a : X (.self F) // n • a = 0}, s (y + a.val) := by
  let e : Equiv.Perm {a : X (.self F) // n • a = 0} := {
    toFun a := ⟨(x-y) + a.val, by rw [smul_add, smul_sub, h, sub_self, zero_add, a.property]⟩
    invFun a := ⟨-(x-y) + a.val, by
      rw [smul_add, smul_neg, smul_sub, h, sub_self, neg_zero, zero_add, a.property]⟩
    left_inv _ := Subtype.ext (neg_add_cancel_left ..)
    right_inv _ := Subtype.ext (add_neg_cancel_left ..)
  }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  change s _ = s (y + ((x-y)+a.val))
  rw [← add_assoc, add_sub_cancel]

lemma lift_of_pull_section (hx : Detect X)
    (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    {V : Bundle X m} {W : Bundle X m'} {g}
    (hd : BDescends n V) (hg : g ∈ V.hom W)
    (t : W.sects) (s : (V.pull (n • 𝟙 X)).sects)
    (hs : Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hg) s = W.Γpull (n • 𝟙 X) t) :
    ∃ t', Bundle.Γmap hg t' = t := by
  let K := {a : X (.self F) // n • a = 0}
  have : Finite K := hfib.finite hn 0
  let := Fintype.ofFinite K
  let v (a : K) : (V.pull (n • 𝟙 X)).sects :=
    ⟨_, deck_translate_mem s.property a.val a.property⟩
  have hv (a : K) : Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hg) (v a) =
      W.Γpull (n • 𝟙 X) t := by
    apply Subtype.ext
    rw [Bundle.Γmap_val, Bundle.Γpull_val, ← deck_translate_fixed g _ a.property]
    dsimp only [v]
    rw [← Matrix.map_mul,
      ← Bundle.Γmap_val (Bundle.comap_mem (n • 𝟙 X) hg), hs, Bundle.Γpull_val,
      deck_translate_fixed _ _ a.property]
  obtain ⟨w,hw,e⟩ := hd (∑ a, v a).property (by
    intro x y hxy
    ext i j
    simp only [Submodule.coe_sum, Matrix.map_apply, Matrix.sum_apply, map_sum, v]
    change (∑ a : K, s.val i j (translate (ofValue a.val) x)) =
      ∑ a : K, s.val i j (translate (ofValue a.val) y)
    simp_rw [deck_translate_apply]
    exact sum_translate_invariant (s.val i j) _ _ hxy)
  have hc : (Fintype.card K : F) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact hfib.card_ne hn 0
  refine ⟨(Fintype.card K : F)⁻¹ • (⟨w,hw⟩ : V.sects), ?_⟩
  apply hx.pull_injective hfib hn
  have e' : V.Γpull (n • 𝟙 X) ⟨w,hw⟩ = ∑ a, v a := Subtype.ext e
  rw [map_smul, map_smul, pull_Γmap, e', map_sum]
  simp_rw [hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F,
    inv_smul_smul₀ hc]

end OAI.NumberTheory.BSD.RADCOM.UnaryAux

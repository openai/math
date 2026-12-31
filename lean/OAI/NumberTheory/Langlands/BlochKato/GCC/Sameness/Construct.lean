module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Price
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Extension
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.URep.UnitBasis

/-!
# Constructing discrepancy

Extend a type to its stabilizer tab, transport the representation across,
and place both actions on the fixed type space, restricting to the
given type. At a stabilizing pair this gives two intertwining isometries
with the same twist, so their ratio is a scalar in the circle. And
trace comparison shows precisely this scalar reads twisted trace transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

open Operators

private abbrev Iso (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E ≃ₗᵢ[ℂ] E

section
variable {H : Type} [Group H] [TopologicalSpace H]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def lin (u : Iso E) := u.toLinearEquiv.toLinearMap
private def tr (u : Iso E) := LinearMap.trace ℂ E (lin u)

private lemma tr_scalar (u : Iso E) (z : Circle) :
    tr (scalar E z * u) = (z : ℂ) * tr u :=
  (LinearMap.trace ℂ E).map_smul (z:ℂ) (lin u)

private lemma char_tr (X : URep H) (h : H) : X.char h = tr (X.isom h) :=
  congrFun X.char_rep.symm h

variable [FiniteDimensional ℂ E]

private lemma char_bridge (X : URep H) (e : E ≃ₗᵢ[ℂ] X.Space)
    (h : H) (u : Iso E) (he : ∀ v, e (u v) = X.act h (e v)) :
    X.char h = tr u := by
  let a := e.toLinearEquiv.toLinearMap
  let b := e.symm.toLinearEquiv.toLinearMap
  have p : a ∘ₗ lin u ∘ₗ b = lin (X.isom h) := LinearMap.ext fun v => by
    change e (u (e.symm v)) = X.act h v
    rw [he, e.apply_symm_apply]
  have q : b ∘ₗ a = LinearMap.id := LinearMap.ext e.symm_apply_apply
  rw [char_tr, tr, ← p, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    q, LinearMap.comp_id]
  rfl

private lemma unitary (M : H →ₜ* Iso E) : ∃ X : URep H, ∀ h, X.char h = tr (M h) := by
  let r : H →* Module.End ℂ E := {
    toFun := fun h => lin (M h)
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h => by rw [map_mul]; rfl }
  obtain ⟨X, e, he⟩ := URep.exists_isometry r (Operators.continuous_iff.mp M.continuous)
    (fun h v => (M h).norm_map v)
  exact ⟨X, fun h => char_bridge X e h (M h) (he h)⟩

omit [FiniteDimensional ℂ E] in
private lemma move (Y : URep H) (e : E ≃ₗᵢ[ℂ] Y.Space) :
    ∃ N : H →ₜ* Iso E, ∀ h v, e (N h v) = Y.act h (e v) := by
  let f h := e.trans ((Y.isom h).trans e.symm)
  have eq h v : e (f h v) = Y.act h (e v) := e.apply_symm_apply _
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, continuous_toFun := ?_ }, eq⟩
  · exact LinearIsometryEquiv.ext fun v => e.injective (by rw [eq, map_one]; rfl)
  · exact fun g h => LinearIsometryEquiv.ext fun v => e.injective (by
      change e _ = e (f g (f h v))
      rw [eq, eq, eq, map_mul]; rfl)
  · exact Operators.continuous_iff.mpr fun v =>
      e.symm.continuous.comp (Y.continuous_act (e v))

end

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G P : Roof Γ}
    (D : Frame G P) (x : UDual G.ker)

private lemma transport (rule : IsometryRule G.ker)
    {U : Subgroup Γ} (hu : IsOpen (U : Set Γ))
    (M : G.tab U →ₜ* Iso x.Space) (hm : ∀ h, M (kernelIn G U h) = x.isom h) :
    ∃ N : P.tab U →ₜ* Iso x.Space, (∀ h, N (kernelIn P U (D.e h)) = x.isom h) ∧
      ∀ (g : G.tab U) (p : P.tab U), D.r g p → tr (M g) = tr (N p) := by
  obtain ⟨X, hX⟩ := unitary M
  obtain ⟨Y, hY⟩ := D.pair.transportLR hu X
  have eq (g : G.tab U) (p : P.tab U) (r : D.r g p) : tr (M g) = Y.char p :=
    (hX g).symm.trans (hY _ _ r g.property p.property)
  let Z := pull Y ((kernelIn P U).comp ⟨D.e.toMonoidHom, D.e.continuous⟩)
  have char h : x.urep.char h = Z.char h := by
    rw [char_tr]
    exact (congrArg tr (hm h)).symm.trans
      (eq _ (kernelIn P U (D.e h)) (D.kernel_pair h))
  obtain ⟨i, hi⟩ := rule x.urep Z char
  obtain ⟨N, hN⟩ := move Y i
  refine ⟨N, fun h => LinearIsometryEquiv.ext fun v => i.injective ?_, fun g p r =>
    (eq g p r).trans (char_bridge Y i p _ (hN p))⟩
  exact (hN _ v).trans (hi h v).symm

private lemma compare
    (B : Subgroup D.F) (mem : ∀ f : D.F, f ∈ B ↔ act (D.L f) x = x)
    (l r : B →ₜ* Iso x.Space)
    (left : ∀ f : B, ∀ h, l f * x.isom h = x.isom (ad (D.L f) h) * l f)
    (right : ∀ f : B, ∀ h, r f * x.isom h = x.isom (ad (D.L f) h) * r f)
    (cmp : ∀ f : B, ∀ h k, D.rel f h k →
      tr (x.isom h * l f) = tr (x.isom k * r f)) :
    ∃ d, Price D x d := by
  classical
  have := type_nontrivial x
  let s := scalar x.Space
  have ex (f : B) : ∃ z, s z = (l f)⁻¹ * r f := by
    apply centralizer
    intro h
    apply mul_left_cancel (a := l f)
    rw [← mul_assoc, mul_inv_cancel_left, ← mul_assoc, left, mul_assoc,
      mul_inv_cancel_left, right]
  choose a ha using ex
  have ratio f : r f = l f * s (a f) := by rw [ha, mul_inv_cancel_left]
  have ca : Continuous a := by
    rw [scalar_embedding (E := x.Space) |>.continuous_iff,
      show s ∘ a = fun f => (l f)⁻¹ * r f from funext ha]
    exact l.continuous.inv.mul r.continuous
  have ma f g : a (f*g) = a f * a g := by
    have center z b : s z * b = b * s z := scalar_central _ _
    apply scalar_inj (E := x.Space)
    change s _ = s _
    apply mul_left_cancel (a := l (f*g))
    rw [← ratio, map_mul r, ratio f, ratio g, ← mul_assoc, mul_assoc _ _ (l g), center]
    simp [mul_assoc]
  let d (f : D.F) := if h : f ∈ B then a ⟨f, h⟩ else 1
  have res f (hf : f ∈ B) : d f = a ⟨f, hf⟩ := dite_eq_left hf
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [show {f : D.F | act (D.L f) x = x} = (B : Set D.F) from
        Set.ext fun f => (mem f).symm,
      continuousOn_iff_continuous_domRestrict]
    exact ca.congr (fun f => (res f f.property).symm)
  · intro f b hf hb
    rw [← mem] at hf hb
    rw [res f hf, res b hb, res _ (B.mul_mem hf hb), ← ma]
    rfl
  · intro f hf
    let b : B := ⟨f, (mem f).mpr hf⟩
    refine ⟨(l b).toLinearEquiv, fun h v => ?_, fun h k e => ?_⟩
    · have := DFunLike.congr_fun (left b h) v
      exact this
    · rw [res f b.property]
      change tr (x.isom h * l b) = (a b : ℂ) * tr (x.isom k * l b)
      rw [cmp b h k e, ratio, ← mul_assoc]
      exact (congrArg tr (scalar_central (a b) _).symm).trans (tr_scalar _ _)

variable [IsTopologicalGroup Γ] [T2Space Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] [IsLie G.ker]

lemma exists_price (t : Tate Γ) (rule : IsometryRule G.ker) :
    ∃ d, Price D x d := by
  let U := stabilizer x
  obtain ⟨M, hm⟩ := extension t rule x
  obtain ⟨N, hn, cmp⟩ := transport D x rule (open_stabilizer x) M hm
  let B := (G.tab U).comap D.L.toMonoidHom
  let L : B →ₜ* G.tab U :=
    ⟨(D.L.toMonoidHom.comp B.subtype).codRestrict (G.tab U) (fun f => f.property),
      (D.L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have mem (f : B) : D.R f ∈ P.tab U := by
    rw [P.mem_tab, ← D.π_same]; exact f.property
  let R : B →ₜ* P.tab U :=
    ⟨(D.R.toMonoidHom.comp B.subtype).codRestrict (P.tab U) mem,
      (D.R.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine compare D x B (fun f => mem_stabilizer _ _) (M.comp L) (N.comp R) ?_ ?_ ?_
  · intro f h
    change M (L f) * _ = _ * M (L f)
    rw [← hm h, ← hm, ← map_mul, ← map_mul]
    apply congrArg M
    apply Subtype.ext
    exact (inv_mul_cancel_right ..).symm
  · intro f h
    change N (R f) * _ = _ * N (R f)
    rw [← hn h, ← hn, ← map_mul, ← map_mul, D.compatibility]
    apply congrArg N
    apply Subtype.ext
    exact (inv_mul_cancel_right ..).symm
  · intro f h k e
    change tr (_ * M (L f)) = tr (_ * N (R f))
    rw [← hm h, ← hn k, ← map_mul, ← map_mul]
    exact cmp _ _ e

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

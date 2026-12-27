module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple

/-!
# Exact sequences of representations

Character, Hom-dimension inequalities (with an equality case),
semisimplification existence by endomorphism-dimension maximization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Representation Representation Function
open scoped RepNotation

variable {G : Type} [Group G] {A V B : Rho G}

abbrev sub (V : Rho G) (P : Subrepresentation V.ρ) : Rho G :=
  of (E := P.toSubmodule) P.toRepresentation

abbrev quotient (V : Rho G) (P : Subrepresentation V.ρ) : Rho G :=
  of (V.ρ.quotient P.toSubmodule P.apply_mem_toSubmodule)

structure SES (i : A.ρ →ᵣ V.ρ) (j : V.ρ →ᵣ B.ρ) : Prop where
  inj : Injective i
  middle : ∀ x, j x = 0 ↔ ∃ y, i y = x
  surj : Surjective j

namespace SES

def mkQ (P : Subrepresentation V.ρ) : V.ρ →ᵣ (V.quotient P).ρ :=
  .ofLinearMap P.toSubmodule.mkQ (fun _ _ => rfl)

lemma sub (P : Subrepresentation V.ρ) :
    SES (A := V.sub P) P.subtype (mkQ P) := by
  refine ⟨Subtype.val_injective, fun x => ?_, P.toSubmodule.mkQ_surjective⟩
  exact (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩

open IntertwiningMap

lemma prod (A B : Rho G) :
    SES (V := A.prod B) (inl _ _ _) (snd _ _ _) := by
  refine ⟨fun _ _ e => congrArg Prod.fst e, ?_, Prod.snd_surjective⟩
  intro x
  exact ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, by rintro ⟨y, rfl⟩; rfl⟩

variable {i : A.ρ →ᵣ V.ρ} {j : V.ρ →ᵣ B.ρ} (h : SES i j)
include h

lemma comp_zero (x) : j (i x) = 0 := (h.middle _).mpr ⟨x, rfl⟩

private lemma split :
    ∃ (p : V →ₗ[ℂ] A) (s : B →ₗ[ℂ] V), (∀ x, p (i x) = x) ∧
      (∀ x, j (s x) = x) ∧ ∀ x, i (p x) + s (j x) = x := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective i.toLinearMap
    (LinearMap.ker_eq_bot.mpr h.inj)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective j.toLinearMap
    (LinearMap.range_eq_top.mpr h.surj)
  have hp' (x) : p (i x) = x := DFunLike.congr_fun hp x
  have hs' (x) : j (s x) = x := DFunLike.congr_fun hs x
  refine ⟨p ∘ₗ (LinearMap.id - s ∘ₗ j.toLinearMap), s, fun x => ?_, hs', fun x => ?_⟩
  · change p (i x - s (j (i x))) = x
    rw [h.comp_zero, map_zero, sub_zero, hp']
  · obtain ⟨y, hy⟩ := (h.middle (x - s (j x))).mp (by rw [map_sub, hs', sub_self])
    change i (p (x - s (j x))) + _ = _
    rw [← hy, hp', hy, sub_add_cancel]

lemma char (g : G) : V.char g = A.char g + B.char g := by
  obtain ⟨p, s, hp, hs, hid⟩ := h.split
  unfold Rho.char character
  have e : V.ρ g = i.toLinearMap ∘ₗ (A.ρ g ∘ₗ p) + (V.ρ g ∘ₗ s) ∘ₗ j.toLinearMap := by
    ext x
    change V.ρ g x = i (A.ρ g (p x)) + V.ρ g (s (j x))
    rw [i.comm, ← map_add, hid]
  have e₁ : (A.ρ g ∘ₗ p) ∘ₗ i.toLinearMap = A.ρ g :=
    LinearMap.ext fun x => congrArg (A.ρ g) (hp x)
  have e₂ : j.toLinearMap ∘ₗ (V.ρ g ∘ₗ s) = B.ρ g :=
    LinearMap.ext fun x => (j.comm ..).trans (congrArg _ (hs x))
  rw [e, map_add, LinearMap.trace_comp_comm', e₁, LinearMap.trace_comp_comm', e₂]

omit h in
private lemma dimension {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z]
    [Module.Finite ℂ Y] [Module.Finite ℂ Z]
    (f : X →ₗ[ℂ] Y) (g : Y →ₗ[ℂ] Z) (hf : Injective f)
    (hex : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    Module.finrank ℂ Y ≤ Module.finrank ℂ Z + Module.finrank ℂ X ∧
      (Module.finrank ℂ Y = Module.finrank ℂ Z + Module.finrank ℂ X ↔ Surjective g) := by
  have e : g.ker = f.range := SetLike.ext hex
  rw [← g.finrank_range_add_finrank_ker, e, ← (LinearEquiv.ofInjective f hf).finrank_eq,
    Nat.add_le_add_iff_right, add_left_inj]
  refine ⟨g.range.finrank_le, ?_⟩
  rw [← LinearMap.range_eq_top]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩

variable (W : Rho G)

lemma left :
    V.homDim W ≤ A.homDim W + B.homDim W ∧
      (V.homDim W = A.homDim W + B.homDim W ↔
       Surjective (fun f : V.ρ →ᵣ W.ρ => f.comp i)) := by
  refine dimension ((llcomp _ _ W.ρ).flip j) ((llcomp _ _ W.ρ).flip i) ?_ ?_
  · intro f g e
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨y, rfl⟩ := h.surj x
    exact DFunLike.congr_fun e y
  · obtain ⟨p, s, _, _, hr⟩ := h.split
    intro f
    constructor
    · intro e
      have h0 (x) : f (i x) = 0 := DFunLike.congr_fun e x
      have hx (x) : f (s (j x)) = f x := by
        conv_rhs => rw [← hr x, map_add, h0, zero_add]
      refine ⟨.ofLinearMap (f.toLinearMap ∘ₗ s) ?_, DFunLike.ext _ _ hx⟩
      intro g z
      obtain ⟨x, rfl⟩ := h.surj z
      change f (s (B.ρ g (j x))) = W.ρ g (f (s (j x)))
      rw [← j.comm, hx, hx, f.comm]
    · rintro ⟨t, rfl⟩
      exact DFunLike.ext _ _ fun x => show t (j (i x)) = 0 by rw [h.comp_zero, map_zero]

lemma right :
    W.homDim V ≤ W.homDim A + W.homDim B ∧
      (W.homDim V = W.homDim A + W.homDim B ↔
       Surjective (fun f : W.ρ →ᵣ V.ρ => j.comp f)) := by
  rw [add_comm]
  refine dimension (llcomp _ _ _ i) (llcomp _ _ _ j) ?_ ?_
  · exact fun _ _ e => DFunLike.ext _ _ fun x => h.inj (DFunLike.congr_fun e x)
  · obtain ⟨p, s, _, _, hr⟩ := h.split
    intro f
    constructor
    · intro e
      have hx (x) : i (p (f x)) = f x := by
        simpa [show j (f x) = 0 from DFunLike.congr_fun e x] using hr (f x)
      refine ⟨.ofLinearMap (p ∘ₗ f.toLinearMap) (fun g x => h.inj ?_), DFunLike.ext _ _ hx⟩
      change i (p (f (W.ρ g x))) = i (A.ρ g (p (f x)))
      rw [hx, i.comm, hx, f.comm]
    · rintro ⟨t, rfl⟩
      exact DFunLike.ext _ _ fun x => h.comp_zero _

end SES

open IntertwiningMap

@[simp] lemma homDim_prod_left (A B V : Rho G) :
    (A.prod B).homDim V = A.homDim V + B.homDim V :=
  ((SES.prod A B).left V).2.mpr fun f => ⟨f.comp (fst _ _ _), DFunLike.ext _ _ fun _ => rfl⟩

@[simp] lemma homDim_prod_right (V A B : Rho G) :
    V.homDim (A.prod B) = V.homDim A + V.homDim B :=
  ((SES.prod A B).right V).2.mpr fun f => ⟨(inr _ _ _).comp f, DFunLike.ext _ _ fun _ => rfl⟩

/-- Splitting a nonsplit extension preserves character, weakly enlarges
kernel, weakly increases both kinds of Hom dimension, and *strictly*
increases the endomorphism dimension. Thus we can iterate without
any multiplicity theory, stopping by the elementary upper bound. -/
structure Better (V W : Rho G) : Prop where
  char : W.char = V.char
  ker : V.ρ.ker ≤ W.ρ.ker
  left (U : Rho G) : V.homDim U ≤ W.homDim U
  right (U : Rho G) : U.homDim V ≤ U.homDim W

lemma Better.self (V : Rho G) : Better V V :=
  ⟨rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩

lemma Better.trans {V W U : Rho G} (h : Better V W) (h' : Better W U) : Better V U :=
  ⟨h'.char.trans h.char, h.ker.trans h'.ker,
    fun _ => (h.left _).trans (h'.left _), fun _ => (h.right _).trans (h'.right _)⟩

lemma Better.le {V W : Rho G} (h : Better V W) : V.homDim V ≤ W.homDim W :=
  (h.left _).trans (h.right _)

lemma SES.better {i : A.ρ →ᵣ V.ρ} {j : V.ρ →ᵣ B.ρ}
    (h : SES i j) : Better V (A.prod B) := by
  refine ⟨funext fun g => ((prod A B).char g).trans (h.char g).symm, ?_, ?_, ?_⟩
  · intro g hg
    change V.ρ g = 1 at hg
    apply LinearMap.ext
    rintro ⟨x, y⟩
    refine Prod.ext (show A.ρ g x = x from ?_) (show B.ρ g y = y from ?_)
    · apply h.inj
      rw [i.comm, hg]; rfl
    · obtain ⟨z, rfl⟩ := h.surj y
      rw [← j.comm, hg]; rfl
  · intro U
    rw [homDim_prod_left]
    exact (h.left U).1
  · intro U
    rw [homDim_prod_right]
    exact (h.right U).1

private lemma maximal_ss (V : Rho G)
    (h : ∀ W, Better V W → W.homDim W ≤ V.homDim V) : V.Semisimple := by
  refine IsSemisimpleRepresentation.of_leftInverse fun P => ?_
  let A := V.sub P
  let W := A.prod (V.quotient P)
  have hw : Better V W := (SES.sub P).better
  have e : V.homDim W = W.homDim W :=
    (hw.left _).antisymm ((h W hw).trans (hw.right _))
  rw [show W.homDim W = A.homDim W + (V.quotient P).homDim W from homDim_prod_left ..] at e
  obtain ⟨f, hf⟩ := ((SES.sub P).left W).2.mp e (inl _ _ _)
  exact ⟨(fst _ _ _).comp f, fun x => congrArg Prod.fst (DFunLike.congr_fun hf x)⟩

lemma exists_maximal (V : Rho G) :
    ∃ W, Better V W ∧ W.Semisimple ∧
      (W.homDim W ≤ V.homDim V → V.Semisimple) := by
  let S : Set ℕ := {n | ∃ W, Better V W ∧ W.homDim W = n}
  have hb : BddAbove S := by
    refine ⟨V.dim * V.dim, ?_⟩
    rintro _ ⟨W, hw, rfl⟩
    have e : W.dim = V.dim := by
      simpa only [dim, char, char_one, Nat.cast_inj] using congrFun hw.char 1
    rw [← e, dim, ← Module.finrank_linearMap]
    exact LinearMap.finrank_le_finrank_of_injective (f := toLinearMapl _ _) (toLinearMap_injective _ _)
  have hn : S.Nonempty := ⟨_, V, .self V, rfl⟩
  obtain ⟨W, hw, he⟩ := Nat.sSup_mem hn hb
  have hm (X) (hx : Better V X) : X.homDim X ≤ W.homDim W :=
    he.symm ▸ le_csSup hb ⟨X, hx, rfl⟩
  exact ⟨W, hw, maximal_ss W (fun X hx => hm X (hw.trans hx)),
    fun hl => maximal_ss V fun X hx => (hm X hx).trans hl⟩

variable {W : Rho G}

lemma Iso.invDim_eq (h : V.Iso W) : V.invDim = W.invDim :=
  (Classical.choice h).invariantsEquiv.finrank_eq

lemma homDim_eq_invDim (V W : Rho G) : V.homDim W = (V.dual.tprod W).invDim :=
  ((Representation.Equiv.dualTensorHom V.ρ W.ρ).invariantsEquiv.trans
    (invariantsEquivIntertwiningMap V.ρ W.ρ)).symm.finrank_eq

lemma Iso.homDim_eq (h : V.Iso W) (h' : A.Iso B) : V.homDim A = W.homDim B := by
  rw [homDim_eq_invDim, homDim_eq_invDim]
  obtain ⟨e⟩ := h
  obtain ⟨d⟩ := h'
  exact Iso.invDim_eq ⟨e.dualEquiv.symm.tensorEquiv d⟩

lemma homDim_triv (V : Rho G) : (triv G).homDim V = V.invDim := by
  let e : ((triv G).ρ.linHom V.ρ) ≃ᵣ V.ρ :=
    .ofLinearEquiv (LinearMap.ringLmapEquivSelf ℂ ℂ V) (fun _ _ => rfl)
  exact ((invariantsEquivIntertwiningMap _ _).symm.trans e.invariantsEquiv).finrank_eq

lemma homDim_triv_right (V : Rho G) : V.homDim (triv G) = V.dual.invDim :=
  (homDim_eq_invDim ..).trans
    (Representation.TensorProduct.rid ..).invariantsEquiv.finrank_eq

@[simp] lemma invDim_prod (V W : Rho G) : (V.prod W).invDim = V.invDim + W.invDim := by
  simp only [← homDim_triv, homDim_prod_right]

private lemma trace_bound (h : V.Semisimple) (h' : W.Semisimple) :
    V.homDim W ≤ W.homDim V := by
  -- Pair the two Hom spaces by trace of the composite. A partial
  -- inverse detects any nonzero intertwiner.
  let T : (V.ρ →ᵣ W.ρ) →ₗ[ℂ] Module.Dual ℂ (W.ρ →ᵣ V.ρ) :=
    (llcomp _ _ _).flip.compr₂ (LinearMap.trace ℂ V ∘ₗ toLinearMapl _ _)
  suffices ht : Injective T by
    simpa only [homDim, Subspace.dual_finrank_eq] using
      LinearMap.finrank_le_finrank_of_injective ht
  rw [injective_iff_map_eq_zero]
  intro f hf
  let P := f.range
  let j : V.ρ →ᵣ P.toRepresentation :=
    .ofLinearMap f.toLinearMap.rangeRestrict fun g x => Subtype.ext (f.comm g x)
  obtain ⟨s, hs⟩ := IsSemisimpleRepresentation.rightInverse h j
    f.toLinearMap.surjective_rangeRestrict
  obtain ⟨r, hr⟩ := IsSemisimpleRepresentation.leftInverse h' P.subtype
    Subtype.val_injective
  let g := s.comp r
  let e := (g.comp f).toLinearMap
  have k (x) : f (g (f x)) = f x := by
    change (j (s (r (P.subtype (j x)))) : W) = _
    rw [hr, hs]; rfl
  have hi : IsIdempotentElem e := LinearMap.ext fun x => congrArg g (k x)
  have hz : e = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi
    (DFunLike.congr_fun hf g)
  exact DFunLike.ext _ _ fun x => (k x).symm.trans (show f (e x) = 0 by simp [hz])

lemma Semisimple.homDim_comm (h : V.Semisimple) (h' : W.Semisimple) :
    V.homDim W = W.homDim V :=
  (trace_bound h h').antisymm (trace_bound h' h)

lemma Semisimple.invDim_dual (h : V.Semisimple) : V.dual.invDim = V.invDim := by
  rw [← homDim_triv_right, ← homDim_triv V,
    Semisimple.homDim_comm h IsSemisimpleRepresentation.trivial]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

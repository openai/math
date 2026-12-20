module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Pattern
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Stitching patterns

Patterns track masses and commute with reindexing, coefficient
amplification, binary word split and lane reindexing.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Cut Arr OAI.NumberTheory.HeckeWeil.AR

namespace Ends
variable {G : Sheet} [G.Tensor] [G.Rectangle]
variable {Λ Γ : Type} [Fintype Λ] [Fintype Γ]
variable {C D J : Type} [Fintype C] [Fintype D] [Fintype J]

omit [G.Tensor] [G.Rectangle] in
theorem map_mix (v : Λ → Ends G.Cut) (f : G.Cut → G.Cut)
    (hs : ∀ A B, f (A ⊔ B) = f A ⊔ f B) (hb : f ⊥ = ⊥) :
    (mix v).map f = mix (fun i => (v i).map f) :=
  Ends.ext (Finset.apply_sup_eq_sup_comp _ hs hb) (Finset.apply_sup_eq_sup_comp _ hs hb)

omit [G.Tensor] [G.Rectangle] in
theorem comap_mix (v : Λ → Ends G.Cut) {f : G.Arr} (hf : f.Iso) :
    (mix v).map f.comap = mix (fun i => (v i).map f.comap) :=
  map_mix _ _ hf.epi.comap_sup ((comap_bot _).trans hf.mono)

open Finset in
theorem mix_mul (v : Λ → Ends G.Cut) (w : Γ → Ends G.Cut) :
    mix v * mix w = mix (fun i : Λ × Γ => v i.1 * w i.2) := by
  have hm (x : Λ → G.Cut) (y : Γ → G.Cut) :
      univ.sup x * univ.sup y = univ.sup (fun i : Λ × Γ => x i.1 * y i.2) := by
    rw [finset_sup_mul]
    simp only [mul_finset_sup]
    exact eq_of_forall_ge_iff fun z => by simp [Prod.forall, Finset.sup_le_iff]
  apply Ends.ext
  · rw [mul_lo, mix_lo, mix_lo, mix_lo, mix_hi, mix_hi, hm, hm, ← Finset.sup_sup]; rfl
  · exact hm _ _

variable {X Y Z M : G.Ob} {e h : Ends G.Cut}

public theorem Valid.withCut (he : e.Valid X.full) {A} (ha : A ≤ Y.full) :
    (e.withCut A).Valid (X * Y).full :=
  ⟨mul_le_mul_left he.le _, mul_le_full he.hi ha⟩

section
variable [G.Length]

omit [G.Tensor] [G.Rectangle] in
theorem mass_comap {f : G.Arr} (hf : f.Iso) (he : e.Valid f.tgt.full) :
    (e.map f.comap).mass = e.mass := by
  unfold mass
  simp only [map_hi, map_lo, hf.mono.len_comap, hf.epi.im,
    inf_eq_right.mpr he.hi, inf_eq_right.mpr he.lo]

variable [G.ProductLength]

public theorem mass_withCut (he : e.Valid X.full) {A} (ha : A ≤ Y.full) :
    (e.withCut A).mass = e.mass * len A := by
  unfold mass withCut
  rw [map_lo, map_hi, Cut.len_mul he.hi ha, Cut.len_mul he.lo ha, sub_mul]

theorem mass_mul [G.PureRects] (he : e.Valid X.full) (hh : h.Valid Y.full) :
    (e * h).mass = e.mass * h.mass := by
  have v := len_val (e.lo * h.hi) (e.hi * h.lo)
  rw [mul_inf_mul_cut he.lo he.hi hh.hi hh.lo, inf_eq_left.mpr he.le,
    inf_eq_right.mpr hh.le, Cut.len_mul he.lo hh.lo,
    Cut.len_mul he.lo hh.hi, Cut.len_mul he.hi hh.lo] at v
  unfold mass
  rw [mul_lo, mul_hi, Cut.len_mul he.hi hh.hi]
  linear_combination -v

end

variable [G.PureRects]

private theorem comap_tensor_id {f : G.Arr} (hf : f.Iso)
    {A B} (ha : A ≤ f.tgt.full) (hb : B ≤ Y.full) :
    (f * Y.id).comap (A * B) = f.comap A * B := by
  have hi : (f * Y.id).Iso := by wt
  rw [comap_mul_mul ha (show B ≤ Y.id.tgt.full by simpa), hi.mono, bot_sup_eq,
    comap_id, inf_eq_left.mpr hb]

theorem rename_withCut (he : e.Valid (M.letter C 1).full)
    {A} (ha : A ≤ Y.full) (i : C ≃ J) :
    (e.withCut A).rename M i Y = (e.rename M i 1).withCut A := by
  have hc {U} (hu : U ≤ (M.letter C 1).full) :
      (M.rename i Y).comap (U * A) = (M.rename i 1).comap U * A := by
    have hf : M.rename i Y = M.rename i 1 * Y.id := by rw [← rename_mul, one_mul]
    rw [hf]
    exact comap_tensor_id (iso_rename ..) (by rwa [tgt_rename]) ha
  exact Ends.ext (hc he.lo) (hc he.hi)

theorem peel_withCut (he : e.Valid (M.letter C 1).full) (hh : h.Valid (M.letter D 1).full)
    {A B} (ha : A ≤ Y.full) (hb : B ≤ Z.full) (i : C ⊕ D ≃ J) :
    (e.withCut A).peel (h.withCut B) M i Y Z =
      (e.peel h M i 1 1).withCut (A * B) := by
  have eq := peel_eq M i Y Z
  rw [← peel_splitTen] at eq
  rw [← letter_one, ← letter_one] at eq
  have hc {U V} (hu : U ≤ (M.letter C 1).full) (hv : V ≤ (M.letter D 1).full) :
      (M.peel i Y Z).comap (U * A * (V * B)) = (M.peel i 1 1).comap (U * V) * (A * B) := by
    rwₒ [eq, comap_comp, comap_interchange hu hv ha hb]
    exact comap_tensor_id (iso_peel ..) (by rw [tgt_peel]; exact mul_le_full hu hv)
      (mul_le_full ha hb)
  refine Ends.ext ?_ (hc he.hi hh.hi)
  simp only [peel, withCut, map_lo, mul_lo, map_hi, (iso_peel ..).epi.comap_sup]
  rw [hc he.lo hh.hi, hc he.hi hh.lo, sup_mul_cut]

end Ends

public section
namespace Gallery
open Ends
attribute [local instance_reducible] Map.Splits.one Map.Splits.mul

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)
variable {g}
variable {C D J R S L Λ Γ : Type}
  [Fintype C] [Fintype D] [Fintype J] [Fintype Λ] [Fintype Γ]
  {l : Λ → R × Bool ↪ C} {l' : Γ → S × Bool ↪ D}
  {y z : Φ.Link} {w : Λ → ℝ} {w' : Γ → ℝ}

theorem valid_withCut (b : Bag C) (u : s.N.Cut) :
    ((g.tile b).withCut (y.cut u)).Valid (g.host C y).full := by
  rw [host, Slots.host, ← base_mul]
  exact (g.valid_tile b).withCut (y.cut_le_full u)

theorem Patch.valid {k : R × Bool ↪ C} {u e} (h : g.Patch k y u e) :
    e.Valid (g.host C y).full := by
  obtain ⟨_, _, rfl⟩ := h.fit; exact g.valid_withCut ..

namespace Pattern

theorem single {k : R × Bool ↪ C} {u e} (h : g.Patch k y u e) :
    g.Pattern (fun _ : Unit => k) y (fun _ => e.mass) e := by
  refine ⟨fun _ => u, fun _ => e, ⟨fun _ => h, ?_, fun _ => rfl⟩, ?_⟩
  · rw [Finset.univ_unique]
    exact Finset.supIndep_singleton ..
  · apply Ends.ext <;> simp [mix, Finset.univ_unique]

theorem relabel {e} (h : g.Pattern l y w e)
    (q : Γ ≃ Λ) {m : Γ → R × Bool ↪ C}
    (hm : ∀ i, m i = l (q i)) (hw : ∀ i, w' i = w (q i)) :
    g.Pattern m y w' e := by
  classical
  obtain ⟨u,v,h,rfl⟩ := h
  refine ⟨u ∘ q, v ∘ q, ⟨fun i => by rw [hm]; exact h.patch _, ?_,
    fun i => by rw [hw]; exact h.mass _⟩, ?_⟩
  · have hu : Finset.univ.SupIndep ((u ∘ q) ∘ q.symm) := by
      rw [Function.comp_assoc, Equiv.self_comp_symm]
      exact h.indep
    simpa using hu.image
  · apply Ends.ext <;> rw [mix, mix]
    · simpa using! (Finset.sup_image (s := Finset.univ) (g := fun i => (v i).lo) (f := q)).symm
    · simpa using! (Finset.sup_image (s := Finset.univ) (g := fun i => (v i).hi) (f := q)).symm

variable [G.PureRects]

theorem rename {e} (h : g.Pattern l y w e)
    (i : C ≃ J) (q : R ≃ S) {m : Λ → S × Bool ↪ J}
    (hm : ∀ a r x, m a (q r, x) = i (l a (r, x))) :
    g.Pattern m y w (e.rename g.S.M i y.tgt) := by
  obtain ⟨u, v, h, rfl⟩ := h
  refine ⟨u, fun a => (v a).rename g.S.M i y.tgt, ⟨fun a => ?_, h.indep, fun a => ?_⟩,
    (comap_mix _ (iso_rename ..)).symm⟩
  · obtain ⟨hu, b, hb, eq⟩ := h.patch a
    refine ⟨hu, Bag.lift _ b, hb.transport i.toEmbedding q (hm a), ?_⟩
    rw [eq, tile_rename, rename_withCut (g.valid_tile b) (y.cut_le_full _)]
  · refine Eq.trans (mass_comap (iso_rename ..) ?_) (h.mass a)
    rw [tgt_rename]; exact (h.patch a).valid

variable [G.ProductLength] [Φ.Rect]

omit [G.PureRects] in
theorem amp {e} (h : g.Pattern l y w e) (z : Φ.Link) :
    g.Pattern l (y * z) (fun a => w a * z.tgt.rk) (e.amp z.tgt) := by
  obtain ⟨u, v, h, rfl⟩ := h
  refine ⟨fun a => u a * z.src.full, fun a => (v a).withCut z.tgt.full,
    ⟨fun a => ?_, ?_, fun a => ?_⟩, (map_mix v (· * _) (sup_mul_cut · · _) (bot_mul_cut _)).symm⟩
  · obtain ⟨hu, b, hb, eq⟩ := h.patch a
    refine ⟨mul_le_full hu le_rfl, b, hb, ?_⟩
    rw [eq, y.cut_mul z hu le_rfl, z.cut_full]
    exact Ends.ext (mul_assoc ..) (mul_assoc ..)
  · exact h.indep.tensorRight (fun a _ => (h.patch a).le) (fun _ _ => le_rfl)
  · rw [mass_withCut (h.patch a).valid le_rfl, len_full, h.mass]

theorem peel {e f} (h : g.Pattern l y w e) (k : g.Pattern l' z w' f)
    (i : C ⊕ D ≃ J) (q : R ⊕ S ≃ L) {m : Λ × Γ → L × Bool ↪ J}
    (hl : ∀ a b r x, m (a,b) (q (.inl r),x) = i (.inl (l a (r,x))))
    (hr : ∀ a b r x, m (a,b) (q (.inr r),x) = i (.inr (l' b (r,x)))) :
    g.Pattern m (y * z) (fun a => w a.1 * w' a.2) (e.peel f g.S.M i y.tgt z.tgt) := by
  obtain ⟨u, v, h, rfl⟩ := h
  obtain ⟨u', v', k, rfl⟩ := k
  refine ⟨fun a => u a.1 * u' a.2,
    fun a => (v a.1).peel (v' a.2) g.S.M i y.tgt z.tgt, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨a,b⟩
    obtain ⟨hu, A, hA, eq⟩ := h.patch a
    obtain ⟨hu', B, hB, eq'⟩ := k.patch b
    refine ⟨mul_le_full hu hu', _, hA.join hB i q (hl a b) (hr a b), ?_⟩
    dsimp only
    rw [eq, eq', tile_join, y.cut_mul z hu hu', peel_withCut (g.valid_tile A)
      (g.valid_tile B) (y.cut_le_full _) (z.cut_le_full _)]
  · simpa using h.indep.tensor k.indep (fun a _ => (h.patch a).le) (fun b _ => (k.patch b).le)
  · intro c
    rw [Ends.peel, mass_comap (iso_peel ..), mass_mul (h.patch _).valid (k.patch _).valid,
      h.mass, k.mass]
    rw [tgt_peel]; exact (h.patch _).valid.mul (k.patch _).valid
  · simp only [Ends.peel, mix_mul, comap_mix _ (iso_peel ..)]

end Pattern
end Gallery
end

end OAI.NumberTheory.BSD.RADCOM.C10

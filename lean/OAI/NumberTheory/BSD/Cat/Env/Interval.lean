module

public import OAI.NumberTheory.BSD.Cat.Env.Over
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C08.Pose.Defs
import OAI.NumberTheory.BSD.C03.TFree

/-!
# Saturated intervals of bundles

We work with pairs of arrows (a strict mono, an epi), avoiding arithmetic
casts with interval endpoints. This relation is transitive by a pullback
of the mono along the epi. We also give some basic closure properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle

open ShaFiniteness Stage Obj Function

variable {A : AC} {B D E K : A.Bundle}

/-- Inclusion as a saturated subobject. -/
structure Hom.IsSatMono (f : B ⟶ᵦ D) : Prop where
  injective : Injective f.obj
  isStrict : f.IsStrict

namespace Hom.IsSatMono

variable {f : B ⟶ᵦ D}

theorem injective_fiber (h : f.IsSatMono) : Injective f.fiber :=
  f.injective_iff.mpr h.injective

theorem free (h : f.IsSatMono) : TF f.obj.range.quot :=
  h.isStrict

theorem of_lexact (g : D ⟶ᵦ E) (h : f.obj.LExact g.obj) :
    f.IsSatMono :=
  ⟨h.injective, E.free.quot_range h.exact⟩

theorem exists_short (h : f.IsSatMono) :
    ∃ (E : A.Bundle) (g : D ⟶ᵦ E), f.obj.Short g.obj :=
  ⟨mkObj A _ h.free, D.ofObj _ f.obj.range.proj, h.injective, f.obj.rexact_range⟩

theorem comp {g : D ⟶ᵦ E} (hg : g.IsSatMono) (hf : f.IsSatMono) :
    (g ∘ᵦ f).IsSatMono := by
  refine ⟨hg.injective.comp hf.injective, ?_⟩
  rw [IsStrict, comp_obj, Obj.Hom.range_comp]
  exact hf.free.quot_map_injective hg.injective hg.free

theorem cancel {g : D ⟶ᵦ E} (hg : Injective g.obj)
    (h : (g ∘ᵦ f).IsSatMono) : f.IsSatMono := by
  obtain ⟨K, q, hs⟩ := h.exists_short
  apply of_lexact (q ∘ᵦ g)
  refine ⟨fun x y hxy => h.injective (congrArg g.obj hxy), Obj.Hom.exact_iff.mpr fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact hs.exact.apply_eq_zero x
  · intro hy
    obtain ⟨x, hx⟩ := hs.exact.exists_eq (y := g.obj y) hy
    exact ⟨x, hg hx⟩

theorem of_bijective (h : Bijective f.obj) : f.IsSatMono :=
  ⟨h.1, TF.quot_range_of_surjective h.2⟩

theorem of_split (g : D ⟶ᵦ B) (h : g ∘ᵦ f = B.id) : f.IsSatMono := by
  have hi (x) : g.obj (f.obj x) = x := congrArg (fun p => p.obj x) h
  apply of_lexact (D.id - f ∘ᵦ g)
  refine ⟨(LeftInverse.injective hi), Obj.Hom.exact_iff.mpr fun y => ?_⟩
  change _ ↔ y - f.obj (g.obj y) = 0
  rw [sub_eq_zero]
  exact ⟨by rintro ⟨x, rfl⟩; rw [hi], fun e => ⟨_, e.symm⟩⟩

/-- Pullback along an epi. Here we only need existence of two legs
  (with the same properties), not the universal property. -/
theorem pullback (hf : f.IsSatMono) (p : E ⟶ᵦ D) (hp : Surjective p.obj) :
    ∃ (K : A.Bundle) (i : K ⟶ᵦ E) (q : K ⟶ᵦ B),
      i.IsSatMono ∧ Surjective q.obj ∧ p ∘ᵦ i = f ∘ᵦ q ∧
      i.obj.range = p.obj.comap f.obj.range := by
  let U := p.obj.comap f.obj.range
  let K := mkObj A U.sub (E.free.sub _)
  let i := K.ofObj E U.incl
  let e := f.obj.subIso hf.injective rfl
  let g := (p.obj ∘ₒ U.incl).restrict f.obj.range (by
    rw [Obj.Hom.range_comp, Obj.Cut.range_incl]
    exact Obj.Hom.map_le.mpr fun _ hx => hx)
  let q := K.ofObj B (e.symm.hom ∘ₒ g)
  have comm (x : U.sub) : p.obj (i.obj x) = f.obj (q.obj x) :=
    congrArg f.obj.range.incl (e.apply_symm_apply (g x)).symm
  refine ⟨K, i, q, ⟨U.incl_injective, ?_⟩, ?_, Hom.ext (Obj.Hom.ext comm), U.range_incl⟩
  · change TF U.incl.range.quot
    rw [U.range_incl]
    exact hf.free.quot_comap _
  · intro b
    obtain ⟨x, hx⟩ := hp (f.obj b)
    have hx' : x ∈ U := Obj.Hom.mem_comap.mpr (by rw [hx]; exact f.obj.range_mem b)
    exact ⟨⟨x,hx'⟩, hf.injective ((comm ⟨x,hx'⟩).symm.trans hx)⟩

/-- Dual: pushout square for a mono and an epi. -/
theorem pushout (hf : f.IsSatMono) (p : B ⟶ᵦ E) (hp : Surjective p.obj) :
    ∃ (K : A.Bundle) (i : E ⟶ᵦ K) (q : D ⟶ᵦ K),
      i.IsSatMono ∧ Surjective q.obj ∧ q ∘ᵦ f = i ∘ᵦ p ∧
      q.obj.ker = f.obj.map p.obj.ker := by
  let V := f.obj.map p.obj.ker
  let K := mkObj A V.quot ((E.free.quot_ker p.obj).quot_map_injective hf.injective hf.free)
  let q := D.ofObj K V.proj
  let s := V.proj ∘ₒ f.obj
  have sk : s.ker = p.obj.ker := by
    rw [Obj.Hom.ker_comp, V.ker_proj]
    exact Obj.Hom.comap_map_of_injective hf.injective _
  let e := (p.obj.quotIso hp rfl).symm.trans (s.toRange.quotIso s.toRange_surjective
    (s.ker_toRange.trans sk))
  let i := E.ofObj K (s.range.incl ∘ₒ e.hom)
  have comm : q ∘ᵦ f = i ∘ᵦ p := by
    refine Hom.ext (Obj.Hom.ext fun x => ?_)
    change s x = s.range.incl (e (p.obj x))
    rw [← p.obj.quotIso_proj hp rfl x]
    unfold e
    rw [Obj.Iso.trans_apply, Obj.Iso.symm_apply_apply, Obj.Hom.quotIso_proj]
    rfl
  have le : V ≤ f.obj.range := f.obj.map_le_range _
  have ir : i.obj.range = V.proj.map f.obj.range := by
    change (s.range.incl ∘ₒ e.hom).range = _
    rw [Obj.Hom.range_comp, e.range_hom, Obj.Hom.map_top, Obj.Cut.range_incl]
    exact Obj.Hom.range_comp _ _
  refine ⟨K, i, q, ⟨(s.range.incl_injective.comp e.injective), ?_⟩,
    V.proj_surjective, comm, V.ker_proj⟩
  rw [IsStrict, ir]
  exact hf.free.quot_proj_map le

end Hom.IsSatMono

theorem Iso.isSatMono (e : B ≅ᵦ D) : e.hom.IsSatMono :=
  .of_bijective e.obj.bijective

theorem isSatMono_id (B : A.Bundle) : B.id.IsSatMono :=
  (Iso.refl B).isSatMono

theorem isSatMono_incl (B : A.Bundle) (X : B.Cut) (h : B.Good X) :
    (B.incl X h).IsSatMono :=
  .of_lexact (B.proj X h) (B.short X h).lexact

namespace IsIntervalOf

theorem of_arrows (i : K ⟶ᵦ D) (p : K ⟶ᵦ B) (hi : i.IsSatMono) (hp : Surjective p.obj) :
    B.IsIntervalOf D :=
  let e := (i.obj.subIso hi.injective rfl).symm
  ⟨_, hi.free, p.obj ∘ₒ e.hom, hp.comp e.surjective⟩

theorem exists_arrows (h : B.IsIntervalOf D) :
    ∃ (K : A.Bundle) (i : K ⟶ᵦ D) (p : K ⟶ᵦ B), i.IsSatMono ∧ Surjective p.obj := by
  obtain ⟨U, hU, f, hf⟩ := h
  let K := mkObj A U.sub (D.free.sub _)
  refine ⟨K, K.ofObj D U.incl, K.ofObj B f, ⟨U.incl_injective, ?_⟩, hf⟩
  change TF U.incl.range.quot
  rwa [U.range_incl]

theorem of_isSatMono (i : B ⟶ᵦ D) (hi : i.IsSatMono) :
    B.IsIntervalOf D :=
  of_arrows i B.id hi surjective_id

theorem of_iso (e : B ≅ᵦ D) : B.IsIntervalOf D :=
  of_isSatMono e.hom e.isSatMono

theorem trans (h : B.IsIntervalOf D) (k : D.IsIntervalOf E) :
    B.IsIntervalOf E := by
  obtain ⟨_, i, p, hi, hp⟩ := h.exists_arrows
  obtain ⟨_, j, q, hj, hq⟩ := k.exists_arrows
  obtain ⟨_, i', q', hi', hq', _⟩ := hi.pullback q hq
  exact of_arrows (j ∘ᵦ i') (p ∘ᵦ q') (hj.comp hi') (hp.comp hq')

theorem iso_left (h : B.IsIntervalOf D) (e : B ≅ᵦ E) :
    E.IsIntervalOf D :=
  (of_iso e.symm).trans h

theorem iso_right (h : B.IsIntervalOf D) (e : D ≅ᵦ E) :
    B.IsIntervalOf E :=
  h.trans (of_iso e)

theorem sub (B : A.Bundle) (X : B.Cut) (h : B.Good X) :
    (B.sub X h).IsIntervalOf B :=
  .of_isSatMono _ (B.isSatMono_incl X h)

theorem quot (B : A.Bundle) (X : B.Cut) (h : B.Good X) :
    (B.quot X h).IsIntervalOf B :=
  .of_surjective _ (B.short X h).surjective

end IsIntervalOf

theorem Pose.isSatMono (P : D.Pose B) : P.ι.IsSatMono :=
  ⟨P.injective, P.strict⟩

theorem Pose.isIntervalOf (P : D.Pose B) : B.IsIntervalOf D :=
  (IsIntervalOf.of_isSatMono P.ι P.isSatMono).trans (.of_surjective _ P.surjective)

theorem IsIntervalOf.pose (h : B.IsIntervalOf D) : Nonempty (D.Pose B) := by
  obtain ⟨_, i, p, hi, hp⟩ := h.exists_arrows
  obtain ⟨K, j, q, hj, hq, _⟩ := hi.pushout p hp
  exact ⟨⟨K, q, j, hq, hj.injective, hj.isStrict⟩⟩

theorem isIntervalOf_iff_pose : B.IsIntervalOf D ↔ Nonempty (D.Pose B) :=
  ⟨IsIntervalOf.pose, fun ⟨P⟩ => P.isIntervalOf⟩

end OAI.NumberTheory.BSD.AC.Bundle

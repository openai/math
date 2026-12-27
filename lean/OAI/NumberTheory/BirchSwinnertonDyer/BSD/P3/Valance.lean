module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Subobjects
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Changing interiors

Given a camera with flags on its rows (after exact embedding),
another camera with the new interiors: transfer any closed space
by intersecting with b, then taking image in f.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Formal.FTag

open Subobject

variable {D : Type*} [Category* D] [Abelian D] {x y z : D}
variable {t : FTag x} {u : FTag y} {g : x ⟶ y}

def dim (t : FTag x) (S : Subobject x) : Subobject t.f :=
  (S.pull t.ba).push t.bf

lemma dim_mono (t : FTag x) : Monotone t.dim :=
  fun _ _ h => push_mono _ (pull_mono _ h)

lemma dim_top (t : FTag x) : t.dim ⊤ = ⊤ := by
  rw [dim,pull_top,push_top,image_eq_top_iff]; infer_instance

lemma Maps.dim_push (h : t.Maps u g) (S : Subobject x) :
    (t.dim S).push h.f ≤ u.dim (S.push g) := by
  rw [dim,← push_comp,h.bf,push_comp]
  exact push_mono _ (push_pull_le_pull_push h.ba.symm _)

lemma bf_image (t : FTag x) : imageSubobject t.kb = kernelSubobject t.bf :=
  (ShortComplex.exact_iff_image_eq_kernel _).mp t.ses.exact

structure Strict (t : FTag x) (u : FTag y) (g : x ⟶ y) : Prop where
  k : t.ks.push g = u.ks
  b : t.bs.push g = u.bs

namespace Strict
variable (h : t.Strict u g)

include h

lemma maps : t.Maps u g :=
  (maps_iff ..).mpr ⟨h.k.le,h.b.le⟩

lemma epi : Epi h.maps.f := by
  apply h.maps.relates.epi_f
  rw [← image_eq_top_iff]
  apply push_injective u.ba
  rw [← image_comp,h.maps.ba,image_comp,push_top,imageSubobject_mono,imageSubobject_mono]
  exact h.b

lemma kernel : kernelSubobject h.maps.f = t.dim (kernelSubobject g) := by
  have bridge :
      (kernelSubobject t.bf).push h.maps.b = kernelSubobject u.bf := by
    apply push_injective u.ba
    rw [← t.bf_image, ← u.bf_image,
      ← push_comp,h.maps.ba,push_comp,
      ← image_comp t.kb,← image_comp u.kb,kb_ba,kb_ba,
      imageSubobject_mono,imageSubobject_mono]
    exact h.k
  unfold dim
  apply pull_injective t.bf
  rw [← kernel_comp,h.maps.bf,kernel_comp,← bridge,pull_push,pull_push,
    ← kernel_comp,← h.maps.ba,kernel_comp,
    show kernelSubobject u.ba = ⊥ by rw [kernel_eq_bot_iff]; infer_instance,pull_bot,sup_comm]

end Strict

variable {C : Type*} [Category* C] {E : C ⥤ D} {a b c : C}
variable {r : FTag (E.obj a)} {s : FTag (E.obj b)} {w : FTag (E.obj c)}
variable {i : a ⟶ b} {j : b ⟶ c} {l : r.f ⟶ s.f} {m : s.f ⟶ w.f}

structure Last (r : FTag (E.obj a)) (s : FTag (E.obj b))
    (i : a ⟶ b) (l : r.f ⟶ s.f) : Prop where
  maps : r.Maps s (E.map i)
  eq : maps.f = l

lemma Maps.last (h : r.Maps s (E.map i)) : r.Last s i h.f := ⟨h,rfl⟩

lemma Relates.last {d} (h : r.Relates s (E.map i) d) :
    r.Last s i (d .f) := ⟨h.maps,h.child _⟩

namespace Last

lemma unique {i' l'} (h : r.Last s i l) (k : r.Last s i' l') (e : i = i') : l = l' := by
  subst i'
  exact h.eq.symm.trans k.eq

lemma of_relates {f d} (h : r.Relates s f d) (e : E.map i = f) (k : d .f = l) :
    r.Last s i l := by subst f; subst l; exact h.last

lemma id (r : FTag (E.obj a)) : r.Last r (𝟙 _) (𝟙 _) :=
  of_relates (.id _) (E.map_id _) rfl

lemma comp (h : r.Last s i l) (k : s.Last w j m) :
    r.Last w (i ≫ j) (l ≫ m) := by
  rw [← h.eq,← k.eq]
  exact of_relates (h.maps.relates.comp k.maps.relates) (E.map_comp ..) rfl

lemma cancel (p : r.Strict s (E.map i)) (h : r.Last w (i ≫ j) (p.maps.f ≫ m)) :
    s.Last w j m := by
  have k : s.Maps w (E.map j) := by
    have q := h.maps
    rw [E.map_comp] at q
    rw [maps_iff, MapsTo, MapsTo, ← p.k, ← p.b, ← push_comp, ← push_comp]
    exact (maps_iff ..).mp q
  have := p.epi
  exact ⟨k,(cancel_epi p.maps.f).mp ((p.maps.last.comp k.last).unique h rfl)⟩

variable [Preadditive C] [E.Additive]

lemma zero (r : FTag (E.obj a)) (s : FTag (E.obj b)) : r.Last s 0 0 :=
  of_relates (.zero ..) (E.map_zero ..) rfl

lemma sum {I : Type*} [Fintype I] {i : I → (a ⟶ b)} {l : I → (r.f ⟶ s.f)}
    (h : ∀ x, r.Last s (i x) (l x)) :
    r.Last s (∑ x, i x) (∑ x, l x) := by
  refine of_relates (Relates.sum _ _ _ (fun x _ => (h x).maps.relates)) (E.map_sum ..)
    (Finset.sum_congr rfl (fun x _ => (h x).eq))

end Last

lemma Maps.dim_le [Abelian C] [E.PreservesEpimorphisms]
    (h : r.Maps s (E.map i)) {U : Subobject a} {V : Subobject b}
    (q : U.push i ≤ V) :
    (r.dim (U.fmap E)).push h.f ≤ s.dim (V.fmap E) :=
  (h.dim_push _).trans (s.dim_mono (by rw [← fmap_push]; exact fmap_mono _ q))

end BSD.P3.Formal.FTag

namespace BSD.P3.Absolute.Camera
open Mobile Formal SharedCat

universe w

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {I : Type} {J : Finset ℝ} {p : Nat.Primes} {W V : Coloring}
variable {Z : C} {N : Camera J I p Z} {s t : Faces J}

structure Coat (N : Camera J I p Z) {E : C ⥤ D} (r : FTag (E.obj Z)) where
  row (P : Runs I p) : FTag (E.obj (N.X P))
  entry (P) : r.Maps (row P) (E.map (N.entry P))
  fire {P Q} (f) (h : P ≤ Q) : (row P).Maps (row Q) (E.map (N.fire f h))
  shine {W : Coloring} {s : Faces J} (α : Tag p W s) : (row _).Maps (row _) (E.map (N.shine α))

namespace Coat
variable {E : C ⥤ D} {r : FTag (E.obj Z)} (K : N.Coat r)
variable {P Q : Runs I p}

lemma res (h : P ≤ Q) : (K.row P).Maps (K.row Q) (E.map (N.r h)) := by
  rw [← N.fire_one]; exact K.fire _ _

variable [PreservesFiniteColimits E] [E.Additive]

open Subobject
abbrev back : Back J I p r.f where
  toLayout := N.toLayout
  Op := N.Op
  X P := (K.row P).f
  r h := (K.res h).f
  fire f h := (K.fire f h).f
  r_id _ := (K.res _).last.unique (.id _) (N.r_id _)
  fire_one _ := (K.fire ..).last.unique (K.res _).last (N.fire_one _)
  fire_two f g h k := ((K.fire f h).last.comp (K.fire g k).last).unique
    (K.fire ..).last (N.fire_two ..)
  entry P := (K.entry P).f
  entry_r _ := ((K.entry _).last.comp (K.res _).last).unique (K.entry _).last (N.entry_r _)
  shutter s a := {
    level d := (K.row _).dim ((N.lock s a d).fmap E)
    anti := fun _ _ h => (K.row _).dim_mono (fmap_mono E ((N.shutter ..).anti h))
  }
  stable u h d := (K.res _).dim_le (N.stable u h d)
  fly_fit f h d := by
    obtain ⟨e,k⟩ := N.fly_fit f h d
    exact ⟨e,(K.fire ..).dim_le k⟩
  agree _ _ _ _ h := (K.row _).dim_mono (fmap_mono E (N.agree _ _ _ _ h))

abbrev form : Camera J I p r.f where
  toBack := K.back
  shine α := (K.shine α).f
  shine_spot α := ((K.shine α).last.comp (K.res _).last).unique (.id _) (N.shine_spot _)
  shine_zero h := ((K.shine _).last.comp (K.res _).last).unique (.zero ..) (N.shine_zero h)
  total_beam := (FTag.Last.sum (fun α => (K.res _).last.comp (K.shine α).last))
    |>.unique (.id _) N.total_beam
  fuzz A P := (K.row P).dim ((N.fuzz A P).fmap E)
  fuzz_fire f h := (K.fire ..).dim_le (N.fuzz_fire f h)
  shine_fuzz α := (K.shine α).dim_le (N.shine_fuzz α)
  fuzz_miss h k := N.fuzz_miss h (fun e => k (by rw [e, fmap_top, FTag.dim_top]))
  lock_fuzz h := by
    obtain ⟨d,k⟩ := N.lock_fuzz h
    exact ⟨d,(K.row _).dim_mono (fmap_mono E k)⟩
  fuzz_lock h s a d := by
    obtain ⟨A,i,j⟩ := N.fuzz_lock h s a d
    exact ⟨A,i,(K.row _).dim_mono (fmap_mono E j)⟩

end Coat
end BSD.P3.Absolute.Camera

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library.Punctual
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sky
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.JoinAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Stacks

/-!
# Formal complexes of an album

Here we set up the compact geometric cochains (`geo`) from any venue
(album with the library hypotheses), Laurent and disk cochains.
Positive width parameters are fixed in the venue.

* All three theories enjoy omission (Palm condition).
* Compact cohomology has finite length.
* Compact cochains are exact in coefficients.
* Compact and Laurent complexes are invariant for shorter horizons.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

namespace Sys
variable {R : Type} [Ring R] {h : ℝ} {G H K : Germ R h}

abbrev Hom.extendCx (f : G.Hom H) : G.extend.formal ⟶d H.extend.formal :=
  f.extend.formal

lemma read_extendCx (f : G.Hom H) (D s x) :
    H.read Set.univ D s (f.extendCx.f x) = f.app D (G.read Set.univ D s x) :=
  read_map ..

lemma extendCx_short [SysAPI] {b} (x : G.extend.Palm b h)
    (y : H.extend.Palm b h) (z : K.extend.Palm b h)
    (f : G.Hom H) (g : H.Hom K)
    (e : ∀ D, SES (f.app D) (g.app D)) :
    Short f.extendCx g.extendCx := by
  apply formal_short _ _ x.sheaf y.sheaf z.sheaf x.shrinks x.horizon
  intro X hx
  let D : ShortFan h := ⟨X,hx⟩
  have F (a) : H.counit.app D (f.extend.app X.area a) = f.app D (G.counit.app D a) :=
    counit_extend f D a
  have J (a) : K.counit.app D (g.extend.app X.area a) = g.app D (H.counit.app D a) :=
    counit_extend g D a
  constructor
  · exact fun _ _ eq => (G.counit_bijective D).1 ((e D).inj (by rw [← F, ← F, eq]))
  · intro b
    rw [← (K.counit_bijective D).1.eq_iff, J, map_zero, (e D).ex]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨a,rfl⟩ := (G.counit_bijective D).2 a
      exact ⟨a, (H.counit_bijective D).1 ((F a).trans ha)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_, (F a).symm⟩
  · intro c
    obtain ⟨b,hb⟩ := (e D).surj (K.counit.app D c)
    obtain ⟨b,rfl⟩ := (H.counit_bijective D).2 b
    exact ⟨b, (K.counit_bijective D).1 ((J b).trans hb)⟩

variable {h' : ℝ}

abbrev widen (le : h ≤ h') (D : ShortFan h) : ShortFan h' :=
  ⟨D.1,D.2.mono le⟩

variable (L : Germ R h')

abbrev narrow (le : h ≤ h') : Germ R h :=
  L.reindex (widen le) (fun _ _ p => p)

def reducer (le : h ≤ h') : L.extend.Hom (L.narrow le).extend where
  app A := {
    toFun := fun x => ⟨fun D d => x.val (widen le D) d, by
      intro D E p
      exact x.property (show widen le D ≤ widen le E from p)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_res _ _ := rfl

abbrev reduce (le : h ≤ h') := (L.reducer le).formal

lemma read_reduce (le : h ≤ h') (D s x) :
    (L.narrow le).read Set.univ D s ((L.reduce le).f x) =
      L.read Set.univ (widen le D) s x := by
  by_cases k : Live Set.univ s ∧ s ⊆ D.val.face
  · rw [read_good _ D k.1 k.2, read_good L _ k.1 k.2]
    rw [reduce, Hom.formal_apply]
    rfl
  · rw [read_bad _ D k, read_bad L (widen le D) k]; rfl

lemma reduce_quasi [SysAPI] {b} (le : h ≤ h') (p : L.extend.Palm b h')
    (q : (L.narrow le).extend.Palm b h) :
    (L.reduce le).Quasi := by
  apply Hom.cell_total_quasi (S := (Plan.full Set.univ).scene) (L.reducer le)
  intro s hs
  apply Hom.bijective p.sheaf q.sheaf q.horizon
  intro D
  exact (((L.narrow le).counit_bijective D).of_comp_iff' _).mp
    (L.counit_bijective (widen le D))

end Sys

/-- Venue for compact comparison. -/
structure Venue {E : Point} {W : Nominal E.R} (B : Album W) where
  b : ℕ → ℝ
  pos : ∀ i, 0 < b i
  scale : W.Scale
  sky : B.Sky
  lib : B.Library
  book : lib.Book
  cubes : lib.Cubes b

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {S : Finset VPlace} {h : ℝ}
variable (V : Venue B) (c : Scene S h)
variable (A : Coat S)

/-- Compact cochains. -/
abbrev core := V.lib.compact c A.good
abbrev geo := (V.core c A).extend.formal

abbrev pay (v : ↥S) := (V.lib.pay c A.good v).extendCx

abbrev exact := V.lib.exact
-- For Laurent cochains no scene is necessary. Index level by h.
abbrev laurent (h : ℝ) (A : Coat S) (v : VPlace) :=
  V.lib.laurent h A.good.toAction v

abbrev disk {v : VPlace} (hv : v ∉ S) :=
  V.lib.disk c A.good hv

lemma palm [SysAPI] : (V.core c A).extend.Palm V.b h :=
  Sys.palm_extend _ (V.book.chapter c A.good).compact
    (V.cubes.opens c A.good).compactTrims V.pos (V.cubes.opens c A.good).compactInserts

include c in
lemma laurent_palm [SysAPI] (v) : (V.laurent h A v).extend.Palm V.b h :=
  Sys.palm_extend _ ((V.book.chapter c A.good).laurent v)
    ((V.cubes.opens c A.good).laurentTrims v) V.pos ((V.cubes.opens c A.good).laurentInserts v)

lemma disk_palm [SysAPI] {v} (hv : v ∉ S) :
    (V.disk c A hv).extend.Palm V.b h :=
  Sys.palm_extend _ ((V.book.chapter c A.good).disk hv)
    ((V.cubes.opens c A.good).diskTrims hv) V.pos ((V.cubes.opens c A.good).diskInserts hv)

def model : (V.lib.net c A.good).Model
    (V.core c A).extend (fun v => (V.laurent h A v).extend)
    (fun v => (V.lib.pay c A.good v).extend) where
  pl := Sys.counit _
  ll _ := Sys.counit _
  pl_bij := Sys.counit_bijective _
  ll_bij _ := Sys.counit_bijective _
  comm _ := Sys.counit_extend _

lemma green : (V.lib.net c A.good).Green V.b := V.lib.green V.book V.cubes c A.good

lemma finite [SysAPI] [JoinAPI] (d : ℕ) : E.length ((V.geo c A).H d) ≠ ⊤ :=
  JoinAPI.finite _ (V.model c A) (V.palm c A) (fun v => V.laurent_palm c A v) (V.green c A) d

lemma read_pay (v : ↥S) (D : ShortFan h) (s x) :
    (V.core c A).read Set.univ D s ((V.pay c A v).f x) =
      (B.fil A.M D.val.test).light S v ((V.laurent h A v).read Set.univ D s x) :=
  Sys.read_extendCx (V.lib.pay c A.good v) D s x

/-! ### Shortening the horizon -/

section
variable {k : ℝ} (c' : Scene S k) (le : h ≤ k)

abbrev red : V.geo c' A ⟶d V.geo c A :=
  (V.core c' A).reduce le

lemma red_quasi [SysAPI] : (V.red c A c' le).Quasi :=
  Sys.reduce_quasi _ _ (V.palm c' A) (V.palm c A)

lemma read_red (D s x) :
    (V.core c A).read Set.univ D s ((V.red c A c' le).f x) =
      (V.core c' A).read Set.univ (Sys.widen le D) s x :=
  Sys.read_reduce (V.core c' A) le D s x

abbrev redL (v : VPlace) :
    (V.laurent k A v).extend.formal ⟶d (V.laurent h A v).extend.formal :=
  (V.laurent k A v).reduce le

include c c' in
lemma redL_quasi [SysAPI] (v : VPlace) : (V.redL A le v).Quasi :=
  Sys.reduce_quasi _ _ (V.laurent_palm c' A v) (V.laurent_palm c A v)

lemma read_redL (v : VPlace) (D s x) :
    (V.laurent h A v).read Set.univ D s ((V.redL A le v).f x) =
      (V.laurent k A v).read Set.univ (Sys.widen le D) s x :=
  Sys.read_reduce (V.laurent k A v) le D s x

lemma red_pay (v : ↥S) (x) :
    (V.red c A c' le).f ((V.pay c' A v).f x) =
      (V.pay c A v).f ((V.redL A le v).f x) := by
  apply Sys.read_ext
  intro s _ D _
  rw [read_red, read_pay, read_pay, read_redL]

end

/-! ### Maps in the coefficients -/

variable {A} {A' A'' : Coat S}

def mapCore (f : A.M →+ A'.M) (hf : A.dye.Maps A'.dye f) :
    (V.core c A).Hom (V.core c A') where
  app D := B.mapP S f D.val
  map_res {D F} p x := by
    change B.mapP _ _ _ (B.send _ _ p x) = B.send _ _ p (B.mapP _ _ _ x)
    obtain ⟨x,rfl⟩ := Curve.mkP_surj x
    rw [V.lib.send_mk c A.good D.property, V.lib.mapP_mk, V.lib.mapP_mk,
      V.lib.send_mk c A'.good D.property]
    congr 1
    funext v
    exact congrArg (fun t => Curve.Hom.loc t v (x v))
      (V.lib.switch_cross A.good.toAction A'.good.toAction (Fan.test_mono p) hf).symm

variable (A A')

abbrev map (f : A.M →+ A'.M) (hf : A.dye.Maps A'.dye f) :
    V.geo c A ⟶d V.geo c A' :=
  (V.mapCore c f hf).extendCx

lemma read_map (f : A.M →+ A'.M) (hf) (D s x) :
    (V.core c A').read Set.univ D s ((V.map c A A' f hf).f x) =
      B.mapP S f D.val ((V.core c A).read Set.univ D s x) :=
  Sys.read_extendCx (V.mapCore c f hf) D s x

lemma map_id (hid) (x) : (V.map c A A (AddMonoidHom.id _) hid).f x = x := by
  apply Sys.read_ext
  intro s _ D _
  rw [read_map]
  exact V.lib.mapP_id ..

variable (A'')

lemma map_comp (g : A'.M →+ A''.M) (f : A.M →+ A'.M) (hg hf k x) :
    (V.map c A A'' (g.comp f) k).f x =
      (V.map c A' A'' g hg).f ((V.map c A A' f hf).f x) := by
  apply Sys.read_ext
  intro s _ D _
  rw [read_map, read_map, read_map]
  exact V.lib.mapP_comp ..

lemma map_short [SysAPI] (f : A.M →+ A'.M) (g : A'.M →+ A''.M)
    (hf hg) (inj : Injective f) (ex : Exact f g) (surj : Surjective g) :
    Short (V.map c A A' f hf) (V.map c A' A'' g hg) := by
  apply Sys.extendCx_short (V.palm c A) (V.palm c A') (V.palm c A'')
  intro D
  have e := V.lib.pp_exact S D
  exact ⟨e.inj inj, e.exact _ _ ex, e.surj surj⟩

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

module

public import OAI.NumberTheory.BSD.Cat.Ultra.Localization
public import OAI.NumberTheory.BSD.Cat.Ultra.Compose
public import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Squares and descent

If the top transport presents its target, then a square lets us descend
monoidal structure (on the left and both transports) to the right-hand
functor; also exactness properties (no tensor needed). In the rank limit
setting we can also descend volume preservation.

Existence of squares by localization: in particular, if top and bottom are
rank-ultraproducts (unscaled) and the left functors are exact and preserve
volume, then we can complete the square.

For uniqueness see `OAI.NumberTheory.BSD.Cat.Ultra.Square.Compare`.

The monoidal argument uses link-level formulas parallel to `Accompanies.monoidal`:
here everything is parameterized by link presentations through the top transport.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)}
    {T : Transport C C'} {B : Transport D D'}

variable {R : AddFun C' D'} (σ : Square ρ L R T B)
variable {X X' Y Y' : ∀ i, (C i).Obj} {x x' y y' : C'.Obj}

def down (t : T.Link X x) :
    B.Link (fun j => (L j).obj (X (ρ j))) (R.obj x) :=
  σ.bottom (fun j => (L j).root _) (R.root x) t

theorem compat_down (t : T.Link X x) :
    σ.Compat (fun j => (L j).root _) (R.root x) t (σ.down t) :=
  σ.compat_bottom _ _ _

theorem down_relHom {t : T.Link X x} {t' : T.Link X' x'} {f a} (h : t.relHom t' f a) :
    (σ.down t).relHom (σ.down t') (fun j => (L j).map (f (ρ j))) (R.map a) :=
  ((σ.compat_down t).relHom (σ.compat_down t') h (fun j => (L j).root_rel_map _)).mp
    (R.root_rel_map a)

theorem compat_iff_down {Z : ∀ j, (D j).Obj} {z : D'.Obj}
    {l : ∀ j, (L j).Link (X (ρ j)) (Z j)} {r : R.Link x z}
    {t : T.Link X x} {b : B.Link Z z} :
    σ.Compat l r t b ↔ (σ.down t).relIso b (fun j => (l j).iso) r.iso := by
  have hl (j) : ((L j).root _).relIso (l j) (.refl _) (l j).iso := by
    simpa only [AddFun.Link.root_change] using ((L j).root _).rel_change (l j)
  have hr : (R.root _).relIso r (.refl _) r.iso := by
    simpa only [AddFun.Link.root_change] using (R.root _).rel_change r
  constructor
  · intro h
    exact ((σ.compat_down t).relIso h t.rel_refl hl).mp hr
  · intro h
    exact Compat.of_surjective t.rel_id h.hom (fun j => (hl j).hom) hr.hom
      (σ.compat_down t) r.iso.surjective

section Monoidal

variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [C'.Tensor] [D'.Tensor]
  [∀ j, (L j).Monoidal] [T.Monoidal] [B.Monoidal]

namespace Desc

def tensAt (t : T.Link X x) (u : T.Link Y y) :
    R.obj (x ⊗ₒ y) ≅ₒ R.obj x ⊗ₒ R.obj y :=
  (σ.down (t.tens u)).mapIso ((σ.down t).tens (σ.down u))
    (fun j => (L j).tensIso _ _)

theorem rel_tensAt (t : T.Link X x) (u : T.Link Y y) :
    (σ.down (t.tens u)).relHom ((σ.down t).tens (σ.down u))
      (fun j => ((L j).tensIso _ _).hom) (tensAt σ t u).hom :=
  rfl

def unit : R.obj C'.unit ≅ₒ D'.unit :=
  (σ.down T.unitLink).mapIso B.unitLink (fun j => (L j).unitIso)

theorem rel_unit :
    (σ.down T.unitLink).relIso B.unitLink (fun j => (L j).unitIso) (unit σ) :=
  (σ.down T.unitLink).rel_mapIso B.unitLink _

theorem natural_at {t : T.Link X x} {u : T.Link Y y}
    {t' : T.Link X' x'} {u' : T.Link Y' y'}
    {f g a b} (hf : t.relHom t' f a) (hg : u.relHom u' g b) :
    (tensAt σ t' u').hom ∘ₒ R.map (a ⊗ₕ b) =
      R.map a ⊗ₕ R.map b ∘ₒ (tensAt σ t u).hom :=
  ((rel_tensAt σ t' u').comp (σ.down_relHom (hf.tens hg))).congr_eq
    (((σ.down_relHom hf).tens (σ.down_relHom hg)).comp (rel_tensAt σ t u))
    (fun j => (L j).tensIso_nat _ _)

variable [T.Exact] (ht : T.Presents)

def tens (x y : C'.Obj) : R.obj (x ⊗ₒ y) ≅ₒ R.obj x ⊗ₒ R.obj y :=
  tensAt σ (ht.link x) (ht.link y)

theorem tens_eq (t : T.Link X x) (u : T.Link Y y) :
    tens σ ht x y = tensAt σ t u := by
  refine ht.constant₂ (fun t u => tensAt σ t u) ?_ (ht.link x) (ht.link y) t u
  intro _ _ _ _ _ _ _ _ _ _ hf hg
  apply Iso.ext_hom
  simpa only [R.map_id, id_tens_id, Hom.comp_id, Hom.id_comp]
    using (natural_at σ hf hg).symm

theorem rel_tens (t : T.Link X x) (u : T.Link Y y) :
    (σ.down (t.tens u)).relIso ((σ.down t).tens (σ.down u))
      (fun j => (L j).tensIso _ _) (tens σ ht x y) := by
  rw [tens_eq σ ht t u]
  exact Link.rel_mapIso _ _ _

end Desc

open Desc
variable [T.Exact] (ht : T.Presents)

/-- Descend monoidal structure to the right functor. -/
@[implicit_reducible] def monoidal : R.Monoidal where
  tens := Desc.tens σ ht
  unit := Desc.unit σ
  naturality {x x' y y'} a b := by
    obtain ⟨_, _, t, t', _, hf⟩ := ht.lift_hom a
    obtain ⟨_, _, u, u', _, hg⟩ := ht.lift_hom b
    rw [tens_eq σ ht t u, tens_eq σ ht t' u']
    exact natural_at σ hf hg
  assoc x y z := by
    let t := ht.link x
    let u := ht.link y
    let v := ht.link z
    exact
      (((σ.down t).rel_id.tens (rel_tens σ ht u v).hom).comp
        ((rel_tens σ ht t (u.tens v)).hom.comp
          (σ.down_relHom (t.rel_assoc u v).hom))).congr_eq
        (((σ.down t).rel_assoc (σ.down u) (σ.down v)).hom.comp
          (((rel_tens σ ht t u).hom.tens (σ.down v).rel_id).comp
            (rel_tens σ ht (t.tens u) v).hom))
        (fun j => ((L j).tensIso_assoc _ _ _).w)
  braid x y := by
    let t := ht.link x
    let u := ht.link y
    exact
      ((rel_tens σ ht u t).hom.comp (σ.down_relHom (t.rel_braid u).hom)).congr_eq
        (((σ.down t).rel_braid (σ.down u)).hom.comp (rel_tens σ ht t u).hom)
        (fun j => ((L j).tensIso_braid _ _).w)
  unitLeft x := by
    let t := ht.link x
    exact (σ.down_relHom t.rel_unitLeft.hom).congr_eq
      ((σ.down t).rel_unitLeft.hom.comp
        (((rel_unit σ).hom.tens (σ.down t).rel_id).comp (rel_tens σ ht T.unitLink t).hom))
      (fun j => ((L j).tensIso_unitLeft _).w)
  unitRight x := by
    let t := ht.link x
    exact (σ.down_relHom t.rel_unitRight.hom).congr_eq
      ((σ.down t).rel_unitRight.hom.comp
        (((σ.down t).rel_id.tens (rel_unit σ).hom).comp (rel_tens σ ht t T.unitLink).hom))
      (fun j => ((L j).tensIso_unitRight _).w)

theorem isMonoidal : letI := σ.monoidal ht; σ.IsMonoidal := by
  let := σ.monoidal ht
  constructor
  · exact σ.compat_iff_down.mpr (rel_unit σ)
  · intro _ _ _ _ _ _ _ _ _ _ t _ _ _ u _ h h'
    exact σ.compat_iff_down.mpr <| (rel_tens σ ht t u).trans
      ((σ.compat_iff_down.mp h).tens (σ.compat_iff_down.mp h'))

end Monoidal

variable [T.Exact]

/-- General square constructor, reducing by precomposition to the
un-reindexed case with identity on the left. -/
def ofFactors (ht : T.Presents) (hf : T.Factors (B.pre ρ L)) :
    Square ρ L (hf.desc ht) T B where
  adm h := (hf.square ht).adm h
  app h := (hf.square ht).app h
  naturality h k f := (hf.square ht).naturality h k f

section Exact
variable (ht : T.Presents) [B.Exact]
include σ ht

theorem lexact [∀ j, (L j).LExact] : R.LExact where
  map_lexact hs := by
    obtain ⟨_, _, _, _, _, _, hf, hg, e⟩ := ht.lift_lexact (ht.link _) hs
    exact (σ.down_relHom hf).lexact (σ.down_relHom hg) fun j => (L j).map_lexact (e (ρ j))

theorem rexact [∀ j, (L j).RExact] : R.RExact where
  map_rexact hs := by
    obtain ⟨_, _, _, _, _, _, hf, hg, e⟩ := ht.lift_rexact (ht.link _) hs
    exact (σ.down_relHom hf).rexact (σ.down_relHom hg) fun j => (L j).map_rexact (e (ρ j))

theorem exact [∀ j, (L j).Exact] : R.Exact where
  toLExact := σ.lexact ht
  toRExact := σ.rexact ht

end Exact

open Filter
variable {u : Ultrafilter ι} {v : Ultrafilter κ}
variable [∀ j, (L j).Vol]

include σ in
theorem vol (ht : T.Ultra u) (hb : B.Limit v) (he : v.map ρ = u) : R.Vol where
  vol_obj x := by
    let t := ht.presents.link x
    have h := ht.tendsto_vol t
    -- reindex the top limit
    have hm : Tendsto ρ (v : Filter κ) (u : Filter ι) := by rw [← he]; exact le_rfl
    apply tendsto_nhds_unique (hb.tendsto_vol (σ.down t))
    simpa only [Function.comp_def, Pi.one_apply, AddFun.vol_obj] using h.comp hm

variable [B.Exact] [∀ j, (L j).Exact]
variable (ρ L) (ht : T.Ultra u) (hb : B.Limit v) (he : v.map ρ = u)
variable (hadm : ∀ {Z : ∀ j, (D j).Obj},
  (∃ r : ℝ, ∀ᶠ j in (v : Filter κ), (Z j).vol ≤ r) → B.adm Z)

include ht hb he hadm in
theorem factors_of_limit [D'.Strict] : T.Factors (B.pre ρ L) := by
  subst u
  refine ht.toLimit.factors (hb.pre ρ L) ?_
  intro X h
  change B.adm (fun j => (L j).obj (X (ρ j)))
  apply hadm
  simpa only [AddFun.vol_obj, Pi.one_apply, one_mul, Ultrafilter.coe_map, eventually_map]
    using ht.bounded h

include ht hb he hadm in
theorem exists_limit [D'.Strict] :
    ∃ R : AddFun C' D', ∃ _ : R.Exact, ∃ _ : R.Vol, Nonempty (Square ρ L R T B) := by
  have hf := factors_of_limit ρ L ht hb he hadm
  let s := ofFactors ht.presents hf
  exact ⟨_, s.exact ht.presents, s.vol ht hb he, ⟨s⟩⟩

variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [C'.Tensor] [D'.Tensor]
  [∀ j, (L j).Monoidal] [T.Monoidal] [B.Monoidal]

include ht hb he hadm in
theorem exists_monoidal_limit [D'.Strict] :
    ∃ R : AddFun C' D', ∃ _ : R.Exact, ∃ _ : R.Vol, ∃ _ : R.Monoidal,
      ∃ σ : Square ρ L R T B, σ.IsMonoidal := by
  obtain ⟨R, hr, hv, ⟨s⟩⟩ := exists_limit ρ L ht hb he hadm
  exact ⟨R, hr, hv, s.monoidal ht.presents, s, s.isMonoidal ht.presents⟩

include ht in
theorem exists_monoidal_ultra (hb : B.Ultra v) (he : v.map ρ = u) :
    ∃ R : AddFun C' D', ∃ _ : R.Exact, ∃ _ : R.Vol, ∃ _ : R.Monoidal,
      ∃ σ : Square ρ L R T B, σ.IsMonoidal := by
  let := hb.strict
  refine exists_monoidal_limit ρ L ht hb.toLimit he ?_
  intro Z h
  exact hb.adm (by simpa only [Pi.one_apply, one_mul] using h)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

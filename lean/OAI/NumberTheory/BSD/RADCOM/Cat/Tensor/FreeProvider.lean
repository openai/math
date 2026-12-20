module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeReplacement
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.ShapeRelabel
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TagTuple
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TagZero
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Square
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

/-!
# Free replacement and aliasing

* Tag and normalize zeros, then replace with generators.
* For aliasing take one generator per link and prescribe its image
  in a strictification.
* To lift a comparison square, first lift with prescribed object
  choices using equivalence, then strictify subject to constraints.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

namespace Map
variable {A C D : Sheet} {F : C.Map D} {P : A.Map C} {F' : A.Map D}

def Realizes (α : (F.comp P).Trans F') : Prop :=
  ∀ {X : C.Ob} {Y : D.Ob} {h : D.Arr},
    (h :ₒ F.ob X ⟶ Y) → h.Iso → ∃ Z, P.ob Z = X ∧ F'.ob Z = Y ∧ α.app Z = h

variable [P.Total] [P.PP] [P.IsEquiv]

theorem left_isoFib (α : (F.comp P).Trans F') (r : Realizes α) : P.IsoFib where
  lift {X f} s i := by
    obtain ⟨Y, h, _⟩ := r (h := (F.ob f.tgt).id) (X := f.tgt) (Y := F.ob f.tgt) (by wt) (by wt)
    have on : f :ₒ P.ob X ⟶ P.ob Y := by wt
    obtain ⟨g, w, e⟩ := P.arr_surjT on
    exact ⟨g, w.src, (P.iso_arr_iffT g).mp (e.symm ▸ i), e⟩

variable [F.Total]

theorem right_isoFib (α : (F.comp P).Trans F') (r : Realizes α) (ai : α.IsIso) :
    F'.IsoFib where
  lift {X f} s i := by
    obtain ⟨Y, h, k, p⟩ := r (X := P.ob X) (h := f ⊚ α.app X) (Y := f.tgt) (by wt) (by wt)
    have on : (P.ob X).id :ₒ P.ob X ⟶ P.ob Y := by wt
    obtain ⟨g, w, e⟩ := P.arr_surjT on
    refine ⟨g, w.src, (P.iso_arr_iffT g).mp (by rw [e]; wt), ?_⟩
    have hi : (α.app X).Iso := by wt
    apply hi.epi.cancel (by wt) (by wt)
    rwₒ [α.natural_on w, comp_arr, e, F.arr_idT, p, comp_id]

variable [A.Tensor] [C.Tensor] [D.Tensor]
variable [F.Sym] [P.Sym] [F'.Sym] [F'.Total]

theorem isAliasing
    [A.Ab] [A.Tag] [A.StrictZero] [C.Ab] [C.Tag] [D.Ab] [D.Tag]
    [P.Strict] [F'.PP] [F'.Strict]
    (α : (F.comp P).Trans F') (r : Realizes α) (ai : α.IsIso) (am : α.Monoidal) :
    IsAliasing α where
  isIso := ai
  monoidal := am
  realize s i := r s i
  lift := by
    intro E _ _ _ _ _ G _ _ _ _ H _ _ _ _ η i m
    -- Lift G with prescribed objects.
    obtain ⟨J, jt, jp, js, u, ui, um, e⟩ :
        ∃ (J : E.Map A) (_ : J.Total) (_ : J.PP) (_ : J.Sym)
          (u : (P.comp J).Trans G),
          u.IsId ∧ u.Monoidal ∧ ∀ X, α.app (J.ob X) = η.app X := by
      choose z h k p using fun X =>
        r (X := G.ob X) (Y := H.ob X) (η.on X) (by wt)
      let d : G.LiftData P :=
        ⟨fun X => ⟨z X, G.ob X, by wt, (P.ob (z X)).id, by wt, by wt⟩, fun _ => rfl⟩
      refine ⟨d.lift, inferInstance, inferInstance, inferInstance, d.compare,
        ?_, d.monoidal_compare, p⟩
      intro X _
      rwₒ [LiftData.compare_app]; rfl

    -- Also F'J = H on the nose (even on Sym structure).
    obtain ⟨v, vi, vm⟩ : ∃ v : (F'.comp J).Trans H, v.IsId ∧ v.Monoidal := by
      let a : ((F.comp P).comp J).Trans (F.comp (P.comp J)) :=
        .ofEq (fun _ _ => by wt) (fun _ _ => rfl) (fun _ _ _ => rfl)
      have a₀ : a.IsId := Trans.isId_ofEq _ _ _
      have a₁ := a₀.monoidal (assoc_unit ..) (fun _ _ => assoc_split _ _ _)
      let d := (u.post F (fun _ _ => by wt)).comp a
      have d₀ : d.IsId := (ui.post _ _).comp a₀
      have d₁ : d.Monoidal := (um.post ..).comp a₁
      refine ⟨(η.comp d).comp ((α.pre J).inv (ai.pre J) (fun _ _ => by wt)), ?_,
        (m.comp d₁).comp ((am.pre J).inv ..)⟩
      intro X _
      rwₒ [Trans.comp_app, Trans.inv_app, Trans.pre_app, Trans.comp_app, ← e,
        d₀.app, comp_id, Iso.comp_inv, Trans.tgt_app, comp_ob]
    -- Strictify J, constrained to keep both equations literal.
    obtain ⟨K, kt, kp, ks, k,ε, ii, _, h⟩ := J.strictify _
      (Shape.Closed.and (u.constraint_closed ui.isIso um) (v.constraint_closed vi.isIso vm))
      (fun X => ⟨J.link X, by wt,
        by rwₒ [Trans.Constraint, iso_link, P.arr_idT, ui.app, src_link, comp_ob],
        by rwₒ [Trans.Constraint, iso_link, F'.arr_idT, vi.app, src_link, comp_ob]⟩)

    obtain ⟨left, l⟩ := u.square ii (fun X => (h X).1)
    obtain ⟨right, q⟩ := v.square ii (fun X => (h X).2)
    refine ⟨K, kt, kp, ks, k, left, right, fun X => ?_⟩
    -- Naturality through ε preserves the α-component.
    have p : P.ob (K.ob X) = G.ob X := congrArg (fun T => T.ob X) left
    have n := α.natural_on (ε.on X) (by wt) (by wt)
    rwₒ [q, vi.app, id_comp, comp_arr, l, ui.app', F.arr_idT, comp_id, e] at n
    exact n.symm

end Map

public theorem freeReplacement : FreeReplacement where
  exists_free C _ _ := by
    obtain ⟨D, da, dt, dg, F, ft, fp, fs, fe⟩ := exists_tagged C
    obtain ⟨E, ea, et, eg, ez, G, gt, gp, gs, ge⟩ := exists_tagged_strictZero D
    obtain ⟨A, aa, at', ag, az, P, pt, pp, ps, pk, pe, _, _, h⟩ :=
      exists_free_generators (fun X : E.Ob => X) (fun X => ⟨X, rfl⟩)
    exact ⟨A, aa, at', ag, az, h.freeShape, (F.comp G).comp P,
      inferInstance, inferInstance, inferInstance, inferInstance⟩
  aliasing := by
    intro C D _ _ _ _ _ _ _ _ F _ _ _
    -- Take generators indexed by links.
    obtain ⟨A, aa, at', ag, az, P, pt, pp, ps, pk, pe, gen, hg, h⟩ :=
      exists_free_generators (fun k : F.Link => k.src) (fun X => ⟨F.link X, by wt⟩)
    let onGen : F.Link → (F.comp P).Link := fun k =>
      ⟨gen k, k.tgt, by wt, k.iso, by rw [Map.comp_ob, hg]; exact k.iso_on, k.isIso⟩
    -- Extend in the shape of links.
    obtain ⟨s, hs, w⟩ : ∃ s : (F.comp P).Section, s.IsStrict ∧ ∀ k, s.l (gen k) = onGen k := by
      obtain ⟨l, hl, w⟩ := h.section_lift (F.comp P).linkShape onGen (fun _ => rfl)
      exact ⟨_, (F.comp P).isStrict_of_shape hl, w⟩

    -- Thus the comparison realizes all generator link choices.
    have r : Map.Realizes s.compare := by
      intro X Y f t i
      let k : F.Link := ⟨X, Y, by wt, f, t, i⟩
      exact ⟨gen k, hg k,
        by rw [s.ob_replace, w],
        by rwₒ [s.compare_app, w]⟩
    have k := s.strict hs
    exact ⟨A, aa, at', ag, az, h.freeShape, P, pt, pp, ps, pk, pe, Map.left_isoFib _ r,
      s.replace, inferInstance, inferInstance, inferInstance, k,
      Map.right_isoFib _ r s.isIso_compare,
      s.compare, Map.isAliasing _ r s.isIso_compare s.monoidal_compare⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet

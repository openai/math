module
public import OAI.NumberTheory.BSD.C06.Lex.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Sec
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.Cat.ExactCriteria

public section
noncomputable section
namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage AG

/-- Existence of bundle cokernels (the geometric input to the cogen theorem). -/
class LexCogenAPI : Prop where
  cokernel {X : Space} {A B : VB X} {f : A ⟶ᵥ B} :
    f.Inj → ∃ (D : VB X) (g : B ⟶ᵥ D), VB.SES f g

variable {I J : Type*}

namespace AG.VB.Cogen

variable {X : Space} {B : I → VB X} {D : J → VB X}

theorem nonempty (h : Cogen B) : Nonempty I := ⟨(h (VB.zero X)).choose⟩

theorem of_pi (h : ∀ V : VB X, ∃ (i : I) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (f : V ⟶ᵥ VB.pi (fun _ : κ => B i)), f.Inj) :
    Cogen B := by
  intro V
  obtain ⟨i, κ, _, _, f, hf⟩ := h V
  let n := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let P := VB.pi (fun _ : κ => B i)
  let Q := VB.pi (fun _ : Fin n => B i)
  let g : P ⟶ᵥ Q := .pi fun k => proj _ (e.symm k)
  let r : Q ⟶ᵥ P := .pi fun k => proj _ (e k)
  refine ⟨i, n, g.comp f, Hom.Inj.comp (Hom.inj_of_leftInverse r ?_) hf⟩
  refine pi_ext fun k => ?_
  dsimp only [r, g, P, Q]
  rw [← Hom.assoc, proj_pi, proj_pi, e.symm_apply_apply, Hom.comp_id]

theorem trans (h : Cogen B)
    (h' : ∀ i, ∃ (j : J) (n : ℕ)
      (f : B i ⟶ᵥ VB.pi (fun _ : Fin n => D j)), f.Inj) :
    Cogen D := by
  apply of_pi
  intro V
  obtain ⟨i, m, f, hf⟩ := h V
  obtain ⟨j, n, g, hg⟩ := h' i
  let P := VB.pi (fun _ : Fin m => VB.pi (fun _ : Fin n => D j))
  let Q := VB.pi (fun _ : Fin m × Fin n => D j)
  let a : P ⟶ᵥ Q := .pi fun k => (proj (fun _ => D j) k.2).comp (proj _ k.1)
  let r : Q ⟶ᵥ P := .pi fun k => .pi fun l => proj _ (k,l)
  have ha : a.Inj := Hom.inj_of_leftInverse r rfl
  exact ⟨j, Fin m × Fin n, inferInstance, inferInstance,
    a.comp ((piMap (fun _ => g)).comp f), ha.comp ((Hom.Inj.piMap fun _ => hg).comp hf)⟩

theorem mono (h : Cogen B)
    (h' : ∀ i, ∃ (j : J) (f : B i ⟶ᵥ D j), f.Inj) :
    Cogen D := by
  intro V
  obtain ⟨i, n, f, hf⟩ := h V
  obtain ⟨j, g, hg⟩ := h' i
  exact ⟨j, n, (piMap (fun _ => g)).comp f, (Hom.Inj.piMap fun _ => hg).comp hf⟩

theorem mono_iso (h : Cogen B) (h' : ∀ i, ∃ j, Nonempty (B i ≃ᵥ D j)) :
    Cogen D :=
  h.mono fun i => by
    obtain ⟨j, ⟨e⟩⟩ := h' i
    exact ⟨j, e.hom, e.bij.inj⟩

theorem iso {B' : I → VB X} (h : Cogen B) (e : ∀ i, B i ≃ᵥ B' i) :
    Cogen B' :=
  h.mono_iso fun i => ⟨i, ⟨e i⟩⟩

theorem mono_range (h : Cogen B) (h' : Set.range B ⊆ Set.range D) :
    Cogen D :=
  h.mono_iso fun i => by
    obtain ⟨j, e⟩ := h' (Set.mem_range_self i)
    exact ⟨j, by rw [e]; exact ⟨.refl _⟩⟩

theorem of_subfamily (f : J → I) (h : Cogen (fun j => B (f j))) :
    Cogen B :=
  h.mono_iso fun j => ⟨f j, ⟨.refl _⟩⟩

theorem all (X : Space) : Cogen (fun V : VB X => V) :=
  fun V => ⟨V, 1, single (fun _ : Fin 1 => V) 0, inj_single (fun _ : Fin 1 => V) 0⟩

end AG.VB.Cogen

namespace LexMod

variable {S : LexChart} {C : Stage}

namespace Cogen

variable {U : I → S.Obj} {V : J → S.Obj}

theorem mono_range (h : Cogen U) (h' : Set.range U ⊆ Set.range V) : Cogen V :=
  VB.Cogen.mono_range h (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, e⟩ := h' (Set.mem_range_self i)
    exact ⟨j, congrArg LexChart.Obj.vb e⟩)

theorem of_subfamily (f : J → I) (h : Cogen (fun j => U (f j))) : Cogen U :=
  VB.Cogen.of_subfamily f h

theorem ofVB (S : LexChart) : Cogen (fun V => (.ofVB V : S.Obj)) :=
  VB.Cogen.all _

theorem all (S : LexChart) : Cogen (fun V : S.Obj => V) :=
  of_subfamily _ (ofVB S)

end Cogen

variable [LexCogenAPI]
variable (F : LexMod S C)
variable (U : I → S.Obj) {V : S.Obj} {Q : C.Obj}

private theorem map_injective_aux (A B : S.Obj) {f : A.vb ⟶ᵥ B.vb} (h : f.Inj) :
    Function.Injective (F.map A B f) := by
  obtain ⟨D, g, hg⟩ := LexCogenAPI.cokernel h
  exact (F.map_ses A B (.ofVB D) hg).1

theorem cogen_ext (h : Cogen U) {x y : F.obj V}
    (he : ∀ i (f : V.vb ⟶ᵥ (U i).vb), F.map V (U i) f x = F.map V (U i) f y) :
    x = y := by
  obtain ⟨i, n, e, he'⟩ := h V.vb
  apply F.map_injective_aux V (.ofVB _) he'
  apply F.piObj_ext (fun _ : Fin n => U i)
  intro k
  rw [← map_comp_apply, ← map_comp_apply]
  apply he

theorem cogen_hom_ext (h : Cogen U) {x y : Q ⟶ₒ F.obj V}
    (he : ∀ i (f : V.vb ⟶ᵥ (U i).vb),
      (F.map V (U i) f).comp x = (F.map V (U i) f).comp y) :
    x = y :=
  Obj.Hom.ext fun a => F.cogen_ext U h fun i f => DFunLike.congr_fun (he i f) a

/-- Detectability of lifting along an injection by maps to probes. -/
theorem cogen_lift (h : Cogen U) (W : S.Obj)
    {e : V.vb ⟶ᵥ W.vb} (he : e.Inj) (y : Q ⟶ₒ F.obj W)
    (hy : ∀ i (a : W.vb ⟶ᵥ (U i).vb), a.comp e = 0 → (F.map W (U i) a).comp y = 0) :
    ∃ x : Q ⟶ₒ F.obj V, (F.map V W e).comp x = y := by
  obtain ⟨D, g, hg⟩ := LexCogenAPI.cokernel he
  have hd : (F.map W (.ofVB D) g).comp y = 0 := by
    apply F.cogen_hom_ext U h
    intro i a
    rw [Obj.Hom.comp_zero, ← Obj.Hom.assoc, ← map_comp]
    apply hy
    rw [VB.Hom.assoc, hg.comp_zero, VB.Hom.comp_zero]
  exact ⟨_, (F.map_ses V W (.ofVB D) hg).comp_lift y hd⟩

private theorem lift_all (h : Cogen U) (W : S.Obj)
    (z : ∀ i, (V.vb ⟶ᵥ (U i).vb) →+ (Q ⟶ₒ F.obj (U i)))
    (hz : ∀ i j (a : (U i).vb ⟶ᵥ (U j).vb) f,
      (F.map (U i) (U j) a).comp (z i f) = z j (a.comp f))
    {e : V.vb ⟶ᵥ W.vb} (he : e.Inj) (y : Q ⟶ₒ F.obj W)
    (hy : ∀ i (a : W.vb ⟶ᵥ (U i).vb), (F.map W (U i) a).comp y = z i (a.comp e)) :
    ∃ x : Q ⟶ₒ F.obj V,
      ∀ i (f : V.vb ⟶ᵥ (U i).vb), (F.map V (U i) f).comp x = z i f := by
  obtain ⟨x, hx⟩ := F.cogen_lift U h W (V := V) he y fun i a ha => by
    rw [hy, ha, _root_.map_zero]
  refine ⟨x, fun i f => ?_⟩
  let P : S.Obj := .ofVB (W.vb.prod (U i).vb)
  have hef : (e.prod f).Inj := VB.Hom.Inj.of_comp (g := VB.fst ..) (by rwa [VB.fst_prod])
  let y' : Q ⟶ₒ F.obj P :=
    (F.map W P (VB.inl ..)).comp y + (F.map (U i) P (VB.inr ..)).comp (z i f)
  have key (T : S.Obj) (a : P.vb ⟶ᵥ T.vb) :
      (F.map P T a).comp y' =
        (F.map W T (a.comp (VB.inl ..))).comp y +
          (F.map (U i) T (a.comp (VB.inr ..))).comp (z i f) := by
    unfold y'
    rw [Obj.Hom.comp_add, ← Obj.Hom.assoc, ← map_comp, ← Obj.Hom.assoc, ← map_comp]
  obtain ⟨x', hx'⟩ := F.cogen_lift U h P (V := V) hef y' fun j a ha => by
    rw [key, hy, hz, ← _root_.map_add]
    have ee : (VB.inl _ (U i).vb).comp e + (VB.inr _ _).comp f = e.prod f := by
      apply VB.prod_ext <;> simp [← VB.Hom.assoc]
    rw [VB.Hom.assoc, VB.Hom.assoc, ← VB.Hom.comp_add, ee, ha, _root_.map_zero]
  have ex : x = x' := by
    have k := key W (VB.fst ..)
    rw [← hx', ← Obj.Hom.assoc, ← map_comp, VB.fst_prod,
      VB.fst_inl, map_id, Obj.Hom.id_comp, VB.fst_inr, map_zero, Obj.Hom.zero_comp, add_zero] at k
    exact Obj.Hom.ext fun q => F.map_injective_aux V W he (DFunLike.congr_fun (hx.trans k.symm) q)
  rw [ex]
  have k := key (U i) (VB.snd ..)
  rwa [← hx', ← Obj.Hom.assoc, ← map_comp, VB.snd_prod,
    VB.snd_inl, map_zero, Obj.Hom.zero_comp, zero_add, VB.snd_inr, map_id, Obj.Hom.id_comp] at k

/-- Density on a cogenerating family, in lifting form. -/
theorem lift_of_cogen (h : Cogen U) (V : S.Obj)
    (z : ∀ i, (V.vb ⟶ᵥ (U i).vb) →+ (Q ⟶ₒ F.obj (U i)))
    (hz : ∀ i j (a : (U i).vb ⟶ᵥ (U j).vb) f,
      (F.map (U i) (U j) a).comp (z i f) = z j (a.comp f)) :
    ∃ x : Q ⟶ₒ F.obj V,
      ∀ i (f : V.vb ⟶ᵥ (U i).vb), (F.map V (U i) f).comp x = z i f := by
  obtain ⟨i, n, e, he⟩ := h V.vb
  let B := fun _ : Fin n => (U i).vb
  let W : S.Obj := .ofVB (VB.pi B)
  refine F.lift_all U h W z hz he
    (∑ k, (F.map (U i) W (VB.single B k)).comp (z i ((VB.proj B k).comp e))) ?_
  intro j a
  rw [Obj.Hom.comp_sum]
  simp_rw [← Obj.Hom.assoc, ← map_comp, hz]
  rw [← _root_.map_sum]
  congr 1
  simp_rw [VB.Hom.assoc, ← VB.Hom.comp_sum]
  simp_rw [← VB.Hom.assoc (VB.single B _)]
  rw [← VB.Hom.sum_comp, VB.sum_single_comp_proj, VB.Hom.id_comp]

variable {F}

/-- Fully faithful restriction when targeting a lex functor. -/
theorem bijective_restrict_secData (j : J → I) (h : Cogen (fun a => U (j a)))
    {T : SecData (fun i => (U i).vb) C} :
    Function.Bijective (fun t : T.Hom (F.restrict U) => t.restrict j) := by
  let A := fun a => U (j a)
  constructor
  · intro t t' ht
    have he (a : J) : t.app (j a) = t'.app (j a) :=
      congrArg (fun s : (T.restrict j).Hom _ => s.app a) ht
    apply SecData.Hom.ext
    intro i
    apply F.cogen_hom_ext A h
    intro a f
    exact (t.naturality i (j a) f).symm.trans (by rw [he]; exact t'.naturality i (j a) f)
  · intro t
    have lift (i : I) :
        ∃ x : T.obj i ⟶ₒ F.obj (U i),
          ∀ a (f : (U i).vb ⟶ᵥ (A a).vb), (F.map (U i) (A a) f).comp x =
            (t.app a).comp (T.map i (j a) f) := by
      let z (a : J) : ((U i).vb ⟶ᵥ (A a).vb) →+ (T.obj i ⟶ₒ F.obj (A a)) :=
        ⟨⟨fun f => (t.app a).comp (T.map i (j a) f),
          by rw [T.map_zero, Obj.Hom.comp_zero]⟩,
          fun _ _ => by dsimp only; rw [T.map_add, Obj.Hom.comp_add]⟩
      refine F.lift_of_cogen A h (U i) z ?_
      intro a b g f
      change (F.map _ _ g).comp ((t.app a).comp (T.map i (j a) f)) =
        (t.app b).comp (T.map i (j b) (g.comp f))
      have ht : (F.map (A a) (A b) g).comp (t.app a) = (t.app b).comp (T.map (j a) (j b) g) :=
        (t.naturality a b g).symm
      rw [← Obj.Hom.assoc, ht, Obj.Hom.assoc, ← T.map_comp]
    choose x hx using lift
    have nat (i k) (f : (U i).vb ⟶ᵥ (U k).vb) :
        (x k).comp (T.map i k f) = (F.map (U i) (U k) f).comp (x i) := by
      apply F.cogen_hom_ext A h
      intro a g
      rw [← Obj.Hom.assoc, hx, Obj.Hom.assoc, ← T.map_comp,
        ← Obj.Hom.assoc _ (F.map ..), ← map_comp, hx]
    refine ⟨⟨x, nat⟩, SecData.Hom.ext fun a => ?_⟩
    have ha : (F.map (U (j a)) (U (j a)) (U (j a)).vb.id).comp (x (j a)) =
        (t.app a).comp (T.map (j a) (j a) (U (j a)).vb.id) :=
      hx (j a) a _
    rw [map_id, Obj.Hom.id_comp, T.map_id, Obj.Hom.comp_id] at ha
    exact ha

theorem bijective_restrict_data (h : Cogen U) {T : SecData (fun V : S.Obj => V.vb) C} :
    Function.Bijective (fun t : T.Hom F.data => t.restrict U) :=
  bijective_restrict_secData (F := F) (fun V => V) U h

variable {G : LexMod S C}

theorem bijective_restrict_hom (h : Cogen U) :
    Function.Bijective (fun t : F.Hom G => t.restrict U) := by
  let e : F.Hom G ≃ F.data.Hom G.data := ⟨Hom.data, Hom.ofData, fun _ => rfl, fun _ => rfl⟩
  exact (bijective_restrict_data U h).comp e.bijective

def extendHom (h : Cogen U) (t : (F.restrict U).Hom (G.restrict U)) : F.Hom G :=
  ((bijective_restrict_hom U h).surjective t).choose

@[simp] theorem extendHom_restrict (h : Cogen U) (t : (F.restrict U).Hom (G.restrict U)) :
    (extendHom U h t).restrict U = t :=
  ((bijective_restrict_hom U h).surjective t).choose_spec

@[simp] theorem extendHom_app (h : Cogen U) (t : (F.restrict U).Hom (G.restrict U)) (i : I) :
    (extendHom U h t).app (U i) = t.app i :=
  congrArg (fun s => s.app i) (extendHom_restrict U h t)

theorem Hom.cogen_ext (h : Cogen U) {t t' : F.Hom G}
    (he : ∀ i, t.app (U i) = t'.app (U i)) :
    t = t' :=
  (bijective_restrict_hom U h).injective (SecData.Hom.ext he)

@[simp] theorem extendHom_of_restrict (h : Cogen U) (t : F.Hom G) :
    extendHom U h (t.restrict U) = t :=
  (bijective_restrict_hom U h).injective (extendHom_restrict ..)

theorem Hom.injective_of_cogen (t : F.Hom G) (h : Cogen U)
    (ht : ∀ i, Function.Injective (t.app (U i))) (V : S.Obj) :
    Function.Injective (t.app V) := by
  intro x y he
  apply F.cogen_ext U h
  intro i f
  apply ht i
  rw [naturality_apply, naturality_apply, he]

theorem Hom.bijective_of_cogen (t : F.Hom G) (h : Cogen U)
    (ht : ∀ i, Function.Bijective (t.app (U i))) (V : S.Obj) :
    Function.Bijective (t.app V) := by
  refine ⟨t.injective_of_cogen U h (fun i => (ht i).injective) V, ?_⟩
  let e := (t.restrict U).iso ht
  have he : t.comp (extendHom U h e.symm.hom) = G.id := by
    apply Hom.cogen_ext U h
    intro i
    rw [comp_app, extendHom_app]
    exact Obj.Hom.ext fun _ => (e.app i).apply_symm_apply _
  exact fun y => ⟨(extendHom U h e.symm.hom).app V y, congrArg (fun s => s.app V y) he⟩

theorem Iso.cogen_ext (h : Cogen U) {e d : F.Iso G}
    (he : ∀ i, e.app (U i) = d.app (U i)) :
    e = d :=
  hom_injective (Hom.cogen_ext U h fun i => congrArg Obj.Iso.hom (he i))

@[expose] def extendIso (h : Cogen U) (e : (F.restrict U).Iso (G.restrict U)) : F.Iso G :=
  (extendHom U h e.hom).iso ((extendHom U h e.hom).bijective_of_cogen U h fun i => by
    rw [extendHom_app]; exact (e.app i).bijective)

theorem extendIso_hom (h : Cogen U) (e : (F.restrict U).Iso (G.restrict U)) :
    (extendIso U h e).hom = extendHom U h e.hom := rfl

@[simp] theorem extendIso_app (h : Cogen U) (e : (F.restrict U).Iso (G.restrict U)) (i : I) :
    (extendIso U h e).app (U i) = e.app i :=
  Obj.Iso.ext fun x => DFunLike.congr_fun (extendHom_app U h e.hom i) x

@[simp] theorem extendIso_restrict (h : Cogen U) (e : (F.restrict U).Iso (G.restrict U)) :
    (extendIso U h e).restrict U = e :=
  SecData.Iso.ext (extendIso_app U h _)

@[simp] theorem extendIso_of_restrict (h : Cogen U) (e : F.Iso G) :
    extendIso U h (e.restrict U) = e :=
  Iso.cogen_ext U h (extendIso_app U h _)

theorem bijective_restrict_iso (h : Cogen U) :
    Function.Bijective (fun t : F.Iso G => t.restrict U) :=
  Function.bijective_iff_has_inverse.mpr ⟨extendIso U h, extendIso_of_restrict U h, extendIso_restrict U h⟩

end LexMod
end OAI.NumberTheory.BSD

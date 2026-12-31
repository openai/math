module

public import OAI.GroupTheory.Langlands.GC.GM
import Mathlib.Tactic.Abel

/-!
# Comparing absolute and relative Brauer classes
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {K L K' L' : Type} [Field K] [Field L] [Field K'] [Field L']

@[expose] def Br.map (r : ClosureHom K K') : Br K →+ Br K' :=
  ((GM.push r).H 2).comp ((gm K).resH r.galMap 2)

namespace Layer

open CFT Topology Filter

variable (f : Layer K L)

abbrev relBr := CFT.Br f.base

abbrev coc := Z2 (unitAct f.base)

private theorem coc_iff [CharZero K] (z : f.Δ → f.Δ → Lˣ) :
    IsCocycle (unitAct f.base) z ↔
      (gm K).Z2 (fun g h ↦ f.elem (z (f.q g) (f.q h))) := by
  rw [IsCocycle, f.surj.forall]
  refine forall_congr' fun g ↦ ?_
  rw [f.surj.forall]
  refine forall_congr' fun h ↦ ?_
  rw [f.surj.forall]
  refine forall_congr' fun k ↦ ?_
  dsimp only
  rw [← f.elem_inj.eq_iff,f.elem_mul,f.elem_mul,f.elem_act,map_mul,map_mul,
    eq_sub_iff_add_eq, ← add_sub_assoc, sub_eq_iff_eq_add,add_comm (f.elem _) (f.elem _)]
  exact eq_comm

theorem continuous_q {X : Type} [TopologicalSpace X] (u : f.Δ → X) :
    Continuous (fun g ↦ u (f.q g)) := by
  rw [continuous_iff_continuousAt]
  intro g
  exact tendsto_const_nhds.congr' ((f.locally_constant g).mono fun _ h ↦ congrArg u h.symm)

def lift (z : f.coc) : (gm K).C 2 :=
  (gm K).mk2 (fun g h ↦ f.elem (z.val (f.q g) (f.q h))) (by
    rw [continuous_iff_continuousAt]
    rintro ⟨g,h⟩
    refine tendsto_const_nhds.congr' ?_
    have a := (continuous_fst.tendsto (g,h)).eventually (f.locally_constant g)
    have b := (continuous_snd.tendsto (g,h)).eventually (f.locally_constant h)
    filter_upwards [a,b] with x hx hy
    change f.elem (z.val (f.q g) (f.q h)) = f.elem (z.val _ _)
    rw [hx,hy])

theorem eval_lift (z : f.coc) (g h) :
    (gm K).eval2 (f.lift z) g h = f.elem (z.val (f.q g) (f.q h)) := by
  rw [lift, GMod.eval2_mk2]

private theorem elem_delta (y) (g h) :
    f.elem ((delta (unitAct f.base) y).val (f.q g) (f.q h)) =
      (gm K).ρ g (f.elem (y (f.q h))) - (f.elem (y (f.q (g*h))) - f.elem (y (f.q g))) := by
  rw [delta_apply,f.elem_div,f.elem_mul,f.elem_act,map_mul]
  abel

variable [CharZero K]

theorem d_lift (z : f.coc) : (gm K).cx.d 2 (f.lift z) = 0 :=
  ((gm K).d_mk2 _ _).mpr ((f.coc_iff _).mp z.prop)

open Multiplicative

private def inflateHom : f.relBr →* Multiplicative (GC.Br K) :=
  H2.lift _ (MonoidHom.mk' (fun z ↦ ofAdd ((gm K).cx.cls (f.lift z))) fun x y ↦ by
    change _ = ofAdd ((gm K).cx.cls (f.lift x) + (gm K).cx.cls (f.lift y))
    rw [← (gm K).cx.cls_add (f.d_lift x) (f.d_lift y)]
    refine congrArg (fun z ↦ ofAdd ((gm K).cx.cls z)) ((gm K).eval2_inj ?_)
    funext g h
    rw [map_add,Pi.add_apply,Pi.add_apply,eval_lift,eval_lift,eval_lift,← f.elem_mul]
    rfl) fun y ↦ by
      refine congrArg ofAdd (((gm K).cls2_eq_zero (f.d_lift _)).mpr ?_)
      exact ⟨_,f.continuous_q (fun x ↦ f.elem (y x)), fun g h ↦ by rw [eval_lift,elem_delta]⟩

/-- Inflation to absolute cohomology. -/
def inflate (x : f.relBr) : GC.Br K := (f.inflateHom x).toAdd

set_option backward.isDefEq.respectTransparency.types false in
theorem inflate_mk (z : f.coc) :
    f.inflate (H2.mk _ z) = (gm K).cx.cls (f.lift z) := by
  rw [inflate,inflateHom,H2.lift_mk]
  rfl

theorem inflate_mul (x y) : f.inflate (x*y) = f.inflate x + f.inflate y :=
  congrArg toAdd (map_mul f.inflateHom _ _)

theorem inflate_div (x y) : f.inflate (x/y) = f.inflate x - f.inflate y :=
  congrArg toAdd (map_div f.inflateHom _ _)

theorem inflate_one : f.inflate 1 = 0 :=
  congrArg toAdd (map_one f.inflateHom)

/-- Brauer classes descend. -/
theorem descend (x : GC.Br K) :
    ∃ U ∈ 𝓝 (1 : AbsGal K), ∀ {L : Type} [Field L] (f : Layer K L),
      (f.kernel : Set (AbsGal K)) ⊆ U → ∃ y, f.inflate y = x := by
  obtain ⟨x,hx,rfl⟩ := (gm K).cx.exists_cls x
  obtain ⟨U,hU,d⟩ := GM.descend_two ((gm K).continuous_eval2 x)
  refine ⟨U,hU,?_⟩
  intro L _ f hf
  obtain ⟨y,hy⟩ := d f hf
  have h : IsCocycle (unitAct f.base) y := (f.coc_iff y).mpr
    (by simp only [hy]; exact ((gm K).d2_zero x).mp hx)
  refine ⟨H2.mk _ ⟨y,h⟩, ?_⟩
  rw [inflate_mk]
  exact congrArg _ ((gm K).eval2_inj (funext fun g ↦ funext fun k ↦
    (f.eval_lift _ g k).trans (hy g k)))

private theorem vanish {x} (hx : (gm K).cx.d 2 x = 0) (h : (gm K).cx.cls x = 0) :
    ∃ U ∈ 𝓝 (1 : AbsGal K), ∀ {L : Type} [Field L] (f : Layer K L),
      (f.kernel : Set (AbsGal K)) ⊆ U → ∀ z, f.lift z = x → H2.mk _ z = 1 := by
  obtain ⟨a,k,b⟩ := ((gm K).cls2_eq_zero hx).mp h
  obtain ⟨U,hU,d⟩ := GM.descend_one k
  refine ⟨U,hU,?_⟩
  rintro L _ f hf z rfl
  obtain ⟨y,hy⟩ := d f hf
  refine (H2.mk_eq_one ..).mpr ⟨y,Subtype.ext ?_⟩
  funext g k
  obtain ⟨g,rfl⟩ := f.surj g
  obtain ⟨k,rfl⟩ := f.surj k
  exact f.elem_inj (by rw [elem_delta,hy,hy,hy,b,eval_lift])

section Grow

variable (e : Layer K L') (he : e.kernel ≤ f.kernel)

@[expose] def up : L →+* L' :=
  have := e.charZero
  (f.r.factor f.fin e.r he).base

theorem up_emb (x) : e.emb (f.up e he x) = f.emb x :=
  have := e.charZero
  f.r.emb_of_comp f.fin e.r e.fin _ (f.r.factor_comp ..) x

theorem up_base (x) : f.up e he (f.base x) = e.base x :=
  e.emb.injective (by rw [up_emb,emb_base,emb_base])

theorem up_sq :
    (f.up e he).comp f.base = e.base.comp (RingHom.id _) :=
  RingHom.ext (f.up_base e he)

abbrev grow : f.relBr →* e.relBr :=
  brRes f.gal e.base (RingHom.id _) (f.up e he) (f.up_sq e he)

private theorem up_q (g) :
    f.gal.restrict e.base _ _ (f.up_sq e he) (e.q g) = f.q g := by
  ext x
  apply f.emb.injective
  rw [emb_q, ← up_emb f e he, f.gal.map_restrict,emb_q,up_emb]


private theorem up_lift (z : f.coc) :
    e.lift (zmap _ _ _ _ (brEquivariant f.gal e.base _ _ (f.up_sq e he)) z) =
      f.lift z := by
  apply (gm K).eval2_inj
  funext g h
  rw [eval_lift,eval_lift]
  apply GM.ext
  rw [val_elem,val_elem]
  let r := f.gal.restrict e.base _ _ (f.up_sq e he)
  change e.emb (f.up e he (z.val (r (e.q g)) (r (e.q h)))) = _
  unfold r
  rw [up_emb,up_q,up_q]

theorem inflate_grow (x) :
    e.inflate (f.grow e he x) = f.inflate x := by
  obtain ⟨z,rfl⟩ := H2.mk_surjective _ x
  rw [grow,brRes_mk,inflate_mk,inflate_mk,up_lift]

theorem zero_grow (x) (h : f.inflate x = 0) :
    ∃ U ∈ 𝓝 (1 : AbsGal K), ∀ {E : Type} [Field E] (e : Layer K E),
      (e.kernel : Set (AbsGal K)) ⊆ U → ∀ he, f.grow e he x = 1 := by
  obtain ⟨z,rfl⟩ := H2.mk_surjective _ x
  rw [inflate_mk] at h
  obtain ⟨U,hU,u⟩ := vanish (f.d_lift z) h
  refine ⟨U,hU,?_⟩
  intro E _ e k he
  rw [grow,brRes_mk]
  exact u e k _ (f.up_lift e he z)

end Grow

theorem map_inflate [CharZero K']
    (e : Layer K' L') (i : ClosureHom K K') (j : L →+* L')
    (sq : j.comp f.base = e.base.comp i.base)
    (emb : ∀ x, e.emb (j x) = i.bar (f.emb x))
    (x) :
    GC.Br.map i (f.inflate x) =
      e.inflate (brRes f.gal e.base i.base j sq x) := by
  let r := f.gal.restrict e.base _ _ sq
  have q (g) : r (e.q g) = f.q (i.galMap g) := by
    ext y
    unfold r
    apply f.emb.injective
    apply i.bar.injective
    rw [← emb, f.gal.map_restrict,emb_q,emb,emb_q,i.bar_galMap]
  obtain ⟨z,rfl⟩ := H2.mk_surjective _ x
  rw [inflate_mk, brRes_mk, inflate_mk, GC.Br.map, AddMonoidHom.comp_apply]
  let φ := (gm K).restrict i.galMap
  rw [GMod.resH,φ.h_cls (f.d_lift z), GMod.Hom.H,Cx.Hom.h_cls _ (φ.cycle (f.d_lift z))]
  refine congrArg _ ((gm K').eval2_inj ?_)
  funext g h
  unfold φ
  rw [GMod.eval2_map,GMod.eval2_restrict,eval_lift,eval_lift]
  apply GM.ext
  rw [GM.val_push,val_elem,val_elem]
  change _ = e.emb (j (z.val (r (e.q g)) (r (e.q h))))
  rw [emb,q,q]

end Layer

end OAI.GroupTheory.Langlands.GC

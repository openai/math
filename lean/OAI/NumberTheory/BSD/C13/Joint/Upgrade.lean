module
public import OAI.NumberTheory.BSD.C13.Joint.Geometry
public import OAI.NumberTheory.BSD.C06.Decor.WidthGrid
public import OAI.NumberTheory.BSD.C12.BLex.Prod

/-!
# Arithmetic upgrade on a comb

We have a generic module. On each positive diagonal marker choice
we have an arithmetic tooth, exact as λ-module. At λ-width zero
we have a common arithmetic spine in the markers, good at the
positive diagonal.

Upgrade to a global arithmetic module, respecting all teeth of the
comb simultaneously.
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C13.Joint.Rack
open AG AC

variable {X : Case} {d : ℕ} {A : AC}

/-- Transfer principle for exactness of teeth sequences. -/
def Transfer (X : Case) (A : AC) : Prop :=
  ∀ (H K L : BLex (toothChart X) A), H.Exact → K.Exact → L.Exact →
    ∀ (f : H.Hom K) (g : K.Hom L),
      (∀ T, GoodWidthIn {lam X} T → (f.gen.eval T).Short (g.gen.eval T)) →
      (∀ T, GoodWidthIn {lam X} T →
        (H.eval T).mass + (L.eval T).mass = (K.eval T).mass) →
      Function.Surjective (g.eval 0).obj →
      ∀ T, GoodWidthIn {lam X} T → (f.eval T).obj.Short (g.eval T).obj


section

variable {F : LexMod (combChart X d) A.G}

/-- Compatibility at the spine. -/
def Rooted (H : Tooth X d → BLex (toothChart X) A)
    (r : Rack F (fun a => (H a).gen))
    (L : BLex (spineChart X d) A)
    (e : ∀ a, (H a).eval 0 ≅ᵦ L.eval a.wt) : Prop :=
  ∀ (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)),
    Sq (e a).fiber.hom (e b).fiber.hom ((r.bar a b hs).eval 0) (L.gen.act _ _ s)

/-- Problem of comb upgrade. -/
structure Upgrade (H : Tooth X d → BLex (toothChart X) A)
    (r : Rack F (fun a => (H a).gen)) where
  exact (a) : (H a).Exact
  lines : (toothChart X).X.HasLines
  acyclic (W) : W ∈ grid X d → F.IsAcyclic W
  proportional (T) : GoodWidthIn {lam X} T →
    ∃ m, ∀ a, ((H a).eval T).mass = m * a.vol
  spine : BLex (spineChart X d) A
  spineAcyclic (a : Tooth X d) : spine.IsAcyclic a.wt
  e (a) : (H a).eval 0 ≅ᵦ spine.eval a.wt
  rooted : r.Rooted H spine e

end

namespace Upgrade

section

variable {C : Stage} {U V U' V' : C.Obj}

theorem col_sq {e : U ≅ₒ U'} {e' : V ≅ₒ V'}
    {f g : U ⟶ₒ V} {f' g' : U' ⟶ₒ V'}
    (hf : Sq e.hom e'.hom f f') (hg : Sq e.hom e'.hom g g') :
    Sq e.hom (e'.prod e').hom (f.prod g) (f'.prod g') :=
  .of_apply fun x => Prod.ext (hf.w_apply x) (hg.w_apply x)

theorem row_sq {e : U ≅ₒ U'} {e' : V ≅ₒ V'}
    {f g : U ⟶ₒ V} {f' g' : U' ⟶ₒ V'}
    (hf : Sq e.hom e'.hom f f') (hg : Sq e.hom e'.hom g g') :
    Sq (e.prod e).hom e'.hom (f.desc g) (f'.desc g') := by
  apply Sq.of_apply
  rintro ⟨x,y⟩
  change e'.hom (f x + g y) = f' (e.hom x) + g' (e.hom y)
  rw [map_add, hf.w_apply, hg.w_apply]

end

section

variable {U V U' V' : A.G.Obj}
variable {f : U ⟶ₒ V} {f' : U' ⟶ₒ V'}
variable {L : A.Form U} {M : A.Form V} {L' : A.Form U'} {M' : A.Form V'}
variable {e : U ≅ₒ U'} {e' : V ≅ₒ V'}
variable (hl : L.transport e = L') (hm : M.transport e' = M')
variable (sq : Sq e.hom e'.hom f f')

include hl hm sq in
theorem integral_of_sq (h : L'.Integral M' f') : L.Integral M f := by
  subst L'; subst M'
  have w : e'.symm.hom ∘ₒ f' ∘ₒ e.hom = f := by
    rw [← sq.w, ← Obj.Hom.assoc]
    simp
  rw [← w]
  exact (M.integral_transport_symm e').comp (h.comp (L.integral_transport e))

include hl hm sq in
theorem embeds_of_sq (h : L'.Embeds M' f') : L.Embeds M f := by
  subst L'; subst M'
  have w : e'.symm.hom ∘ₒ f' ∘ₒ e.hom = f := by
    rw [← sq.w, ← Obj.Hom.assoc]
    simp
  rw [← w]
  exact (M.embeds_transport_symm e').comp (h.comp (L.embeds_transport e))

end

variable {F : LexMod (combChart X d) A.G}
variable {H : Tooth X d → BLex (toothChart X) A}
variable {r : Rack F (fun a => (H a).gen)}
variable (u : Upgrade H r)


include u in
/-- Marker operators lift integrally on all teeth. -/
theorem integral_bar (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (H a).Integral (H b) (r.bar a b hs) :=
  (BLex.integral_iff_eval u.lines (u.exact a) 0).mpr
    (integral_sq (u.e a) (u.e b) (u.rooted a b hs) (u.spine.act _ _ s).integral)

def bar (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (H a).Hom (H b) :=
  (u.integral_bar a b hs).lift

theorem over_sq (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    Sq (u.e a).obj.hom (u.e b).obj.hom ((u.bar a b hs).over.eval 0)
      (u.spine.over.act a.wt b.wt s) := by
  have h : (u.e b).hom ∘ᵦ (u.bar a b hs).eval 0 =
      u.spine.act a.wt b.wt s ∘ᵦ (u.e a).hom :=
    Bundle.Hom.ext_fiber (u.rooted a b hs).w
  exact ⟨congrArg Bundle.Hom.obj h⟩

variable [MarkAPI]

section Bump

variable (a : Tooth X d) (i : Fin d)

theorem zmem :
    markZ X.E (y X i)^2 ∈ marks X.E ((a.bump i).wt - a.wt) := by
  rw [a.wt_bump, add_sub_cancel_left]
  exact pow_mem_sections (markZ_mem ..) 2

theorem xmem :
    markX X.E (y X i) ∈ marks X.E ((a.bump i).wt - a.wt) := by
  rw [a.wt_bump, add_sub_cancel_left]
  exact markX_mem ..

theorem neg_mem :
    -markX X.E (y X i) ∈ marks X.E ((a.bump i).wt - a.wt) :=
  Submodule.neg_mem _ (xmem a i)

def col :
    (H a).Hom ((H (a.bump i)).prod (H (a.bump i))) :=
  (u.bar _ _ (zmem a i)).prod (u.bar _ _ (xmem a i))

def row :
    ((H (a.bump i)).prod (H (a.bump i))).Hom (H ((a.bump i).bump i)) :=
  (u.bar _ _ (neg_mem (a.bump i) i)).comp (BLex.fst _ _) +
  (u.bar _ _ (zmem (a.bump i) i)).comp (BLex.snd _ _)

variable {a}

theorem across_col {T W} (p : Notch a T W) :
    Sq (r.iso p).hom ((r.iso (p.step_y i)).prod (r.iso (p.step_y i))).hom
      (F.stepCol W (y X i)) ((u.col a i).gen.eval T) :=
  col_sq (r.across p (p.step_y i) (zmem a i))
    (r.across p (p.step_y i) (xmem a i))

theorem across_row {T W} (p : Notch a T W) :
    Sq ((r.iso (p.step_y i)).prod (r.iso (p.step_y i))).hom
      (r.iso ((p.step_y i).step_y i)).hom
      (F.stepRow W (y X i)) ((u.row a i).gen.eval T) :=
  row_sq (r.across _ _ (neg_mem _ _)) (r.across _ _ (zmem _ _))

variable (a)
variable [EncodeAPI] [stage.GradeAPI]

theorem row_surj : Function.Surjective ((u.row a i).over.eval 0) := by
  let b := a.bump i
  let c := b.bump i
  let z := markZ X.E (y X i)^2
  let x := -markX X.E (y X i)
  have s : Sq ((u.e b).obj.prod (u.e b).obj).hom (u.e c).obj.hom
      ((u.row a i).over.eval 0)
      ((u.spine.over.act b.wt c.wt x).desc (u.spine.over.act b.wt c.wt z)) :=
    row_sq (u.over_sq _ _ (neg_mem b i)) (u.over_sq _ _ (zmem b i))
  apply s.flip.hinv.surj
  rw [Tooth.wt_bump b i, Tooth.wt_bump a i]
  exact (u.spine.over.short_step (u.spineAcyclic a) (y_mem X i)).surjective

theorem y_short (tr : Transfer X A)
    {T} (hT : GoodWidthIn {lam X} T) :
    ((u.col a i).eval T).obj.Short ((u.row a i).eval T).obj := by
  refine tr _ _ _ (u.exact _) ((u.exact _).prod (u.exact _)) (u.exact _)
    _ _ ?_ ?_ (u.row_surj a i) _ hT
  · intro U hU
    have p := a.atWidth hU
    exact (u.across_col i p).flip.short (u.across_row i p).flip
      (F.short_step (u.acyclic _ p.mem) ((parts_v X d).left (y_mem X i)))
  · intro U hU
    change _ = ((H _).eval U ×ᵦ (H _).eval U).mass
    obtain ⟨m,hm⟩ := u.proportional U hU
    simp only [Bundle.mass_prod, hm]
    rw [← mul_add, Tooth.vol_bump, two_mul, mul_add]

theorem col_embeds (tr : Transfer X A)
    {T} (hT : GoodWidthIn {lam X} T) :
    let M := ((H (a.bump i)).eval T).form
    ((H a).eval T).form.Embeds (M.prod M) ((u.col a i).gen.eval T) := by
  dsimp only
  rw [← Bundle.prod_form]
  obtain ⟨s,_,g⟩ := (Bundle.Hom.short_iff ..).mp (u.y_short _ _ tr hT)
  exact ⟨(Bundle.Hom.form_strict_iff _).mpr s, g.injective⟩

end Bump

/-! ## Grid form -/

variable {a : Tooth X d} {T W : Width}

/-- Proposed form on the grid. -/
def Respects (x : ∀ W ∈ grid X d, A.Form (F.eval W)) (_u : Upgrade H r) : Prop :=
  ∀ {a T W} (p : Notch a T W),
    (x W p.mem).transport (r.iso p) = ((H a).eval T).form

omit [MarkAPI] in
theorem exists_respects : ∃ x, Respects x u := by
  obtain ⟨x,hx⟩ := grid.descend (D := fun W => A.Form (F.eval W))
    (fun {a T _} p => ((H a).eval T).form.transport (r.iso p).symm)
  refine ⟨x,fun p => ?_⟩
  rw [hx p, Form.transport_symm_transport]

namespace Respects

variable {u} {x} (hx : Respects x u)
include hx

omit [MarkAPI] in
theorem mass (p : Notch a T W) : (x W p.mem).mass = ((H a).eval T).mass := by
  rw [← Bundle.form_mass, ← hx p, Form.mass_transport]

omit [MarkAPI] in
theorem prod (p : Notch a T W) :
    ((x W p.mem).prod (x W p.mem)).transport ((r.iso p).prod (r.iso p)) =
      ((H a).eval T).form.prod ((H a).eval T).form := by
  rw [Form.transport_prod, hx p]

theorem integral_act [EncodeAPI] [stage.GradeAPI]
    (U V) (h : U ∈ grid X d) (g : V ∈ grid X d) (s) (hs : s ∈ marks X.E (V-U)) :
    (x U h).Integral (x V g) (F.act U V s) := by
  refine grid.induction (fun U V h g s => (x U h).Integral (x V g) (F.act U V s))
    ?_ ?_ ?_ ?_ h g hs
  · intro U V h g s t ps pt
    rw [F.act_add]
    exact ps.add pt
  · intro U W V h m g s t hs ht ps pt
    have val := (grid.isGrid X d).valid
    rw [mul_comm, F.act_mul (val h) (val m) (val g) ht hs]
    exact pt.comp ps
  · intro a T U W V p q s hs
    exact integral_of_sq (hx p) (hx q) (r.tooth p q hs)
      ((H a).act _ _ s).formIntegral
  · intro a b T W V p q s hs
    exact integral_of_sq (hx p) (hx q) (r.across p q hs)
      ((u.bar a b hs).eval T).formIntegral

theorem embeds_col [EncodeAPI] [stage.GradeAPI] [DecorGridAPI]
    (tr : Transfer X A)
    (W) (hW : W ∈ grid X d) (j) (hj : j ∈ vScope X d) :
    let M := x _ ((grid.isGrid X d).step hW hj)
    (x W hW).Embeds (M.prod M) (F.stepCol W j) := by
  obtain ⟨a,T,p⟩ := hW
  rcases ((parts_v X d).mem _).mp hj with hy | hl
  · obtain ⟨i,rfl⟩ := (mem_yScope X).mp hy
    exact embeds_of_sq (hx p) (hx.prod (p.step_y i))
      (u.across_col i p) (u.col_embeds _ _ tr p.ok)
  · obtain rfl := Finset.mem_singleton.mp hl
    refine embeds_of_sq (hx p) (hx.prod p.step_lam) ?_
      ((H a).form.embeds_stepCol p.ok hl)
    refine col_sq (r.tooth p p.step_lam ?_) (r.tooth p p.step_lam ?_)
    · rw [add_sub_cancel_left]
      exact pow_mem_sections (markZ_mem ..) 2
    · rw [add_sub_cancel_left]
      exact markX_mem ..

omit [MarkAPI] in
theorem mass_step [DecorGridAPI] (W) (hW : W ∈ grid X d) (j) (hj : j ∈ vScope X d) :
    let g := grid.isGrid X d
    (x W hW).mass + (x _ (g.step (g.step hW hj) hj)).mass =
      2 * (x _ (g.step hW hj)).mass := by
  obtain ⟨a,T,p⟩ := hW
  dsimp only
  rw [hx.mass p]
  rcases ((parts_v X d).mem _).mp hj with hy | hl
  · obtain ⟨i,rfl⟩ := (mem_yScope X).mp hy
    obtain ⟨m,hm⟩ := u.proportional T p.ok
    rw [hx.mass (p.step_y i), hx.mass ((p.step_y i).step_y i)]
    rw [hm, hm, hm, ← mul_add, Tooth.vol_bump, mul_left_comm]
  · obtain rfl := Finset.mem_singleton.mp hl
    rw [hx.mass p.step_lam, hx.mass p.step_lam.step_lam]
    simp only [← Bundle.form_mass]
    exact (H a).form.mass_step p.ok hl (((H a).form_acyclic _).mpr (u.exact a _))

end Respects

variable [EncodeAPI] [stage.GradeAPI] [DecorGridAPI]
variable [stage.PDDAPI] [LexSiteAPI]

include u in
/-- Upgrade a module from its teeth. -/
theorem exists_sound (tr : Transfer X A) :
    ∃ m : BLex.Form A F, r.Sound m.toBLex H := by
  obtain ⟨x,hx⟩ := u.exists_respects
  have g := grid.isGrid X d
  obtain ⟨m,hm⟩ := BLex.Form.exists_of_grid F g x hx.integral_act
    (fun W hW i hi => (hx.embeds_col tr W hW i hi).strict)
  refine ⟨m, ?_, u.exact, ?_⟩
  · refine fun h => grid.good m.toBLex.over ((m.acyclic_grid_mass g).mpr ⟨u.acyclic, ?_⟩) h
    intro W hW i hi
    rw [hm _ hW, hm _ (g.step hW hi), hm _ (g.step (g.step hW hi) hi)]
    exact hx.mass_step W hW i hi
  · intro a T W p
    change (m.eval W).bundle.form.transport (r.iso p) = _
    rw [Form.bundle_form, hm _ p.mem]
    exact hx p

end Upgrade
end OAI.NumberTheory.BSD.C13.Joint.Rack

module

public import OAI.NumberTheory.BSD.C11.C.Lift.TL.Shears
public import OAI.NumberTheory.BSD.C11.Script.QWindows
public import OAI.NumberTheory.BSD.C12.Amp.Rank
import OAI.NumberTheory.BSD.C12.Amp.Subquot
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.C09.Chart.PiWindow

/-!
# Extending the window structure

The heart of transverse lifting. Suppose we know localized arrows
shearable on the chosen line for each basis. Then we can put a window
on every evaluation, independently of basis, with the `LocalShears`
property, hence get a valid rep. Also any valid rep starting on such a
line has that same property.

Proof: the property of being `Admissible` for a window. A closure under
subobjects with saturated inclusion and quotients with strict projection,
starting at assemblies of copies. No basis dependence! Verify localized
shear descent separately for each basis. Crucially every evaluated
subbundle of an admissible window is a regular cut; one basis suffices
to establish this. Hence can put the subobject/quotient window as
required. Now get all bundles because the chosen line generates by
subquotients of copies.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.TL

open ShaFiniteness Stage Obj QChart Function Filter Lift
open AG

set_option autoImplicit false

variable {S : LexChart} {G : Stage} [G.Full] {P : Palette G}
    {F : LexMod S G} {ι : Type} [Fintype ι]
    (D : QChart (ι × Fin 2) P) (B : S.Obj) (b : D.Win (F.obj B))

/-- On copies use a resolution of the identity by integral actual-arrow factors. -/
def Span (U : S.Obj) (u : D.Win (F.obj U)) : Prop :=
  ∃ (I : Type) (_ : Fintype I)
    (p : I → (U.vb ⟶ᵥ B.vb)) (i : I → (B.vb ⟶ᵥ U.vb)),
    (∀ j, D.win.Integral u.expr b.expr (F.map U B (p j))) ∧
    (∀ j, D.win.Integral b.expr u.expr (F.map B U (i j))) ∧
    ∀ x, ∑ j, F.map B U (i j) (F.map U B (p j) x) = x

inductive Admissible : ∀ U : S.Obj, D.Win (F.obj U) → Prop
  | span {U u} (h : Span D B b U u) : Admissible U u
  | sub {U u} (h : Admissible U u) (V v)
      {i : V.vb ⟶ᵥ U.vb} (hi : i.Inj)
      (hs : ∀ z, (D.win.probe z).SatMono v.expr u.expr (F.map V U i)) :
      Admissible V v
  | quot {U u} (h : Admissible U u) (V v)
      {p : U.vb ⟶ᵥ V.vb} (hp : p.Surj)
      (hs : ∀ z, (D.win.probe z).StrictEpi u.expr v.expr (F.map U V p)) :
      Admissible V v

variable (Δ : Submodule ℝ (QHerm (ι × Fin 2))) (L : F.Loc)

def Local {U V} (u : D.Win (F.obj U)) (v : D.Win (F.obj V)) : Prop :=
  ∀ᶠ f in L.arrows U V, D.win.Shears Δ u.expr v.expr f

@[expose] public def Seed : Prop :=
  ∀ᶠ f in L.arrows B B, D.win.Shearable Δ b.expr b.expr f

variable {D B b Δ L}
    {U V : S.Obj} {u : D.Win (F.obj U)} {v : D.Win (F.obj V)}

lemma Seed.span (h : Seed D B b Δ L) (hu : Span D B b U u) (hv : Span D B b V v) :
    Local D Δ L u v := by
  obtain ⟨I,_,p,i,hp,_,hU⟩ := hu
  obtain ⟨J,_,q,k,_,hk,hV⟩ := hv
  have entry (a j) :=
    (L.pre B U V (i a)).eventually ((L.post B V B (q j)).eventually h)
  refine (eventually_all.mpr (fun a => eventually_all.mpr (entry a))).mono (fun f hf => ?_)
  have sm := shearable_sum Finset.univ _ fun a _ => shearable_sum Finset.univ _ fun j _ =>
    (hk j).shearable.comp ((hf a j).comp (hp a).shearable)
  convert sm.shears using 1
  ext x
  simp only [Hom.sum_apply, Obj.Hom.comp_apply, hV]
  rw [← map_sum,hU]

lemma Seed.on_admissible (h : Seed D B b Δ L)
    (hu : Admissible D B b U u) (hv : Admissible D B b V v) :
    Local D Δ L u v := by
  induction hu with
  | @span U u hU =>
    induction hv with
    | span hV => exact h.span hU hV
    | @sub V v _ W w i _ hs ih =>
      exact ((L.post U W V i).eventually ih).mono fun _ hf =>
        hf.restrict (fun _ => Chart.satMono_id ..) hs rfl
    | @quot V v _ W w p hp hs ih =>
      refine (L.lift_arrow V (W := W) hp ih).mono ?_
      rintro _ ⟨f,hf,rfl⟩
      exact hf.quotient (fun _ => Chart.strictEpi_id ..) hs rfl
  | @sub U u _ W w i hi hs ih =>
    refine (L.extend_arrow U (U := W) hi ih).mono ?_
    rintro _ ⟨f,hf,rfl⟩
    exact hf.restrict hs (fun _ => Chart.satMono_id ..) rfl
  | @quot U u _ W w p _ hs ih =>
    exact ((L.pre U W V p).eventually ih).mono fun _ hf =>
      hf.quotient hs (fun _ => Chart.strictEpi_id ..) rfl

/-! Subobjects and quotients: the regularity needed to make their
windows is automatic by taking a local splitting. -/

lemma Admissible.exists_sub (hu : Admissible D B b U u)
    (h : Seed D B b Δ L) (V : S.Obj)
    {i : V.vb ⟶ᵥ U.vb} (hi : i.Inj) :
    ∃ v, Admissible D B b V v := by
  obtain ⟨f,hf,e⟩ := L.event_id (L.extend_arrow U (U := V) hi
    ((L.post U V U i).eventually (h.on_admissible hu hu)))
  have surj : Surjective f := fun x => ⟨_, DFunLike.congr_fun e x⟩
  have hh := (hf.pole.1.probe 0).reg_range
  rw [Hom.range, Hom.comp_map, Hom.map_top f, Hom.range_eq_top.mpr surj] at hh
  refine ⟨u.mono _ (loc_inj L V U hi) hh, .sub hu _ _ hi ?_⟩
  intro z
  rw [probe_win]
  exact Chart.satMono_mono ..

lemma Admissible.exists_quot (hu : Admissible D B b U u)
    (h : Seed D B b Δ L) (V : S.Obj)
    {p : U.vb ⟶ᵥ V.vb} (hp : p.Surj) :
    ∃ v, Admissible D B b V v := by
  obtain ⟨f,hf,e⟩ := L.event_id (L.lift_arrow U (W := V) hp
    ((L.pre U V U p).eventually (h.on_admissible hu hu)))
  have inj : Injective f := LeftInverse.injective (g := F.map U V p) (DFunLike.congr_fun e)
  have hh := (hf.pole.1.probe 0).reg_ker
  rw [Hom.ker, Hom.comp_comap, Hom.comap_bot f, Hom.ker_eq_bot.mpr inj] at hh
  refine ⟨u.epi _ (loc_surj L U V hp) hh, .quot hu _ _ hp ?_⟩
  intro z
  rw [probe_win]
  exact Chart.strictEpi_epi ..

section Copies

variable (B) (I : Type) [Fintype I] [DecidableEq I]

abbrev copiesObj : S.Obj := .ofVB (VB.pi (fun _ : I => B.vb))

-- As pi_inv_single, C06/Decor/Coat
omit [G.Full] in
private lemma pi_single (F : LexMod S G) (i : I) :
    (F.piObjIso (fun _ : I => B)).symm.hom.comp (single _ i) =
      F.map B (copiesObj B I) (VB.single (fun _ => B.vb) i) := by
  ext x
  apply (F.piObjIso (fun _ : I => B)).injective
  rw [Obj.Hom.comp_apply,Iso.hom_apply,Iso.apply_symm_apply]
  funext j
  rw [F.piObjIso_apply, ← F.map_comp_apply]
  by_cases h : j = i
  · subst j; rw [VB.proj_single, F.map_id]; simp
  · rw [VB.proj_single_of_ne _ h,F.map_zero]; simp [h]

variable (D b)
local notation "q" => VB.proj (fun _ : I => B.vb)
local notation "j" => VB.single (fun _ : I => B.vb)

lemma adm_copies (v : D.Win (F.obj (copiesObj B I)))
    (hp : ∀ i, D.win.Integral v.expr b.expr (F.map (copiesObj B I) B (q i)))
    (hi : ∀ i, D.win.Integral b.expr v.expr (F.map B (copiesObj B I) (j i))) :
    Admissible D B b _ v :=
  .span ⟨I, inferInstance, _, _, hp, hi, F.piObj_expand (fun _ => B)⟩

lemma exists_copies : ∃ v, Admissible D B b (copiesObj B I) v := by
  have : Nonempty P.Expr := ⟨b.x⟩
  let e := F.piObjIso (fun _ : I => B)
  let v := (Palette.Window.pi (fun _ : I => b)).transport e
  have hv z : (D.win.probe z).IsPi v.expr (fun _ => b.expr) e := by
    rw [probe_win]
    exact (Chart.isPi_windowPi _ _ _).trans (Chart.isom_transport _ _ _ e)
  refine ⟨v, adm_copies _ _ _ _ _ (fun i z => (hv z).eval i) (fun i z => ?_)⟩
  rw [← pi_single]
  exact (hv z).single i

end Copies

lemma adm_self : Admissible D B b B b :=
  have hi (_ : Unit) : D.win.Integral b.expr b.expr (F.map B B B.vb.id) := by
    rw [F.map_id]; exact fun _ => Chart.integral_id ..
  .span ⟨Unit,inferInstance,fun _ => _,fun _ => _,hi,hi,by simp⟩

public abbrev objLine (S : LexChart) (M : Line S.X) : S.Obj :=
  .ofVB M.vb

variable (D) (hs : S.X.HasLines) (M : Line S.X)
include hs

lemma Seed.exists_admissible {w : D.Win (F.sec M)}
    (h : Seed D (objLine S M) w Δ L) (V : S.Obj) :
    ∃ v, Admissible D (objLine S M) w V v := by
  obtain ⟨W,I,_,_,i,p,hi,hp⟩ := hs.subquot V.vb M
  obtain ⟨_,ha⟩ := exists_copies D _ w I
  obtain ⟨_,ha⟩ := ha.exists_sub h (.ofVB W) hi
  exact ha.exists_quot h V hp

lemma adm_valid {A : F.Rep D.domain} (h : A.QValid D.win) (V : S.Obj) :
    Admissible D (objLine S M) (A.sec M) V (A.obj V) := by
  obtain ⟨W,I,_,_,i,p,hi,hp⟩ := hs.subquot V.vb M
  let B := objLine S M
  let T := copiesObj B I
  have a := adm_copies D B (A.obj B) I (A.obj T)
    (fun _ => h.integral _ _ _) (fun _ => h.integral _ _ _)
  exact (a.sub (.ofVB W) (A.on W) hi (fun z => (h z).satMono _ _ hi)).quot
    _ _ hp fun z => (h z).strictEpi _ _ hp

variable (loc : Basis → F.Loc)

public lemma local_valid (A : F.Rep D.domain) (h : A.QValid D.win)
    (hl : ∀ b, Seed D (objLine S M) (A.sec M) (diagSpan ι b.rows) (loc b)) :
    LocalShears D.win A loc :=
  fun b U V => (hl b).on_admissible (adm_valid D hs M h U) (adm_valid D hs M h V)

public lemma lift_valid (w : D.Win (F.sec M))
    (hl : ∀ b, Seed D (objLine S M) w (diagSpan ι b.rows) (loc b)) :
    ∃ A : F.Rep D.domain, A.QValid D.win ∧ A.sec M = w := by
  classical
  choose r hr using Seed.exists_admissible D hs M (hl default)
  let B := objLine S M
  let A : F.Rep D.domain := ⟨update r B w⟩
  have e : A.obj B = w := update_self B w r
  have a (V) : Admissible D B w V (A.obj V) := by
    by_cases h : V = B
    · subst V; rw [e]; exact adm_self
    · rw [show A.obj V = r V from update_of_ne h w r]; exact hr V
  have s : LocalShears D.win A loc := fun b U V => (hl b).on_admissible (a U) (a V)
  exact ⟨A,s.valid,e⟩

end OAI.NumberTheory.BSD.C11.TL

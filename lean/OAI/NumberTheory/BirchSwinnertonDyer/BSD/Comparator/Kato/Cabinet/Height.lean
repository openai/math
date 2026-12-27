module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Sequence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Forms
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Algebra.Category.Grp.EnoughInjectives

/-!
# Skyscraper acyclicity; binding the two-step resolution; main result
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory Filter Common Simplex
open BSDSpec.Kato (Γ Shelf)
open Nat (Primes)

variable {p q : Primes} {R : Type} [CommRing R] {M N : CRep R Γ} {n : ℕ}

open Limits

variable {X Y : Site p}

section
variable (F : Point p)

abbrev sky : AddCommGrpCat.{0} ⥤ AbSite p := F.skyscraperSheafFunctor

lemma sky_inj (A) [Injective A] : Injective ((sky F).obj A) :=
  F.skyscraperSheafAdjunction.map_injective A inferInstance

open AddCommGrpCat

lemma prod_bij {T : Type} (A : AddCommGrpCat.{0}) :
    Function.Bijective (fun s (i : T) => (Pi.π (fun _ => A) i) s) := by
  constructor
  · intro s t h
    obtain ⟨a,rfl⟩ := (uliftZMultiplesAddEquiv _).surjective s
    obtain ⟨b,rfl⟩ := (uliftZMultiplesAddEquiv _).surjective t
    apply congrArg
    exact Pi.hom_ext _ _ (fun i => (uliftZMultiplesAddEquiv _).injective (congrFun h i))
  · intro t
    choose a ha using fun i => (uliftZMultiplesAddEquiv A).surjective (t i)
    refine ⟨uliftZMultiplesAddEquiv _ (Pi.lift a),funext fun i => ?_⟩
    change uliftZMultiplesAddEquiv _ (Pi.lift a ≫ Pi.π _ i) = _
    rw [Pi.lift_comp_π,ha]

variable {A B' : AddCommGrpCat.{0}}

def glass : Sec ((sky F).obj A) X ≃+ (F.fiber.obj X → A) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun s i => (Pi.π (fun _ => A) i) s)
      (fun _ _ => funext fun i => map_add (Pi.π (fun _ => A) i).hom _ _))
    (prod_bij A)

lemma glass_map (f : A ⟶ B') (s : Sec ((sky F).obj A) X) (x) :
    glass F (applyAt ((sky F).map f) s) x = f (glass F s x) :=
  ConcreteCategory.congr_hom (Pi.map_π (fun _ => f) x) s

lemma glass_res (i : Y ⟶ X) (s : Sec ((sky F).obj A) X) (y) :
    glass F (restrictTo i s) y = glass F s (F.fiber.map i y) :=
  ConcreteCategory.congr_hom (Pi.lift_comp_π (fun y => Pi.π (fun _ => A) (F.fiber.map i y)) y) s

lemma surj_sky (f : A ⟶ B') [Epi f] :
    Function.Surjective (applyAt (X := X) ((sky F).map f)) := by
  intro s
  choose a ha using fun x => (epi_iff_surjective f).mp inferInstance (glass F s x)
  refine ⟨(glass F).symm a,(glass F).injective (funext fun x => ?_)⟩
  rw [glass_map, AddEquiv.apply_symm_apply, ha]

lemma sky_empty (n) (A : AddCommGrpCat.{0}) : EmptyAt ((sky F).obj A) (n+1) := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    let f := Injective.ι A
    let S := (ShortComplex.cokernelSequence f).map (sky F)
    have e : S.ShortExact := {
      exact := (ShortComplex.cokernelSequence_exact f).map_of_mono_of_preservesKernel (sky F)
        (show Mono f from inferInstance) inferInstance
      mono_f := show Mono ((sky F).map f) from inferInstance
      epi_g := epi_of_surj ((sky F).map (cokernel.π f)) (fun _ => surj_sky F _)
    }
    have q : Quiet S.X₂ := by
      have := sky_inj F (Injective.under A)
      exact quiet_injective ((sky F).obj (Injective.under A))
    change EmptyAt S.X₁ _
    refine empty_of_zero fun x => ?_
    cases n with
    | zero =>
      obtain ⟨a,rfl⟩ := boundary_surj e q x
      exact (boundary_zero e _).mpr (surj_sky F (cokernel.π f) a)
    | succ n =>
      obtain ⟨a,rfl⟩ := shift_surj e (q _) x
      have z : EmptyAt S.X₃ (n+1) := ih n (by omega) (cokernel f)
      rw [z.elim a 0,map_zero]

lemma sky_quiet (A) : Quiet ((sky F).obj A) := fun _ => sky_empty ..

end

/-- Projection onto equivariant functions by using the first vertex. -/
def angle (s : P X → Col M n) (x : P X) : Col M n where
  toFun v := spin M (v 0)⁻¹ (s (v 0 • x)) v
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro v₀
    have c : Continuous (fun v : Fin (n+1) → Γ => spin M (v 0)⁻¹ (s (v₀ 0 • x)) v) :=
      ((spin_cont _).comp (continuous_apply 0).inv).eval continuous_id
    have d : Continuous (fun v : Fin (n+1) → Γ => (v₀ 0)⁻¹ * v 0) := by fun_prop
    apply c.continuousAt.congr
    filter_upwards [(d.tendsto v₀) ((orbit_open x).mem_nhds (by simp))] with v hv
    change ((v₀ 0)⁻¹ * v 0) • x = x at hv
    rw [mul_smul, inv_smul_eq_iff] at hv
    rw [hv]

def tilt : (P X → Col M n) →+ Pad M n X :=
  .mk' (fun s => ⟨angle s, by
    intro g x
    change P X at x
    ext v
    change angle s (g • x) v = _
    rw [spin_apply]
    change spin M _ _ v = M.ρ g (spin M (v 0 * g)⁻¹ (s ((v 0 * g) • x)) _)
    rw [← spin_apply, ← spin_mul,mul_inv_rev,mul_inv_cancel_left,mul_smul]⟩) (by
      intro s t; apply atPad_ext; intro x; ext v
      exact DFunLike.congr_fun (map_add (spin M (v 0)⁻¹) (s (v 0 • x)) (t (v 0 • x))) v)

abbrev Stack (p : Primes) (M : CRep R Γ) (n : ℕ) : AbSite p :=
  Shelf.sheaf (shelf_proof p) (spin (n := n) M)

abbrev Tower (p : Primes) (M : CRep R Γ) (n : ℕ) : AbSite p :=
  (sky (generic p)).obj (.of (Col M n))

def byApp {A B' : AbSite p} (k : ∀ X, Sec A X →+ Sec B' X)
    (h : ∀ {X Y} (i : Y ⟶ X) s, k _ (restrictTo i s) = restrictTo i (k _ s)) : A ⟶ B' where
  hom := {
    app := fun _ => AddCommGrpCat.ofHom (k _)
    naturality := fun _ _ i => by ext; exact h i.unop _
  }

def pane : Sec (Tower p M n) X ≃+ (P X → Col M n) :=
  glass (generic p) (A := .of (Col M n)) (X := X)

lemma pane_res (s : Sec (Tower p M n) X) (i : Y ⟶ X) (y) :
    pane (restrictTo i s) y = pane s (pmap i y) :=
  glass_res (generic p) i s y

def outAt : Sec (Stack p M n) X →+ Sec (Tower p M n) X :=
  pane.symm.toAddMonoidHom.comp
    (.mk' (fun s x => atPad x s) (fun _ _ => rfl))

lemma pane_out (s : Sec (Stack p M n) X) :
    pane (outAt s) = fun x => atPad x s :=
  pane.apply_symm_apply _

def outset : Stack p M n ⟶ Tower p M n :=
  byApp (fun _ => outAt) (by
    intro X Y i s
    apply pane.injective
    funext y
    rw [pane_res,pane_out,pane_out]; rfl)

def returnMap : Tower p M n ⟶ Stack p M n :=
  byApp (fun _ => tilt.comp pane.toAddMonoidHom) (by
    intro X Y i s
    refine atPad_ext fun y => ContinuousMap.ext (fun v => ?_)
    change spin M (v 0)⁻¹ (pane (restrictTo i s) (v 0 • y)) v =
      spin M (v 0)⁻¹ (pane s (v 0 • pmap i y)) v
    rw [pane_res,pmap_act])

lemma quiet_stack (p) (M : CRep R Γ) (n) : Quiet (Stack p M n) := by
  refine quiet_of_retract outset returnMap (app_ext fun X s => ?_) (sky_quiet _ _)
  refine atPad_ext fun x => ContinuousMap.ext (fun v => ?_)
  change spin M (v 0)⁻¹ (pane (outAt s) (v 0 • x)) v = _
  rw [pane_out]; beta_reduce
  rw [atPad_act, ← spin_mul, inv_mul_cancel, spin_one]
  rfl

/-! ### Bind the resolution -/

variable (s : Shelf p)

abbrev QuotientSheaf (p : Primes) (M : CRep R Γ) : AbSite p :=
  ⟨preQ p M,preQ_sheaf p M⟩

def insertStack : s.sheaf (act M) ⟶ Stack p M 0 :=
  byApp (fun _ => file) (fun _ _ => rfl)

def nextStack : Stack p M n ⟶ Stack p M (n+1) :=
  byApp (fun _ => up) (fun _ _ => rfl)

def mapStack (u : M ⟶ N) : Stack p M n ⟶ Stack p N n :=
  byApp (fun _ => carry u) (fun _ _ => rfl)

def mapQuotient (u : M ⟶ N) : QuotientSheaf p M ⟶ QuotientSheaf p N :=
  byApp (fun _ => copySheet u) (fun _ _ => rfl)

def endStack [DiscreteTopology M] : Stack p M 1 ⟶ QuotientSheaf p M :=
  byApp (fun _ => post) (fun _ _ => rfl)

def binding (M : CRep R Γ) [DiscreteTopology M] : Spine p where
  E := s.sheaf (act M)
  I := Stack p M 0
  J := Stack p M 1
  Q := QuotientSheaf p M
  f := insertStack s
  d := nextStack
  g := endStack
  fd := app_ext fun _ a => up_file a
  dg := app_ext fun _ a => post_up a
  mono := mono_of_inj _ (fun _ => file_inj)
  exact _ a := exists_file a
  lift _ a h _ hq _ hx := local_up a h hq hx
  epi := epi_of_local _ (fun _ a _ hq _ hx => local_post a hq hx)
  quietI := quiet_stack _ _ _
  quietJ := quiet_stack _ _ _

def changeBinding [DiscreteTopology M] [DiscreteTopology N] (u : M ⟶ N) :
    Spine.Change (binding s M) (binding s N) where
  e := actHom s u
  a := mapStack u
  b := mapStack u
  c := mapQuotient u
  ef := rfl
  ad := app_ext fun _ a => (carry_up u a).symm
  bg := app_ext fun _ a => (copy_post u a).symm

/-! ### Comparison for records -/

variable [DiscreteTopology M]

section
variable (z : Visits p M)

abbrev row := s.row (act M) (jotCocycle z)

lemma row_short : (row s z).ShortExact where
  exact := exact_of_app _ (by
    intro X a h
    obtain ⟨t,ht⟩ := ticket_empty z a (fun x => congrFun (congrArg Subtype.val h) x)
    exact ⟨t,Subtype.ext (funext ht)⟩)
  mono_f := mono_of_inj _ (fun _ _ _ h =>
    Subtype.ext (funext fun x => congrArg Prod.fst (congrFun (congrArg Subtype.val h) x)))
  epi_g := epi_of_local _ (by
    intro X a q hq x hx
    obtain ⟨Y,i,y,hy,e,u,h⟩ := local_up (bookmark z a) (post_bookmark z a) hq hx
    obtain ⟨t,ht⟩ := ticket_exists z (restrictTo i a) u h
    exact ⟨Y,i,y,hy,e,t,Subtype.ext (funext ht)⟩)

def rowMid : (row s z).X₂ ⟶ Stack p M 0 := s.hom (rod z) (spin_rod z)

def rowRight : (row s z).X₃ ⟶ Stack p M 1 :=
  s.hom (tag z) (fun g v => (spin_tag z v g).symm)

def rowOne : Global (row s z).X₃ := ⟨fun _ => 1,fun _ _ => rfl⟩

lemma records_of_names {x : Et s M 1} (h : (binding s M).Names (Slip z) x) :
    s.Records (act M) (jotCocycle z) x := by
  refine ⟨row_short s z, root p, rootTerminal p, ?_⟩
  suffices g : (binding s M).Names (Slip z) (boundary (row_short s z) (rowOne s z))
    from g.unique h
  have := (binding s M).names_sequence (row_short s z)
    (𝟙 _) (rowMid s z) (rowRight s z)
    (app_ext (fun _ a => atPad_ext fun _ => (rod_inl z _).symm))
    (app_ext (fun _ a => atPad_ext fun _ => step_rod z _))
    (app_ext (fun _ a => post_bookmark z a))
    (rowOne s z)
  have e : applyAt (rowRight s z) (rowOne s z) = Slip z := bookmark_slip z
  erw [e,Sheaf.H.map_id_apply] at this
  exact this

end

/-! ### Reading -/

private lemma exists_one : ∃ k : Visits p M →+ Et s M 1,
    ∀ z, (binding s M).Names (Slip z) (k z) :=
  (binding s M).via_names Slip post_slip

private def one : Visits p M →+ Et s M 1 := (exists_one s).choose

private def two : Pairs p M →+ Et s M 2 :=
  (binding s M).top.comp printSheet

private lemma one_spec (z : Visits p M) : (binding s M).Names (Slip z) (one s z) :=
  (exists_one s).choose_spec z

variable [DiscreteTopology N]

private lemma natural_one (f : M ⟶ N) (z : Visits p M) :
    transfer s 1 f (one s z) = one s (Visits.send f z) := by
  have := (one_spec s z).change (changeBinding s f)
  change (binding s N).Names (carry f (Slip z)) (transfer s 1 f _) at this
  rw [slip_carry] at this
  exact this.unique (one_spec ..)

private lemma natural_two (f : M ⟶ N) (z : Pairs p M) :
    transfer s 2 f (two s z) = two s (Pairs.send f z) :=
  ((changeBinding s f).natural (printSheet z)).trans
    (congrArg (binding s N).top (print_copy f z))

variable (R) in
theorem read_proof : Nonempty (Reading R s) :=
  ⟨{
    one := fun M _ _ => { one s with
      map_smul' := fun r z => (natural_one s (r • 𝟙 M) z).symm }
    two := fun M _ _ => { two s with
      map_smul' := fun r z => (natural_two s (r • 𝟙 M) z).symm }
    one_onto := by
      intro M _ _ x
      obtain ⟨u,hu,h⟩ := (binding s M).names_surj x
      obtain ⟨z,rfl⟩ := exists_slip u hu
      exact ⟨z,(one_spec s z).unique h⟩
    two_onto := fun M _ _ => (binding s M).top_surj.comp print_onto
    one_zero := fun z => (one_spec s z).zero.trans (slip_up z)
    two_zero := fun {M} _ _ z =>
      ((binding s M).top_zero (printSheet z)).trans (print_spec z).post_iff
    one_transfer := natural_one s
    two_transfer := natural_two s
    records := fun z => records_of_names s z (one_spec s z)
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

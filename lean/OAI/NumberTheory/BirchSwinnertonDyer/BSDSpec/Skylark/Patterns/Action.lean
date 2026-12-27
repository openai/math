module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Sym
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Sym.SymBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD

namespace BSDSpec.Skylark.Patterns

variable {S : Type} [SemilatticeInf S]

namespace Pattern

variable (e : S ≃o S) (U V : Pattern S)

omit [SemilatticeInf S] in
theorem finite_support : U.support.Finite := (List.finite_toSet U.tests).image _

theorem rename_congr {e e' : S ≃o S} (h : Set.EqOn e e' U.support) :
    rename e U = rename e' U := by
  have he : U.tests.map (Test.rename e) = U.tests.map (Test.rename e') := by
    apply List.map_congr_left
    intro t ht
    unfold Test.rename
    rw [h (show t.reader ∈ U.support from ⟨t,ht,rfl⟩)]
  simp [rename,he]

theorem rename_refl : rename (OrderIso.refl S) U = U := by
  have he : Test.rename (a := U.code) (OrderIso.refl S) = id := rfl
  simp [rename,he]

theorem rename_trans (e e' : S ≃o S) (U : Pattern S) :
    rename (e.trans e') U = rename e' (rename e U) := by
  simp only [rename,List.map_map]; rfl

theorem rename_prod : rename e (prod U V) = prod (rename e U) (rename e V) := by
  simp only [rename,prod,List.map_append,List.map_map]; rfl

theorem rename_single (a : Code) (s : S) :
    rename e (single a s : Pattern S) = single a (e s) := rfl

theorem entails_rename_test {t} (ht : t ∈ U.tests) :
    (rename e U).Entails (e t.reader) t.out t.f :=
  .test (U := rename e U) (t := t.rename e) (List.mem_map_of_mem ht)

theorem agree_rename (s : S) (x y) :
    (rename e U).agree (e s) x y ↔ U.agree s x y := by
  constructor
  · exact fun h _ _ k =>
      h (k.substitute e (U := rename e U) id fun _ ht => entails_rename_test _ _ ht)
  · intro h a f k
    have k' := k.substitute e.symm (U := U) id (by
      intro t hm
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      simp only [Test.rename,e.symm_apply_apply, Function.comp_id]
      exact .test ht)
    rw [e.symm_apply_apply] at k'
    exact h k'

variable {U V}

@[instance_reducible]
def renameArrow : (U ⟶ V) ≃ (rename e U ⟶ rename e V) where
  toFun a := ⟨a, by
    intro s
    obtain ⟨s,rfl⟩ := e.surjective s
    exact fun _ _ h => (agree_rename ..).mpr (respects a _ ((agree_rename ..).mp h))⟩
  invFun a := ⟨a, fun _ _ _ h => (agree_rename e ..).mp
    (respects a _ ((agree_rename ..).mpr h))⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [OrderBot S]

theorem agree_rename_bot (x y) :
    (rename e U).agree ⊥ x y ↔ U.agree ⊥ x y := by
  simpa using agree_rename e U ⊥ x y

theorem silent_rename (a : U ⟶ V) :
    silent (renameArrow e a) ↔ silent a :=
  ⟨fun h _ _ hk => h ((agree_rename_bot ..).mpr hk),
    fun h _ _ hk => h ((agree_rename_bot ..).mp hk)⟩

theorem quiet_rename : (kit S).quiet (rename e U) ↔ (kit S).quiet U :=
  silent_rename e (𝟙 U)

theorem rename_fiber (a : U ⟶ V) :
    rename e (fiber a) = fiber (renameArrow e a) := by
  simp only [fiber,rename,List.map_cons,Test.rename,map_bot]; rfl

omit [OrderBot S] in
theorem eqToHom_apply (h : U = V) (x : U.Letter) :
    (eqToHom h) x = cast (by rw [h]) x := by subst h; rfl

end Pattern

open Pattern

/-- Volume-scaling action. -/
structure Action (v : S → ℝ) (G : Type*) [Group G] where
  iso : G → S ≃o S
  scale : G →* ℝ
  one (s : S) : iso 1 s = s
  mul (g h s) : iso (g*h) s = iso g (iso h s)
  pos (g) : 0 < scale g
  vol (g s) : v (iso g s) = scale g * v s

scoped instance [IsDirectedOrder S] : IsDirectedOrder (WithBot S) where
  directed := by
    intro a b
    induction a with
    | bot => exact ⟨_,bot_le,le_rfl⟩
    | coe a =>
      induction b with
      | bot => exact ⟨_,le_rfl,bot_le⟩
      | coe b =>
        obtain ⟨c,h,k⟩ := exists_ge_ge a b
        exact ⟨↑c,WithBot.coe_le_coe.mpr h,WithBot.coe_le_coe.mpr k⟩

def withQuiet {S : Type} (v : S → ℝ) : WithBot S → ℝ :=
  WithBot.recBotCoe 0 v

namespace Action

variable {v : S → ℝ} {G : Type*} [Group G] (A : Action v G)

/-- Adjoin a fresh bottom ("quiet"). -/
@[instance_reducible]
def withBot : Action (withQuiet v) G where
  iso g := (A.iso g).withBotCongr
  scale := A.scale
  one s := by
    induction s with
    | bot => rfl
    | coe s => exact congrArg _ (A.one s)
  mul g h s := by
    induction s with
    | bot => rfl
    | coe s => exact congrArg _ (A.mul g h s)
  pos := A.pos
  vol g s := by
    induction s with
    | bot => exact (mul_zero _).symm
    | coe s => exact A.vol g s

@[instance_reducible]
def obj (g : G) (U : Pattern S) := rename (A.iso g) U

@[simp]
theorem obj_one (U : Pattern S) : A.obj 1 U = U :=
  (rename_congr U (fun s _ => A.one s) (e' := OrderIso.refl S)).trans (rename_refl _)

theorem obj_mul (g h : G) (U : Pattern S) :
    A.obj (g*h) U = A.obj g (A.obj h U) :=
  (rename_congr U (fun s _ => A.mul g h s) (e' := (A.iso h).trans (A.iso g))).trans
    (rename_trans _ _ _)

@[simp] theorem obj_inv_obj (g : G) (U : Pattern S) : A.obj g⁻¹ (A.obj g U) = U := by
  rw [← obj_mul, inv_mul_cancel, obj_one]

@[simp] theorem obj_obj_inv (g : G) (U : Pattern S) : A.obj g (A.obj g⁻¹ U) = U := by
  rw [← obj_mul, mul_inv_cancel, obj_one]

/-- Left action on law vectors. -/
def act (g : G) (d : Pattern S → ℝ) : Pattern S → ℝ :=
  fun U => A.scale g * d (A.obj g⁻¹ U)

theorem act_one (d : Pattern S → ℝ) : A.act 1 d = d := by
  funext U; simp [act]

theorem act_mul (g h : G) (d : Pattern S → ℝ) :
    A.act (g*h) d = A.act g (A.act h d) := by
  funext U; simp [act,obj_mul,mul_assoc]

theorem act_fixed_iff (g : G) (d : Pattern S → ℝ) :
    A.act g d = d ↔ ∀ U, d (A.obj g U) = A.scale g * d U := by
  constructor
  · intro h U
    simpa only [act,obj_inv_obj] using congrFun h.symm (A.obj g U)
  · intro h
    funext U
    rw [act, ← h, obj_obj_inv]

variable [OrderBot S] {d : Pattern S → ℝ}

theorem law_act (g : G) (h : Law v d) : Law v (A.act g d) where
  nonneg _ := mul_nonneg (A.pos g).le (h.nonneg _)
  quiet hq := by rw [act,obj, h.quiet ((quiet_rename _).mpr hq), mul_zero]
  prod U V := by simp only [act,obj,rename_prod,h.prod,mul_add]
  fiber a := by
    simp only [act,obj,rename_fiber,← mul_add]
    exact mul_le_mul_of_nonneg_left (h.fiber _) (A.pos g).le
  single a s := by
    rw [act,obj,rename_single,h.single,A.vol,← mul_assoc,← mul_assoc,
      ← map_mul,mul_inv_cancel,map_one,one_mul]

structure SymLaw (d : Pattern S → ℝ) : Prop extends Law v d where
  dim (g U) : d (A.obj g U) = A.scale g * d U

/-- Pareto-extreme among symmetric laws. -/
structure Best (d : Pattern S → ℝ) : Prop extends A.SymLaw d where
  best {x y : Pattern S → ℝ} {a b : ℝ} : A.SymLaw x → A.SymLaw y →
    0 < a → 0 < b → a + b = 1 →
    (∀ U, d U ≤ a * x U + b * y U) → x = d ∧ y = d

namespace SymLaw

open Probe Stone

variable {A} (h : A.SymLaw d)

theorem loss (g : G) {U V : Pattern S} (a : U ⟶ V) :
    h.toLaw.realDim.loss (renameArrow (A.iso g) a) =
      A.scale g * h.toLaw.realDim.loss a := by
  change d (A.obj g V) - d (A.obj g U) + d (fiber _) =
    _ * (d V - d U + d (fiber a))
  rw [← rename_fiber]
  rw [mul_add,mul_sub,← h.dim,← h.dim,← h.dim]; rfl

@[instance_reducible]
def relabel (g : G) : h.toLaw.realDim.probe.Relabel where
  obj := ⟨A.obj g, A.obj g⁻¹, A.obj_inv_obj _, A.obj_obj_inv _⟩
  map := renameArrow _
  scale := ⟨A.scale g, (A.pos g).le⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  scale_pos := A.pos g
  silent := silent_rename _
  loss a := by
    refine (congrArg ENNReal.ofReal (h.loss g a)).trans
      ((ENNReal.ofReal_mul (A.pos g).le).trans ?_)
    exact congrArg (· * h.toLaw.realDim.probe.loss a)
      (@ENNReal.ofReal_coe_nnreal ⟨A.scale g, (A.pos g).le⟩)

@[instance_reducible]
def sym (g : G) : (Site.stone h.toLaw.realDim).Sym where
  relabel := h.relabel g
  homeo _ := Homeomorph.refl _
  natural _ _ := rfl

theorem sym_one : h.sym 1 = 1 := by
  refine Stone.Sym.ext (Relabel.ext (A.obj_one) ?_ (NNReal.eq (map_one A.scale))) ?_
  · intro U V a
    apply arrow_ext
    intro x
    rw [Pattern.comp_apply,Pattern.comp_apply,eqToHom_apply,eqToHom_apply]
    rfl
  · intro U x
    exact (eqToHom_apply (A.obj_one U).symm x).symm

theorem sym_mul (f g : G) : h.sym (f*g) = h.sym f * h.sym g := by
  refine Stone.Sym.ext (Relabel.ext (A.obj_mul _ _) ?_ (NNReal.eq (map_mul A.scale f g))) ?_
  · intro U V a
    apply arrow_ext
    intro x
    rw [Pattern.comp_apply,Pattern.comp_apply,eqToHom_apply,eqToHom_apply]
    rfl
  · intro U x
    exact (eqToHom_apply (A.obj_mul f g U).symm x).symm

@[instance_reducible]
def symm : G →* (Site.stone h.toLaw.realDim).Sym :=
  ⟨⟨h.sym,h.sym_one⟩,h.sym_mul⟩

theorem obj_eq (g : G) (U : Pattern S) :
    (h.symm g).relabel.obj U = A.obj g U := rfl

theorem scale_eq (g : G) : ((h.symm g).relabel.scale : ℝ) = A.scale g := rfl

theorem maps_alg (g : G) (s : S) :
    (h.symm g).Maps ((Site.fields h.toLaw.realDim).alg s)
      ((Site.fields h.toLaw.realDim).alg (A.iso g s)) := by
  intro U x
  refine (Channel.read_iff ..).trans (Iff.trans ((h.symm g).relabel.loc_iff _)
    (Iff.trans ?_ (Channel.read_iff ..).symm))
  have aux {V} (y : (Site.stone h.toLaw.realDim).L V Bool) :
      (Site.reader _ (A.iso g s)).respects ((h.symm g).act y) ↔
      (Site.reader _ s).respects y :=
    ⟨fun k _ _ ha => k _ _ ((agree_rename ..).mpr ha),
      fun k _ _ ha => k _ _ ((agree_rename ..).mp ha)⟩
  simp only [← Stone.Sym.act_pull,aux]

theorem maps_quiet (g : G) :
    (h.symm g).Maps (Site.fields h.toLaw.realDim).quiet
      (Site.fields h.toLaw.realDim).quiet := by
  simpa using h.maps_alg g ⊥

/-- If one translate of the probe has all named sensors smaller than
another's, we can restrict from the latter, matching all label actions.
Applied also when all named sensors agree. -/
theorem restriction (f g : G) (U : Pattern S)
    (hle : ∀ s ∈ U.support, A.iso f s ≤ A.iso g s) :
    ∃ a : (h.symm f).relabel.obj U ⟶ (h.symm g).relabel.obj U,
      ∀ (M : Type) (x : (Site.stone h.toLaw.realDim).L U M),
        (Site.stone h.toLaw.realDim).pull a ((h.symm g).act x) = (h.symm f).act x := by
  let a : A.obj f U ⟶ A.obj g U := arrow id (by
    intro t hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact (entails_rename_test _ _ ht).mono (hle _ ⟨t,ht,rfl⟩))
  exact ⟨a,fun _ _ => rfl⟩

end SymLaw
end Action
end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Langlands.AcOp
public import OAI.NumberTheory.Langlands.PPLength
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.CutsModel
import Mathlib.Algebra.Module.CharacterModule

/-!
# Opposite predicate systems
-/

namespace OAI.NumberTheory.Langlands

variable {C : Ac}

@[expose] public def RawPP.op (S : RawPP C) : RawPP C.op where
  pred X := (S.pred X.unop)ᵒᵈ
  latt := inferInstance
  bound := inferInstance
  map f := S.pre f.unop
  pre f := S.map f.unop

namespace Ann

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

abbrev Chi (A) [AddCommGroup A] := A →+ AddCircle (1 : ℚ)

open QuotientAddGroup

theorem detect (P : AddSubgroup A) (x : A)
    (h : ∀ c : Chi A, (∀ y ∈ P, c y = 0) → c x = 0) : x ∈ P := by
  refine (eq_zero_iff x).mp (CharacterModule.eq_zero_of_character_apply ?_)
  change ∀ c : Chi (A ⧸ P), c (mk' P x) = 0
  intro c
  refine h (c.comp (mk' P)) (fun y hy => ?_)
  have : mk' P y = 0 := (eq_zero_iff y).mpr hy
  rw [AddMonoidHom.comp_apply, this, map_zero]

theorem extend (f : A →+ B) (c : Chi A) (h : f.ker ≤ c.ker) :
    ∃ d : Chi B, ∀ x, d (f x) = c x := by
  obtain ⟨d,hd⟩ := CharacterModule.dual_surjective_of_injective
    (kerLift f).toIntLinearMap (kerLift_injective f) (lift _ c h)
  exact ⟨d, fun x => DFunLike.congr_fun hd (mk' _ x)⟩

theorem through (f : A →+ B) (P : AddSubgroup B) (c : Chi A)
    (h : ∀ x, f x ∈ P → c x = 0) :
    ∃ d : Chi B, (∀ y ∈ P, d y = 0) ∧ ∀ x, d (f x) = c x := by
  obtain ⟨d,hd⟩ := extend ((mk' P).comp f) c (fun _ hx => h _ ((eq_zero_iff _).mp hx))
  exact ⟨d.comp (mk' P), fun y hy => (congrArg d ((eq_zero_iff y).mpr hy)).trans (map_zero d), hd⟩

noncomputable def model {S : RawPP C} (M : S.Model) : S.op.Model where
  El X := Chi (M.El X.unop)
  act f :=
    { toFun := fun c => c.comp (M.act f.unop)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  act_aid c := AddMonoidHom.ext fun x => congrArg c (M.act_aid x)
  act_seq f g c := AddMonoidHom.ext fun x => congrArg c (M.act_seq g.unop f.unop x)
  act_add f g c := AddMonoidHom.ext fun x =>
    (congrArg c (M.act_add f.unop g.unop x)).trans (map_add _ _ _)
  mem p c := ∀ x, M.mem p x → c x = 0
  le_iff p q := by
    refine (M.le_iff q p).trans ⟨fun h c hc x hx => hc x (h x hx), fun h x hx => ?_⟩
    exact detect (M.subgroup p) x (fun c hc => h c hc x hx)
  mem_top c x hx := by
    rw [(M.mem_bot x).mp hx, map_zero]
  mem_bot c := by
    refine ⟨fun h => AddMonoidHom.ext (fun x => h x (M.mem_top _)), ?_⟩
    rintro rfl; exact fun _ _ => rfl
  mem_inf p q c := by
    constructor
    · intro h
      exact ⟨fun x hx => h x (M.mono le_sup_left hx), fun x hx => h x (M.mono le_sup_right hx)⟩
    · rintro ⟨hp,hq⟩ x hx
      obtain ⟨y,z,hy,hz,rfl⟩ := (M.mem_sup p q x).mp hx
      rw [map_add, hp y hy, hq z hz, add_zero]
  mem_sup p q c := by
    constructor
    · intro h
      obtain ⟨d,hd,hd'⟩ := through (M.subgroup q).subtype (M.subgroup p)
        (c.comp (M.subgroup q).subtype) (fun x hx => h _ ((M.mem_inf p q _).mpr ⟨hx,x.2⟩))
      refine ⟨d,c - d,hd,?_,add_sub_cancel _ _⟩
      intro x hx
      exact sub_eq_zero.mpr (hd' ⟨x,hx⟩).symm
    · rintro ⟨d,e,hd,he,rfl⟩ x hx
      obtain ⟨hp,hq⟩ := (M.mem_inf p q x).mp hx
      rw [AddMonoidHom.add_apply, hd x hp, he x hq, add_zero]
  mem_map f p c := by
    constructor
    · intro h
      obtain ⟨d,hd,e⟩ := through (M.act f.unop) (M.subgroup p) c
        (fun x hx => h x ((M.mem_pre ..).mpr hx))
      exact ⟨d,hd,AddMonoidHom.ext e⟩
    · rintro ⟨d,hd,rfl⟩ x hx
      exact hd _ ((M.mem_pre ..).mp hx)
  mem_pre f q c := by
    constructor
    · exact fun h x hx => h _ (M.map_mem f.unop hx)
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := (M.mem_map f.unop q _).mp hy
      exact h x hx
  mem_neg p c := by simp

end Ann

public theorem RawPP.Sound.op {S : RawPP C} (h : S.Sound) : S.op.Sound :=
  h.elim fun m => ⟨Ann.model m⟩

@[expose] public def PP.op (S : PP C) : PP C.op :=
  ⟨S.toRawPP.op, S.sound.op⟩

end OAI.NumberTheory.Langlands

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {C : Ac}

theorem RawPP.op_op (S : RawPP C) : S.op.op = S := rfl
theorem PP.op_op (S : PP C) : S.op.op = S := rfl

variable {G : Type} [AddCommGroup G]

theorem RawPP.Length.sub_pre {S : PP C} (L : S.Length G)
    {X Y : C} (f : Mor Y X) (p : S.pred X) :
    L (⊤ : S.pred X) - L p = (L (⊤ : S.pred X) - L (p ⊔ S.map f ⊤)) +
      (L (⊤ : S.pred Y) - L (S.pre f p)) := by
  have e := L.add f ⊤
  rw [top_inf_eq] at e
  rw [e, L.pre f p, sup_comm]
  have s := L.sup_add_inf (S.map f ⊤) p
  rw [← eq_sub_iff_add_eq] at s
  rw [s]
  abel

def RawPP.Length.op {S : PP C} (L : S.Length G) : S.op.Length G where
  val {X} p := L (⊤ : S.pred X.unop) - L p
  bot := sub_self _
  add f p := L.sub_pre f.unop p

def RankPP.op [PartialOrder G] [IsOrderedAddMonoid G] (S : RankPP C G) :
    RankPP C.op G where
  toPP := S.toPP.op
  len := S.len.op
  strict := fun _ _ _ h => sub_lt_sub_left (S.strict h) _

end OAI.NumberTheory.Langlands

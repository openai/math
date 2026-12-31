module

public import OAI.NumberTheory.Langlands.AG.Parameter.NearPatch
public import OAI.NumberTheory.Langlands.AG.EQC.Atlas

/-! # Extending a vertical line to the split cover -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Parameter
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X U : Space k} {G : GD X}
    {A B : CommAlgCat.{0} k}


namespace Relief
variable {t : Parameter G} {f : U ⟶ X} (L : VLine (t.onChoices f))

def qc : QC (t.split f) where
  obj
    | .inl u => L.line.sheaf.val.obj u
    | .inr x => (QC.unit X).obj x.val
  map := by
    rintro A B (u|x) (v|y) φ e
    · exact L.line.sheaf.val.map φ (Sum.inl.inj e)
    · cases e
    · cases e
    · exact fun v => φ.hom v
  map_add' := by
    rintro A B (u|x) _ φ rfl
    · exact L.line.sheaf.val.map_add' φ (x := u) rfl
    · exact map_add φ.hom
  map_smul' := by
    rintro A B (u|x) _ φ rfl
    · exact L.line.sheaf.val.map_smul' φ (x := u) rfl
    · exact map_mul φ.hom
  map_id
    | .inl u => L.line.sheaf.val.map_id u
    | .inr _ => fun _ => rfl
  map_map := by
    rintro A B C (u|x) _ _ φ ψ rfl rfl
    · exact L.line.sheaf.val.map_map φ ψ (x := u) rfl rfl
    · intro; rfl
  isBC' := by
    rintro A B (u|x) _ φ rfl
    · exact L.line.sheaf.val.isBC' φ (x := u) rfl
    · exact (QC.unit X).isBC' φ (x := x.val) rfl

abbrev line : QC.Line (t.split f) where
  sheaf := qc L
  isLine := by
    rintro A (u|x)
    · exact L.line.val.isLine u
    · exact (ELine.one G).val.isLine x.val

variable {x y : t.split f A}

def flag (h : t.Fresh ((t.pour f).app x)) : (line L).Frame x := by
  cases x with
  | inl u => exact ⟨(L.frame u h).coeffL⟩
  | inr _ => exact ⟨LinearEquiv.refl A A⟩

lemma map_flag {y : t.split f B} (φ : A ⟶ B) (e : (t.split f).map φ x = y) (hx hy) :
    (qc L).map φ e (flag L hx).vec = (flag L hy).vec := by
  subst y
  cases x with
  | inl u => exact L.map (x := u) φ rfl hx hy
  | inr _ => exact map_one φ.hom

def act {a} (e : G.Edge a ((t.pour f).app x) ((t.pour f).app y)) :
    (qc L).obj x →ₗ[A] (qc L).obj y := by
  cases x <;> cases y
  · rename_i u v
    exact L.line.sheaf.act (choice_edge (x := u) (y := v) (f:=f) e)
  · rename_i u y
    exact (L.frame u ((fresh_iff (t:=t) e).mpr y.2)).coeffL.toLinearMap
  · rename_i x u
    exact (L.frame u ((fresh_iff (t:=t) e).mp x.2)).coeffL.symm.toLinearMap
  · exact LinearMap.id

lemma act_flag {a} (e : G.Edge a ((t.pour f).app x) ((t.pour f).app y)) (hx hy) :
    act L e (flag L hx).vec = (flag L hy).vec := by
  cases x <;> cases y
  · rename_i u v
    exact L.act (choice_edge (x := u) (y := v) (f:=f) e) hx hy
  · rename_i u _
    exact (L.frame u hx).coeff_vec
  · rfl
  · rfl

private lemma span (hx) (v : (qc L).obj x) : ∃ r : A, v = r • (flag L hx).vec :=
  ⟨_, ((flag L hx).coeff_smul_vec v).symm⟩

private lemma persist (hx : t.Fresh ((t.pour f).app x)) (φ : A ⟶ B) :
    t.Fresh ((t.pour f).app ((t.split f).map φ x)) := by
  rw [Space.Hom.naturality]
  exact t.fresh_map hx φ

def atlas : EQC.Atlas G (t.pour f) (qc L) where
  act := act L
  id := by
    rintro A (u|x)
    · exact L.line.sheaf.act_id (x := u)
    · intro; rfl
  trans := by
    rintro A x y z a b _ e d g rfl v
    by_cases hx : t.Fresh ((t.pour f).app x)
    · have hy := (fresh_iff e).mp hx
      have hz := (fresh_iff d).mp hy
      obtain ⟨r,rfl⟩ := span L hx v
      rw [map_smul, map_smul, map_smul, act_flag L e hx hy,
          act_flag L d hy hz,act_flag L g hx hz]
    obtain ⟨u,rfl⟩ := choices_fresh.resolve_right hx
    obtain ⟨w,rfl⟩ := choices_fresh.resolve_right ((fresh_iff e).not.mp hx)
    obtain ⟨s,rfl⟩ := choices_fresh.resolve_right ((fresh_iff g).not.mp hx)
    change G.Edge _ (f.app u) (f.app w) at e
    change G.Edge _ (f.app w) (f.app s) at d
    exact L.line.sheaf.act_act (choice_edge e) (choice_edge d) ((choice_edge e).comp (choice_edge d)) rfl _
  map := by
    rintro A B x y _ _ a _ φ e g rfl rfl rfl v
    by_cases hx : t.Fresh ((t.pour f).app x)
    · have hy := (fresh_iff e).mp hx
      obtain ⟨r,rfl⟩ := span L hx v
      rw [map_smul, QC.map_smul', QC.map_smul', map_smul,
          act_flag L e hx hy, map_flag L φ rfl hy (persist hy φ),
          map_flag L φ rfl hx (persist hx φ), act_flag L g (persist hx φ) (persist hy φ)]
    obtain ⟨u,rfl⟩ := choices_fresh.resolve_right hx
    obtain ⟨w,rfl⟩ := choices_fresh.resolve_right ((fresh_iff e).not.mp hx)
    change G.Edge _ (f.app u) (f.app w) at e
    exact L.line.sheaf.map_act φ (choice_edge e) ((choice_edge e).map φ) rfl rfl rfl _

end OAI.NumberTheory.Langlands.AG.Parameter.Relief

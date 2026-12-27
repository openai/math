module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader

/-!
# The universal endpoint reader
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open ProdCat Ar

universe u v u' v'
variable {C : Type u} {C' : Type u'} [Category.{v} C] [Category.{v'} C']
variable [ProdCat C] [ProdCat C']
variable {B X B' X' B'' X'' J : C} {n m : Ar}

namespace Reader

/-- A total reader has base the space X, start point constant,
end point universal. -/
structure Total (T : Reader X X) : Prop where
  z : T.z = 𝟙 X
  const {J : C} (x y : J ⟶ X) : x ≫ T.a = y ≫ T.a

/-- Same start point as a total reader. -/
structure Reach (S : Reader B X) (T : Reader X X) : Prop where
  total : T.Total
  a : S.a = S.z ≫ T.a

variable {T : Reader X X} {S : Reader B X} {S' : Reader B' X}

lemma Total.reach (h : T.Total) : T.Reach T := ⟨h, by simp [h.z]⟩

lemma Reach.const (h : S.Reach T) (b : J ⟶ B) (x : J ⟶ X) :
    b ≫ S.a = x ≫ T.a := by rw [h.a, ← Category.assoc, h.total.const _ x]

variable (F : C ⥤ C') (hF : Preserves F)

lemma Total.map (h : T.Total) : (T.map F hF).Total where
  z := show F.map T.z = _ by simp [h.z]
  const x y := by
    have := hF X X
    have e : fst (F.obj X) (F.obj X) ≫ F.map T.a = snd (F.obj X) (F.obj X) ≫ F.map T.a := by
      apply (cancel_epi (cmp F X X)).mp
      rw [cmp_fst_assoc, cmp_snd_assoc, ← F.map_comp, ← F.map_comp, h.const _ (snd X X)]
    change x ≫ F.map T.a = y ≫ F.map T.a
    simpa only [fork_fst_assoc, fork_snd_assoc] using fork x y ≫= e

lemma Reach.map (h : S.Reach T) : (S.map F hF).Reach (T.map F hF) :=
  ⟨h.total.map F hF, (congrArg F.map h.a).trans (F.map_comp ..)⟩

namespace Reach

def res (h : S.Reach T) : S.Link T :=
  ⟨S.z, 𝟙 _, by rw [Category.comp_id, h.a], by rw [h.total.z]⟩

lemma map_res (h : S.Reach T) :
    h.res.map F hF = (h.map F hF).res := by
  ext
  · rfl
  · exact F.map_id _

lemma res_self (h : T.Reach T) : h.res = T.ident := Link.ext h.total.z rfl

lemma link_res (h : S.Reach T) (h' : S'.Reach T)
    (L : S.Link S') (hx : L.x = 𝟙 _) :
    L.comp h'.res = h.res :=
  Link.ext ((L.z).symm.trans (show _ = S.z by rw [hx, Category.comp_id]))
    ((Category.comp_id _).trans hx)

/-- Forget the base parameter and promote the fresh first slot
to the new end point. -/
def at_ (_h : S.Reach T) (n : Ar) : S.read.obj n.succ ⟶ T.read.obj n :=
  T.fill n (S.q n.succ 0) (fun i => S.q n.succ i.succ)

@[reassoc (attr := simp)] lemma at_p (h : S.Reach T) (n : Ar) :
    h.at_ n ≫ T.p n = S.q n.succ 0 := T.fill_p ..

@[reassoc (attr := simp)] lemma at_q (h : S.Reach T) (n : Ar) (i) :
    h.at_ n ≫ T.q n i = S.q n.succ i.succ := T.fill_q ..

lemma at_nat (h : S.Reach T) (f : n ⟶ m) :
    S.read.map (fresh.map f) ≫ h.at_ m = h.at_ n ≫ T.read.map f := by
  apply T.ext
  · erw [Category.assoc, Category.assoc, map_p, h.at_p, h.at_p, map_q]
    rfl
  · intro i
    erw [Category.assoc, Category.assoc, h.at_q, map_q, map_q]
    change val S.a S.z (S.p n.succ) (S.q n.succ) (.old (f.at_ i).fresh) = _
    rcases f.at_ i with (_|j)|_
    · simpa [Addr.fresh, val] using h.const (S.p n.succ) (S.q n.succ 0)
    · simp [Addr.fresh, val]
    · simp [Addr.fresh, val, h.total.z]

def erase (h : S.Reach T) : seq fresh S.read ⟶ T.read where
  app := h.at_
  naturality _ _ := h.at_nat

lemma link_at (h : S.Reach T) (h' : S'.Reach T)
    (L : S.Link S') (hx : L.x = 𝟙 _) (n : Ar) :
    L.nat.app n.succ ≫ h'.at_ n = h.at_ n := by
  apply T.ext <;> simp [hx]

lemma map_at (h : S.Reach T) (n : Ar) : F.map (h.at_ n) = (h.map F hF).at_ n := by
  apply (T.map F hF).ext n
  · erw [at_p]
    exact (F.map_comp _ _).symm.trans (congrArg F.map (h.at_p n))
  · intro i
    erw [at_q]
    exact (F.map_comp _ _).symm.trans (congrArg F.map (h.at_q n i))

lemma η_at (h : S.Reach T) (n : Ar) :
    S.read.map (η.app n) ≫ h.at_ n = h.res.nat.app n := by
  apply T.ext n
  · erw [Link.nat_p, Category.assoc, at_p, map_q]
    rfl
  · intro i
    erw [Link.nat_q, Category.assoc, at_q, map_q]
    exact (Category.comp_id _).symm

lemma reset (h : S.Reach T) : S.reset.Reach T :=
  ⟨h.total, h.a.trans (h.total.const S.z S.a)⟩

lemma reset_at (h : S.Reach T) (n : Ar) :
    h.reset.at_ n = h.at_ n := rfl

instance (h : S.Reach T) (n : Ar) : IsIso (fork (S.p n.succ) (h.at_ n)) := by
  let q : Fin n.succ.n → (B ×ᶜ T.read.obj n ⟶ X) :=
    Fin.cases (snd _ _ ≫ T.p n) (fun i => snd _ _ ≫ T.q n i)
  refine ⟨S.fill n.succ (fst _ _) q, ?_, ?_⟩
  · apply S.ext
    · simp
    · intro i
      cases i using Fin.cases <;> simp [q]
  · apply ProdCat.ext
    · simp
    · apply T.ext <;> simp [q]

lemma isIso_at (h : S.Reach T) (ht : Limits.IsTerminal B) (n : Ar) : IsIso (h.at_ n) := by
  have : IsIso (snd B (T.read.obj n)) :=
    ⟨fork (ht.from _) (𝟙 _), ProdCat.ext (ht.hom_ext _ _) (by simp), by simp⟩
  rw [← fork_snd (S.p n.succ) (h.at_ n)]
  infer_instance

lemma isIso_erase (h : S.Reach T) (ht : Limits.IsTerminal B) : IsIso h.erase := by
  have : ∀ n, IsIso (h.erase.app n) := h.isIso_at ht
  exact NatIso.isIso_of_isIso_app _

def zipNat (h : S.Reach T) : seq fresh S.read ⟶ seq T.read (ProdCat.left B) where
  app n := fork (S.p n.succ) (h.at_ n)
  naturality n m f := by
    change S.read.map (fresh.map f) ≫ _ = _ ≫ pm _ (T.read.map f)
    erw [fork_pm, comp_fork, Category.comp_id, map_p, at_nat]
    rfl

instance (h : S.Reach T) : IsIso h.zipNat := by
  have : ∀ n, IsIso (h.zipNat.app n) :=
    fun n => inferInstanceAs (IsIso (fork (S.p n.succ) (h.at_ n)))
  exact NatIso.isIso_of_isIso_app _

end Reach

end Reader

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar

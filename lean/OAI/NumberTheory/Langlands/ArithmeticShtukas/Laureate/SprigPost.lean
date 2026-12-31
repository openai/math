module

public import OAI.NumberTheory.Langlands.DG.Hull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sprig
import OAI.NumberTheory.Langlands.DG.DGCat.Equiv
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Trial
import OAI.NumberTheory.Langlands.DG.Graph.Rep.Binding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Basis along priced equivalences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open LatticeModifications

open CategoryTheory DG
variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
  {F F' : Enh A B} {G : Enh B C} {k l : ℝ}

lemma Pace.descends [F.h.EssSurj] (d : Pace P Q 1 F) (a : Pace P R k (G.comp F)) :
    Pace Q R k G :=
  let D := Pace.one.mp d
  let e (Y : B.Obj) := F.h.objObjPreimageIso Y
  { nonneg := a.nonneg
    high _ Y h := R.high_iso (a.high (D.high_iff.mp (Q.high_iso h (e Y).symm))) (G.h.mapIso (e Y))
    low _ Y h := R.low_iso (a.low (D.low_iff.mp (Q.low_iso h (e Y).symm))) (G.h.mapIso (e Y))
    charge Y := (R.Z_iso (G.h.mapIso (e Y))).symm.trans ((a.charge _).trans
      (congrArg _ ((D.charge _).symm.trans (Q.Z_iso (e Y)))))
    mass Y := (R.mass_iso (G.h.mapIso (e Y))).symm.trans ((a.mass _).trans
      (congrArg _ ((D.mass _).symm.trans (Q.mass_iso (e Y))))) }

variable {M : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : M.Rep A.Obj}

private lemma binds (a : Basis m p v) (c : Rich m q)
    (f : Speed p q k F) (g : Speed p q l F') : v.Binds F F' :=
  (v.binds_iff).mpr ⟨fun _ _ => a.ext c f g,
    fun u => a.full c f g u.app (fun _ _ => u.naturality)⟩



variable [MoritaLaw] [F.h.IsEquivalence]

private lemma post_binds (a : Basis m p v) (d : Speed p q 1 F)
    (c : Rich m r) {G' : Enh B C} (g : Speed q r k G) (h : Speed q r l G') :
    (v.post F.h).Binds G G' :=
  (binds a c (d.pre g) (d.pre h)).post (F.pre_of_isEquivalence.1.bijective G G')

lemma Basis.post (a : Basis m p v) (d : Speed p q 1 F) (c : Rich m q) :
    Basis m q (v.post F.h) where
  rich := c
  bright := a.bright.map d
  ext {_} _ {_} u {_ _ _ _} g h := (post_binds a d u g h).ext
  full {_} _ {_} u {_ _ _ _} g h u₀ t := (post_binds a d u g h).lift ⟨u₀,fun e => t e⟩
  lift {C D} _ _ {_ _} u w {E} e {_ H} h {_} k := by
    rw [← nest] at k
    obtain ⟨I,i,⟨z⟩⟩ := a.lift u w e (d.pre h) k
    obtain ⟨J,⟨b⟩⟩ := F.pre_of_isEquivalence.2.mem_essImage I
    change J.comp F ≅ _ at b
    refine ⟨J, fun j => (d j).descends ((i j).iso b.symm), ?_⟩
    rw [← nest]
    exact ⟨(v.onGen C).mapIso b ≪≫ z⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

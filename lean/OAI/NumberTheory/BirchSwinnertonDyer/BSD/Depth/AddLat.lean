module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Add
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda

/-!
# Rank additivity on lattices
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
open _root_.CategoryTheory CategoryTheory
open P3.Vol Log RankCat

lemma RankAdd.of_map {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [RankCat C] [RankCat D] [RankAdd D]
    (F : C ⥤ D) [F.Additive] (e : ∀ {X Y} (f : X ⟶ Y), rk (F.map f) = rk f) :
    RankAdd C where
  orthogonal p q hp hq hpq hqp := by
    rw [←e, ←e p, ←e q, F.map_add]
    apply RankAdd.orthogonal
    all_goals rw [←F.map_comp]
    · rw [hp]
    · rw [hq]
    · rw [hpq, F.map_zero]
    · rw [hqp, F.map_zero]

variable {P : Probe} [P.Saturated] (W : Lat P)

instance : RankAdd (Lat P) where
  orthogonal {X} p q hp hq _ hqp := by
    change Ban.arrowRank (p + q).arch = Ban.arrowRank p.arch + Ban.arrowRank q.arch
    rw [Lat.add_arch]
    apply Ban.arrowRank_add_orthogonal X.finite
    · rw [←Lat.comp_arch,hp]
    · rw [←Lat.comp_arch,hq]
    · rw [←Lat.comp_arch,hqp,Lat.zero_arch]

instance : RankAdd (Raw W.Λ) := .of_map W.eval (fun _ => rfl)

instance : RankAdd (Raw W.A) := .of_map W.evalA (fun _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

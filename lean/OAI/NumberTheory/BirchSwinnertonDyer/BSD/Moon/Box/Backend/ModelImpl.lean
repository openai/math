module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Backend.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawCone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Inj.NullHomotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawMap.Closed.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-!
# Construction of a derived model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

namespace Backend

variable {X : Land} {A B C T : Box X}

/-- Precomposition is bijective when mapping into any injective. -/
def Good (f : (A.raw B).H) : Prop :=
  ∀ ⦃I : Box X⦄, I.Inj → Function.Bijective (kpre (C:=I) f)

namespace Good

variable {f : (A.raw B).H} {g : (B.raw C).H}

theorem comp_iff (a : Good f) : Good (kcomp g f) ↔ Good g := by
  unfold Good
  refine forall_congr' (fun I => forall_congr' (fun b => ?_))
  rw [show ⇑(kpre (C:=I) (kcomp g f)) = kpre f ∘ kpre g from
    funext fun _ => (kcomp_assoc ..).symm]
  exact (a b).of_comp_iff' _

theorem of_both {h : (C.raw T).H}
    (a : Good (kcomp g f)) (c : Good (kcomp h g)) : Good g := by
  intro I b
  constructor
  · intro x y e
    exact (a b).1 (by simpa only [kpre_apply,kcomp_assoc] using congrArg (kpre f) e)
  · intro x
    obtain ⟨y,rfl⟩ := (c b).2 x
    exact ⟨kcomp y h,kcomp_assoc ..⟩

theorem iso (s : Good f) (a : A.Inj) (b : B.Inj) :
    ∃ t : (B.raw A).H, kcomp t f = kid A ∧ kcomp f t = kid B := by
  obtain ⟨t,e⟩ := (s a).2 (kid A)
  rw [kpre_apply] at e
  exact ⟨t,e,(s b).1 (by simp [kcomp_assoc,e])⟩

theorem post (s : Good f) (a : A.Inj) (b : B.Inj) (T : Box X) :
    Function.Bijective (kpost (A:=T) f) := by
  obtain ⟨t,e,j⟩ := s.iso a b
  constructor
  · intro x y h
    simpa [← kcomp_assoc,e] using congrArg (kpost t) h
  · exact fun x => ⟨kcomp t x,by simp [← kcomp_assoc,j]⟩

end Good

theorem good_qi₀ {u : A.raw B} (q : u.QI 0) :
    Good ((A.raw B).cl u q.cyc) := by
  intro I b
  have z := b.kzero (A:=q.closed.cone)
    (fun x => (DG.Hom.qi_iff_cone_acyclic _).mp (q.bij x))
  have s := q.closed.rawCone
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun y e => ?_
    obtain ⟨t,rfl⟩ := (s.kmiddle.pre I y).mp e
    rw [z t,map_zero]
  · exact fun x => (s.kleft.pre I x).mp (z _)

theorem good_qi {u : A.raw B} {k} (q : u.QI k) :
    Good ((A.raw B).cl u q.cyc) := by
  have a := (A.closed_lower k).qi_of_bij (A.bij_lower k)
  have b := (B.closed_raiser (-k)).qi_of_bij (B.bij_raiser _)
  apply Good.of_both (f:=DG.cl _ _ a.cyc) (h:=DG.cl _ _ b.cyc)
  · rw [kcomp_cl]
    exact good_qi₀ ((q.comp a).cast (by omega))
  · rw [kcomp_cl]
    exact good_qi₀ ((b.comp q).cast (by omega))

variable (r : ∀ A : Box X, Resolution A)

def inc (A : Box X) : (A.raw (r A).obj).H := DG.cl _ _ (r A).qi.cyc

theorem good_inc (A : Box X) : Good (inc r A) := good_qi (r A).qi

theorem deg_inc (A : Box X) : (A.raw (r A).obj).H.Deg 0 (inc r A) :=
  (r A).qi.deg.cl _

def restrict : ((r A).obj.raw B).H.Hom (A.raw B).H :=
  .mkZero (kpre (inc r A)) (fun _ _ d => (deg_kcomp d (deg_inc r A)).cast (zero_add _))
    (by simp)

def includeMap : (A.raw B).H.Hom (A.raw (r B).obj).H :=
  kcompPair.left (inc r B) (deg_inc r B) (DG.cycle_H ..)

/-- By the comparison square, move homotopy classes to resolutions. -/
def lift : (A.raw B).H.Hom ((r A).obj.raw (r B).obj).H :=
  ((restrict r).inverse₀ (good_inc r A (r B).inj)).comp (includeMap r)

theorem lift_inc (x : (A.raw B).H) :
    kcomp (lift r x) (inc r A) = kcomp (inc r B) x :=
  (restrict r).apply_inverse₀ (good_inc r A (r B).inj) (includeMap r x)

theorem lift_id (A) : lift r (kid A) = kid (r A).obj :=
  (good_inc r A (r A).inj).1 (by simp [lift_inc])

theorem lift_comp (g : (B.raw C).H) (f : (A.raw B).H) :
    lift r (kcomp g f) = kcomp (lift r g) (lift r f) := by
  apply (good_inc r A (r C).inj).1
  rw [kpre_apply,kpre_apply,lift_inc,kcomp_assoc,lift_inc,
      ← kcomp_assoc (inc r B),lift_inc,kcomp_assoc]

theorem lift_bij (b : B.Inj) : Function.Bijective (lift r (A:=A) (B:=B)) := by
  rw [← (good_inc r A (r B).inj).of_comp_iff' _]
  have e : _ = (kpost (A:=A) (inc r B) : _ → _) :=
    funext (lift_inc r (A:=A) (B:=B))
  change kpre (inc r A) ∘ lift r = _ at e
  rw [e]
  exact (good_inc r B).post b (r B).inj A

theorem lift_good {x : (A.raw B).H} (s : Good x) :
    Good (lift r x) := by
  rw [← (good_inc r A).comp_iff, lift_inc]
  exact s.comp_iff.mpr (good_inc r B)

def model : DerivedModel X where
  hom A B := ((r A).obj.raw (r B).obj).H
  zero_d _ := DG.d_H ..
  comp := kcompPair
  fromK := lift r
  assoc _ _ _ := (kcomp_assoc ..).symm
  id_comp x := by rw [lift_id,kcompPair_apply,kcomp_id]
  comp_id x := by rw [lift_id,kcompPair_apply,kid_comp]
  functorial := lift_comp r
  bij _ := lift_bij r
  iso {A B} _ _ q := by
    rw [lift_id,lift_id]
    exact (lift_good r (good_qi q)).iso (r A).inj (r B).inj

theorem exists_model (X : Land) : Nonempty (DerivedModel X) :=
  ⟨model (fun A => Classical.choice (exists_resolution A))⟩

end Backend

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

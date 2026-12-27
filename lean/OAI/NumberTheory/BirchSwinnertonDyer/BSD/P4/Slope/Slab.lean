module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Chimney

/-!

# Slab profiles for the residue term

Again two-stage cofinality: pro in the upper cutoff, ind in
the lower cutoff.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}

variable (Q : Quilt K p)

structure Brow (l : Line) : Prop where
  flow {s t} : s ≤ t → Flow (Q.star s) (Q.star t) (Q.read s l) (Q.read t l)

abbrev Quilt.slab (s : Q.Part) (l u : Line) : Slab := ⟨Q.read s l, Q.read s u⟩

structure Crease (l u : Line) : Prop where
  pass {s t} : s ≤ t → Pass (Q.star s) (Q.star t) (Q.slab s l u) (Q.slab t l u)

variable {Q} {l u : Line}

lemma Crease.brow (x : Crease Q l u) : Brow Q l :=
  ⟨fun st => (x.pass st).flow⟩

namespace Crease

variable {v : Line} (x : Crease Q l u) (y : Crease Q l v) (P : Parade K C r)

@[instance_reducible]
def sweep : Sweep Q C :=
  P.sweep Q (fun s => markStep (Q.star s) (Q.slab s l u))
    (fun f => Frame.Edge.eyeEdge (Eye.Edge.turn (x.pass f.le)))
    (fun i _ => (P.x i).sight.turn_id ..)
    (fun i _ _ _ f g => (P.x i).sight.turn_turn
      (x.pass f.le) (x.pass g.le) (x.pass (f.le.trans g.le)))

abbrev pan := (x.sweep P).pan

include x in
lemma narrow (le : v ≤ u) {s t} (h : s ≤ t) :
    Pass (Q.star s) (Q.star t) (Q.slab s l u) (Q.slab t l v) :=
  (x.pass h).mono ⟨le_rfl, le _⟩

@[instance_reducible]
def trace (le : v ≤ u) : x.pan P ⟶ y.pan P :=
  Sweep.map (x.sweep P) (y.sweep P)
    (fun i _ => (P.raw.obj i).sight.turn (x.narrow le le_rfl))
    (fun i _ _ f =>
      let a := x.narrow le f.le
      ((P.x i).sight.turn_turn (x.pass f.le) _ a).trans
        ((P.x i).sight.turn_turn _ (y.pass f.le) a).symm)
    (fun a _ => ((P.raw.map a).naturality
      (Frame.Edge.eyeEdge (Eye.Edge.turn (x.narrow le le_rfl)))).symm)

end Crease

namespace Brow

variable {b : Line} (h : Brow Q l) (k : Brow Q b) (P : Parade K C r)

/-- Pro-tail. -/
@[instance_reducible]
def tip : Sweep Q (Pro C) where
  row i :=
    let d := (P.x i).hatMove
    ⟨fun s => ((P.x i).hat (Q.star s)).obj (Q.read s l),
      fun f => d.go (h.flow f.le), fun _ => d.id ..,
      fun f g => (d.comp (h.flow f.le) (h.flow g.le) (h.flow (f.le.trans g.le))).symm⟩
  jump a s := (P.link a).hatMap (Q.star s) (Q.read s l)
  move a _ _ f := (P.link a).hatMap_go (h.flow f.le)

@[instance_reducible]
def tipMap (le : l ≤ b) : (h.tip P).pan ⟶ (k.tip P).pan :=
  Sweep.map (h.tip P) (k.tip P)
    (fun i s => ((P.x i).hat (Q.star s)).jump (Q.read s l) (Q.read s b))
    (fun i _ _ f =>
      let d := (P.x i).hatMove
      let a := (h.flow f.le).later (le _)
      (_ ≫= (d.self (le _)).symm).trans
        ((d.comp (h.flow f.le) _ a).trans
          (((d.self (le _)).symm =≫ _).trans (d.comp _ (k.flow f.le) a)).symm))
    (fun a _ => ((P.link a).hatMap_jump ..).symm)

@[instance_reducible]
def project (x : Crease Q l u) : (h.tip P).pan ⟶ (x.pan P).post Pro.const :=
  Sweep.map (h.tip P) ((x.sweep P).post Pro.const)
    (fun i s => ((P.x i).hat (Q.star s)).get (I := Q.slab s l u) le_rfl)
    (fun i _ _ f => (P.x i).hatMove.get (h.flow f.le) le_rfl le_rfl (x.pass f.le))
    (fun {_ j} a s =>
      ((P.link a).hatMap_get (Q.star s) le_rfl).trans
        (_ ≫= (P.x _).hom_herePro (P.x j) (P.raw.map a) _))

@[instance_reducible]
def finish : (h.tip P).pan.post Ind.yoneda ⟶ (P.z Q).pan :=
  Sweep.map ((h.tip P).post Ind.yoneda) (P.z Q)
    (fun i s => ((P.x i).panel (Q.star s)).residueπ (Q.read s l))
    (fun i _ _ f => ((P.x i).residueπ_z_map (Q.stars.map f) (h.flow f.le)).symm)
    (fun a _ => ((P.x _).residueπ_zhom (P.x _) (P.raw.map a) ..).symm)

variable {d : ℕ} {e : ℤ}

include h in
theorem inner (w : Often (fun u => ∃ x : Crease Q l u, Snow d e (x.pan P))) :
    Snow d e (h.tip P).pan := by
  have := w.filtered
  let I := {u // ∃ x : Crease Q l u, Snow d e (x.pan P)}
  let x (i : Iᵒᵖ) := i.unop.property.choose
  refine Snow.of_limit (fun i => ((x i).pan P).post Pro.const)
    (fun f => ((x _).trace (x _) P f.unop.le).post Pro.const)
    (fun i => h.project P (x i)) ?_
    (fun i => i.unop.property.choose_spec.post Pro.const)
  intro i s
  let t := (Q.lift i).obj s
  exact Slope.first (((P.x i).panel (Q.star t)).hatLim (Q.read t l))
    (Often.rising _ (Q.root t)).op (w.high _)

variable (Q) in
theorem outer (w : Often (fun l => Often (fun u => ∃ x : Crease Q l u, Snow d e (x.pan P)))) :
    Snow d e (P.z Q).pan := by
  have := w.filtered
  let I := {l // Often (fun u => ∃ x : Crease Q l u, Snow d e (x.pan P))}
  have g (i : I) : Brow Q i.val := by
    obtain ⟨_, _, x, _⟩ := i.property 0
    exact x.brow
  refine Snow.of_colimit (fun i => ((g i).tip P).pan.post Ind.yoneda)
    (fun f => ((g _).tipMap (g _) P f.le).post Ind.yoneda)
    (fun i => (g i).finish P) ?_ (fun i => ((g i).inner P i.property).post _)
  intro i s
  let t := (Q.lift i).obj s
  exact Slope.last ((P.x i).panel (Q.star t)).residueColimit
    (Often.rising _ (Q.root t)) (w.up _)

end Brow

variable (P : Parade K C r)

@[instance_reducible]
def Crease.see {c A} (x : Crease Q l u) (X : Perch Q r c A) :
    X.pan P ⟶ x.pan P :=
  Sweep.map (X.sweep P) (x.sweep P)
    (fun i s => (P.raw.obj i).see (Q.star s) ..)
    (fun i _ _ f => ((P.strong i).see_turn (X.trip f.le) (x.pass f.le)).symm)
    (fun a _ => ((P.raw.map a).naturality (Frame.Edge.see ..)).symm)

/-! ## Summary of mesh devissage -/

variable (Q)

/-- It suffices to solve three finite cofinality problems for
perches and creases. -/
structure Register (m : ℤ) : Prop where
  high : Often (fun z : Line × Staff p => Paid Q P (m+4) z.1 z.2)
  pair (v : p.V) :
    Often (fun k : Line => Often (fun l : Line =>
      ∃ c A B, Paid Q P (m+4) c A ∧ Paid Q P (m+4) c B ∧
        (∀ i, Wide.Bump v (A i) (B i)) ∧ (∀ i, A i v = -l i) ∧ (∀ i, B i v = k i)))
  step : Often (fun l => Often (fun u => ∃ x : Crease Q l u, Snow 4 (m+1) (x.pan P)))

variable {Q P}

theorem Register.snow {m} (h : Register Q P m) (w : K.Long m) : Snow 5 m P.V :=
  P.visor Q w
    ((meromorphic Q P h.high).earlier (by omega))
    (fun v => (chimney Q P (m+4) v (h.pair v)).earlier (by omega))
    (Brow.outer Q P h.step)

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer

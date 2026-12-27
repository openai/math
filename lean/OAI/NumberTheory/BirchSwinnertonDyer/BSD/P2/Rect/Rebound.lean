module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Glint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Dawn

/-!
# Return to the rectangle

The composite of two mirrors with an extension between them is
identified with the starting scalar on rectangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

open Stage
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I ι : Type} [Finite I] {b : Budget ι}
variable {D E : Point A}

local notation "G" => rect.page A r

variable {X : Scalar (rect.page A r) L M} {Z : Scalar (neg.page A r) L.op M.op}

abbrev firstLeg (hr : 0 ≤ mass r) (x : Clear rect X.toScalarCore) :
    Mirror rect rect X L.op M.op :=
  ⟨.rect,LogPair.op L M,hr,x⟩

abbrev lastLeg (hr : 0 ≤ mass r) (z : Clear neg Z.toScalarCore) :
    Mirror neg pos Z L M :=
  ⟨.neg,(LogPair.op L M).symm,hr,z⟩

structure ArcTrip (X : Scalar (rect.page A r) L M) (Z : Scalar (neg.page A r) L.op M.op) where
  hr : 0 ≤ mass r
  fx : Clear rect X.toScalarCore
  fz : Clear neg Z.toScalarCore
  back : (Z.restrict rect_le_neg).Eqv (firstLeg hr fx).scalar

namespace ArcTrip

variable (p : ArcTrip X Z)

abbrev first := firstLeg p.hr p.fx
abbrev last := lastLeg p.hr p.fz
abbrev final := p.last.scalar

lemma pr : (G) ≤ pos.page A r := rect_le_pos

def rebound (i : (G).Good D) :
    X.raw i ⟶ p.final.raw (pr.good i) :=
  X.rawMap _ (p.first.receive (p.first.receive i)) (τ_le p.hr) ≫
    p.last.pair.raw.map (p.back.rawApp (p.first.receive i)).op

theorem lift {Ω D} (i : (G).Fits b Ω D) :
    VP.LiftWith (X.obj i) (p.final.obj (pr.fits i))
      (fun j => p.rebound (i.good j)) IsSplitMono := by
  let f := X.map i (p.first.recvfit (p.first.recvfit i)) (fun _ => τ_le p.hr)
  let g : X.obj (p.first.recvfit (p.first.recvfit i)) ⟶ p.final.obj (pr.fits i) :=
    (p.last.pair.vp b Ω).map (p.back.app (p.first.recvfit i)).op
  have : IsSplitMono f := by unfold f; infer_instance
  have : IsIso g := inferInstanceAs (IsIso ((p.last.pair.vp b Ω).map (p.back.app (p.first.recvfit i)).op))
  exact VP.Hom.liftWith (f ≫ g) (by infer_instance)

theorem tight {x : I → Pole} (h : Daylight x) (k : I ↪ A) :
    Same (p.rebound (baseGood .rect r k x))
      (p.last.pair.raw.map (p.back.rawApp (baseGood .rect r k (starBox r x))).op) := by
  have aux {D E} (i : (G).Good D) (j : (rect.page A r).Good E)
      (w : τ r (τ r D) = D) (t : τ r D = E) :
      Same (p.rebound i) (p.last.pair.raw.map (p.back.rawApp j).op) := by
    subst E
    have e : Same (X.rawMap i (p.first.receive j) (τ_le p.hr))
        (𝟙 (X.raw (p.first.receive j))) :=
      (rawMap_congr X.toScalarCore w.symm rfl).trans (Same.of_eq (X.rawMap_id (p.first.receive j)))
    exact (e.comp (.refl (f := p.last.pair.raw.map (p.back.rawApp j).op))).trans
      (.of_eq (Category.id_comp _))
  exact aux _ _ (h.double p.hr k) (τ_baseKey p.hr k x)

theorem iso (k : I ↪ A) :
    NaturalIso (baseNet rect X.toScalarCore k) (baseNet pos p.final.toScalarCore k)
      (fun x => p.rebound (baseGood .rect r k x)) :=
  Dawn.returnIso p.hr (p.fx.baseDawn k) (p.fz.baseDawn k)
    (p.fx.baseSecs k) (p.fz.baseSecs k)
    (p.first.baseNet_dual k) (p.last.baseNet_dual k)
    (baseEqv .rect p.back.toEqv k) _ (fun _ h => p.tight h k)

@[instance_reducible]
def compare :
    X.toScalarCore.Eqv (p.final.toScalarCore.restrict pr) :=
  windowEqv p.rebound p.iso p.lift

variable {s t z : Set A}

abbrev there (i : (G).On s D) := p.first.recv i

abbrev double (i : (G).On s D) := p.first.recv (p.there i)

def after (i : (G).On s D) : X.here (p.double i) ⟶ p.final.here (i.inc pr) :=
  (p.last.pair.rawOver s).map (p.back.hereApp (p.there i)).op

theorem faces (i : (G).On s D) : Faces p.last.pair (p.after i) (p.back.hereApp (p.there i)) :=
  Same.refl

theorem product (q : Forked s t z) (i : (G).On s D) (j : (G).On t E) :
    let k := i.boxplus j q
    X.hereMul q i j k le_rfl ≫
      (X.hereMap _ (p.double k) (τ_le p.hr) ≫ p.after k) =
    (M.kron q).map (X.hereMap i (p.double i) (τ_le p.hr) ≫ p.after i)
        (X.hereMap j (p.double j) (τ_le p.hr) ≫ p.after j) ≫
      p.final.hereMul q (i.inc pr) (j.inc pr) (k.inc pr) le_rfl := by
  intro k
  have u := p.last.target (i.disjoint j q) rfl
  have v := p.first.target ((p.there i).disjoint (p.there j) q) u
  rw [Kronecker.map_comp, Category.assoc,← X.laws.mul_nat_assoc q i j
    k (p.double i) (p.double j) (p.double k) le_rfl v.le
    (τ_le p.hr) (τ_le p.hr) (τ_le p.hr)]
  apply congrArg (_ ≫ ·)
  exact (((p.faces i).kron q (p.faces j)).turn (p.faces k)
    (p.first.tracks q (p.there i) (p.there j) (p.there k) u).op_symm
    (p.last.tracks q (i.inc pr) (j.inc pr) (k.inc pr) rfl)
    (p.back.app_mul q (p.there i) (p.there j) (p.there k) u.le).symm).symm

theorem unit (s) :
    let i := (G).on_base s
    X.hereUnit i le_rfl ≫
      (X.hereMap _ (p.double i) (τ_le p.hr) ≫ p.after i) =
    p.final.hereUnit (i.inc pr) le_rfl := by
  intro i
  rw [X.laws.unit_nat_assoc]
  have a : Faces p.last.pair (𝟙 (M.one s)) (𝟙 (M.op.one s)) :=
    (Same.id (one_dual p.last.pair s)).trans (Faces.id p.last.pair _).same
  have u := p.last.targetUnit rfl
  refine (a.turn (p.faces i) (p.first.tracks_unit (p.there i) u).op_symm
    (p.last.tracks_unit (i.inc pr) rfl) ?_).symm.trans (Category.id_comp _)
  exact (Category.id_comp _).trans (p.back.app_unit (p.there i) u.le).symm

@[instance_reducible]
def eqv : X.Eqv (p.final.restrict pr) :=
  eqvOfTaut p.compare (fun q _ _ i j => p.product q i j) p.unit

end ArcTrip
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer

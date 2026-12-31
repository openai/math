module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Session
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Diagonal and two-frame collapse
-/

namespace Gate
open Filter
open scoped Ac Topology

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  {S : Store.{0}} {W : Stock A S} {w : W.F.Scales 1}
  {I : Type} {D : UFrame I} [Serre.Available.{0}]

section
variable [W.Sound] (s : Session D W w)

@[instance_reducible]
def diag : Gate W s.stock :=
  build (D.rankedDiagT A) (fun f => s.roll _ _ (fun _ => f))
    (fun _ _ => by rw [← s.roll_seq])
    (fun _ _ => by rw [← s.roll_add])
    (by
      intro X Y f
      change _ = s.stock.F.map ((D.rankedDiag A).map f)
      rw [D.rankedDiag_map,s.raw]
      rfl)
    (by
      intro X Y f Z
      rw [D.rankedDiagT_mul,D.rankedDiagT_mul,IsoA.refl_hom,IsoA.refl_hom,
        AF.map_aid, AF.map_aid, Mor.seq_aid, Mor.aid_seq,s.wr]
      rfl)
    (by
      intro X
      rw [s.rank_eq, ← W.len_eq,w.len_eq]
      exact ((D.rankedDiag_scales A).len_eq X).symm)

theorem diag_moves (m : S.Move) : (diag s).Moves m (D.cls fun _ => m) :=
  fun {X Y} f => s.move ((D.rankedDiagT A) X) ((D.rankedDiagT A) Y) (fun _ => f) (fun _ => m)

theorem diag_send (x : Shelf W) : (diag s).send x = entry s (fun _ => x) := by
  have e : (diag s).j.unit = .refl _ := D.rankedDiagT_unit A
  rw [send,e,IsoA.refl_hom,IsoA.refl_inv,AF.map_aid,Mor.aid_seq]
  exact Mor.seq_aid _

end

abbrev Duo {I J : Type} (D : UFrame I) (E : UFrame J) (B : Ac.{0}) [Abel B] [Measured B] :=
  Stack D (Stack E B).cat

variable {J K : Type} {E : UFrame J} {F : UFrame K}
    (r : F.Reindex (D.bind fun _ => E))

section
variable (B : Ac.{0}) [Abel B] [Measured B]

@[instance_reducible]
def tandem : AF (Duo D E B).cat (Stack F B).cat :=
  (D.rankedFlat (fun _ => E) (fun _ _ => B)).seq (r.ranked _)

theorem tandem_scales : (tandem r B).Scales 1 :=
  (D.rankedFlat_scales _ _).seq_one (r.ranked_scales _)

theorem tandem_raw (X Y : (Duo D E B).cat)
    (f : ∀ i j, Mor ((X.rep i).rep j) ((Y.rep i).rep j)) :
    (tandem r B).map ((Duo D E B).double _ X Y f) =
      (Stack F B).map _ _ (fun k => f (r k).1 (r k).2) := by
  unfold tandem
  rw [AF.seq_map,D.rankedFlat_map,r.ranked_map]
  rfl

variable [Tensor B] [TensorMeasured B]

@[instance_reducible]
def tandemT : TFun (Duo D E B).cat (Stack F B).cat :=
  (D.rankedFlatT (fun _ => E) (fun _ _ => B)).seq (r.rankedT _)

theorem tandemT_mul (X Y) :
    ((tandemT r B).mul X Y).hom = aid _ := by
  let q := D.rankedFlatT (fun _ => E) (fun _ _ => B)
  let p := r.rankedT (fun _ => B)
  change (p.mul (q X) (q Y)).hom ≫ₐ p.map (aid _) = _
  rw [AF.map_aid,Mor.seq_aid]
  unfold p
  rw [r.rankedT_mul]
  rfl

theorem tandemT_unit :
    (tandemT r B).unit.hom = aid _ := by
  let p := r.rankedT (fun _ => B)
  change p.unit.hom ≫ₐ p.map (aid _) = _
  rw [AF.map_aid,Mor.seq_aid]
  unfold p
  rw [r.rankedT_unit]
  rfl

end

variable (s : Session E W w)
    (t : Session D s.stock s.scales) (u : Session F W w)
    (X Y Z : (Duo D E A).cat)

def doubleRoll (f : ∀ i j, W.arr ((X.rep i).rep j) ((Y.rep i).rep j)) : t.stock.arr X Y :=
  t.roll X Y (fun i => s.roll _ _ (f i))

theorem doubleRoll_surj : Function.Surjective (doubleRoll s t X Y) := by
  intro f
  obtain ⟨g,rfl⟩ := t.roll_surj X Y f
  choose a ha using fun i => s.roll_surj _ _ (g i)
  exact ⟨a,t.congr _ _ ha⟩

theorem double_passive (f : ∀ i j, Mor ((X.rep i).rep j) ((Y.rep i).rep j)) :
    t.stock.F.map ((Duo D E A).double _ X Y f) =
      doubleRoll s t X Y (fun i j => W.F.map (f i j)) := by
  unfold ULPlan.double doubleRoll
  rw [t.raw]
  exact t.congr _ _ (fun _ => s.raw _ _ _)

theorem double_wr (f) :
    t.stock.A.wr (doubleRoll s t X Y f) Z =
      doubleRoll s t _ _ (fun i j => W.A.wr (f i j) ((Z.rep i).rep j)) := by
  unfold doubleRoll; rw [t.wr]
  exact t.congr _ _ (fun _ => s.wr _ _ _ _)

theorem double_move (m : I → J → S.Move) (f) :
    t.stock.stored.move (D.cls fun i => E.cls (m i)) (doubleRoll s t X Y f) =
      doubleRoll s t _ _ (fun i j => W.stored.move (m i j) (f i j)) := by
  unfold doubleRoll; rw [t.move]
  exact t.congr _ _ (fun _ => s.move _ _ _ _)

def slide (f : t.stock.arr X Y) : u.stock.arr (tandemT r A X) (tandemT r A Y) :=
  (tandem r W.C).map (X := t.stock.F X) (Y := t.stock.F Y) f

theorem slide_raw (f) :
    slide r s t u X Y (doubleRoll s t X Y f) =
      u.roll _ _ (fun k => f (r k).1 (r k).2) :=
  tandem_raw r W.C (t.stock.F X) (t.stock.F Y) f

theorem slide_pas (f : Mor X Y) :
    slide r s t u X Y (t.stock.F.map f) =
      u.stock.F.map ((tandemT r A).map f) := by
  let P := t.stock.F.seq (tandem r W.C)
  let Q := (tandem r A).seq u.stock.F
  have h (X Y g) :
      P.map ((Duo D E A).double _ X Y g) =
        Q.map ((Duo D E A).double _ X Y g) := by
    change slide r s t u _ _ (t.stock.F.map _) = u.stock.F.map ((tandem r A).map _)
    rw [double_passive,slide_raw,tandem_raw,u.raw]
    rfl
  change P.map f = Q.map f
  obtain ⟨_,a,b,ha,hf⟩ := (Duo D E A).double_roof _ f
  apply (P.map_isIso ha).cancel_left.mp
  rw [← P.map_seq,hf,h,h]
  exact (congrArg Q.map hf.symm).trans (Q.map_seq _ _)

theorem slide_wr (f : t.stock.arr X Y) :
    u.stock.A.wr (slide r s t u X Y f) (tandemT r A Z) =
      slide r s t u _ _ (t.stock.A.wr f Z) := by
  obtain ⟨_,rfl⟩ := doubleRoll_surj s t X Y f
  rw [double_wr,slide_raw,slide_raw,u.wr]
  rfl

@[instance_reducible]
def collapse : Gate t.stock u.stock :=
  build (tandemT r A) (fun f => slide r s t u _ _ f)
    (fun {X Y Z} f g => (tandem r W.C).map_seq
      (X := t.stock.F X) (Y := t.stock.F Y) (Z := t.stock.F Z) f g)
    (fun {X Y} f g => (tandem r W.C).map_add
      (X := t.stock.F X) (Y := t.stock.F Y) f g)
    (fun _ => slide_pas r s t u _ _ _)
    (by
      intro _ _ _ _
      rw [tandemT_mul,tandemT_mul,AF.map_aid,AF.map_aid,Mor.seq_aid]
      exact (slide_wr r s t u _ _ _ _).trans (Mor.aid_seq _).symm)
    (by
      intro X
      rw [t.rank_eq,u.rank_eq]
      exact ((tandem_scales r A).len_eq X).symm)

theorem collapse_roll (f) :
    (collapse r s t u).map (doubleRoll s t X Y f) =
      u.roll _ _ (fun k => f (r k).1 (r k).2) :=
  slide_raw r s t u X Y f

theorem collapse_moves (m : I → J → S.Move) :
    (collapse r s t u).Moves (D.cls fun i => E.cls (m i))
      (F.cls fun k => m (r k).1 (r k).2) := by
  intro X Y f
  obtain ⟨_,rfl⟩ := doubleRoll_surj s t X Y f
  rw [double_move,collapse_roll,collapse_roll,u.move]

theorem collapse_send (x : I → J → Shelf W) :
    (collapse r s t u).send (entry t (fun i => entry s (x i))) =
      entry u (fun k => x (r k).1 (r k).2) := by
  apply (u.stock.F.map_isIso (collapse r s t u).j.unit.hom_isIso).cancel_right.mp
  have e : (collapse r s t u).j.unit.hom = aid _ := tandemT_unit r A
  rw [send_unit,e,AF.map_aid,Mor.seq_aid]
  exact (Mor.aid_seq _).trans (collapse_roll r s t u (tUnit _) (tUnit _) x)

end Gate
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

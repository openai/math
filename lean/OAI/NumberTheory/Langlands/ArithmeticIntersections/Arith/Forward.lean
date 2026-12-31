module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReindexAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChartModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ALim.FactorG
import OAI.NumberTheory.Langlands.SeqRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain

/-!
# Preparing induced maps to other limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


  {J : Type} {V : UFrame J} {R' : J → Arith}
  {T L T' L' E : Arith} {s : Map T L} {s' : Map T' L'}
  {l : ALim U R s} {l' : ALim V R' s'}
  {r : V.Reindex U} {m : ∀ j, Map (R (r j)) (R' j)}

namespace Forward

section

variable (r : V.Reindex U) (m : ∀ j, Map (R (r j)) (R' j))

@[instance_reducible]
def coord (j : J) : TFun (GSeq U R) (R' j).G where
  toAF := (U.seqEval _ (r j)).seq (m j).g
  mul X Y := (m j).gT.mul (X.1 (r j)) (Y.1 (r j))
  unit := (m j).gT.unit
  mul_nat f g := (m j).gT.mul_nat ((U.seqEval _ _).map f) ((U.seqEval _ _).map g)
  assoc X Y Z := (m j).gT.assoc (X.1 _) (Y.1 _) (Z.1 _)
  braid X Y := (m j).gT.braid (X.1 _) (Y.1 _)
  lunit X := (m j).gT.lunit (X.1 _)
  runit X := (m j).gT.runit (X.1 _)

@[instance_reducible]
def stamp : Stamp V R' (GSeq U R) where
  g := coord r m
  exact j := by exact (U.seqEval_exact _).seq (m j).exactG
  bound X := by
    obtain ⟨c,h⟩ := X.2
    exact ⟨c,(r.tendsto.eventually h).mono
      fun j hj => ((m j).rank_eq (X.1 (r j))).le.trans hj⟩

structure Data (l : ALim U R s) (l' : ALim V R' s') extends Tail l ((stamp r m).F l') where
  rank (Y) : L'.rank (F Y) = L.rank Y

theorem exists_data [Serre.Available.{0}] (l : ALim U R s) (l' : ALim V R' s') :
    Nonempty (Data r m l l') := by
  let d := stamp r m
  have z (X : GSeq U R) : L'.rank (d.F l' X) = L.rank (l.g X) :=
    tendsto_nhds_unique (d.rank_F l' X)
      (((l.rank X).comp r.tendsto).congr (fun j => ((m j).rank_eq _).symm))
  have h (X : GSeq U R) :
      Tendsto (fun i => (R i).rank (X.1 i)) U.f (𝓝 (L'.rank (d.F l' X))) := by
    rw [z]; exact l.rank X
  obtain ⟨F,hF,hR,⟨i⟩⟩ := l.factorRank _ (d.exact_F l') h
  exact ⟨⟨⟨F,hF,i⟩,hR⟩⟩

end

namespace Data

variable (d : Data r m l l')
  {A C : ∀ i, (R i).Bundle} {B D : T.Bundle}
  (a : Bridge l.pass A B) (b : Bridge l.pass C D)

def raw : Raw l' (fun j => (m j).g (A (r j)).gen) (d.fn B.gen) :=
  ((stamp r m).point l' a.ui.gen).via (d.edge a)

theorem map_eq (f : ∀ i, Mor (A i).obj (C i).obj) :
    (d.raw a).map (d.raw b) (fun j =>
      ((m j).bundle (A (r j))).map ((m j).bundle (C (r j))) ((m j).c.map (f (r j)))) =
      d.fn.map (B.map D (a.mor b f)) := by
  simp_rw [AddMap.bundle_map]
  rw [raw,raw,Raw.via_map]
  erw [(stamp r m).map l' (U.seqMor a.ui.gen b.ui.gen (fun i => (A i).map (C i) (f i)))]
  exact d.edge_map ..

theorem cut_eq {p q} (e : a.Cut p q) :
    (d.raw a).cut (fun j => (m j).g.sub (p (r j))) = d.fn.sub q := by
  have he (j) : (m j).g.sub (p (r j)) =
      ((stamp r m).g j).sub (U.seqCut a.ui.gen p) := by
    erw [(U.seqEval_exact _).seq_sub,U.sub_seqCut]
  simp_rw [he]
  erw [raw,Raw.via_cut,(stamp r m).cut]
  exact d.edge_cut a e


private theorem suffix {P Q : ∀ j, (R' j).G} {X Y Z : L'.G}
    (x : Raw l' P X) (y : Raw l' Q Y) (i : IsoA Y X) (j : IsoA X Z)
    {f} (h : x.map (y.via i) f = aid _) :
    x.map (y.via (i.trans j)) f = j.hom := by
  rw [← Raw.via_via,← x.via_refl,Raw.via_map,h]; simp

theorem unit :
    (Raw.unit l').map (d.raw l.pass.unit) (fun j => (m j).gT.unit.hom) =
      d.fn.unit.hom := by
  erw [raw,d.edge_unit]
  exact suffix _ _ _ _ ((stamp r m).via_unit l')

theorem tensor :
    ((d.raw a).tensor (d.raw b)).map (d.raw (a.tensor b))
      (fun j => ((m j).gT.mul _ _).hom) = (d.fn.mul _ _).hom := by
  erw [raw,raw,raw,d.edge_tensor]
  exact suffix _ _ _ _ ((stamp r m).via_tensor l' (d.edge a) (d.edge b))

theorem bip :
    ((d.raw a).bip (d.raw b)).map (d.raw (a.bip b))
      (fun j => ((m j).g.bipIso _ _).inv) = (d.fn.bipIso _ _).inv := by
  erw [raw,raw,raw,d.edge_bip]
  exact suffix _ _ _ _ ((stamp r m).via_bip l' (d.edge a) (d.edge b))


theorem unit_t :
    (Raw.unit l').map (d.raw l.pass.unit)
      (fun j => (R' j).unit.map ((m j).bundle (R (r j)).unit) (m j).tc.unit.hom) =
      d.fn.unit.hom := by
  simp_rw [TMap.unit_hom]; exact d.unit

theorem tensor_t :
    ((d.raw a).tensor (d.raw b)).map (d.raw (a.tensor b))
      (fun j => (((m j).bundle (A (r j))).tensor ((m j).bundle (C (r j)))).map
        ((m j).bundle ((A (r j)).tensor (C (r j)))) ((m j).tc.mul _ _).hom) =
      (d.fn.mul _ _).hom := by
  simp_rw [TMap.mul_hom]; exact d.tensor ..

inductive Mark (d : Data r m l l') :
    ∀ (B : T.Bundle) (M : ∀ j, (R' j).Bundle),
      Raw l' (fun j => (M j).gen) (d.fn B.gen) → Prop where
  | hit {A : _} {B : _} (a : Bridge l.pass A B) :
      Mark d B (fun j => (m j).bundle (A (r j))) (d.raw a)

@[instance_reducible]
def chart (d : Data r m l l') (h : ∀ᶠ j in V.f, (m j).Strong) : Chart l' d.fn where
  exact := d.exact_fn
  rank Y := (d.rank (s.g Y)).trans (s.rank_eq _)
  calibrated := by have := l.coherent; exact .self T
  mark := d.Mark
  cover B := by
    obtain ⟨_,⟨a⟩⟩ := l.exists_bridge B
    exact ⟨_,_,.hit a⟩
  ui := by
    rintro _ _ _ ⟨a⟩
    exact (a.ui.reindex r).map m h

  test := by
    rintro B _ _ (@⟨A,_,a⟩)
    choose q hq using a.exists_Cut
    refine ⟨fun p j => (m j).g.sub (q p (r j)), fun p => d.cut_eq a (hq p), ?_⟩
    intro J t
    have z := a.tendsto_tiltSup J (fun k => hq k.2)
      (c := fun k _ => k.1) (d := Prod.fst) (fun _ => tendsto_const_nhds)
      (x := t) (t := fun _ => t) tendsto_const_nhds
    rw [show (J.map fun k => (k.1,k.2)) = J by simp] at z
    refine (z.comp r.tendsto).congr' ?_
    filter_upwards [h] with j hj
    simp only [Function.comp_apply,← hj (A _) (J.map _),List.map_map]; rfl
  unit := by
    exact ⟨_,_,.hit l.pass.unit,fun j => (m j).tc.unit.hom,
      Filter.Eventually.of_forall (fun _ => IsoA.hom_isIso _),d.unit_t⟩
  tensor := by
    rintro _ _ _ _ _ _ ⟨a⟩ ⟨b⟩
    exact ⟨_,_,.hit (a.tensor b), fun j => ((m j).tc.mul _ _).hom,
      Filter.Eventually.of_forall (fun _ => IsoA.hom_isIso _),d.tensor_t ..⟩
  bip := by
    rintro _ _ _ _ _ _ ⟨a⟩ ⟨b⟩
    refine ⟨_,_,.hit (a.bip b),fun j => ((m j).c.bipIso _ _).inv,
      Filter.Eventually.of_forall (fun _ => IsoA.inv_isIso _),?_⟩
    simp_rw [AddMap.bundle_bipIso_inv]; exact d.bip ..

end Data

section

variable {l' : ALim V (fun j => R (r j)) s'} {p : Passage V (fun j => R (r j)) E}
  {d : Data r (fun _ => Map.id _) l l'}
  {A : ∀ i, (R i).Bundle} {B : T.Bundle}

theorem Data.mark_id (d : Data r (fun _ => Map.id _) l l') (a : Bridge l.pass A B) :
    d.Mark B (fun j => A (r j)) (d.raw a) := by
  let z (i : ∀ j, IsoA ((R (r j)).η (A (r j)).obj) (A (r j)).gen) :=
    d.Mark B (fun j => {A (r j) with iso := i j}) (d.raw a)
  exact (congrArg z (funext fun _ => Map.id_bundle_iso _)).mp (.hit a)

def reindex (q : Chart.Signal (d.chart (Filter.Eventually.of_forall (fun _ =>
      Map.id_strong _))) p) :
    Reindexing r l.pass p q.m where
  strong := q.strong
  bridge a := q.bridge (d.mark_id a)
  cut a x _ e := q.cut (q.sends _) <| by
    rw [← d.cut_eq a e]
    exact congrArg _ (funext (fun _ => (AF.id_sub _).symm))
  mor {A B C D} a b f := q.mor (q.sends _) (q.sends _) _ _ <| by
    have z := d.map_eq a b f
    simp_rw [AddMap.bundle_map] at z; exact z
  tensor a b := q.unique (q.sends _) <| by
    erw [Raw.eq_via _ _ _ (d.tensor a b)]
    exact q.tensorSent (q.sends _) (q.sends _)
  unit := q.unique (q.sends _) <| by
    erw [Raw.eq_via _ _ _ d.unit]
    exact q.unitSent


theorem exists_reindex [Serre.Available.{0}] [LiftAPI] (r : V.Reindex U)
    (l : ALim U R s) (p : Passage V (fun j => R (r j)) E) (h : Routes T p.s) :
    ∃ n, Nonempty (Reindexing r l.pass p n) := by
  obtain ⟨d⟩ := exists_data r (fun _ => Map.id _) l p.core
  obtain ⟨q⟩ := Chart.exists_signal p (d.chart (Filter.Eventually.of_forall
    (fun _ => Map.id_strong _))) h
  exact ⟨_,⟨reindex q⟩⟩

end

end Forward

theorem reindexAPI [Serre.Available.{0}] [LiftAPI] [TrimFactorAPI] : ReindexAPI where
  wide r l l' := Forward.exists_reindex r l l'.pass (Routes.id _ _)
  reindex r l q := Forward.exists_reindex r l q (q.core.routes _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

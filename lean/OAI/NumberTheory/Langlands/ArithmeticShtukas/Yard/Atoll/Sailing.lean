module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Reef
public import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Atoll API — both postings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac ENNReal Topology
open Depths LatticeModifications Filter

variable [Serre.Available.{0}]

namespace Atoll

variable {I : Type} (s : Atoll I)

variable [Brew]

@[instance_reducible] def F : AF s.d.plan.cat s.post.plan.cat :=
  s.reef_full.lift s.reef_faithful s.coconut
    (fun X => s.post.obj fun k => ((s.wide (X.rep k.1)).rep k.2).op)
    (fun _ => IsoA.refl _)

lemma reef_F_map {X Y} (f : Mor X Y) :
    s.reef.map (s.F.map f) = s.coconut.map f :=
  (s.reef_full.map_lift_map s.reef_faithful s.coconut
    (fun X => s.F X) (fun _ => IsoA.refl _) f).trans
    ((Mor.aid_seq _).trans (Mor.seq_aid _))

lemma F_faithful : s.F.Faithful :=
  fun _ _ _ _ h => s.coconut_faithful
    ((s.reef_F_map _).symm.trans ((congrArg _ h).trans (s.reef_F_map _)))

lemma F_elen (X) : elen _ (s.F X) = elen _ X :=
  (s.reef_elen _).symm.trans (s.coconut_elen X)

lemma F_exact : s.F.Exact := by
  refine AF.Exact.of_seq ?_ s.reef_faithful
  intro _ _ _ f g h
  rw [AF.seq_map, AF.seq_map, reef_F_map, reef_F_map]
  exact s.coconut_exact h

lemma reef_F_sub {X} (p : Sb X) :
    s.reef.sub (s.F.sub p) = s.coconut.sub p :=
  (s.reef_exact.sub_range (s.F.map p.incl)).trans
    (congrArg Mor.range (s.reef_F_map p.incl))

lemma unfold_map (X Y : s.d.plan.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (g : ∀ k, Mor ((s.F X).rep k) ((s.F Y).rep k))
    (h : ∀ᶠ i in s.U.f, Aperture.incl.map (f i) =
      (s.jar.map (s.wide (Y.rep i)) (s.wide (X.rep i))
        (fun j => (g ⟨i,j⟩).unop)).op) :
    s.F.map (s.d.plan.map X Y f) = s.post.plan.map (s.F X) (s.F Y) g := by
  apply s.reef_faithful
  refine ((s.reef_F_map _).trans (s.coconut_map ..)).trans
    (Eq.trans ?_ (s.reef_map ..).symm)
  refine s.shell.map_congr_ae _ _ (h.mono fun i hi => ?_)
  exact (congrArg s.jam.op.map hi).trans (congrArg Mor.op (s.jam_map ..))

lemma unfold_sub (X : s.d.plan.cat) (p : ∀ i, Sb (X.rep i))
    (r : ∀ k, Sb ((s.F X).rep k))
    (h : ∀ᶠ i in s.U.f, Aperture.incl.sub (p i) =
      (s.jar.sub (s.wide (X.rep i)) (fun j => (r ⟨i,j⟩).unop)).op) :
    s.F.sub (s.d.plan.sub X p) = s.post.plan.sub (s.F X) r := by
  apply s.reef_faithful.sub_injective
  refine ((s.reef_F_sub _).trans (s.coconut_sub ..)).trans
    (Eq.trans ?_ (s.reef_sub ..).symm)
  refine s.shell.sub_congr_ae _ (h.mono fun i hi => ?_)
  exact ((Aperture.exact _ _).seq_sub ..).trans <|
    (congrArg s.jam.op.sub hi).trans <|
      (s.jam_exact.op_sub _).symm.trans (congrArg Sb.op (s.jam_sub ..))

variable (X Y : I → s.N)

abbrev dv := s.d.obj fun i => (s.hold i).F (X i)

abbrev av := s.a.obj fun k =>
  (s.hold k.1).G ((s.hold k.1).peek k.2 (X k.1))

lemma load_map (f : ∀ k, Mor ((s.av X).rep k) ((s.av Y).rep k)) :
    s.F.map (s.d.plan.map (s.dv X) (s.dv Y)
      (fun i => (s.hold i).load (X i) (Y i) (fun j => f ⟨i,j⟩))) =
    s.G.map (s.a.plan.map (s.av X) (s.av Y) f) :=
  Eq.trans (s.unfold_map _ _ _ _ (.of_forall fun _ => rfl)) (s.G_map ..).symm

lemma ship_sub [Wires.ExtensionKit.{0,0}] (p : ∀ k, Sb ((s.av X).rep k)) :
    s.F.sub (s.d.plan.sub (s.dv X)
      (fun i => (s.hold i).ship (X i) (fun j => p ⟨i,j⟩))) =
    s.G.sub (s.a.plan.sub (s.av X) p) := by
  rw [G_sub]
  refine s.unfold_sub _ _ _ (.of_forall fun i => ?_)
  exact (s.hold i).spread_ship (X i) (fun j => p ⟨i,j⟩)

end Atoll

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

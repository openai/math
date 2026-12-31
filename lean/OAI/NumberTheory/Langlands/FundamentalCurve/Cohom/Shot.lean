module

public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.FundamentalCurve.CohomBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Presenting calculations in prolongation by their stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open CategoryTheory.Langlands

open scoped Ac Topology ENNReal
open Prolongation Filter

universe u
variable [Serre.Available.{u}]
    {H : Ac.{u}} [Abel H] [Measured H]

structure Shot (X : Prolongation H) where
  seq : SeqA H
  iso : IsoA (Q H seq) X

namespace Shot

variable {X Y : Prolongation H}

abbrev atN (x : Shot X) (n) := SeqA.ev n x.seq

def Pose (x : Shot X) (y : Shot Y) (f : Mor X Y) (g : ∀ n, Mor (x.atN n) (y.atN n)) : Prop :=
  ∃ u : Mor x.seq y.seq, (∀ n, (SeqA.ev n).map u = g n) ∧
    (Q H).map u ≫ₐ y.iso.hom = x.iso.hom ≫ₐ f

def Veil (x : Shot X) (S : Sb X) (s : ∀ n, Sb (x.atN n)) : Prop :=
  ∃ t, (∀ n, (SeqA.ev n).sub t = s n) ∧ x.iso.hom.push ((Q H).sub t) = S


def plain (s : SeqA H) : Shot (Q H s) := ⟨s,.refl _⟩

abbrev const (X : H) : Shot (inc H X) := plain (SeqA.const H X)

theorem const_map {A B : H} (f : Mor A B) :
    (const A).Pose (const B) ((inc H).map f) (fun _ => f) :=
  ⟨(SeqA.const H).map f, fun _ => rfl,
    (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩

variable {W Z : Prolongation H}
    {w : Shot W} {x : Shot X} {y : Shot Y} {z : Shot Z}
    {f : Mor X Y} {f' : ∀ n, Mor (x.atN n) (y.atN n)}
    {S : Sb X} {S' : ∀ n, Sb (x.atN n)}

theorem Pose.seq {g : Mor Y Z} {g'} (h : x.Pose y f f') (k : y.Pose z g g') :
    x.Pose z (f ≫ₐ g) (fun n => f' n ≫ₐ g' n) := by
  obtain ⟨u,h1,h2⟩ := h; obtain ⟨v,k1,k2⟩ := k
  exact ⟨u ≫ₐ v, fun n => by rw [AF.map_seq,h1,k1], by
    rw [AF.map_seq,Mor.seq_assoc,k2,← Mor.seq_assoc,h2,Mor.seq_assoc]⟩

theorem id (x : Shot X) : x.Pose x (aid X) (fun _ => aid _) :=
  ⟨aid _, fun _ => AF.map_aid .., by simp⟩

theorem Pose.eq {g g'} (h : x.Pose y f f') (k : x.Pose y g g') (he : ∀ n, f' n = g' n) :
    f = g := by
  obtain ⟨u,h1,h2⟩ := h; obtain ⟨v,k1,k2⟩ := k
  have huv : u = v := SeqA.shape.ext fun n => (h1 n).trans ((he n).trans (k1 n).symm)
  exact x.iso.hom_epic.cancel.mp (by rw [← h2, huv, k2])

theorem pose_exists
    (h : ∀ n, f' n ≫ₐ SeqA.step y.seq n = SeqA.step x.seq n ≫ₐ f' (n+1)) :
    ∃ f, x.Pose y f f' :=
  let u : Mor x.seq y.seq := SeqA.shape.hom f' h
  ⟨x.iso.inv ≫ₐ (Q H).map u ≫ₐ y.iso.hom, u, fun _ => rfl, by simp⟩

theorem Pose.monic (h : x.Pose y f f') (hm : ∀ n, (f' n).Monic) : f.Monic := by
  obtain ⟨u,h1,h2⟩ := h
  have hu : u.Monic := SeqA.shape.monic_iff.mpr fun n => (h1 n).symm ▸ hm n
  have : f = x.iso.inv ≫ₐ (Q H).map u ≫ₐ y.iso.hom := by simp [h2]
  rw [this]
  exact x.iso.inv_monic.seq (((Q_exact _).map_monic hu).seq y.iso.hom_monic)

theorem Veil.push (k : x.Veil S S') (h : x.Pose y f f') :
    y.Veil (f.push S) (fun n => (f' n).push (S' n)) := by
  obtain ⟨u,h1,h2⟩ := h; obtain ⟨t,k1,rfl⟩ := k
  exact ⟨u.push t,fun n => by
    rw [(SeqA.shape.eval_exact n).sub_push,h1,k1], by
    rw [(Q_exact _).sub_push, ← Mor.seq_push, h2, Mor.seq_push]⟩

theorem Veil.pull {S S'} (k : y.Veil S S') (h : x.Pose y f f') :
    x.Veil (f.pull S) (fun n => (f' n).pull (S' n)) := by
  obtain ⟨u,h1,h2⟩ := h; obtain ⟨t,k1,rfl⟩ := k
  refine ⟨u.pull t,fun n => by rw [(SeqA.shape.eval_exact n).sub_pull,h1,k1],?_⟩
  rw [(Q_exact _).sub_pull]
  apply x.iso.hom_epic.pull_injective
  rw [x.iso.hom_monic.pull_push, ← Mor.seq_pull, ← h2, Mor.seq_pull,
    y.iso.hom_monic.pull_push]

theorem Veil.inf {T T'} (h : x.Veil S S') (k : x.Veil T T') :
    x.Veil (S ⊓ T) (fun n => S' n ⊓ T' n) := by
  obtain ⟨s,h1,rfl⟩ := h; obtain ⟨t,k1,rfl⟩ := k
  exact ⟨s ⊓ t,fun n => by rw [(SeqA.shape.eval_exact n).sub_inf,h1,k1], by
    rw [(Q_exact _).sub_inf,x.iso.hom_monic.push_inf]⟩


theorem Veil.sup {T T'} (h : x.Veil S S') (k : x.Veil T T') :
    x.Veil (S ⊔ T) (fun n => S' n ⊔ T' n) := by
  obtain ⟨s,h1,rfl⟩ := h; obtain ⟨t,k1,rfl⟩ := k
  exact ⟨s ⊔ t,fun n => by rw [(SeqA.shape.eval_exact n).sub_sup,h1,k1], by
    rw [(Q_exact _).sub_sup,Mor.push_sup]⟩

theorem top (x : Shot X) : x.Veil ⊤ (fun _ => ⊤) :=
  ⟨⊤,fun _ => by simp,by simp [x.iso.hom_epic.range]⟩

theorem bot (x : Shot X) : x.Veil ⊥ (fun _ => ⊥) :=
  ⟨⊥,fun _ => by simp,by simp⟩
end Shot
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

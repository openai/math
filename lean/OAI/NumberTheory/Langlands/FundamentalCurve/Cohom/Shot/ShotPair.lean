module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot
public import OAI.NumberTheory.Langlands.AF.Frame

/-!
# Pair stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Shot

open CategoryTheory.Langlands

universe u
variable [Serre.Available.{u}]
    {H : Ac.{u}} [Abel H] [Measured H]
    {W X Y Z : Prolongation H}
    {w : Shot W} {x : Shot X} {y : Shot Y} {z : Shot Z}
    {f : Mor X Y} {f' : ∀ n, Mor (x.atN n) (y.atN n)}
    {S : Sb X} {S' : ∀ n, Sb (x.atN n)}

abbrev pair (x : Shot X) (y : Shot Y) : Shot (bip X Y) :=
  ⟨bip x.seq y.seq,(Q H).bipFrame x.iso y.iso⟩

theorem fst (x : Shot X) (y : Shot Y) :
    (x.pair y).Pose x bip.fst (fun _ => bip.fst) :=
  ⟨bip.fst, fun _ => rfl, ((Q H).bipFrame_fst x.iso y.iso).symm⟩

theorem snd (x : Shot X) (y : Shot Y) :
    (x.pair y).Pose y bip.snd (fun _ => bip.snd) :=
  ⟨bip.snd, fun _ => rfl, ((Q H).bipFrame_snd x.iso y.iso).symm⟩

theorem Veil.prod {T T'} (h : x.Veil S S') (k : y.Veil T T') :
    (x.pair y).Veil (S.prod T) (fun n => (S' n).prod (T' n)) :=
  (h.pull (x.fst y)).inf (k.pull (x.snd y))

theorem pose_iff :
    x.Pose y f f' ↔ ∃ u, (∀ n, (SeqA.ev n).map u = f' n) ∧
      (Q H).atMor x.iso y.iso u = f := by
  simp only [Pose,AF.atMor_eq_iff]

theorem Pose.neg (h : x.Pose y f f') :
    x.Pose y (-f) (fun n => -f' n) := by
  obtain ⟨u,hu,rfl⟩ := pose_iff.mp h
  exact pose_iff.mpr ⟨-u,fun n => by rw [AF.map_neg,hu],AF.atMor_neg ..⟩

theorem Pose.lift (h : x.Pose y f f') {g g'} (k : x.Pose z g g') :
    x.Pose (y.pair z) (bip.lift f g) (fun n => bip.lift (f' n) (g' n)) := by
  obtain ⟨u,hu,rfl⟩ := pose_iff.mp h
  obtain ⟨v,hv,rfl⟩ := pose_iff.mp k
  exact pose_iff.mpr ⟨bip.lift u v,fun n => by rw [← hu, ← hv]; rfl, AF.atMor_lift ..⟩

theorem Pose.desc (h : x.Pose y f f') {g g'} (k : z.Pose y g g') :
    (x.pair z).Pose y (bip.desc f g) (fun n => bip.desc (f' n) (g' n)) := by
  obtain ⟨u,hu,rfl⟩ := pose_iff.mp h
  obtain ⟨v,hv,rfl⟩ := pose_iff.mp k
  exact pose_iff.mpr ⟨bip.desc u v,fun n => by rw [← hu, ← hv]; rfl, AF.atMor_desc ..⟩
end Shot
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

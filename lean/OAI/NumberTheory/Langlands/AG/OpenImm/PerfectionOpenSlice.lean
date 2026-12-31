module

public import OAI.NumberTheory.Langlands.RelativeLocal
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # Detecting an open slice in a perfect space -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y}

lemma OpenImm.perfectLocal (h : OpenImm f) [PerfectLocal p Y] : PerfectLocal p X := by
  refine .relative p f fun A _ i => ?_
  have := h.representable (pb.isPullback f i)
  have := (h.base (pb.isPullback _ i)).isPerfect p
  infer_instance

variable {p} {U V : Space k} {a : U ⟶ X} {b : V ⟶ Y} {j : U ⟶ V}
    [Zariski U] [Zariski V] [PerfectLocal p U] [PerfectLocal p V]

lemma OpenImm.perfect_pb (h : OpenImm f) (ha : PerfectEquiv p a) (hb : PerfectEquiv p b)
    (e : a ≫ f = j ≫ b) :
    IsPullback a j f b := by
  have u := h.base (pb.isPullback _ b)
  have := u.perfectLocal p
  have := u.relZariski.dom
  have : IsIso (pb.lift a j e) := PerfectEquiv.isIso
    (.of_comp_right ha (hb.base (pb.isPullback f b).flip))
  have w : IsPullback (pb.lift a j e) j (pb.snd ..) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  exact w.paste_horiz (pb.isPullback ..)

end OAI.NumberTheory.Langlands.AG

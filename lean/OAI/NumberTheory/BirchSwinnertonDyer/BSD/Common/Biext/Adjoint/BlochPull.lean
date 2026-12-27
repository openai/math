module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Graph.GraphOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
open FrameGrid

variable {R S : Type} [CommRing R] [CommRing S]
  {A B C D : GS R} {P : Biext A B} {Q : Biext C D}
  {ι : Type} [Finite ι] {q : ι → B.pts R} {r : ι → D.pts R}
  {f : A ⟶ C} {g : D ⟶ B}

namespace Biext.Adjoint

variable (u : P.Adjoint Q f g)
  (e : ∀ i, g.app (algebraMap R R) (r i) = q i)
  (a : R →+* S)

omit [Finite ι] in
include e in
theorem eq_map (i) :
    g.app a (D.map a rfl (r i)) = B.map a rfl (q i) :=
  (g.naturality (f := algebraMap R R) (g := a) a rfl (r i)).trans (congrArg (B.map a rfl) (e i))

def pushPt (x : (P.bloch q).pt a) : (Q.bloch r).pt a :=
  ⟨f.app a x.base, fun i =>
    (u.graph a).push (x.frame i) (D.map a rfl (r i)) (by rw [eq_map e a i, x.snd]),
    by simp, by simp⟩

theorem rel_pushPt (x i) :
    (u.graph a).rel (x.frame i) ((u.pushPt e a x).frame i) :=
  (u.graph a).rel_push _ _ (by rw [eq_map e, x.snd])

/-- Pulling back a Bloch extension along f corresponds to composing
the tuple of points with g. This is the map from the pullback. -/
def blochPull : P.bloch q ⟶ Q.bloch r where
  app b := AddMonoidHom.mk' (u.pushPt e b) (by
    intro x y
    refine bloch_ext _ _ (map_add (f.app b) x.base y.base) (fun i => ?_)
    apply (u.graph b).right_unique (rel_pushPt ..) _ (by simp)
    rw [bloch_frame_add,bloch_frame_add]
    exact (u.graph b).add_h (rel_pushPt ..) (rel_pushPt ..) (by simp))
  naturality {S T} _ _ {b c} j h x := by
    change u.pushPt e c _ = (Q.bloch r).map _ _ (u.pushPt e b _)
    refine bloch_ext _ _ (f.naturality j h x.base) (fun i => ?_)
    exact (u.graph c).right_unique (rel_pushPt ..) (u.naturality j h (rel_pushPt ..)) (by simp only [BlochPt.snd])

theorem rel_blochPull (x i) :
    (u.graph a).rel (x.frame i) (((u.blochPull e).app a x).frame i) :=
  rel_pushPt u e a x i

@[simp] theorem blochPull_base (x) :
    ((u.blochPull e).app a x).base = f.app a x.base := rfl

theorem blochPull_proj :
    u.blochPull e ≫ Q.blochProj r = P.blochProj q ≫ f := rfl

theorem blochPull_incl :
    P.blochIncl q ≫ u.blochPull e = Q.blochIncl r := by
  refine GS.hom_ext (fun b x => ?_)
  rw [GS.comp_app]
  refine bloch_ext _ _ (by simp) (fun i => ?_)
  apply (u.graph b).right_unique (rel_blochPull ..) _ (by simp only [BlochPt.snd])
  rw [blochIncl_frame, blochIncl_frame, ← eq_map e]
  exact (u.graph b).smul _ ((u.graph b).zero_h _)

/-- Cartesian on all points. -/
theorem existsUnique_blochPull (b) (y : (Q.bloch r).pt a) (h : y.base = f.app a b) :
    ∃! x, x.base = b ∧ (u.blochPull e).app a x = y := by
  choose w hw rw' using fun i => ((u.graph a).back (y.frame i) b (by simp [h])).exists
  let x : (P.bloch q).pt a := ⟨b,w,hw, fun i => by rw [(u.graph a).snd (rw' i), y.snd, eq_map e]⟩
  refine ⟨x, ⟨rfl,bloch_ext _ _ h.symm (fun i =>
    (u.graph a).right_unique (u.rel_blochPull e a x i) (rw' i) (by simp))⟩, ?_⟩
  rintro z ⟨hz,eq⟩
  refine bloch_ext _ _ hz (fun i => ?_)
  have t := u.rel_blochPull e a z i
  rw [eq] at t
  exact (u.graph a).left_unique t (rw' i) (by rw [z.fst,hz,hw])

theorem blochPull_bijective (h : Function.Bijective (f.app a)) :
    Function.Bijective ((u.blochPull e).app a) := by
  constructor
  · intro x z k
    have hb : x.base = z.base := h.1 congr(($k).base)
    exact (u.existsUnique_blochPull e a z.base _ rfl).unique ⟨hb,k⟩ ⟨rfl,rfl⟩
  · intro y
    obtain ⟨b,hb⟩ := h.2 y.base
    obtain ⟨x,_,hx⟩ := (u.existsUnique_blochPull e a b y hb.symm).exists
    exact ⟨x,hx⟩

instance [IsIso f] : IsIso (u.blochPull e) :=
  inferInstanceAs (IsIso (GS.isoOfBijective _
    (fun a => u.blochPull_bijective e a (GS.isoPt (asIso f) a).bijective)).hom)

end Biext.Adjoint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

module

public import OAI.NumberTheory.Langlands.AG.Orbit.Free
public import OAI.NumberTheory.Langlands.AG.PerfectionStage

/-!
# Mixed stage readiness
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Langlands

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}


section

variable {X Y Z X' Y' Z' W W' : Space k}

/-- A morphism of fiber products with iso on the base. -/
lemma affine_pb
    {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y} (s : IsPullback a b f g)
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {a' : W' ⟶ X'} {b' : W' ⟶ Y'}
    (s' : IsPullback a' b' f' g')
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'} {w : W ⟶ W'} [IsIso z]
    (fx : f ≫ z = x ≫ f') (gy : g ≫ z = y ≫ g')
    (ax : w ≫ a' = a ≫ x) (by' : w ≫ b' = b ≫ y)
    (hx : Affine x) (hy : Affine y) :
    Affine w := by
  have q : IsPullback a b (x ≫ f') (y ≫ g') := by
    rw [← fx,← gy]
    have h : IsPullback f (𝟙 _) z (f ≫ z) :=
      .of_vert_isIso (by simp)
    simpa using s.flip.paste_vert h |>.flip
  have t := pb.isPullback x a'
  have sq : IsPullback (pb.fst x a') (pb.snd x a' ≫ b') (x ≫ f') g' :=
    t.paste_vert s'
  obtain ⟨u,i,j⟩ := t.exists_lift a w ax.symm
  have h : IsPullback u b (pb.snd x a' ≫ b') y := IsPullback.of_right
    (by rw [i]; exact q) (by rw [←Category.assoc,j,by']) sq
  rw [← j]
  exact (hy.base h.flip).comp (hx.base t)

end

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]


def Rootwise (X : Space k) := ∀ n, Affine (X.rootStep p n)

lemma root_iso (X : Space k) [IsPerfect p X] (n : ℕ) : IsIso (X.rootStep p n) := by
  have : IsPerfect p (X.rootStage p n) := by
    induction n with
    | zero => exact ‹IsPerfect p X›
    | succ n ih => exact (OpenImm.of_isIso ((X.rootStage p n).rootProjHom p)).isPerfect p
  exact inferInstanceAs (IsIso ((X.rootStage p n).rootProjHom p))

lemma root_scheme [TargetLocal (k := k) Affine] (X : Space k) [IsScheme X] :
    Rootwise p X := by
  intro n
  have : IsScheme (X.rootStage p n) := by
    induction n with
    | zero => exact ‹IsScheme X›
    | succ n ih => exact (affine_rootProjHom p _).representable.scheme
  exact affine_rootProjHom p _

lemma Rootwise.pb {X Y Z W : Space k} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    [IsPerfect p Z] (hx : Rootwise p X) (hy : Rootwise p Y) (s : IsPullback a b f g) :
    Rootwise p W := by
  intro n
  have := root_iso p Z n
  exact affine_pb (z := Z.rootStep p n) (s.rootStage p _) (s.rootStage p _)
    (hom_ext (fun _ _ => (rootStep_naturality ..).symm))
    (hom_ext (fun _ _ => (rootStep_naturality ..).symm))
    (hom_ext (fun _ _ => rootStep_naturality ..))
    (hom_ext (fun _ _ => rootStep_naturality ..))
    (hx n) (hy n)

structure Abundant (X : Nest G) : Prop where
  live : LiveAtlas p X.space
  ready : Ready p X

variable {p} {X : Nest G}

lemma abundant (x : Clear p X) (s : SmoothAtlas p X.space) (n : X.gd.GoodNet) :
    Abundant p X := by
  have := x.space
  have := x.arr
  refine ⟨liveAtlas s,n,GD.cart_root_proj_perfect p _,fun i => ?_⟩
  have := root_iso p X.space i
  exact .of_isIso _

lemma Abundant.on [IsPerfect p B] (x : Abundant p X)
    (P : Probe G) (s : Sleek P.base) (r : Rootwise p P.space) :
    Abundant p (P.on X) := by
  have l := x.live.source (s.base (P.square X))
  refine ⟨l,?_,(P.cart X).root_proj p x.ready.cart,r.pb p x.ready.affine (P.square X)⟩
  obtain ⟨_,u,h,e,-⟩ := l
  refine {
    atlas := ⟨_,u.app (𝟙 _),by simpa,by simpa⟩
    src := x.ready.net.src.base (P.cart X).sq
    qc_src := x.ready.net.qc_src.base (P.cart X).sq
    qs_src := x.ready.net.qs_src.base (P.cart X).sq
    qs := (s.base (P.square X)).sep.quasiSeparated.comp x.ready.net.qs
  }

end Orbit
end OAI.NumberTheory.Langlands.AG

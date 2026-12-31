module

public import OAI.NumberTheory.Langlands.AG.Tiny.Trim
public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict

/-! # Descending equivariant morphisms -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tiny.Trim

open Space QC

variable {k : Type} [Field k] {X : Space k} {G : GD X}
    (D : Trim X)

private def actMap (M : EQC G) :
    (pull G.src).obj M.val ⟶ (pull G.tgt).obj M.val :=
  Hom.mk' (fun a => M.act (a := a) ⟨rfl, rfl⟩)
    (fun φ h m => (M.map_act φ _ _ _ _ h m).symm)

@[expose] def Fixed (G : GD X) : Prop :=
  ∀ n {A} (a : G.arr A), (D.cut n).mem (G.src.app a) → (D.cut n).mem (G.tgt.app a)

variable [AffineLimitLaw] [ChartedAPI k]

lemma lift_equivariant (hx : Charted X) (ha : Charted G.arr)
    (hf : D.Fixed G)
    {M N : EQC G} (hm : M.val.IsBundle)
    (u : (EQC.pull (G.restrictMap D.edge.ι)).obj M ⟶
      (EQC.pull (G.restrictMap D.edge.ι)).obj N) :
    ∃ n, ∃ v : (EQC.pull (G.restrictMap (D.cut n).ι)).obj M ⟶
      (EQC.pull (G.restrictMap (D.cut n).ι)).obj N,
      (pull (D.proj n)).map v.hom = u.hom := by
  obtain ⟨n, f, e⟩ := D.lift_hom hx hm (N := N.val) u.hom
  let T := D.pre G.src
  let c := (D.cut n).preimageMap G.src
  let d := (T.cut n).restrict _ G.tgt fun {_ a} h => hf n a h
  let b (L : EQC G) := (pull (T.cut n).ι).map (actMap L)
  obtain ⟨m, h, w⟩ := T.eq_hom ha n
    ((hm.pull G.src).pull (T.cut n).ι)
    (u := b M ≫ (pull d).map f)
    (v := (pull c).map f ≫ b N) (by
      ext A x a
      let y : D.edge.space A := ⟨_, x.2⟩
      let z : D.edge.space A :=
        ⟨_, (D.mem _).mpr fun i => hf i x.1 ((D.mem _).mp x.2 i)⟩
      let i : G.Edge x.1 y.1 z.1 := ⟨rfl, rfl⟩
      let j : (G.restrict D.edge.ι).Edge ⟨y, z, x.1, i⟩ y z := ⟨rfl, rfl⟩
      change ((pull (D.proj n)).map f).app z (M.act i a) =
        N.act i (((pull (D.proj n)).map f).app y a)
      erw [e]
      exact u.app_act j a)
  refine ⟨m, ⟨(pull (D.face h)).map f, ?_⟩, e⟩
  rintro A x y ⟨l, r, a, i⟩ ⟨e, g⟩ t
  change l = x at e
  change r = y at g
  subst l r
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  change G.Edge a x y at i
  rcases i with ⟨rfl, rfl⟩
  exact congrArg (fun g => g.app ⟨a, hx⟩ t) w

end OAI.NumberTheory.Langlands.AG.Tiny.Trim

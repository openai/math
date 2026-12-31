module

public import OAI.NumberTheory.Langlands.AG.Net.K.Tri
import OAI.NumberTheory.Langlands.AG.Net.K.KGlue
import OAI.NumberTheory.Langlands.AG.BComplex.Cone
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# The triangle relation is local

After transporting everything to a flat cover, a comparison with
a cone is given by linear equations (invertibility automatic).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P Q R : BComplex A} {P' Q' R' : BComplex B}
  {φ : A ⟶ B}

variable {x : ArrK P Q} {y : ArrK Q R} {z : ArrK R P.shift}
  {f : Hom P Q} {g : Hom Q R} {h : Hom R P.shift}
  {x' : ArrK P' Q'} {y' : ArrK Q' R'} {z' : ArrK R' P'.shift}
  {a : ArrK P P'} {b : ArrK Q Q'} {c : ArrK R R'}

def TriThere (x : ArrK P Q) (y : ArrK Q R) (z : ArrK R P.shift) (φ : A ⟶ B) : Prop :=
  ∃ (P' Q' R' : BComplex B) (a : ArrK P P') (b : ArrK Q Q') (c : ArrK R R')
    (x' : ArrK P' Q') (y' : ArrK Q' R') (z' : ArrK R' P'.shift),
    P'.IsPerf ∧ Q'.IsPerf ∧ R'.IsPerf ∧
    ⌊a⌋ₐ = φ ∧ ⌊b⌋ₐ = φ ∧ ⌊c⌋ₐ = φ ∧ Cart a ∧ Cart b ∧ Cart c ∧
    x ≫ₐ b = a ≫ₐ x' ∧ y ≫ₐ c = b ≫ₐ y' ∧ z ≫ₐ sh a = c ≫ₐ z' ∧ Tri x' y' z'

/-- A target for the system of equations. -/
private structure Test (f : Hom P Q) (y : ArrK Q R) (z : ArrK R P.shift)
    (φ : A ⟶ B) where
  U : BComplex B
  V : BComplex B
  c : ArrK R U
  d : ArrK P.shift V
  t : ArrK U V
  bc : ⌊c⌋ₐ = φ
  bd : ⌊d⌋ₐ = φ
  bt : ⌊t⌋ₐ = 𝟙 _
  cc : Cart c
  cd : Cart d
  comm : z ≫ₐ d = c ≫ₐ t
  solve : ∃ e, ⌊e⌋ₐ = φ ∧ cin f ≫ₐ e = y ≫ₐ c ∧ e ≫ₐ t = cout f ≫ₐ d
  auto (e) : ⌊e⌋ₐ = φ → cin f ≫ₐ e = y ≫ₐ c → e ≫ₐ t = cout f ≫ₐ d → Cart e

set_option backward.isDefEq.respectTransparency.types false in
private lemma test (p : P.IsPerf) (q : Q.IsPerf) (h : TriThere (vhit f) y z φ) :
    Nonempty (Test f y z φ) := by
  obtain ⟨_, _, _, a, b, c, x', y', z', p', q', r', ea, eb, ec, ca, cb, cc,
    mx, my, mz, t⟩ := h
  obtain ⟨g, rfl⟩ := exists_vhit x' t.bx
  obtain ⟨d, ed, cd, i, j⟩ := carry_cone p q p' q' ea eb ca cb mx
  refine ⟨⟨_, _, c, sh a, z', ec, ea, t.bz, cc, sh_cart ca, mz, ?_, ?_⟩⟩
  · obtain ⟨w, ew, _, u, v⟩ := t.compare
    exact ⟨d ≫ₐ w, by simp [ed, ew],
      by rw [← Fluid.assoc, i, Fluid.assoc, u, my], by rw [Fluid.assoc, v, j]⟩
  · intro e m u v
    obtain ⟨w, ew, rfl⟩ := cd.lift (𝟙 _) e (by rw [Category.comp_id, ed, m])
    refine cd.comp (t.auto_cart p' q' r' ew (cb.ext ?_ ?_) (cd.ext ?_ ?_))
    · simp [cin, vhit, ew, t.by_]
    · rw [← Fluid.assoc, ← i, Fluid.assoc, u, my]
    · simp [cout, vhit, ew, t.bz]
    · rw [← Fluid.assoc, v, j]

section
variable {M N : ModuleCat.{0} A} {M' N' : ModuleCat.{0} B}
  (g : M →ₛₗ[ring φ] M') (h : N →ₛₗ[ring φ] N')

def pair : (M × N) →ₛₗ[ring φ] (M' × N') where
  toFun x := (g x.1, h x.2)
  map_add' _ _ := Prod.ext (map_add g _ _) (map_add h _ _)
  map_smul' _ _ := Prod.ext (g.map_smulₛₗ ..) (h.map_smulₛₗ ..)

private lemma pair_bc (a : IsBC g) (b : IsBC h) : IsBC (pair g h) := by
  have e : (singleMap g 0).comp (0 : Hom (single N 0) _) =
      (0 : Hom _ _).comp (singleMap h 0) :=
    map_ext fun _ => map_zero g
  exact bc_coneMap e b a

end

private def systemMap (φ : A ⟶ B) (f : Hom P Q) {U V : BComplex B}
    (t : ArrK U V) (bt : ⌊t⌋ₐ = 𝟙 _) :
    maps φ (cone f) U →ₗ[B] maps φ Q U × maps φ (cone f) V :=
  (pre (cin f) (Category.id_comp φ)).prod (postId φ t bt)

private abbrev after (c : ArrK R R') (bc : ⌊c⌋ₐ = φ) :=
  post (P := Q) c bc (Category.id_comp φ)

private lemma soluble (p : P.IsPerf) (q : Q.IsPerf)
    (bz : ⌊z⌋ₐ = 𝟙 _) (s : FLocal A (fun φ => FF φ → Nonempty (Test f y z φ)))
    (u : maps (𝟙 A) Q R) (v : maps (𝟙 A) (cone f) P.shift)
    (hu : launch u = y) (hv : launch v = cout f) :
    (u, v) ∈ (systemMap (𝟙 A) f z bz).range := by
  refine mem_of_near fun x => ?_
  obtain ⟨B, φ, w, rfl, ff, h⟩ := s.exists_flat x
  obtain ⟨T⟩ := h ff
  have k := perf_cone f p q
  have bc := post_bc k T.c T.bc (Category.id_comp φ) ff T.cc
  let l := pair (after (Q := Q) T.c T.bc) (after (Q := cone f) T.d T.bd)
  have bl : IsBC l := pair_bc _ _
    (post_bc q _ _ _ ff T.cc) (post_bc k _ _ _ ff T.cd)
  let m := systemMap φ f T.t T.bt
  refine bl.nearMem ff w (bc.range_le_spanMap (j := m) ?_ ?_)
  · intro r
    refine Prod.ext (launch_injective ?_) (launch_injective ?_)
    · change launch (pre _ _ (post _ _ _ _)) = launch (post _ _ _ (pre _ _ _))
      erw [launch_pre, launch_post, launch_post, launch_pre, Fluid.assoc]
    · change launch (postId _ _ _ (post _ _ _ _)) = launch (post _ _ _ (postId _ _ _ _))
      erw [launch_postId, launch_post, launch_post, launch_postId,
        Fluid.assoc, Fluid.assoc, T.comm]
  · obtain ⟨e, be, i, j⟩ := T.solve
    obtain ⟨r, rfl⟩ := exists_launch e be
    refine ⟨r, Prod.ext (launch_injective ?_) (launch_injective ?_)⟩
    · change launch (pre _ _ _) = launch (post _ _ _ _)
      erw [launch_pre, launch_post, hu, i]
    · change launch (postId _ _ _ _) = launch (post _ _ _ _)
      rw [launch_postId, launch_post, hv, j]

set_option backward.isDefEq.respectTransparency.types false in
lemma tri_local (p : P.IsPerf) (q : Q.IsPerf) (r : R.IsPerf)
    (bx : ⌊x⌋ₐ = 𝟙 _) (yy : ⌊y⌋ₐ = 𝟙 _) (bz : ⌊z⌋ₐ = 𝟙 _)
    (s : FLocal A (fun φ => FF φ → TriThere x y z φ)) :
    Tri x y z := by
  obtain ⟨f, rfl⟩ := exists_vhit x bx
  have h : FLocal A (fun φ => FF φ → Nonempty (Test f y z φ)) :=
    s.mono fun _ a ff => test p q (a ff)
  obtain ⟨u, hu⟩ := exists_launch y yy
  obtain ⟨v, hv⟩ := exists_launch (cout f) (φ := 𝟙 A) rfl
  obtain ⟨m, e⟩ := soluble p q bz h u v hu hv
  have i : cin f ≫ₐ launch m = y := (launch_pre _ (Category.id_comp _) _).symm.trans
    ((congrArg launch (congrArg Prod.fst e)).trans hu)
  have j : launch m ≫ₐ z = cout f := (launch_postId _ bz _).symm.trans
    ((congrArg launch (congrArg Prod.snd e)).trans hv)
  refine tri_compare p q yy bz (base_launch m) (clearCart (perf_cone f p q) r (h.mono ?_)) i j
  intro B φ b ff
  obtain ⟨T⟩ := b ff
  refine ⟨_, T.c, T.bc, T.cc, T.auto _ (by simp [T.bc]) ?_ ?_⟩
  · rw [← Fluid.assoc, i]
  · rw [Fluid.assoc, ← T.comm, ← Fluid.assoc, j]

end Net.K
end OAI.NumberTheory.Langlands.AG

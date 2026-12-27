module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice

/-! A coherence square for three splices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}
open BSD.P2

namespace Net
variable [Finite I] (N : Net I T)
theorem cost_split (k l) : (N.cost (k+l)).val ≤ (N.cost k).val + (N.cost l).val := by
  rw [cost_add]; exact le_rfl
theorem cost_merge (k l) : (N.cost k).val + (N.cost l).val ≤ (N.cost (k+l)).val := by
  rw [cost_add]; exact le_rfl
theorem cost_split' (k l) : (N.cost (k+l)).val ≤ (N.cost l).val + (N.cost k).val := by
  rw [add_comm k l]; exact N.cost_split l k
end Net


variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] {N : Net I T}
variable {F G H : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G} {w : Skylight N H}
variable {s t r : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
  [Fintype r] [DecidableEq r]
variable {B : Grid I N.P s} {D : Grid I N.P t} {K : Grid I N.P r}

variable (η : Splice v w B) (θ : Splice u v D) (ζ : Splice u w K)

/-- Splicing equation, requiring compatibility of the frames. -/
structure Stitch (e : s × t ≃ r) : Prop where
  grid : (B.tensor D).reindex e = K
  spec (k hk l hl hkl a b) : (η.out k hk a).comp (θ.out l hl b) =
    (ζ.out (k+l) hkl (e (a,b))).relax (N.cost_split k l)

namespace Stitch


variable {η θ ζ} {e : s × t ≃ r}
variable (p : Stitch η θ ζ e)
include p

theorem clear {k l} (hk : B.Clears k) (hl : D.Clears l) : K.Clears (k+l) :=
  p.grid ▸ (hk.tensor hl).reindex _

theorem inv_clear {k l} (hk : B⁻¹.Clears k) (hl : D⁻¹.Clears l) : K⁻¹.Clears (k+l) := by
  rw [← p.grid]
  exact (hk.tensor hl).reindex _

theorem out (k hk l hl a b) : (η.out k hk a).comp (θ.out l hl b) =
    (ζ.out (k+l) (p.clear hk hl) (e (a,b))).relax (N.cost_split k l) :=
  p.spec ..

end Stitch

theorem testMap_relax_eq {D : Type*} [Category* D] {F G : T ⥤ C ⥤ D}
    {d d' : T} (f : Sat F G d) (h : d ≤ d') (he : d = d') (p : D ⥤ AddCommGrpCat) :
    testMap (f.relax h) p = testMap f p :=
  by subst d'; rfl

namespace Stitch
variable {η θ ζ} {e : s × t ≃ r}
variable (p : Stitch η θ ζ e)

theorem testOut (k hk l hl) (q : Obj P ⥤ AddCommGrpCat) (x a b) :
    proj (e (a,b)) (ζ.testOut (k+l) (p.clear hk hl) q x) =
      proj b (θ.testOut l hl q (proj a (η.testOut k hk q x))) := by
  simp only [Splice.testOut, proj_testCol]
  rw [← Map.comp_apply, ← testMap_comp, p.out, testMap_relax_eq]
  rw [N.cost_add]; rfl

private theorem out_testMap_back (η : Splice u v B) (k hk m hm)
    (q : Obj P ⥤ AddCommGrpCat) [q.Additive] (x a b) :
    proj a (η.testOut k hk q (testMap (η.back m hm b) q x)) =
      if a = b then (test F q).shift (N.cost (k+m)) x else 0 := by
  rw [← testRow_basis]
  change proj a (η.testOut _ _ _ (η.testBack _ _ _ _)) = _
  rw [Splice.testOut_testBack, proj_shift]
  split <;> simp_all [basis]

theorem back (m hm n hn a b) : (θ.back n hn b).comp (η.back m hm a) =
    (ζ.back (m+n) (p.inv_clear hm hn) (e (a,b))).relax (N.cost_split' m n) := by
  obtain ⟨k,hk⟩ := B.clear
  obtain ⟨l,hl⟩ := D.clear
  refine testMap_ext fun q => Map.ext fun x => ?_
  rw [testMap_comp, Map.comp_apply, testMap_relax_eq]
  · apply (ζ.patch _ (p.clear hk hl) q).injective
    apply pi_ext
    intro c
    obtain ⟨⟨a',b'⟩,rfl⟩ := e.surjective c
    change proj _ (ζ.testOut _ _ _ _) = proj _ (ζ.testOut _ _ _ _)
    rw [p.testOut k hk l hl, out_testMap_back, out_testMap_back]
    split
    · next ha =>
        rw [Map.map_shift, proj_shift, out_testMap_back]
        split
        · next hb =>
            simp only [ha,hb,_root_.ite_true]
            rw [← shift_add_apply, ← N.cost_add, add_add_add_comm]
        · next hb => simp [hb]
    · next ha => simp [ha]
  · rw [add_comm m n, N.cost_add]; rfl

include p

theorem unique_left {η' : Splice v w B} (p' : Stitch η' θ ζ e) :
    η = η' := by
  obtain ⟨k,hk⟩ := B.clear
  obtain ⟨l,hl⟩ := D.clear
  refine η.out_ext η' k hk (funext fun a => θ.out_cancel l hl (fun b => ?_))
  rw [p.out, p'.out]

theorem unique_total {ζ' : Splice u w K} (p' : Stitch η θ ζ' e) :
    ζ = ζ' := by
  obtain ⟨k,hk⟩ := B.clear
  obtain ⟨l,hl⟩ := D.clear
  refine ζ.out_ext ζ' _ (p.clear hk hl) (funext fun c => ?_)
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective c
  refine testMap_ext (fun q => Map.ext fun x => ?_)
  change proj _ (ζ.testOut _ _ _ x) = proj _ (ζ'.testOut _ _ _ x)
  rw [p.testOut k hk l hl, p'.testOut k hk l hl]

end Stitch
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer

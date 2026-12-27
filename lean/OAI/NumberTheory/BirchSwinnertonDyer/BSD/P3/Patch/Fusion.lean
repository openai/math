module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PatchChord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Tensor

/-!
# Splice assembly calculus

Creating a splice from one clearance; composing; splitting through any
inner splice. Window action transport through atomic splices comes later.
-/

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
variable {P : Type*} [Category* P] [Preadditive P] {N : Net I T}
variable {F G H : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G} {w : Skylight N H}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}

namespace Skylight

variable {d e : T}

theorem Respects.comp {f : Sat F G d} {g : Sat G H e}
    (hf : u.Respects v f) (hg : v.Respects w g) : u.Respects w (f.comp g) := by
  rw [respects_iff_eval]; intro r
  rw [testMap_comp]
  exact (hg.test _).comp (hf.test _)

theorem respects_id (u : Skylight N F) : u.Respects u (Sat.id F) := by
  rw [respects_iff_eval]; intro r
  rw [testMap_id]
  exact Win.respects_id _

theorem respects_zero (u : Skylight N F) (v : Skylight N G) (d) :
    u.Respects v (0 : Sat F G d) := by
  rw [respects_iff_eval]; intro r
  rw [testMap_zero]
  exact Win.respects_zero _ _

theorem Respects.relax {f : Sat F G d} (hf : u.Respects v f) (h : d ≤ e) :
    u.Respects v (f.relax h) := by
  rw [respects_iff_eval]; intro r
  rw [testMap_relax]
  exact (Win.respects_shift _ _).comp (hf.test _)

end Skylight

variable [Finite I]

namespace Splice

theorem respects_back (η : Splice u v B) (l hl a) :
    u.Respects v (η.back l hl a) := by
  obtain ⟨k, hk⟩ := B.clear
  apply η.reflects_out k hk; intro b
  rw [back_out]
  split
  · exact u.respects_id.relax _
  · exact u.respects_zero _ _

variable {k : I → ℕ}

private theorem change {f : s → Sat G F (N.cost k)}
    (hf : ∀ a, v.Respects u (f a))
    (hp : ∀ r, IsPatch (u.eval r) B k (testCol f (Obj.eval r)))
    (l) (hl : B.Clears l) :
    ∃ g : s → Sat G F (N.cost l),
      (∀ a, v.Respects u (g a)) ∧
      (∀ r, IsPatch (u.eval r) B l (testCol g (Obj.eval r))) ∧
      ∀ r x, ((test F (Obj.eval r)).arr s).shift (N.cost k) (testCol g (Obj.eval r) x) =
        ((test F (Obj.eval r)).arr s).shift (N.cost l) (testCol f (Obj.eval r) x) := by
  choose G' gp ge using fun r => (hp r).change hl
  have e (a r x) :
      (test F (Obj.eval r)).shift (N.cost k) (proj a (G' r x)) =
        (test F (Obj.eval r)).shift (N.cost l) (testMap (f a) (Obj.eval r) x) :=
    congrArg (proj a) (ge r x)
  have gd (a) : TestDegree (fun r => (proj a).comp (G' r)) (N.cost l) := by
    refine ⟨fun r => (degree_proj ..).zero_comp (gp r).degree, ?_⟩
    intro r t h x
    apply (u.eval t).box.cost k
    rw [Map.comp_apply, Map.comp_apply, ← (testLE F _).map_shift,
      e, e, testMap_le, (testLE F _).map_shift]
  let g a := ofTestMap _ (gd a)
  have eg r : testCol g (Obj.eval r) = G' r := by
    unfold g
    ext x; exact pi_ext fun a => by rw [proj_testCol, testMap_ofTestMap, Map.comp_apply]
  refine ⟨g, ?_, fun r => eg r ▸ gp r, fun r x => by rw [eg, ge]⟩
  intro a; rw [Skylight.respects_iff_eval]; intro r
  unfold g
  rw [testMap_ofTestMap, ← Win.respects_shift_cost _ _ k,
    show ((test F (Obj.eval r)).shift (N.cost k)).comp ((proj a).comp (G' r)) =
      ((test F (Obj.eval r)).shift (N.cost l)).comp (testMap (f a) (Obj.eval r)) from
        Map.ext (e a r), Win.respects_shift_cost]
  exact (hf a).test _

/-- Construct a splice from a single clearance. -/
theorem create (hk : B.Clears k) (f : s → Sat G F (N.cost k))
    (hf : ∀ a, v.Respects u (f a))
    (hp : ∀ r, IsPatch (u.eval r) B k (testCol f (Obj.eval r))) :
    ∃ η : Splice u v B, η.out k hk = f := by
  choose g gh gp ge using change hf hp
  have rel {l l'} (h : l ≤ l') (hl : B.Clears l) :
      (fun a => (g l hl a).relax (N.cost_mono h)) = g l' (hl.mono h) := by
    apply testCol_ext; intro r
    ext x
    apply ((u.eval r).box.arr s).cost k
    rw [testCol_relax, Map.comp_apply, shift_comm _ (N.cost k), ge, ge,
      ← shift_add_apply]
    change ((test F _).arr s).shift (Cut.diff (N.cost_mono h) + N.cost l) _ = _
    rw [Cut.diff_add]
  refine ⟨⟨g, fun h hl => congrFun (rel h hl), gh, gp⟩, ?_⟩
  exact testCol_ext fun r => Map.ext fun x =>
    ((u.eval r).box.arr s).cost k (ge k hk r x)

/-- Assemble also the window structure, if it can be recovered
separately on the universal tests. -/
theorem assemble (hk : B.Clears k) (f : s → Sat G F (N.cost k))
    (hp : ∀ r, IsPatch (u.eval r) B k (testCol f (Obj.eval r)))
    (hw : ∀ r, ∃ v : Win N (test G (Obj.eval r)),
      v.RespectsArr (u.eval r) (testCol f (Obj.eval r))) :
    ∃ (v : Skylight N G) (η : Splice u v B), η.out k hk = f := by
  choose v hv using hw
  have vr {r t} (h : r ⟶ t) : (v r).Respects (v t) (testLE G (evalMap h)) := by
    rw [(hp t).respects_iff (hv t)]
    intro a
    change (v r).Respects _ ((testMap (f a) _).comp _)
    rw [show (testMap (f a) _).comp (testLE G (evalMap h)) =
      (testLE F (evalMap h)).comp (testMap (f a) _) from Map.ext (testMap_le _ _)]
    exact (u.respects_testLE _).comp (show (v r).Respects _ (testMap (f a) _) from hv r a)
  refine ⟨Skylight.ofEval v vr, create hk f (fun a => ?_) hp⟩
  rw [Skylight.respects_iff_eval]
  intro r; rw [Skylight.eval_ofEval]
  exact hv r a

end Splice

variable {t r : Type} [Fintype t] [DecidableEq t] [Fintype r] [DecidableEq r]
variable {D : Grid I N.P t} {K : Grid I N.P r}
variable {k l : I → ℕ}

omit [Finite I] in
theorem Grid.Clears.of_reindex {P : Period} {B : Grid I P s} (e : s ≃ t)
    (h : (B.reindex e).Clears k) : B.Clears k := by
  have := h.reindex e.symm
  rwa [Grid.reindex_symm] at this

theorem Splice.patch_permute (η : Splice u v B) (e : s ≃ t) (k)
    (hk : (B.reindex e).Clears k) (q) :
    IsPatch (u.eval q) (B.reindex e) k
      (testCol (fun a => η.out k (hk.of_reindex e) (e.symm a)) (Obj.eval q)) :=
  (η.patch k (hk.of_reindex e) q).reindex e

/-- Relabel basis indices. -/
def Splice.permute (η : Splice u v B) (e : s ≃ t) :
    Splice u v (B.reindex e) where
  out k hk a := η.out k (hk.of_reindex e) (e.symm a)
  relax_out h hk _ := η.relax_out h (hk.of_reindex e) _
  respects_out k hk _ := η.respects_out k (hk.of_reindex e) _
  patch := η.patch_permute e

variable (η : Splice v w B) (θ : Splice u v D) (ζ : Splice u w K)
variable (e : s × t ≃ r)

/-- Stitch test at one pair of clearances. -/
theorem Stitch.of_out (he : (B.tensor D).reindex e = K)
    (hk : B.Clears k) (hl : D.Clears l) (hkl : K.Clears (k+l))
    (h : ∀ a b, (η.out k hk a).comp (θ.out l hl b) =
      (ζ.out (k+l) hkl (e (a,b))).relax (N.cost_split k l)) :
    Stitch η θ ζ e := by
  refine ⟨he, ?_⟩
  intro m hm n hn hmn a b
  refine testMap_ext fun q => Map.ext fun x => ?_
  apply (u.eval q).box.cost (k+l)
  rw [testMap_relax_eq _ _ (by rw [Net.cost_add]; rfl),
    ζ.testMap_out_comm _ _ hmn hkl]
  conv_lhs => rw [N.cost_add k l]
  rw [testMap_comp, Map.comp_apply, shift_add_apply,
    θ.testMap_out_comm _ _ hn hl,
    shift_comm _ (N.cost k), ← (testMap (θ.out _ _ _) _).map_shift,
    η.testMap_out_comm _ _ hm hk, (testMap (θ.out _ _ _) _).map_shift,
    ← shift_add_apply, add_comm (N.cost n), ← N.cost_add,
    ← Map.comp_apply _ _ x, ← testMap_comp, h, testMap_relax_eq _ _ (by rw [Net.cost_add]; rfl)]

/-- Composite splice. -/
theorem Splice.tensor : ∃ ζ : Splice u w (B.tensor D),
    Stitch η θ ζ (Equiv.refl (s × t)) := by
  obtain ⟨k, hk⟩ := B.clear
  obtain ⟨l, hl⟩ := D.clear
  let f (a : s × t) := ((η.out k hk a.1).comp (θ.out l hl a.2)).relax (N.cost_merge k l)
  have hf (a) : w.Respects u (f a) :=
    ((η.respects_out k hk _).comp (θ.respects_out l hl _)).relax _
  have hp (q) : IsPatch (u.eval q) (B.tensor D) (k+l) (testCol f (Obj.eval q)) := by
    convert (η.patch k hk q).tensor (θ.patch l hl q) (θ.respects_testOut l hl _) using 1
    ext x; apply pi_ext; intro a
    unfold f
    rw [proj_testCol, testMap_relax_eq _ _ (by rw [Net.cost_add]; rfl), testMap_comp]
    rfl
  obtain ⟨ζ, hz⟩ := create (hk.tensor hl) f hf hp
  refine ⟨ζ, Stitch.of_out _ _ _ _ rfl hk hl (hk.tensor hl) ?_⟩
  intro a b
  rw [hz]
  rfl

/-- Peel off the outer factor splice. -/
theorem Stitch.peel (he : (B.tensor D).reindex e = K) :
    ∃ η : Splice v w B, Stitch η θ ζ e := by
  subst K
  obtain ⟨k, hk⟩ := B.clear
  obtain ⟨l, hl⟩ := D.clear
  have hkl := (hk.tensor hl).reindex e
  let row (a b) := (ζ.out (k+l) hkl (e (a,b))).relax (N.cost_split k l)
  let f (x : s × t) := row x.1 x.2
  have hp (q) : IsPatch (u.eval q) (B.tensor D) (k+l) (testCol f (Obj.eval q)) := by
    have hh := (ζ.patch (k+l) hkl q).reindex e.symm
    rw [Grid.reindex_symm] at hh
    convert hh using 1
    ext x; apply pi_ext; intro p
    unfold f row
    rw [proj_testCol, testMap_relax_eq _ _ (by rw [Net.cost_add]; rfl)]
    rfl
  have lift (a) : ∃ g : Sat H G (N.cost k), ∀ b, g.comp (θ.out l hl b) = row a b := by
    apply θ.lift l hl; intro i q x
    have hh := (hp q).pass i x
    rw [← Space.uncurry_curry (testCol f _ x)] at hh
    exact (u.eval q).pass_tensor_right hk hl hh a
  choose g hg using lift
  have hr (a) : w.Respects v (g a) := by
    refine θ.reflects_out l hl (fun b => ?_)
    rw [hg]
    exact (ζ.respects_out _ _ _).relax _
  have gp (q) : IsPatch (v.eval q) B k (testCol g (Obj.eval q)) := by
    apply (θ.patch l hl q).of_tensor (θ.respects_testOut l hl _) hk (degree_testCol ..)
    convert hp q using 1
    ext x; apply pi_ext; rintro ⟨a,b⟩
    simp only [Map.comp_apply, proj_uncurry, Map.proj_arr, proj_testCol]
    rw [← Map.comp_apply, ← testMap_comp, hg]
  obtain ⟨η, hh⟩ := Splice.create hk g hr gp
  exact ⟨η, Stitch.of_out _ _ _ _ rfl hk hl hkl (fun a b => by rw [hh]; exact hg a b)⟩

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer

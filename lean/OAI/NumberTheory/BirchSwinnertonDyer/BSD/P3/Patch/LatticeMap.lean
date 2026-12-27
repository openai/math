module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PatchChord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Strict

/-!
# Lattice maps

A constant integer matrix between grids lifts to a map between splices
if each conjugate has integral entries. Compatibility with normalized
completed coordinates as well.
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

namespace Space

section

variable {X : Space.{u} C T} {Y : Space.{v} C T}
variable {s t : Type*} [Fintype s]

/-- Action by an integer matrix. -/
def byInt (X : Space C T) (M : Matrix t s ℤ) : Map (X.arr s) (X.arr t) :=
  action (Int.castRingHom _) M

theorem proj_byInt (M : Matrix t s ℤ) (x : X.arr s) (b) :
    proj b (X.byInt M x) = ∑ a, M b a • proj a x := by
  rw [byInt, proj_action]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Int.coe_castRingHom]
  erw [← zsmul_one, Map.zsmul_apply, Map.one_apply]

theorem Map.arr_byInt (f : Map X Y) (M : Matrix t s ℤ) (x) :
    f.arr t (X.byInt M x) = Y.byInt M (f.arr s x) := by
  apply pi_ext
  intro b
  simp only [proj_arr, proj_byInt, map_sum, map_zsmul]

variable {p : Period} {a : Cut T} (d : Desk X a p)

theorem Desk.byInt_eq (M : Matrix t s ℤ) :
    X.byInt M = d.cleared (Period.Clears.map (k := 0)
      (M.map (Int.castRingHom p.A))) := by
  rw [cleared_map, zero_nsmul]
  ext x
  apply pi_ext
  intro b
  rw [Map.comp_apply, shift_zero_apply, proj_byInt, proj_action]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Matrix.map_apply, Int.coe_castRingHom, map_intCast, ← zsmul_one, Map.zsmul_apply,
    Map.one_apply]

variable [Fintype t] {k : ℕ} {A : Matrix s s p.L} {B : Matrix t t p.L}
variable (M : Matrix t s ℤ) {W : Matrix t s p.A}

theorem Desk.byInt_cleared (ha : p.Clears A k) (hb : p.Clears B k)
    (h : M.map (Int.castRingHom _) * A = B * W.map p.incl) (x) :
    X.byInt M (d.cleared ha x) = d.cleared hb (action d.act W x) := by
  have h' : (M.map (Int.castRingHom _)).map p.incl * A = B * W.map p.incl := by
    rw [← h]
    congr 1
    ext
    simp
  rw [d.byInt_eq, ← Map.comp_apply, ← d.cleared_mul,
    d.cleared_congr _ (hb.mul (.map (k := 0) W)) h' (add_comm _ _),
    d.cleared_mul hb (.map W), Map.comp_apply, d.cleared_map, zero_nsmul, Map.comp_apply, shift_zero_apply]

end

variable {t : Type} [Fintype t] [DecidableEq t]
variable {D : Grid I N.P t} {k : I → ℕ}
variable {X : Space.{u} C T} {u : Win N X}

theorem Win.Pass.byInt {hb : B.Clears k} (hd : D.Clears k)
    (M : Matrix t s ℤ) {i} {W : Matrix t s N.P.A}
    (h : M.map (Int.castRingHom _) * (B i).val = (D i).val * W.map N.P.incl)
    {x} (hx : u.Pass hb i x) :
    u.Pass hd i (X.byInt M x) := by
  obtain ⟨y,hy⟩ := hx
  exact ⟨_, by rw [Map.arr_byInt, ← hy, (u.desk i).byInt_cleared M _ (hd i) h]⟩

variable [Finite I]

theorem IsPatch.norm_byInt {Y Z : Space C T} {η : Map Y (X.arr s)} {ζ : Map Z (X.arr t)}
    (p : IsPatch u B k η) (q : IsPatch u D k ζ)
    {M : Matrix t s ℤ} (f : Map Y Z) (hf : ∀ y, ζ (f y) = X.byInt M (η y))
    (i : I) {W : Matrix t s N.P.A}
    (h : M.map (Int.castRingHom _) * (B i).val = (D i).val * W.map N.P.incl) (y) :
    q.norm i (f.compAt _ y) = action (u.desk i).act W (p.norm i y) := by
  rw [← Map.comp_apply, ← Map.comp_apply]
  refine Map.congr_fun (((X.complete_compAt _).arr t).separated.hom_ext ?_) y
  intro x
  apply (u.desk i).injective_cleared (q.clears i)
  rw [Map.comp_apply, Map.comp_apply, Map.compAt_toComp, q.cleared_norm_toComp,
    hf, Map.arr_byInt, ← p.cleared_norm_toComp]
  exact (u.desk i).byInt_cleared M _ _ h _

end Space

variable {t : Type} [Fintype t] [DecidableEq t]
variable {D : Grid I N.P t}
variable [Finite I]

namespace Splice

variable (η : Splice u v B) (ζ : Splice u w D) (M : Matrix t s ℤ)


theorem out_cancel_nat (k) (hk : B.Clears k) {f g : H ⟶ G}
    (h : ∀ a, (η.out k hk a).prepend f = (η.out k hk a).prepend g) : f = g := by
  apply testNat_ext
  intro r
  ext x
  apply (η.patch k hk r).injective
  apply pi_ext
  intro a
  rw [proj_testCol, proj_testCol, ← Map.comp_apply, ← testMap_prepend, h,
    testMap_prepend, Map.comp_apply]

theorem lift_nat (k) (hk : B.Clears k) (f : s → Sat H F (N.cost k))
    (h : ∀ i r x, (u.eval r).Pass hk i (testCol f (Obj.eval r) x)) :
    ∃ g, ∀ a, (η.out k hk a).prepend g = f a := by
  let z := (zero_add (N.cost k).val).symm
  have e r x : testCol (fun a => (f a).relax z.le) (Obj.eval r) x =
      testCol f (Obj.eval r) x := by
    apply pi_ext
    intro a
    rw [proj_testCol, proj_testCol, testMap_relax_eq _ _ z]
  obtain ⟨g,hg⟩ := η.lift k hk _ (fun i r x => (e r x).symm ▸ h i r x)
  refine ⟨g.nat,fun a => testMap_ext (fun r => ?_)⟩
  rw [testMap_prepend, testNat_nat, ← testMap_comp, hg, testMap_relax_eq _ _ z]

/-- Étale action by a matrix. -/
def ByInt (f : G ⟶ H) : Prop :=
  ∀ k hd hb c, (ζ.out k hd c).prepend f = ∑ a, M c a • η.out k hb a

omit [Fintype t] [DecidableEq t] in
theorem testCol_byInt (k hb) (r : Obj P ⥤ AddCommGrpCat) [r.Additive] (x) :
    testCol (fun c => ∑ a, M c a • η.out k hb a) r x =
      (test F r).byInt M (η.testOut k hb r x) := by
  apply pi_ext
  intro c
  rw [proj_testCol, ← testMapAdd_apply, map_sum, Map.sum_apply, proj_byInt]
  simp only [map_zsmul, Map.zsmul_apply, testOut, proj_testCol, testMapAdd_apply]

theorem testOut_of_byInt {f : G ⟶ H} (k hd hb)
    (h : ∀ c, (ζ.out k hd c).prepend f = ∑ a, M c a • η.out k hb a)
    (r : Obj P ⥤ AddCommGrpCat) [r.Additive] (x) :
    ζ.testOut k hd r (testNat f r x) =
      (test F r).byInt M (η.testOut k hb r x) := by
  rw [← testCol_byInt]
  apply pi_ext
  intro c
  rw [testOut, proj_testCol, proj_testCol, ← Map.comp_apply,
    ← testMap_prepend, h]

theorem exists_byInt (h : ∀ i, ∃ W : Matrix t s N.P.A,
    M.map (Int.castRingHom _) * (B i).val = (D i).val * W.map N.P.incl) :
    ∃ f, η.ByInt ζ M f := by
  obtain ⟨k,hb,hd⟩ : ∃ k, B.Clears k ∧ D.Clears k :=
    let ⟨a,ha⟩ := B.clear
    let ⟨b,hb⟩ := D.clear
    ⟨a+b, ha.mono le_self_add, hb.mono le_add_self⟩
  obtain ⟨f,hf⟩ := ζ.lift_nat k hd (fun c => ∑ a, M c a • η.out k hb a) (by
    intro i r x
    rw [testCol_byInt]
    obtain ⟨W,hW⟩ := h i
    exact ((η.patch k hb r).pass i x).byInt hd M hW)
  refine ⟨f,fun l hd' hb' c => testMap_ext (fun r => ?_)⟩
  ext x
  rw [testMap_prepend, Map.comp_apply, ← proj_testCol _ _ _ c,
    ← proj_testCol (fun c => ∑ a, M c a • η.out l hb' a) _ _ c, testCol_byInt]
  suffices ζ.testOut l hd' (Obj.eval r) (testNat f (Obj.eval r) x) =
      (test F (Obj.eval r)).byInt M (η.testOut l hb' (Obj.eval r) x) from congrArg (proj c) this
  apply injective_shift_pi (fun _ => (u.eval r).box.cost k)
  rw [ζ.testOut_comm l k hd' hd, testOut_of_byInt η ζ M k hd hb hf,
    ← Map.map_shift, η.testOut_comm k l hb hb', Map.map_shift]

theorem reflects_prepend (k hb) (f : H ⟶ G)
    (h : ∀ a, w.Respects u ((η.out k hb a).prepend f)) :
    w.Respects v (Sat.ofNat f) := by
  rw [Skylight.respects_iff_eval]
  intro r i x y
  refine η.testComp_cancel (Obj.eval r) i k hb fun a => ?_
  rw [(η.respects_out k hb a).test (Obj.eval r) i x]
  have hh := (h a).test (Obj.eval r) i x y
  rwa [testMap_prepend, Map.compAt_comp] at hh

theorem exists_inclusion {D : Grid I N.P s} (ζ : Splice u w D)
    (h : ∀ i, ∃ W : Matrix s s N.P.A, (B i).val = (D i).val * W.map N.P.incl) :
    ∃ f : G ⟶ H, ∀ k hd hb a, (ζ.out k hd a).prepend f = η.out k hb a := by
  obtain ⟨f,hf⟩ := η.exists_byInt ζ 1 (fun i => by
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    exact h i)
  exact ⟨f,fun k hd hb a => by
    rw [hf k hd hb a]
    simp [Matrix.one_apply]⟩

end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer

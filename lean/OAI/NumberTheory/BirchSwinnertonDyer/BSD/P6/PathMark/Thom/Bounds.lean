module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Diagram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Extremal cohomology recorded by a Thom lane
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Function Character

/-- Bottom cohomology line with specified generator y (automatically
of degree i in uses). -/
structure Bottom {X : Obj} (i : ℤ) (y : X.BQ) : Prop where
  ne : y ≠ 0
  span {j} {x} : j ≤ i → X.BQ.Deg j x → x ≠ 0 →
    j = i ∧ ∃ r : ℚ, x = r • y

variable {X Y : Obj} {i : ℤ} {x : X.BQ}

lemma Bottom.ge (h : Bottom i x) : X.BQ.GE i :=
  fun _ lt _ d => by_contra fun ne => lt.ne (h.span lt.le d ne).1

lemma Bottom.line (v : X.BQ.slice i) (h : Bottom i v.val) :
    Bijective (LinearMap.toSpanSingleton ℚ _ v) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro r e
    have h' : r • v.val = 0 := congrArg Subtype.val e
    exact (smul_eq_zero.mp h').resolve_right h.ne
  · intro y
    by_cases hy : y.val = 0
    · exact ⟨0, by rw [map_zero]; exact Subtype.ext hy.symm⟩
    obtain ⟨r,e⟩ := (h.span le_rfl y.2 hy).2
    exact ⟨r,Subtype.ext e.symm⟩

lemma split_ne_zero {f : M Y X} {g : M X Y} (e : g ≫ᵐ f = M.id X)
    (ne : x ≠ 0) : f.pull x ≠ 0 :=
  fun z => ne (by rw [← pull_id X x, ← e, pull_comp,z,map_zero])

lemma Bottom.split (h : Bottom i x)
    {f : M Y X} {g : M X Y} (e : g ≫ᵐ f = M.id X)
    {j a b : ℤ} (ji : j+a=i) (hg : g.Pure a b)
    (full : ∀ {k y}, k ≤ j → Y.BQ.Deg k y → f.pull (g.pull y) = y) :
    Bottom j (f.pull x) where
  ne := split_ne_zero e h.ne
  span {k y} le d ne := by
    have t := full le d
    have ne' : g.pull y ≠ 0 := fun z => ne (by rw [← t,z,map_zero])
    obtain ⟨w,r,c⟩ := h.span (by omega) (hg.pull_deg d) ne'
    exact ⟨by omega,r,by rw [← map_smul, ← c,t]⟩

lemma Bottom.via_inv (h : Bottom i x)
    {g : M X Y} (iso : g.IsIso)
    {j a b : ℤ} (ji : j+a=i) (hg : g.Pure a b) :
    Bottom j (g.inv.pull x) :=
  h.split iso.hom_inv ji hg fun _ _ => by rw [← pull_comp,iso.inv_hom,pull_id]

section PB

variable {k : ℕ} (b : Balcony X Y (k+1))

private lemma full (i : Fin (k+1)) (y : Y.BQ)
    (h : ∀ j, j ≠ i → (b.β j).pull y = 0) :
    (b.pick i).pull ((b.β i).pull y) = y := by
  have t := b.pb.pull_sum_incl y
  rwa [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ e => by rw [h _ e,map_zero])] at t

lemma Bottom.balcony (h : Bottom i x) : Bottom i (b.π.pull x) := by
  have v : b.pick 0 = b.π := by simp [Balcony.pick]
  rw [← v]
  refine h.split (b.pb.diag _) (by simp) (b.pure_β _) fun {n y} le d => full b 0 y fun j ne => ?_
  have u : j.val ≠ 0 := fun e => ne (Fin.ext e)
  exact h.ge (by omega) ((b.pure_β j).pull_deg d)

variable (le : X.BQ.LE 1)
include le

lemma top_full {y} (hi : 2*(k:ℤ) ≤ i) (d : Y.BQ.Deg i y) :
    (b.pick (Fin.last k)).pull ((b.β (Fin.last k)).pull y) = y :=
  full b _ y fun j ne =>
    have u : j.val ≠ k := fun e => ne (Fin.ext e)
    le (by omega) ((b.pure_β _).pull_deg d)

include b in
lemma top_le : Y.BQ.LE (2*(k:ℤ)+1) := by
  intro j hj y d
  have z : (b.β (Fin.last k)).pull y = 0 :=
    le (by rw [Fin.val_last]; omega) ((b.pure_β _).pull_deg d)
  rw [← top_full b le (by omega) d,z,map_zero]

end PB

open CategoryTheory

private lemma low_id {D : Dia TopCat.{0}} (u : D ⟶ᵈ D)
    (h : ∀ i, D.deg i ≤ 0 → u.mat i = Word.single ⟨i,𝟙 _⟩)
    {j x} (le : j ≤ 0) (d : (D.B ℚ).Deg j x) :
    u.B ℚ x = x := by
  obtain ⟨y,hy,dy,rfl⟩ := d.exists_cl
  refine ((u.eval (Sing ℚ)).H_cl y hy).trans (DG.cl_congr (D.get_injective _ (funext fun i => ?_)))
  by_cases e : D.deg i ≤ 0
  · rw [u.get_eval,h i e,Word.run_single,Theory.pull_id]
  · have van {v} (dv : (D.eval (Sing ℚ)).Deg j v) : D.get _ v i = 0 :=
      Sing.Co_GE _ _ (by omega) ((D.eval_deg_iff _).mp dv i)
    exact (van ((u.eval _).deg₀ dy)).trans (van dy).symm

lemma low_id_pull (u : X ⟶ᵈ X)
    (h : ∀ i, X.deg i ≤ 0 → u.mat i = Word.single ⟨i,𝟙 _⟩)
    {j x} (le : j ≤ 0) (d : X.BQ.Deg j x) :
    u.m.pull x = x := by
  rw [pull_m]
  refine low_id (u.pt archQ) (fun i l => ?_) le d
  change (u.mat i).map _ = _
  rw [h i l]; rfl

variable {C : Type} [Category C] {D : Dia C}

lemma Bottom.tip (p : Tip D) (B : QP ℚ)
    {v} (h : Bottom (X := Dia.of B) 0 v) :
    Bottom 0 ((p.coda.atObj B).m.pull v) := by
  let g := p.into.map ((Functor.const _).obj B)
  refine h.split (g := g.m) ?_ rfl g.pure_m fun le d => ?_
  · dsimp only [g]; rw [← Dia.Hom.m_post,p.into_coda]; simp
  · rw [← pull_comp, ← Dia.Hom.m_post]
    refine low_id_pull _ (fun i l => ?_) le d
    obtain rfl := p.unique i (le_antisymm l (p.pos i))
    dsimp only [g]
    rw [Dia.Hom.mat_post,DMat.seq_apply,p.coda.atObj_mat,p.val,one_smul,Word.single_bind,p.into_mat]
    rfl

open Sing

lemma bottom_one (S : QP ℚ) (h : PathConnectedSpace (S.pt archQ)) :
    Bottom (X := Dia.of S) 0 S.bqOne := by
  let s : S.pt archQ := Classical.ofNonempty
  constructor
  · intro z
    have t : bAtPt s S.bqOne = 1 := bAtPt_bOne _
    rw [z,map_zero] at t
    exact zero_ne_one t
  · intro j x le d ne
    rcases le.eq_or_lt with rfl|lt
    · exact ⟨rfl,_,d.eq.symm.trans ((bAtPt_const s x).trans (bCnst_eq_smul ..))⟩
    · exact (ne (Betti_GE _ _ lt d)).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom

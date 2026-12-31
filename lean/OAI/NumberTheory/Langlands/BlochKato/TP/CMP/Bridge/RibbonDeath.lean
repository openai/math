module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Triangles

/-!
# Split-guard death after a change of root

If the tuple of reduced lower cuts at the sending fan jointly
guards a receiving edge, the incidence composed with transport
is zero. We use the thickness triangle hypothesis on compact
seams in explicit form.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


namespace Bridge

open Cello
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

namespace Lethal

structure Swallows (F : Fabric R (Paint K)) (k : Set (Paint K)) (a b : Paint K) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  absorbs (d) : F.w (d-a) ≤ F.w (d-b) ⊔ F.den k d

variable {F : Fabric R (Paint K)} {k : Set (Paint K)}

lemma Swallows.weaker {a b} (hb : 0 ≤ b) (ba : b ≤ a) : Swallows F k a b :=
  ⟨hb.trans ba, hb, fun _ => le_sup_of_le_left (F.mono (sub_le_sub_left ba _))⟩

lemma Swallows.add {a b x y} (s : Swallows F k a b) (t : Swallows F k x y) :
    Swallows F k (a+x) (b+y) := by
  refine ⟨add_nonneg s.ha t.ha, add_nonneg s.hb t.hb, fun d => ?_⟩
  have m {z} (h : 0 ≤ z) := le_sup_of_le_right
    (a := F.w (d-(b+y))) (F.den_mono k (sub_le_self d h))
  rw [← sub_sub _ a]
  refine (t.absorbs _).trans (sup_le ?_ (m s.ha))
  rw [sub_right_comm]
  refine (s.absorbs _).trans (sup_le ?_ (m t.hb))
  rw [sub_right_comm, sub_sub]
  exact le_sup_left

lemma Swallows.sum (s : Finset ℕ) (a b : ℕ → Paint K)
    (h : ∀ i ∈ s, Swallows F k (a i) (b i)) :
    Swallows F k (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Swallows.weaker (F:=F) (k:=k) le_rfl le_rfl
  | @insert i s ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Swallows.guard {a b c} (hb : 0 ≤ b) (hc : 0 ≤ c) (ck : c ∈ k)
    (h : F.Guard {c,b} a) : Swallows F k a b := by
  refine ⟨h.nonneg,hb,fun d => (h.le _).trans ?_⟩
  rw [sub_add_cancel,F.den_insert hc,F.den_singleton hb]
  exact sup_le (le_sup_of_le_right (F.le_den ck hc d)) le_sup_left

lemma Swallows.finish {a b} (s : Swallows F k a b) (bk : b ∈ k) : F.Guard k a := by
  refine ⟨s.ha,fun d => ?_⟩
  simpa only [add_sub_cancel_right] using (s.absorbs (d+a)).trans (sup_le (F.le_den bk s.hb _) le_rfl)

private def Part (X : Fan) (r : ℕ) (v : Windows) (i : ℕ) (p : ℝ) :=
  ∀ t, 0 < thick X.win X.root t r →
    (i ≠ X.root → 0 < thick X.win X.root t i) →
    thick X.win X.root t i + p * thick X.win X.root t r ≤ thick v r t i

variable {X : Fan} {r i : ℕ} {v : Windows} {p : ℝ}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma coincide (rX : r ≠ X.root) (path : Part X r v X.root p) :
    (p • (X.win r).run K).flip ≤ (v X.root).run K := by
  intro z
  rw [Seam.flip_apply]
  change exp (-z.1.toAdd) * (p * X.win r (-z.1.toAdd)) ≤ v X.root z.1.toAdd
  rcases (X.win r).nonneg (-z.1.toAdd) |>.eq_or_lt with h|h
  · rw [← h,mul_zero,mul_zero]; exact Win.nonneg ..
  let t := Function.update (fun _ => (0:ℝ)) r (-z.1.toAdd)
  have hr : 0 < thick X.win X.root t r := by
    simpa [thick,rX,t,Ne.symm rX] using mul_pos (Real.exp_pos (-z.1.toAdd)) h
  rw [mul_left_comm _ p]
  simpa [thick,rX,t,Ne.symm rX] using path t hr (by simp)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma arms (rX : r ≠ X.root) (iX : i ≠ X.root) (ir : i ≠ r)
    (hp : 0 < p) (path : Part X r v i p) (x y z : TimeGroup K)
    (hy : 0 < ((X.win i).run K).flip (x * y⁻¹))
    (hz : 0 < (p • (X.win r).run K).flip (x * z⁻¹)) :
    exp x.1.toAdd * (((X.win i).run K).flip (x * y⁻¹) +
      (p • (X.win r).run K).flip (x * z⁻¹)) ≤
      exp y.1.toAdd * (v i).run K (y * z⁻¹) := by
  let t := Function.update (Function.update (fun _ => x.1.toAdd) r z.1.toAdd) i y.1.toAdd
  have ey : exp x.1.toAdd * ((X.win i).run K).flip (x * y⁻¹) =
      thick X.win X.root t i := by
    rw [Seam.scale_flip]
    simp [thick,iX,t,Ne.symm iX,Ne.symm rX,sub_eq_add_neg]
  have ez : exp x.1.toAdd * (p • (X.win r).run K).flip (x * z⁻¹) =
      p * thick X.win X.root t r := by
    rw [Seam.scale_flip]
    simp [thick,rX,t,Ne.symm iX,Ne.symm rX,Ne.symm ir,sub_eq_add_neg]
    ring
  rw [mul_add,ey,ez]
  apply (path t _ _).trans
  · simp [thick,ir,t,Ne.symm ir,sub_eq_add_neg]
  · rw [← mul_pos_iff_of_pos_left hp, ← ez]
    exact mul_pos (Real.exp_pos _) hz
  · rw [← ey]
    exact fun _ => mul_pos (Real.exp_pos _) hy

private lemma flip_place (i j : ℕ) (w : Seam K) :
    (seam i j w.flip : Paint K) = seam j i w := seam_turn ..

private lemma split_one (tr : F.Triangles) (rX : r ≠ X.root) (iX : i ∈ X.face)
    (ir : i ≠ r) (hp : 0 ≤ p) (path : 0 < p → Part X r v i p) :
    Swallows F (X.cut K) (chip K i r (v i)) (seam r X.root (p • (X.win r).run K)) := by
  have ha := Win.run_nonneg K (X.win i)
  have hb : 0 ≤ p • (X.win r).run K := fun _ => mul_nonneg hp (Win.nonneg ..)
  have hc := Win.run_nonneg K (v i)
  rcases hp.eq_or_lt with rfl|pos
  · rw [zero_smul,map_zero]
    exact Swallows.weaker le_rfl (seam_nonneg hc)
  obtain rfl|ne := eq_or_ne i X.root
  · apply Swallows.weaker (seam_nonneg hb)
    rw [← flip_place]
    exact seam_mono _ _ (coincide rX (path pos))
  · have hb' : HasCompactSupport (p • (X.win r).run K) := by
      exact (Win.run_compact K _).smul_left
    have g := tr (Ne.symm ne) (Ne.symm rX) ir (Seam.flip_nonneg.mpr ha)
      (Seam.flip_nonneg.mpr hb) hc (Seam.compact_flip (Win.run_compact ..))
      (Seam.compact_flip hb') (arms rX ne ir pos (path pos))
    rw [flip_place,flip_place] at g
    exact Swallows.guard (seam_nonneg hb) (seam_nonneg ha)
      ⟨i,Finset.mem_erase.mpr ⟨ne,iX⟩,rfl⟩ g

lemma death_guard (tr : F.Triangles) {Y : Fan} (axes : Y.face ⊆ X.face)
    (ne : Y.root ≠ X.root) (path : SplitPath Y.face Y.root v X.root X.win) :
    F.Guard (X.cut K) (pricks Y.root Y.leaves (fun i => (v i).run K)) := by
  obtain ⟨p,hp,h1,path⟩ := path
  have s := Swallows.sum Y.leaves
    (fun i => chip K i Y.root (v i)) (fun i => seam Y.root X.root (p i • (X.win Y.root).run K))
    (fun i hi => split_one tr ne (axes (Finset.mem_erase.mp hi).2)
      (Finset.mem_erase.mp hi).1 (hp i) (path i hi))
  change ∑ i ∈ Y.leaves, p i = 1 at h1
  rw [← map_sum, ← Finset.sum_smul, h1, one_smul] at s
  exact s.finish ⟨Y.root,Finset.mem_erase.mpr ⟨ne,axes Y.rooted⟩,rfl⟩

end Lethal

variable {E : Point} {W : Nominal E.R} {B : Album W} {F : Coef → Fabric E.R (Paint K)}
variable {A : Affix F B} {M : Coef} {α : Dye M}
variable {b : ℕ → ℝ} {S : Finset VPlace} {h : ℝ}

namespace Play

variable (p : Play A α b S h)
variable {X Y : Fan}


variable {d e : ℝ}

structure Passage (l : X ≤ Y) (f : p.zone Y d ⟶d p.zone X e) : Prop where
  fits : (port A M Y).Fits (port A M X) (A.shift α (Fan.test_mono l)) f
  moves (v) : (port A M Y).raft.Moves (port A M X).raft (A.shift α (Fan.test_mono l)) v
    (p.dp d v) (p.dp e v)
  kills (z) : (A.plain M (Fan.test_mono l)).f z = 0 → (A.shift α (Fan.test_mono l)).f z = 0

variable {p} {l : X ≤ Y} {f : p.zone Y d ⟶d p.zone X e}

lemma Passage.read (u : p.Passage l f) (sh : X.Short h) (su : Y.Short h) (x) :
    f.H 1 (p.read Y d x) = p.read X e (rp p.sys l.1 x) :=
  p.read_map l sh su _ f (p.cred.shift_sync p.ha.toAction _) u.fits u.moves x

variable {k : Set (Paint K)} {q : Paint K}

private lemma Passage.chain_zero (u : p.Passage l f)
    (g : (F M).Guard (X.cut K) q)
    (m : (F M).To k (p.pitch Y d - q) (Y.cut K) (p.pitch Y d)) (z) :
    f.f (m.map.f z) = 0 := by
  apply (port A M X).inj (p.active X e)
  rw [map_zero, ← u.fits]
  apply u.kills
  refine (p.cred.place_fits M (A.uncolored Y) (A.uncolored X) _ (p.active Y d) _).trans ?_
  rw [Fabric.To.map_trans]
  obtain ⟨x,rfl⟩ := (F M).rf_surj _ _ z
  rw [Fabric.To.map_rf]
  refine (congrArg _ ?_).trans (map_zero _)
  rw [Fabric.rf_zero]
  have g' := g.le (p.pitch Y d - q)
  rw [sub_add_cancel] at g'
  exact g' x.prop

lemma Passage.death (u : p.Passage l f) (sh : X.Short h) (su : Y.Short h)
    (g : (F M).Guard (X.cut K) q)
    (m : (F M).To k (p.pitch Y d - q) (Y.cut K) (p.pitch Y d)) (x)
    (hx : p.read Y d x ∈ (m.map.H 1).range) :
    p.read X e (rp p.sys l.1 x) = 0 := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨z,rfl⟩ := DC.mkH_surjective _ _ z
  rw [← u.read sh su, ← hz, DC.Hom.H_mkH, DC.Hom.H_mkH]
  exact (congrArg _ (Subtype.ext (u.chain_zero g m z))).trans (map_zero _)

end Play
end Bridge

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

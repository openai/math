module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Hear
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Large-aperture rank recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {C D : TriCat.{0}} {U : Type}

/-- High-evaluation monitor: a consequence at a fixed scale of
aperture with arbitrary precision. -/
def Monitor (R : Price C) (Q : Price D) [Preorder U] (eval : U → C ⥤ D) : Prop :=
  ∀ L : U, ∃ (s : Finset U) (k : ℝ), (∀ u ∈ s, L ≤ u) ∧
    ∀ p f : ℝ, -7/8 ≤ p → p + 1/8 ≤ f → Hifi R f Q p eval s k

def LowCheck (R : Price C) (f : ℝ) (Q : Price D) (eval : U → C ⥤ D) (s : Finset U) : Prop :=
  ∀ X, (∀ u ∈ s, Q.Low 0 ((eval u).obj X)) → R.Low (f+1) X

variable {R : Price C} {Q : Price D} {eval : U → C ⥤ D} {f : ℝ}

lemma Hifi.cost {s : Finset U} {p k} (h : Hifi R f Q p eval s k)
    {X} (low : ∀ u ∈ s, Q.Low 0 ((eval u).obj X)) :
    R.r f X ≤ k * ∑ u ∈ s, Q.r p ((eval u).obj X) := by
  rw [← R.rk_id]
  apply h.2.2 _ _ (Finset.sum_nonneg fun _ _ => Q.r_nonneg ..) (fun u m => ⟨low u m, ?_⟩)
  rw [(eval u).map_id, Q.rk_id]
  exact Finset.single_le_sum (f := fun u => Q.r p ((eval u).obj X)) (fun _ _ => Q.r_nonneg ..) m

variable [Preorder U]

lemma Monitor.get (h : Monitor R Q eval) (ff : -3/4 ≤ f) (L : U) :
    ∃ (s : Finset U) (k : ℝ), (∀ u ∈ s, L ≤ u) ∧ Hifi R f Q (-7/8) eval s k ∧
      LowCheck R f Q eval s := by
  obtain ⟨s,k,b,z⟩ := h L
  refine ⟨s,k,b,z _ _ le_rfl (by linarith), fun X low => ?_⟩
  rw [R.low_iff_r]
  intro p hp
  have t := (z 0 p (by norm_num) (by linarith)).cost low
  rw [Finset.sum_eq_zero (fun u m => Q.r_low (low u m)), mul_zero] at t
  exact t.antisymm (R.r_nonneg ..)

variable {C' D' : TriCat.{0}} {R' : Price C'} {Q' : Price D'}

lemma Monitor.pre (h : Monitor R Q eval) {F : C' ⥤ C} (d : R'.Display R F) :
    Monitor R' Q (fun u => F ⋙ eval u) := by
  have := d.exact.additive
  intro L
  obtain ⟨s,k,b,z⟩ := h L
  refine ⟨s,k,b,fun p f a c => ?_⟩
  obtain ⟨i,pos,r⟩ := z p f a c
  exact ⟨fun u => by infer_instance,pos,fun X Y g ε e b =>
    (d.rk f g).symm.le.trans (r _ _ e b)⟩

lemma Monitor.post (h : Monitor R Q eval) {F : D ⥤ D'} (d : Q.Display Q' F) :
    Monitor R Q' (fun u => eval u ⋙ F) := by
  have := d.exact.additive
  intro L
  obtain ⟨s,k,b,z⟩ := h L
  refine ⟨s,k,b,fun p f a c => ?_⟩
  obtain ⟨i,pos,r⟩ := z p f a c
  exact ⟨fun u => by infer_instance,pos,fun X Y g ε e b =>
    r g ε e fun u m => ⟨d.low_iff.mp (b u m).1, (d.rk ..).ge.trans (b u m).2⟩⟩

/-- Transfer along a cofinal family provided every sufficiently high
test of the original monitor is among these, up to isomorphism. -/
lemma Monitor.shift (h : Monitor R Q eval)
    {V : Type} [Preorder V] {test : V → C ⥤ D} (add : ∀ v, (test v).Additive)
    (w : ∀ L : V, ∃ M : U, ∀ u, M ≤ u → ∃ v, L ≤ v ∧ Nonempty (eval u ≅ test v)) :
    Monitor R Q test := by
  classical
  intro L
  obtain ⟨M,m⟩ := w L
  obtain ⟨s,k,b,z⟩ := h M
  choose v l i using fun x : s => m _ (b x x.property)
  refine ⟨Finset.univ.image v,k, ?_, fun p f a c => ?_⟩
  · intro y r
    obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp r
    exact l x
  obtain ⟨-,pos,r⟩ := z p f a c
  refine ⟨add,pos,fun X Y g ε e d => r g ε e fun u n => ?_⟩
  let j := (i ⟨u,n⟩).some
  obtain ⟨lo,bound⟩ := d _ (Finset.mem_image_of_mem v (Finset.mem_univ (⟨u,n⟩ : s)))
  refine ⟨Q.low_iso lo (j.app Y).symm,?_⟩
  have e' : (eval u).map g = j.hom.app X ≫ (test (v ⟨u,n⟩)).map g ≫ j.inv.app Y := by
    rw [← j.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [e']
  exact (Q.rk_comp_le_right ..).trans ((Q.rk_comp_le_left ..).trans bound)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

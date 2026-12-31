module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rail

/-!
# Placing displays freely
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}

section

variable [Engine] [Nontrivial N] [Good M]

lemma gather {ι : Type*} [Countable ι] (P : ι → ∀ v : World D, w ≤ v → Prop)
    (h : ∀ i v (hv : w ≤ v), ∃ u, ∃ k : v.Free u, P i u (hv.trans k.le))
    (mono : ∀ i v u hv, P i v hv → ∀ k : v ≤ u, P i u (hv.trans k)) :
    ∃ v, ∃ k : w.Free v, ∀ i, P i v k.le := by
  cases isEmpty_or_nonempty ι
  · exact ⟨w,World.Cost.refl,isEmptyElim⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  choose r hr hp using h
  let g : ℕ → {v // w ≤ v} := Nat.rec ⟨w,le_rfl⟩ fun n v =>
    ⟨_,v.property.trans (hr (f n) v.val v.property).le⟩
  obtain ⟨v,k⟩ := Law.chain_free (d := D.rawData) (fun n => (g n).val)
    (fun n => hr (f n) _ (g n).property)
  refine ⟨_,k 0,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := hf i
  exact mono _ (g (n+1)).val v _ (hp (f n) _ (g n).property) (k (n+1)).le

lemma panel_free (hx : w.Val t X b) (ho : (M.cuts w t a).On C (M.val w t X)) (n) :
    ∃ v, w.Free v ∧ Panel v a C t b X n := by
  obtain ⟨u,k,Y,l,g⟩ := split_half hx (neg_ne_zero.mpr (radius_pos n).ne')
  obtain ⟨v,h,Z,m,r⟩ := split_half g.1.val (radius_pos n).ne'
  have T : Three v t b n X Y Z :=
    ⟨(Relay.extend h.le).low l,(Relay.extend h.le).high g,m,r⟩
  refine ⟨v,k.trans h,_,_,T,(walls_iff (M := M) T.compact m.1.val).mpr ?_⟩
  rw [← T.eq a, ← Good.map_val (k.trans h).le hx.1]
  exact (on_map _ ho).proj _

lemma display_free (hg : Grade x b) (ho : (M.cuts w t a).On C x) :
    Poss x (fun v => Display v a C t b) := by
  obtain ⟨u,h,X,l,e⟩ := Good.represent x
  change w.Free u at h
  have g := grade_map h.le hg
  have o := on_map h.le ho
  rw [e] at g o
  have k := (grade_val l _).mp g
  obtain ⟨v,h',k'⟩ := gather (w := u) (fun n v _ => Panel v a C t b X n)
    (fun n v hv => by
      have o := on_map hv o
      rw [Good.map_val _ l] at o
      obtain ⟨_,h,k⟩ := panel_free (k.extend hv) o n
      exact ⟨_,h,k⟩)
    (fun _ _ _ _ k e => (Relay.extend e).panel k)
  exact ⟨_,h.trans h',_,⟨k.extend h'.le,k'⟩,by rw [← Good.map_trans h.le h'.le,e,Good.map_val _ l]⟩

end

/-!
# Positive diagrams specifying projections

Choose any subdivision containing the desired cell. Given the input
with value at least b and a live output, `Graph` certifies projection;
it is available after a free extension iff the equality holds.

-/

section

variable {S : Finset (Cell Plane)}

/-- Certificate of a projected value. -/
def Graph (w : World D) (a : Apt N) (S : Finset (Cell Plane)) (C : Cell Plane)
    (t b : ℝ) (X Y : Raw p Ls) : Prop :=
  ∃ f : Cell Plane → Raw p Ls, (∀ i ∈ S, Display w a i t b (f i)) ∧
    w.Null t (X - ∑ i ∈ S, f i) ∧ w.Null t (Y - f C)

variable {L' : Type} [Finite L']
variable {Ls' : Ω → Type} {κ' : Casting Ls' L'} [∀ n, Finite (Ls' n)]
variable {E : Stage p N κ'} {w' : World E}
variable {φ : Raw p Ls →+* Raw p Ls'}

lemma Relay.graph (h : Relay w w' φ) (k : Graph w a S C t b X Y) :
    Graph w' a S C t b (φ X) (φ Y) := by
  obtain ⟨f,d,e,g⟩ := k
  exact ⟨_,fun i hi => h.display (d i hi),by simpa using h.null e,by simpa using h.null g⟩

variable [Engine] [Nontrivial N] [Good M]
variable (hs : Cell.IsSubdivision S ⊤) (hC : C ∈ S)
include hs hC

lemma Graph.correct (hx : w.Live t X) (hy : w.Live t Y) (k : Graph w a S C t b X Y) :
    (M.cuts w t a).proj C (M.val w t X) = M.val w t Y := by
  obtain ⟨f,d,e,g⟩ := k
  obtain ⟨l,r⟩ := val_sum (M := M) (fun i hi => (d i hi).val.1)
  rw [(null_sub hx l).mp e,(null_sub hy (d C hC).val.1).mp g,
    r,map_sum,Finset.sum_eq_single_of_mem C hC]
  · exact (d C hC).on
  · exact fun i hi hn => (d i hi).on.disjoint (hs.disjoint hi hC hn)

lemma Graph.sound (hx : w.Live t X) (hy : w.Live t Y) (h : w.Free v)
    (k : Graph v a S C t b X Y) :
    (M.cuts w t a).proj C (M.val w t X) = M.val w t Y := by
  refine map_inj h ?_
  rw [Good.map_cuts,Good.map_val h.le hx, Good.map_val h.le hy]
  exact k.correct hs hC (hx.extend h.le) (hy.extend h.le)

theorem graph_iff (hx : w.Val t X b) (hy : w.Live t Y) :
    (∃ v, w.Free v ∧ Graph v a S C t b X Y) ↔
      (M.cuts w t a).proj C (M.val w t X) = M.val w t Y := by
  refine ⟨by rintro ⟨_,h,k⟩; exact k.sound hs hC hx.1 hy h, fun eq => ?_⟩
  let z (i : Cell Plane) := (M.cuts w t a).proj i (M.val w t X)
  have g i : Grade (z i) b := grade_proj a i ((grade_val hx.1 _).mpr hx)
  let P (i : Cell Plane) v hv := ∃ Z, Display v a i t b Z ∧ M.map hv (z i) = M.val v t Z
  obtain ⟨v,h,k⟩ := gather (fun i : S => P i)
    (fun i v hv => by
      obtain ⟨u,e,Z,d,k⟩ := display_free (grade_map hv (g i))
        (on_map hv (CellCuts.on_proj ..))
      rw [Good.map_trans] at k
      exact ⟨_,e,Z,d,k⟩)

    (by
      rintro i v u hv ⟨Z,d,k⟩ e
      exact ⟨Z,(Relay.extend e).display d,
        by rw [← Good.map_trans hv e,k,Good.map_val e d.val.1]⟩)
  have all : ∀ i ∈ S, P i v h.le := fun i hi => k ⟨i,hi⟩
  unfold P at all
  choose! f d e using all
  obtain ⟨l,r⟩ := val_sum (M := M) (fun i hi => (d i hi).val.1)
  refine ⟨v,h,f,d,(null_sub (M := M) (hx.extend h.le).1 l).mpr ?_,
    (null_sub (M := M) (hy.extend h.le) (d C hC).val.1).mpr ?_⟩
  · rw [← Good.map_val h.le hx.1,r,
      ← Finset.sum_congr (s₁ := S) rfl e,← map_sum]
    dsimp only [z]
    rw [CellCuts.sum_proj (f := fun i => i) _ hs,CellCuts.proj_top]
  · rw [← Good.map_val h.le hy,← e C hC,← eq]

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

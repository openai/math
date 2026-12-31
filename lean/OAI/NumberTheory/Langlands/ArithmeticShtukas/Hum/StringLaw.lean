module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.String
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.SparkLaw
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.Rack.SignedOps
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.HumLaw
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.Cyc.Contact
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.Combinatorics.Langlands.GapSup

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum

open Combinatorics.Langlands
open BLine Cyc Rack Ranked Filter
variable {p : ℕ} [Fact p.Prime]

section

variable {f g : K p → K p → ℝ → ℝ} {e e' : ℝ}

def Bend (f : K p → K p → ℝ → ℝ) (e : ℝ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ ⦃z y : K p⦄, Good z → Good y →
      ∀ ⦃t : ℝ⦄, 0 < t → Contact (C*t) z y → f z y t ≤ (e + ε)*t

lemma Bend.add (hf : Bend f e) (hg : Bend g e') :
    Bend (fun z y t => f z y t + g z y t) (e + e') := by
  intro ε hε
  obtain ⟨a,ha,hf⟩ := hf _ (half_pos hε)
  obtain ⟨b,-,hg⟩ := hg _ (half_pos hε)
  refine ⟨max a b, ha.trans_le (le_max_left ..), ?_⟩
  intro z y hz hy t ht h
  exact (add_le_add
    (hf hz hy ht (h.mono (mul_le_mul_of_nonneg_right (le_max_left ..) ht.le)))
    (hg hz hy ht (h.mono (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)))).trans
    (le_of_eq (by ring))


lemma Bend.scale (hf : Bend f 0) {c : ℝ} (hc : 0 < c) :
    Bend (fun z y t => c * f z y t) 0 := by
  intro ε hε
  obtain ⟨a,ha,hf⟩ := hf _ (div_pos hε hc)
  refine ⟨a, ha, ?_⟩
  intro z y hz hy t ht h
  exact (mul_le_mul_of_nonneg_left (hf hz hy ht h) hc.le).trans
    (le_of_eq (by simp only [zero_add]; field_simp))

lemma Bend.of_le (hf : Bend f e) (h : ∀ z y t, g z y t ≤ f z y t) (he : e ≤ e') :
    Bend g e' := by
  intro ε hε
  obtain ⟨a,ha,hf⟩ := hf _ hε
  refine ⟨a, ha, ?_⟩
  intro z y hz hy t ht h'
  exact (h z y t).trans ((hf hz hy ht h').trans (by gcongr))

end

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
variable {W : Set (BLine (K p)) → Gens S (K p) → Prop}
variable {x x' : K p → ℝ → S A} {y : K p → ℝ → S B} {e : ℝ}

lemma Clear.bends (hx : Clear x e) : Bend (fun z y t => gap (x z t) (x y t)) e := hx.hold

lemma Lit.act (hx : Lit W x) (i : A.Iso B) : Lit W (fun z t => S.act i (x z t)) where
  linear := by simpa only [← S.act_zero i, S.dist_act] using hx.linear
  hold := by simpa only [S.gap_act] using hx.hold
  pos h b hb w hw hw' T := (hx.pos h b hb w hw hw' T).act _

lemma dist_sum (h : A.Same B) (x : S A) (y : S B) :
    dist (S.sum h x y) 0 ≤ dist x 0 + dist y 0 := by
  rw [← S.sum_zero_zero h]
  exact (S.dist_sum_le ..).trans
    (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))

lemma dist_sup (x y : S A) : dist (x ⊔ y) 0 ≤ dist x 0 + dist y 0 := by
  refine (dist_triangle _ (0 ⊔ y) _).trans
    (add_le_add (BTMetric.dist_sup_right_le ..) ?_)
  simpa [sup_comm 0 y] using (BTMetric.dist_sup_right_le y 0 0)
lemma Lit.sum (hx : Lit W x) (hy : Lit W y) (h : A.Same B) :
    Lit W (fun z t => S.sum h (x z t) (y z t)) where
  linear := by
    obtain ⟨a,ha⟩ := hx.linear
    obtain ⟨b,hb⟩ := hy.linear
    refine ⟨a+b, ?_⟩
    intro z hz t ht
    rw [add_mul]
    exact (dist_sum ..).trans (add_le_add (ha hz ht) (hb hz ht))
  hold := by
    change Bend (fun z y' t => gap (S.sum h (x z t) (y z t)) _) 0
    refine (hx.bends.add hy.bends).of_le (fun z y' t => ?_) (by norm_num)
    apply le_of_mul_le_mul_left _ h.sum.dim_pos
    rw [S.gap_sum, mul_add, Row.dim_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right B.dim_pos.le) (gap_nonneg ..))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A.dim_pos.le) (gap_nonneg ..))
  pos g b hb w hw hw' T := (hx.pos g b hb w hw hw' T).sum _ (hy.pos g b hb w hw hw' T)

lemma Lit.sup (hx : Lit W x) (hy : Lit W x') :
    Lit W (fun z t => x z t ⊔ x' z t) where
  linear := by
    obtain ⟨a,ha⟩ := hx.linear
    obtain ⟨b,hb⟩ := hy.linear
    refine ⟨a+b, ?_⟩
    intro z hz t ht
    rw [add_mul]
    exact (dist_sup ..).trans (add_le_add (ha hz ht) (hb hz ht))
  hold :=
    (hx.bends.add hy.bends).of_le (g := fun z y t =>
      gap (x z t ⊔ x' z t) (x y t ⊔ x' y t)) (fun _ _ _ => gap_sup₂ ..) (by norm_num)
  pos g b hb w hw hw' T := (hx.pos g b hb w hw hw' T).sup (hy.pos g b hb w hw hw' T)

lemma Strum.pad (hx : Strum W x e) (B : Row C) :
    Strum W (fun z t => S.mul (x z t) (0 : S B)) e where
  linear := by simpa only [← S.mul_zero_zero A B, S.dist_mul_left] using hx.linear
  hold := by simpa only [S.gap_mul_left] using hx.hold
  nonneg := hx.nonneg
  spark b hb w hw hw' T := by
    obtain ⟨U,g,h,h',s⟩ := hx.spark b hb w hw hw' T
    exact ⟨U,g,h,h',s.pad B⟩

lemma Strum.tone [TransferAPI.{u,0}] [NatTransferWorks.{u,0}]
    (hx : Strum W x e) (hW : ∀ {U g}, W U g → Jensen.On S U g)
    (h : A.Same B) {z : K p → ℝ → S h.sum} (hy : Lit W y) (hz : Lit W z) :
    Tone (fun v t => hum h (y v t) (z v t) (x v t)) (4*e) where
  fee := mul_nonneg (by norm_num) hx.nonneg
  hold := ((hz.bends.scale (div_pos h.sum.dim_pos A.dim_pos)).add
      (hy.bends.scale (div_pos B.dim_pos A.dim_pos)) |>.add hx.bends).of_le
    (g := fun v w t => hum h (y v t) (z v t) (x v t) - hum h (y w t) (z w t) (x w t))
    (fun _ _ _ => sub_le ..) (by linarith [hx.nonneg])
  linear := by
    obtain ⟨a,ha⟩ := hx.linear
    obtain ⟨b,hb⟩ := hy.linear
    obtain ⟨c,hc⟩ := hz.linear
    refine ⟨(h.sum.dim / A.dim) * (c + (a + b)), ?_⟩
    intro v hv t ht
    rw [hum, abs_mul, abs_of_pos (div_pos h.sum.dim_pos A.dim_pos), mul_assoc, add_mul, add_mul]
    apply mul_le_mul_of_nonneg_left _ (div_pos h.sum.dim_pos A.dim_pos).le
    have m := BTMetric.abs_rk_sub_le_dist (z v t ⊔ S.sum h (x v t) (y v t)) 0
    simp [S.mass, S.rk_zero] at m
    exact (m.trans (dist_sup ..)).trans (add_le_add (hc hv ht)
      ((dist_sum ..).trans (add_le_add (ha hv ht) (hb hv ht))))
  chamber b hb w hw hw' T := by
    obtain ⟨u,hu,hu'⟩ := b.isCompact.exists_isMinOn
      ⟨_,T.center.property⟩ hw.continuousOn
    obtain ⟨U,g,hg,hb',hs⟩ := hx.spark b hb w hw hw' T
    refine hs.hush ((hW hg).joint hb' T) hx.nonneg (T.harm_mem hw)
      (hw' _ hu) ?_ h
      (hy.pos hg b hb' w hw hw' T) (hz.pos hg b hb' w hw hw' T)
    intro i
    rw [← (hw _ i.property).extend_pt]
    exact hu' i.property

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum

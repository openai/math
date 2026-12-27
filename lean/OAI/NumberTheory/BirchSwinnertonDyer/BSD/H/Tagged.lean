module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CalSensor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField

variable {F K : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {A B : Type}

/-- Follow a color by the local embedding. -/
def hue (v : FPlace F) (g : K →ₐ[ℚ] F) : K →+* CPlus v.p :=
  (CPlus.embed v).comp g.toRingHom

section
open Twist

variable {p : Nat.Primes} {j : ℤ} {σ : K →+* CPlus p}
  [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]

lemma Twist.Tag.cancel {c : Twist (Font p A) K} (hc : IsRegular (eval j σ c))
    {x : Twist (Font p A) K} {m : ℕ}
    (h : Tag j σ m (c*x)) :
    Tag j σ m x := by
  induction m generalizing x with
  | zero => exact .zero_order
  | succ m ih =>
    have e := h.eval_zero (Nat.succ_pos _)
    rw [map_mul] at e
    have z : Tag j σ 1 x := Tag.one_order.mpr (hc.left (by simp only [e,mul_zero]))
    rw [Tag, pow_one] at z
    obtain ⟨x,rfl⟩ := z
    rw [mul_left_comm, tag_beta_mul] at h
    exact tag_beta_mul.mpr (ih h)

lemma Twist.Tag.cancel_inc {c : 𝓞 K} (hc : c ≠ 0)
    {x : Twist (Font p A) K} {m : ℕ}
    (h : Tag j σ m (inc _ c * x)) :
    Tag j σ m x := by
  apply h.cancel
  rw [eval_inc]
  exact ((isUnit_iff_ne_zero.mpr ((map_ne_zero σ).mpr (by simpa using hc))).map _).isRegular

end

namespace Stock

/-- Tag on every strict interior band, at every finite place.
The Page argument actually does not matter. -/
def Tagged (X : Stock F A) (e : Axis) (g : K →ₐ[ℚ] F)
    (b : Band) (m : ℕ) (x : A → 𝓞 K) : Prop :=
  ∀ (v : FPlace F) (P : Page) (i : Band), i.Inside b →
    Twist.Tag 0 (hue v g) m ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK x))

variable {X Y : Stock F A} {e : Axis} {g : K →ₐ[ℚ] F}
  {b b' : Band} {m n : ℕ} {x y : A → 𝓞 K}

namespace Tagged

lemma congr (h : X.Tagged e g b m x) (eq : X.values.EqOn x y) :
    X.Tagged e g b m y := by
  intro v P i ib
  rw [← X.readK_congr v eq]
  exact h v P i ib

lemma order (h : X.Tagged e g b m x) (le : n ≤ m) :
    X.Tagged e g b n x :=
  fun v P i ib => (h v P i ib).mono le

lemma narrow (h : X.Tagged e g b m x) (a : b.a ≤ b'.a) (u : b'.b ≤ b.b) :
    X.Tagged e g b' m x :=
  fun v P i ib => h v P i ⟨a.trans_lt ib.1,ib.2.trans_le u⟩

lemma zero_order : X.Tagged e g b 0 x :=
  fun _ _ _ _ => .zero_order

lemma add (hx : X.Tagged e g b m x) (hy : X.Tagged e g b m y) :
    X.Tagged e g b m (x+y) := by
  intro v P i ib
  rw [map_add,map_add]
  exact (hx v P i ib).add (hy v P i ib)

lemma neg (hx : X.Tagged e g b m x) : X.Tagged e g b m (-x) := by
  intro v P i ib
  rw [map_neg,map_neg]
  exact (hx v P i ib).neg

lemma sub (hx : X.Tagged e g b m x) (hy : X.Tagged e g b m y) :
    X.Tagged e g b m (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma const (c : 𝓞 K) : X.Tagged e g b m (fun _ => c) := by
  intro v P i ib
  rw [Listener.readK_const]
  rw [← Twist.base_inc (R := Ink v.p), BandAlg.twistProj_const_eq_zero _ _ _
    (i.zero_notMem_cell e)]
  exact .zero

lemma zero : X.Tagged e g b m 0 :=
  const _

lemma sum {ι : Type*} {S : Finset ι} {z : ι → A → 𝓞 K}
    (h : ∀ j ∈ S, X.Tagged e g b m (z j)) :
    X.Tagged e g b m (∑ j ∈ S, z j) := by
  intro v P i ib
  rw [map_sum,map_sum]
  exact .sum fun j hj => h j hj v P i ib

omit [NumberField K] in
private lemma pointwise (c : 𝓞 K) (x : A → 𝓞 K) :
    c • x = (fun _ => c) * x := by ext a; rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]

lemma smul (h : X.Tagged e g b m x) (c : 𝓞 K) : X.Tagged e g b m (c • x) := by
  rw [pointwise]
  intro v P i ib
  rw [map_mul, Listener.readK_const, BandAlg.twistProj_inc_mul]
  exact (h v P i ib).mul_left _

lemma cancel {c : 𝓞 K} (hc : c ≠ 0) (h : X.Tagged e g b m (c • x)) :
    X.Tagged e g b m x := by
  intro v P i ib
  rw [pointwise] at h
  specialize h v P i ib
  rw [map_mul, Listener.readK_const, BandAlg.twistProj_inc_mul] at h
  exact h.cancel_inc hc

lemma continues (h : X.Tagged e g b m x) (r : X.Continues e Y) :
    Y.Tagged e g b m x :=
  fun v P i ib => r.tag_readK (i.axBound e) (h v P i ib)

end Tagged

lemma Tagged.of_signal {Z : Stock F B} {z : B → 𝓞 K}
    (h : X.Tagged e g b m x)
    (r : (X.map x).Continues e (Z.map z)) :
    Z.Tagged e g b m z :=
  fun v P i ib => r.signal_tag (i.axBound e) (h v P i ib)

lemma Also.tagged (h : (X.map x).Also e.val) :
    X.Tagged e g b m x := by
  intro v P i _
  rw [h.readK]
  exact .zero

@[simp] lemma tagged_map (f : A → B) (z : B → 𝓞 K) :
    (X.map f).Tagged e g b m z ↔ X.Tagged e g b m (fun a => z (f a)) := by
  simp [Tagged]

lemma tagged_one_iff :
    X.Tagged e g b 1 x ↔
      ∀ (v : FPlace F) (P : Page) (i : Band), i.Inside b →
        (X.alg v).pr.proj P (i.cell e)
          (X.mic v (fun a => CPlus.embed v (g (x a)))) = 0 := by
  simp [Tagged,Twist.Tag.one_order,BandAlg.eval_twistProj,Listener.eval_readK,hue]

lemma tagged_install (f : A → B) (s : Sensor F B) (i : s.I)
    (eq : ∀ a ∈ X.values, s.z i (f a) = g (x a)) :
    (X.install f s).Tagged s.axis g (s.band i) 1 x := by
  refine tagged_one_iff.mpr fun v P u hu => ?_
  rw [← (X.install f s).mic_congr v (f := fun a => CPlus.embed v (s.z i (f a))) ?eq]
  · exact X.install_zero f s v P i hu
  rw [(X.continues_install f s).values]
  intro a m
  exact congrArg _ (eq a m)

/-- Stitch across a positive overlap. -/
lemma Tagged.stitch {B : Band}
    (h : X.Tagged e g b m x) (h' : X.Tagged e g b' m x)
    (l : b.a ≤ B.a) (r : B.b ≤ b'.b) (overlap : b'.a < b.b) :
    X.Tagged e g B m x := by
  intro v P i hi
  have bi := l.trans_lt hi.1
  have ib := hi.2.trans_le r
  rcases lt_or_ge i.b b.b with l' | l'
  · exact h v P i ⟨bi,l'⟩
  rcases lt_or_ge b'.a i.a with r' | r'
  · exact h' v P i ⟨r',ib⟩
  obtain ⟨t,xt,ty⟩ := exists_between overlap
  have tp := b'.pos.trans xt
  rw [← BandAlg.twistProj_cut_add _ P ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK x)) (Base.plane e.val) tp.ne',
    BandAlg.twistProj_proj,BandAlg.twistProj_proj]
  apply Twist.Tag.add
  · refine (h v P ⟨i.a,t,i.pos,r'.trans_lt xt⟩ ⟨bi,ty⟩).refine_cell (fun q hq => ?_)
    exact Band.mem_cell.mpr ⟨(Band.mem_cell.mp hq.2).1,(Cell.mem_cut tp.ne').mp hq.1⟩
  · refine (h' v P ⟨t,i.b,tp,ty.trans_le l'⟩ ⟨xt,ib⟩).refine_cell (fun q hq => ?_)
    refine Band.mem_cell.mpr ⟨?_,(Band.mem_cell.mp hq.2).2⟩
    have le := (Cell.mem_cut (neg_ne_zero.mpr tp.ne')).mp hq.1
    rw [inner_neg_left] at le
    exact neg_lt_neg_iff.mp le

lemma Tagged.of_page (P : Page)
    (h : ∀ (v : FPlace F) (i : Band), i.Inside b →
      Twist.Tag 0 (hue v g) m ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK x))) :
    X.Tagged e g b m x := by
  intro v Q i ib
  rw [Band.cell, BandAlg.twistProj_band _ _ _ P]
  exact h v i ib

lemma Tagged.gTint (h : X.Tagged e g b m x)
    {q : Plane} (hq : horizontal e q ∈ b.range) (v : FPlace F) (P : Page) (t : ℝ) :
    (X.alg v).GTint P q 0 (hue v g) m t ((X.mic v).readK x) := by
  obtain ⟨i,qi,ib⟩ := Band.exists_mem_inside hq
  exact .of (Band.mem_cell.mpr qi) (h v P i ib).tint

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

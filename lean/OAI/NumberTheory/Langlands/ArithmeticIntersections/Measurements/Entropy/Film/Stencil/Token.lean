module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Slot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Code
import Mathlib.Tactic.Positivity

/-!
# Resolution to token

Each node forks into one term for each resolution label and each triple of child scores.
Tags and the lower-scores quietness invariant propagate by testing on shards. On every spot
we have an exact reproduction, using trilinearity and the reproduction on bits along with exact
child totals. Then the correction for the parent row (to make its total also exact) does not
spoil tags.

Finally trim and verify the token interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film
namespace Stencil

open Real (exp)

variable {O Ω : Type} [CommRing O] {P : Params O}
variable {s : Shape P} {u : Pin Ω O} {z : Zone} {k : ℕ}
variable {t : Test P Ω}

open Filter

variable {ε : ℝ} {L : Label}

private lemma localized_grade {x y v w : Ω → O} {K : Lens}
    (hw : Displays t K x y v w)
    (d : Spot t.tube)
    (hK : ∀ N, Localized d (K t.tube N) ε L.a L.b L.c)
    (T : Tape t.tube) {A B C n : ℕ}
    (h : n ≤ A+B+C)
    (hx : ∀ f i, d.ShardAt f i → |f-L.a| ≤ ε → Kaleid.Air.pick t.tube i (t.ev x) ∈ T.grade A)
    (hy : ∀ f i, d.ShardAt f i → |f-L.b| ≤ ε → Kaleid.Air.pick t.tube i (t.ev y) ∈ T.grade B)
    (hv : ∀ f i, d.ShardAt f i → |f-L.c| ≤ ε → Kaleid.Air.pick t.tube i (t.ev v) ∈ T.grade C) :
    d.op (t.ev w) ∈ T.grade n := by
  obtain ⟨N,hN⟩ := (hw d).exists
  rw [hN]
  apply d.check_tri _ (t.rises _) (t.rises _) (t.rises _)
  intro a b c i j k hi hj hk hadd e
  obtain ⟨ha,hb,hc⟩ := hK N (hi.pure _) (hj.pure _) (hk.pure _) hadd e
  exact Tape.gate (Tape.lower ((K t.tube N).grade T (hx _ _ hi ha) (hy _ _ hj hb)
    (hv _ _ hk hc)) h) _ _

private lemma child_tag {ℓ p} (bud : Bud k ε p ℓ)
    {x} {a : Slot ℓ} (h : Clear t z a x) {d : Spot t.tube}
    (l : z.lo k < d.val) (r : d.val < z.hi k)
    (f i) (hi : d.ShardAt f i) (hf : |f-p| ≤ ε) :
    Kaleid.Air.pick t.tube i (t.ev x) ∈ t.tag.grade (weight a) := by
  rcases ℓ.eq_zero_or_pos with he | hpos
  · have hz : a.val = 0 := by have := a.isLt; omega
    rw [hz, weight_zero]
    exact t.tag.init _
  · obtain ⟨hl,hr⟩ := bud.band z hpos hf l r
    exact h.tag (hi.spot (bud.pos hpos hf)) hl hr

private lemma child_quiet {ℓ p} (bud : Bud k ε p ℓ)
    {x} {a : Slot ℓ} (h : Clear t z a x) (n) {d : Spot t.tube}
    (f i) (hi : d.ShardAt f i) (hf : |f-p| ≤ ε) :
    Kaleid.Air.pick t.tube i (t.ev x) ∈ t.level.grade (if a.val < ℓ then n else 0) := by
  split
  · next hl => exact h.quiet hl n (hi.spot (bud.pos (by omega) hf))
  · exact t.level.init _

abbrev Fork.Triple (F : Fork k ε L) := Slot F.r × Slot F.s × Slot F.t

def Fork.score (F : Fork k ε L) (p : F.Triple) : Slot k :=
  ⟨p.1.val+p.2.1.val+p.2.2.val, by
    have := p.1.isLt
    have := p.2.1.isLt
    have := p.2.2.isLt
    have := F.add
    omega⟩

lemma Fork.clear (F : Fork k ε L) (p : F.Triple)
    {x y v w : Ω → O} {K : Lens}
    (hx : Clear t z p.1 x) (hy : Clear t z p.2.1 y) (hv : Clear t z p.2.2 v)
    (hw : Displays t K x y v w) (hg : t.Good w)
    (hK : ∀ d N, Localized d (K t.tube N) ε L.a L.b L.c) :
    Clear t z (F.score p) w := by
  refine ⟨hg, ?_, ?_⟩
  · intro d l r
    exact localized_grade hw d (hK d) t.tag (weight_three ..)
      (child_tag F.first hx l r) (child_tag F.second hy l r) (child_tag F.third hv l r)
  · intro h n d
    refine localized_grade hw d (hK d) t.level ?_
      (child_quiet F.first hx n) (child_quiet F.second hy n) (child_quiet F.third hv n)
    change p.1.val+p.2.1.val+p.2.2.val < k at h
    have := F.add
    split_ifs <;> omega

abbrev Table (Ω O : Type) := ∀ k, Row Ω O k

private lemma scale_tri {E : Kaleid.Tube}
    (M : Tri E) (a b c : ℕ) (x y v : Kaleid.Air E) :
    M (a • x) (b • y) (c • v) = (a*b*c) • M x y v := by
  have h₁ (y v) : M (a • x) y v = a • M x y v :=
    map_nsmul (M.reg1 y v).hom _ _
  have h₂ (v) : M x (b • y) v = b • M x y v :=
    map_nsmul (M.reg2 x v).hom _ _
  have h₃ : M x y (c • v) = c • M x y v :=
    map_nsmul (M.reg3 x y).hom _ _
  rw [h₁,h₂,h₃,mul_smul,mul_smul]

private lemma sum_triple (F : Fork k ε L)
    {x : Table Ω O} (hx : ∀ i, i < k → Exact s u (x i))
    (M : Tri t.tube) :
    (∑ p : F.Triple, M (t.ev (x F.r p.1)) (t.ev (x F.s p.2.1))
      (t.ev (twist s (x F.t) p.2.2))) =
    s.beam k • M (t.ev u.bit) (t.ev u.bit) (3-2*t.ev u.bit) := by
  calc
    _ = M (t.ev (∑ a, x F.r a)) (t.ev (∑ b, x F.s b)) (t.ev (∑ c, twist s (x F.t) c)) := by
      simp only [Fork.Triple, Fintype.sum_prod_type, map_sum]
      rw [M.sum1]
      simp only [Tri.sum2]
      simp only [Tri.sum3]
    _ = _ := by

      rw [(hx _ F.first.lt).total, (hx _ F.second.lt).total,
        (hx _ F.third.lt).twisted]
      simp only [target, map_nsmul, map_sub, map_mul, map_ofNat, scale_tri, s.beam_fork F]

namespace Layer

variable (B : Balanced ε) (F : ∀ i, Fork k ε (B.label i))

abbrev Term := (i : B.Index) × (F i).Triple

def score (p : Term B F) : Slot k := (F p.1).score p.2

def shows (s : Shape P) (x : Table Ω O) (p : Term B F)
    (w : Ω → O) (t : Test P Ω) : Prop :=
  Displays t (B.lens p.1)
    (x (F p.1).r p.2.1) (x (F p.1).s p.2.2.1) (twist s (x (F p.1).t) p.2.2.2) w

lemma reproduction {x : Table Ω O} (hx : ∀ i, i < k → Exact s u (x i))
    (hb : t.Good u.bit) {w : Term B F → Ω → O}
    (hw : ∀ p, shows B F s x p (w p) t)
    (d : Spot t.tube) :
    ∑ p, d.op (t.ev (w p)) = d.op (t.ev (target s u k)) := by
  obtain ⟨N,hN⟩ := (eventually_all.mpr (fun p => hw p d)).exists
  simp_rw [hN]
  rw [Fintype.sum_sigma]
  have bits : t.ev u.bit * t.ev u.bit = t.ev u.bit := by
    rw [← map_mul]; congr 1
    ext i
    rcases u.bit_is i with h|h <;> simp [h]
  calc
    _ = ∑ i, s.beam k • d.op (B.lens i t.tube N (t.ev u.bit) (t.ev u.bit) (3-2*t.ev u.bit)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_sum, ← map_nsmul]
      exact congrArg d.op (sum_triple (F i) hx (B.lens i t.tube N))
    _ = _ := by

      rw [← Finset.smul_sum, B.bit t.tube d N bits hb, target, map_nsmul, map_nsmul]

lemma card (hc : (Fintype.card B.Index : ℝ) ≤ exp (s.C * s.x k)) :
    (Fintype.card (Term B F) : ℝ) ≤ exp (s.bulk k) := by
  unfold Term
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _i : B.Index, ((k:ℝ)+1)^3 := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Fork.Triple, Slot, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      rw [pow_succ',sq]
      gcongr
      · exact (F i).first.lt.le
      · exact (F i).second.lt.le
      · exact (F i).third.lt.le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (s.bulk_exp k)

variable {R : Rig P Ω}

private lemma one (hk : 0 < k) (z : Zone)
    (hB : ∀ i, Implements R s.C (s.x k) (B.lens i))
    {x : Table Ω O} (hx : ∀ i, i < k → Exact s u (x i))
    (p : Term B F) :
    Build R.machine (exp (-s.toll k))
      (fun w => P.box.Bound w (exp (s.width k (score B F p) - 3 - s.bulk k)))
      (fun w t Q =>
        (∀ i, i < k → Clean t z (x i)) →
        Clear t z (score B F p) w ∧ shows B F s x p w t ∧ (t.Quiet u.bit → Q)) := by
  rcases p with ⟨i,p⟩
  have er := hx _ (F i).first.lt
  have es := hx _ (F i).second.lt
  have et := hx _ (F i).third.lt
  refine Build.map (hB i (s.toll_ge hk) (er.bound p.1) (es.bound p.2.1)
    (et.twist_bound p.2.2)) le_rfl ?_
  intro w bound
  refine ⟨w,bound.exp_mono (s.envelope hk (F i) ..), ?_⟩
  intro t Q h c
  have cr := c _ (F i).first.lt
  have cs := c _ (F i).second.lt
  have ct := c _ (F i).third.lt
  obtain ⟨g,disp,q⟩ := h (cr _).good (cs _).good (ct.twisted s _).good
  refine ⟨(F i).clear p (cr _) (cs _) (ct.twisted s _) disp g (B.loc i t.tube),disp,?_⟩
  intro hb
  exact (q (cr.quiet er hb _) (cs.quiet es hb _) (quiet_twist s (ct.quiet et hb _))).2

include F in
lemma parent (hk : 0 < k) (z : Zone)
    (hc : (Fintype.card B.Index : ℝ) ≤ exp (s.C * s.x k))
    (hB : ∀ i, Implements R s.C (s.x k) (B.lens i))
    {x : Table Ω O} (hx : ∀ i, i < k → Exact s u (x i)) :
    Build R.machine (exp (s.bulk k) * exp (-s.toll k))
      (fun w : Row Ω O k => Exact s u w)
      (fun w t Q =>
        t.Ready z.a s.D u → (∀ i, i < k → Clean t z (x i)) →
        Clean t z w ∧ (t.Quiet u.bit → Q)) := by
  have bound := card B F hc
  refine (Build.parallel (one B F hk z hB hx)).map ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
  intro w hw
  refine ⟨_,collect_exact u bound hw,?_⟩
  rintro t Q ⟨q,hq,finish⟩ hb c
  exact ⟨collect_clean hb.bit (fun i => (hq i c).1)
    (reproduction B F hx hb.bit (fun i => (hq i c).2.1)),
    fun h => finish (fun i => (hq i c).2.2 h)⟩

end Layer

section
variable (s : Shape P) (u : Pin Ω O) (z : Zone) (R : Rig P Ω)
    (hR : ∀ ⦃g⦄, 100 ≤ g → Offers P s.C g (Implements R s.C g))
include hR

private lemma next_row (hk : 0 < k)
    {x : Table Ω O} (hx : ∀ i, i < k → Exact s u (x i)) :
    Build R.machine (exp (s.bulk k) * exp (-s.toll k))
      (fun w : Row Ω O k => Exact s u w)
      (fun w t Q =>
        t.Ready z.a s.D u → (∀ i, i < k → Clean t z (x i)) →
        Clean t z w ∧ (t.Quiet u.bit → Q)) := by
  rcases le_or_gt k slotCount with h|h
  · obtain ⟨w,e,n⟩ := leaf s u z h
    exact Build.ret (by positivity) w e fun t hb _ => ⟨n t hb,fun _ => trivial⟩
  obtain ⟨B,hc,hB⟩ := (hR (s.xmin hk)).2
  exact Layer.parent B (fun i => (split h (s.precision k) (B.label i)).some) hk z hc hB hx

lemma table (k : ℕ) :
    Build R.machine (s.budget k)
      (fun x : Table Ω O => ∀ i, i ≤ k → Exact s u (x i))
      (fun x t Q =>
        t.Ready z.a s.D u → (∀ i, i ≤ k → Clean t z (x i)) ∧ (t.Quiet u.bit → Q)) := by
  induction k with
  | zero =>
    obtain ⟨w,e,n⟩ := leaf s u z (Nat.zero_le _)
    let x : Table Ω O
      | 0 => w
      | _+1 => 0
    refine Build.ret (by simp [Shape.budget]) x ?_ ?_

    · simpa [x] using e
    · intro t hb; simpa [x] using n t hb
  | succ k ih =>
    apply ih.cut
    intro x hx
    refine (next_row s u z R hR (Nat.succ_pos k)
      (fun i hi => hx i (Nat.le_of_lt_succ hi))).map (s.budget_step k) ?_
    intro w hw
    refine ⟨Function.update x (k+1) w, ?_, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|lt
      · simpa
      · rw [Function.update_of_ne lt.ne]
        exact hx i (Nat.le_of_lt_succ lt)
    · intro t Q h A hA hb
      obtain ⟨cold,q₁⟩ := hA hb
      obtain ⟨cnew,q₂⟩ := h hb (fun i hi => cold i (Nat.le_of_lt_succ hi))
      refine ⟨?_, fun l => ⟨q₁ l,q₂ l⟩⟩
      intro i hi
      rcases hi.eq_or_lt with rfl|lt
      · simpa
      · rw [Function.update_of_ne lt.ne]
        exact cold i (Nat.le_of_lt_succ lt)

end

theorem token (h : Resolution) : Token := by
  intro O _ P
  obtain ⟨C,hc,hR⟩ := h P
  obtain ⟨C',hc',mk⟩ := setup P C hc
  refine ⟨C',by linarith [P.box.one_le_factor], ?_⟩
  intro g hg D hD m hm
  obtain ⟨s,rfl,rfl,rfl⟩ := mk hg hD
  refine ⟨s.D * root m, ?_⟩
  intro a b ha hab ratio Ω R u
  let z : Zone := ⟨a,b,ha,hab,ratio⟩
  refine (table s u z R (fun _ h => hR h R) (root m)).map (s.budget_bound _) ?_
  intro x hx
  have e := hx _ le_rfl
  refine ⟨keep (x (root m)),e.keep_bound.mono ?_, ?_⟩
  · unfold Shape.beam
    push_cast
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  · intro t Q ht hb
    obtain ⟨g,j,q⟩ := at_root hm ((ht hb).1 _ le_rfl) e
    exact ⟨g,j,by simpa [target,Shape.beam] using q, (ht hb).2⟩

end Stencil

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

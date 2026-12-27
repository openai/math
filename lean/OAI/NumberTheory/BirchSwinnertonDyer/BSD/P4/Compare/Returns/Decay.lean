module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Debt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.P3.Vol BSD.Bound

namespace BSD.P4.Compare.Returns

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {I J : Type*}

/-- Rapid decay at a fixed positive decay rate. -/
def Quick (X Y : I → PropCat C) (s t : Speed) (u w : I → ℝ)
    (F : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    PDecay u (fun i => (F i).mat) (fun i => (X i).seq.level s) (fun i => (Y i).seq.level t)
      (fun _ => c) w

section API
variable (X Y : ℤ → PropCat C) (s t : Speed)

abbrev Swift (f : ∀ n, X n ⟶ Y n) :=
  Quick X Y s t (fun n : ℤ => (n : ℝ)) (fun _ => 0) f

abbrev SwiftTail (F : ∀ n, ℕ → (X n ⟶ Y n)) :=
  Quick (fun i : ℤ × ℕ => X i.1) (fun i => Y i.1) s t (fun i => i.1)
    (fun i => -2*((i.2:ℝ)+2)^2) (fun i => F i.1 i.2)


/-- Coherent returns for lane operators S,T intertwined by f.
The index k stands for coefficient k+1. -/
structure Package (S : ∀ n, End (X n)) (T : ∀ n, End (Y n))
    (f : ∀ n, X n ⟶ Y n) (L : ∀ n, ℕ → (Y n ⟶ X n)) : Prop where
  move (n) : S n ≫ f n = f n ≫ T n
  swiftS : Swift X X s s S
  swiftT : Swift Y Y t t T
  swiftf : Swift X Y s t f
  swiftL (k) : Swift Y X t s (fun n => L n k)
  pre : SwiftTail X X s s (fun n k => (S n ^ (k+1)).asHom - f n ≫ L n k)
  post : SwiftTail Y Y t t (fun n k => (T n ^ (k+1)).asHom - L n k ≫ f n)
  nextPre : SwiftTail Y X t s (fun n k => L n (k+1) - T n ≫ L n k)
  nextPost : SwiftTail Y X t s (fun n k => L n (k+1) - L n k ≫ S n)
end API

variable {X Y : I → PropCat C} {s t : Speed} {F G : ∀ i, X i ⟶ Y i} {u v w w' : I → ℝ}

namespace Quick

lemma congr (h : Quick X Y s t u w F) (e : ∀ i, F i = G i) :
    Quick X Y s t u w G := funext e ▸ h

lemma reindex (h : Quick X Y s t u w F) (e : J → I) :
    Quick (fun j => X (e j)) (fun j => Y (e j)) s t
      (fun j => u (e j)) (fun j => w (e j)) (fun j => F (e j)) :=
  let ⟨c,hc,h⟩ := h; ⟨c,hc,h.preindex _⟩

lemma mono (h : Quick X Y s t u w F) (hu : Poly v u) :
    Quick X Y s t v w F := let ⟨c,hc,h⟩ := h; ⟨c,hc,h.mono hu⟩

lemma of_le_add (h : Quick X Y s t u w F)
    {d} (hd : Poly u d) (hw : ∀ i, w i ≤ w' i + d i) :
    Quick X Y s t u w' F := let ⟨c,hc,h⟩ := h; ⟨c,hc,h.of_le_add hd hw⟩

lemma of_le (h : Quick X Y s t u w F) (hw : ∀ i, w i ≤ w' i) :
    Quick X Y s t u w' F := let ⟨c,hc,h⟩ := h; ⟨c,hc,h.of_le hw⟩

lemma add (hf : Quick X Y s t u w F) (hg : Quick X Y s t u w G) :
    Quick X Y s t u w (fun i => F i + G i) :=
  let ⟨c,hc,hf⟩ := hf; let ⟨d,hd,hg⟩ := hg; ⟨min c d, lt_min hc hd,hf.add_sup hg⟩

lemma neg (hf : Quick X Y s t u w F) : Quick X Y s t u w (fun i => -F i) :=
  let ⟨c,hc,h⟩ := hf; ⟨c,hc,h.neg⟩

lemma sub (hf : Quick X Y s t u w F) (hg : Quick X Y s t u w G) :
    Quick X Y s t u w (fun i => F i - G i) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma decays (hf : Quick X Y s t u w F) (i) :
    PDecays (F i).mat ((X i).seq.level s) ((Y i).seq.level t) :=
  let ⟨_,_,h⟩ := hf; h.pdecays i

lemma defer (x : I → ℝ)
    (hX : Format u (fun i => (X i).seq.toShape))
    (hY : Format u (fun i => (Y i).seq.toShape))
    (h : Quick X Y s t (fun i => |u i| + |x i|) w F) :
    ∃ p : Growth, Quick X Y s t u (fun i => w i + p |x i|) F := by
  obtain ⟨c,hc,h⟩ := h
  have hd : Poly
      (fun e : MEntry (fun i => (X i).seq) (fun i => (Y i).seq) =>
        |Entry.param u e| + |x e.i|)
      (Entry.param (fun i => |u i| + |x i|)) :=
    (Poly.refl _).congr fun e => by
      rw [abs_of_nonneg (Entry.param_nonneg ..)]
      dsimp [Entry.param]
      rw [abs_of_nonneg (by positivity : 0 ≤ |u e.i| + |x e.i|)]
      ring
  obtain ⟨p,hp⟩ := Weight.defer _ (fun _ => abs_nonneg _) (h.entries.weight.mono hd)
  exact ⟨p,c,hc,hX,hY,.const _ hc,of_weight (hp.of_le fun _ => (by ring_nf; exact le_rfl))⟩

end Quick


abbrev Slot := ℤ × ℕ
abbrev cost (i : Slot) : ℝ := |(i.1:ℝ)| + (i.2:ℝ)

section
variable (X Y : ℤ → PropCat C) (s t : Speed)

abbrev Rapid (F : ∀ i : Slot, X i.1 ⟶ Y i.1) :=
  Quick (fun i : Slot => X i.1) (fun i => Y i.1) s t cost 0 F

def penny (p : Growth) (c : ℝ) (i : Slot) : ℝ :=
  if p |(i.1:ℝ)| ≤ i.2 then -Real.exp (c*i.2) else 0

def Tiny (F : ∀ i : Slot, X i.1 ⟶ Y i.1) : Prop :=
  ∃ (p : Growth) (c : ℝ), 0 < c ∧
    Quick (fun i : Slot => X i.1) (fun i => Y i.1) s t cost (penny p c) F

/-- Gap: exact recovery to exponential output depth. -/
def Gap (F G : ∀ i : Slot, X i.1 ⟶ Y i.1) : Prop :=
  ∃ (p : Growth) (c : ℝ), 0 < c ∧
    ∀ i y x, p |(i.1:ℝ)| ≤ i.2 → F i y x ≠ G i y x →
      Real.exp (c*i.2) ≤ (Y i.1).seq.d y

lemma penny_nonpos (p : Growth) (c : ℝ) (i : Slot) : penny p c i ≤ 0 := by
  unfold penny
  split
  · exact neg_nonpos.mpr (Real.exp_pos _).le
  · exact le_rfl

lemma penny_le {p q : Growth} {c d : ℝ} (hp : ∀ x, p x ≤ q x) (hc : d ≤ c)
    (i : Slot) : penny p c i ≤ penny q d i := by
  conv_rhs => unfold penny
  split
  · next h =>
      rw [penny,_root_.ite_eq_left ((hp _).trans h)]
      gcongr
  · exact penny_nonpos ..

variable {X Y s t} {A B : ∀ i : Slot, X i.1 ⟶ Y i.1}

lemma Rapid.swift (h : Rapid X Y s t A) (k) :
    Swift X Y s t (fun n => A (n,k)) :=
  (h.reindex (fun n => (n,k))).mono ((Poly.refl _).abs.add (.const _ k))

lemma cost_subseq (p : ℕ → ℕ) (hp : ∀ k, p k ≤ k+1) :
    Poly cost (fun i => cost (i.1,p i.2)) := by
  refine ((Poly.refl cost).add (Poly.const _ 1)).of_le' fun i => ?_
  unfold cost
  rw [abs_of_nonneg (show (0:ℝ) ≤ _ + _ by positivity), add_assoc]
  gcongr
  exact_mod_cast hp i.2

lemma Rapid.subseq (h : Rapid X Y s t A) (p : ℕ → ℕ) (hp : ∀ k, p k ≤ k+1) :
    Rapid X Y s t (fun i => A (i.1,p i.2)) :=
  (h.reindex (fun i : Slot => (i.1,p i.2))).mono (cost_subseq p hp)

lemma Gap.tail (h : ∀ i : Slot, 10 ≤ i.2 → A i = B i) : Gap X Y A B := by
  refine ⟨Growth.const 10,1,one_pos,fun i y x hi ne => (ne ?_).elim⟩
  norm_num at hi
  rw [h i (by exact_mod_cast hi)]

private lemma gap_weight {r c d : ℝ} (hr : 0 < r) {p : Growth} {i : Slot}
    (h : p |(i.1:ℝ)| ≤ i.2 → Real.exp (c*i.2) ≤ d) :
    0 ≤ penny p (c/4) i + r/2 * √|d| + r⁻¹ := by
  unfold penny
  split
  case isFalse => positivity
  case isTrue hi =>
    let t := Real.exp (c/4*i.2)
    have ht : t^2 ≤ √|d| := Real.le_sqrt_of_sq_le (by
      dsimp [t]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      push_cast
      ring_nf
      exact (h hi).trans (le_abs_self _))
    apply nonneg_of_mul_nonneg_left _ hr
    change 0 ≤ (-t + _ + _) * r
    rw [add_mul,inv_mul_cancel₀ hr.ne']
    nlinarith only [sq_nonneg (r*t - 1), mul_le_mul_of_nonneg_left ht (sq_nonneg r)]

/-- Gap implies tiny error by using half the depth decay. -/
lemma Gap.tiny (h : Gap X Y A B)
    (hA : Rapid X Y s t A) (hB : Rapid X Y s t B) :
    Tiny X Y s t (fun i => A i - B i) := by
  obtain ⟨p,c,hc,h⟩ := h
  obtain ⟨r,hr,d⟩ := hA.sub hB
  refine ⟨p,c/4,by positivity,r/2,half_pos hr,d.source,d.target,
    .const _ (half_pos hr),of_weight ?_⟩
  apply ScaledWeight.cases (fun e => A e.i e.y e.x = B e.i e.y e.x)
  · exact ScaledWeight.zero.congr fun e => Eq.symm (sub_eq_zero.mpr e.property)
  · refine (d.entries.weight.reindex _).of_le_add (.const _ r⁻¹) ?_
    rintro ⟨⟨i,x,y⟩,ne⟩
    have := gap_weight hr fun hi => h i y x hi ne
    dsimp [Entry.dx, Entry.dy]
    linarith only [this,mul_nonneg hr.le (Real.sqrt_nonneg |((X i.1).seq.d x:ℝ)|)]

lemma Tiny.add (h : Tiny X Y s t A) (g : Tiny X Y s t B) :
    Tiny X Y s t (fun i => A i + B i) := by
  obtain ⟨p,c,hc,h⟩ := h
  obtain ⟨q,d,hd,g⟩ := g
  refine ⟨p+q,min c d,lt_min hc hd,(h.of_le ?_).add (g.of_le ?_)⟩
  · exact penny_le (fun x => by simp [q.nonneg]) (min_le_left ..)
  · exact penny_le (fun x => by simp [p.nonneg]) (min_le_right ..)

lemma Tiny.neg (h : Tiny X Y s t A) :
    Tiny X Y s t (fun i => -A i) :=
  let ⟨p,c,hc,h⟩ := h; ⟨p,c,hc,h.neg⟩

lemma Tiny.congr (h : Tiny X Y s t A) (e : ∀ i, A i = B i) :
    Tiny X Y s t B := funext e ▸ h

lemma Tiny.subseq (h : Tiny X Y s t A) (j : ℕ → ℕ)
    (hj : ∀ k, j k ≤ k+1 ∧ k ≤ 3*j k+6) :
    Tiny X Y s t (fun i => A (i.1,j i.2)) := by
  obtain ⟨p,c,hc,h⟩ := h
  refine ⟨Growth.const 3 * p + Growth.const 12,c/6,by positivity,
    ((h.reindex (fun i : Slot => (i.1,j i.2))).mono
      (cost_subseq j (fun k => (hj k).1))).of_le fun i => ?_⟩
  conv_rhs => unfold penny
  split
  case isFalse => exact penny_nonpos ..
  case isTrue hi =>
    simp at hi
    have hi' : (i.2:ℝ) ≤ 3*(j i.2:ℝ) + 6 := by exact_mod_cast (hj i.2).2
    rw [penny,_root_.ite_eq_left (by dsimp; linarith),neg_le_neg_iff,Real.exp_le_exp,
      div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [p.nonneg |(i.1:ℝ)|]) hc.le

open Filter in
/-- Arbitrary polynomial saving in k at cost n. -/
lemma Tiny.save (h : Tiny X Y s t A) (q : Growth) :
    Quick (fun i : Slot => X i.1) (fun i => Y i.1)
      s t (fun i => i.1) (fun i => -q i.2) A := by
  obtain ⟨p,c,hc,h⟩ := h
  have h0 : Rapid X Y s t A := h.of_le (penny_nonpos _ _)
  obtain ⟨_,_,d⟩ := h0.swift 0
  obtain ⟨r,hr⟩ := Quick.defer (s := s) (t := t) (w := penny p c) (F := A) (fun i => i.2)
    (d.source.reindex Prod.fst (.refl _)) (d.target.reindex Prod.fst (.refl _))
    (by simpa only [Nat.abs_cast] using h)
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (((Poly.refl (fun k : ℝ => k)).growth (r+q)).eventually_lt_exp_mul tendsto_id hc)
  let z := p + Growth.const a
  refine hr.of_le_add (((Poly.refl _).abs.growth z).growth (r+q)) fun i => ?_
  rw [Nat.abs_cast]
  rcases le_total (z |(i.1:ℝ)|) i.2 with hi|hi
  · rw [Growth.add_apply,Growth.const_apply] at hi
    rw [penny,_root_.ite_eq_left (by linarith [abs_nonneg a])]
    have := lt_of_abs_lt (ha i.2 (by linarith [p.nonneg |(i.1:ℝ)|, le_abs_self a]))
    rw [Growth.add_apply] at this
    linarith [(r+q).nonneg (z |(i.1:ℝ)|)]
  · have := (r+q).mono_apply hi
    rw [Growth.add_apply] at this
    linarith [penny_nonpos p c i]

lemma Tiny.swiftTail (h : Tiny X Y s t A) :
    SwiftTail X Y s t (fun n k => A (n,k)) :=
  (h.save (2 * (Growth.id + 2)^2)).of_le fun i => by simp [pow_two, neg_mul]

end
end BSD.P4.Compare.Returns

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Garden

/-! ## Feather -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script

variable (x : h.Script u) (d : NT u s) (i : ↥s)

def excess : Ctrl u ℝ := d.width i - x.fee i

lemma excess_pull (r : J → I) :
    (x.pull r).excess (d.reindex r (.refl _)) i =
      Ctrl.reindex r (.refl _) (x.excess d i) := by
  rw [excess, Twist.width_reindex]; rfl

def trim (b : Bool) (p : Ctrl u ℝ) : NT u s :=
  d - (nominalRays u s).ray i b p

lemma trim_width (b p j) :
    (trim d i b p).width j = d.width j - if j = i then p else 0 := by
  simp [trim,nominalRays,Twist.width_unary]

lemma excess_trim (b p) :
    x.excess (trim d i b p) i = x.excess d i - p := by
  simp [excess,trim_width,sub_right_comm]

lemma trim_le (b) {p} (hp : 0 ≤ p) : trim d i b p ≤ d :=
  sub_le_self _ (map_nonneg _ hp)

lemma trim_pull (b p) (r : J → I) :
    (trim d i b p).reindex r (.refl _) =
      trim (d.reindex r (.refl _)) i b (Ctrl.reindex r (.refl _) p) := by
  change (d - Twist.unary i ((atlas _).ray b p)).reindex _ _ = _
  rw [Twist.reindex_sub, Twist.reindex_unary]
  rfl

namespace Roomy

variable {x d} (z : x.Roomy d)

include z in
lemma excess_nonneg : 0 ≤ x.excess d i := sub_nonneg.mpr (z.pays i)

include z in
lemma shaved (b) {p} (lp : p ≤ x.excess d i) : x.Roomy (trim d i b p) := by
  refine ⟨z.null.sub ?_, fun j => ?_⟩
  · simp [nominalRays]
  · rw [trim_width]; split
    · next h => subst j; exact le_sub_comm.mp lp
    · simpa using z.pays j

include z in
lemma square {p q : Ctrl u ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (l : p + q ≤ x.excess d i) :
    x.Square (trim (trim d i true p) i false q)
      (trim d i true p) (trim d i false q) d := by
  have r := z.shaved i true ((le_add_of_nonneg_right hq).trans l)
  refine ⟨r.shaved i false ?_,r,z.shaved i false ((le_add_of_nonneg_left hp).trans l),z,
    trim_le _ _ _ hq, sub_le_sub (trim_le _ _ _ hp) le_rfl,
    trim_le _ _ _ hp, trim_le _ _ _ hq,
    i,⟨q,hq⟩,⟨p,hp⟩, sub_add_cancel ..,?_,sub_add_cancel ..⟩
  · rw [excess_trim]
    exact le_sub_iff_add_le'.mpr l
  · exact (sub_add_eq_add_sub ..).trans
      (congrArg (· - _) (sub_add_cancel ..))

end Roomy

namespace Feather

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tree

def spend (a : ℝ) (b : Bool) : ∀ n, sprig n → ℝ
  | 0,_ => 0
  | n+1,r => spend a b n r.1 + if b = r.2 then a / 2^n / 2 else 0

lemma spend_nonneg {a : ℝ} (ha : 0 ≤ a) (b : Bool) :
    ∀ n r, 0 ≤ spend a b n r
  | 0,_ => le_rfl
  | n+1,r => add_nonneg (spend_nonneg ha b n r.1) (by split <;> positivity)

lemma spent (a : ℝ) (n) (r) :
    a - spend a true n r - spend a false n r = a / 2^n := by
  induction n with
  | zero => simp [spend]
  | succ n ih =>
    simp only [spend,pow_succ,div_mul_eq_div_div]
    cases r.2 <;> norm_num <;> linarith [ih r.1]

lemma both_le {a : ℝ} (ha : 0 ≤ a) (n r) :
    spend a true n r + spend a false n r ≤ a := by
  linarith [spent a n r,show 0 ≤ a / 2^n from by positivity]

lemma one_le {a : ℝ} (ha : 0 ≤ a) (b n r) : spend a b n r ≤ a := by
  cases b <;> linarith [both_le ha n r,spend_nonneg ha true n r,spend_nonneg ha false n r]

variable {x d} (z : x.Roomy d) (N : I → ℕ)

include z in
def fee (b : Bool) : Ctrl (u ∘ soil N) ℝ :=
  ⟨fun v => spend (x.excess d i v.i) b v.n v.spr,
    ((x.excess d i).expLin.comp (soil N)).of_le' fun v => by
      rw [abs_of_nonneg (spend_nonneg (z.excess_nonneg i v.i) ..)]
      exact one_le (z.excess_nonneg i v.i) ..⟩

lemma fee_nn (b) : 0 ≤ fee i z N b :=
  fun v => spend_nonneg (z.excess_nonneg i v.i) ..

def page :=
  trim (trim (reNT (soil N) d) i true (fee i z N true)) i false (fee i z N false)

lemma le : page i z N ≤ reNT (soil N) d :=
  (trim_le _ _ _ (fee_nn _ _ _ _)).trans (trim_le _ _ _ (fee_nn _ _ _ _))

lemma roomy : (x.pull (soil N)).Roomy (page i z N) := by
  refine ((z.pull (soil N)).square i (fee_nn _ _ _ _) (fee_nn _ _ _ _) ?_).ra
  rw [excess_pull]
  exact fun v => both_le (z.excess_nonneg i v.i) ..

lemma leftover (v) :
    (x.pull (soil N)).excess (page i z N) i v = x.excess d i v.i / 2^v.n := by
  unfold page
  rw [excess_trim,excess_trim]
  erw [excess_pull]
  exact spent _ v.n v.spr

abbrev pullFee {J : Type} (r : J → Node N) (b : Bool) :=
  Ctrl.reindex r (.refl _) (fee i z N b)

lemma pull_page {J : Type} (r : J → Node N) :
    reNT r (page i z N) =
      trim (trim (reNT (soil N ∘ r) d) i true (pullFee i z N r true))
        i false (pullFee i z N r false) := by
  change (trim _ _ _ _).reindex _ _ = _
  rw [trim_pull,trim_pull]
  rfl

lemma top_eq : reNT (top N) (page i z N) = d := by
  rw [pull_page]
  have hf b : pullFee i z N (top N) b = 0 := rfl
  rw [hf,hf]
  change trim (trim d i true 0) i false 0 = d
  rw [trim,trim,map_zero,map_zero,sub_zero,sub_zero]

abbrev family := (x.pull (soil N)).pull (par N)
abbrev amount := (family (x := x) N).excess (reNT (par N) (page i z N)) i

lemma amount_nn : 0 ≤ amount i z N :=
  ((roomy i z N).pull (par N)).excess_nonneg i

def half : Ctrl ((u ∘ soil N) ∘ par N) ℝ :=
  ⟨fun f => amount i z N f / 2,
    (amount i z N).expLin.of_le' fun f => by
      rw [abs_of_nonneg (div_nonneg (amount_nn i z N f) (by norm_num))]
      exact half_le_self (amount_nn i z N f)⟩

lemma half_nn : 0 ≤ half i z N :=
  fun _ => div_nonneg (amount_nn i z N _) (by norm_num)

lemma fee_bud (c b : Bool) :
    pullFee i z N (bud N c) b =
      pullFee i z N (par N) b + if b = c then half i z N else 0 := by
  ext f
  change spend (x.excess d i f.val.i) b (f.val.n+1) (f.val.spr,c) = _
  rw [spend]
  split
  · change _ = _ + amount i z N f / 2
    have : amount i z N f = x.excess d i f.val.i / 2^f.val.n := by
      unfold amount family
      erw [excess_pull]
      exact leftover i z N f.val
    rw [this]
    rfl
  · rfl

private lemma combine (t : NT u s) (p q a : Ctrl u ℝ) (c : Bool) :
    trim (trim t i true (p + if true = c then a else 0)) i false
        (q + if false = c then a else 0) =
    trim (trim (trim t i true p) i false q) i c a := by
  unfold trim
  split_ifs <;> subst_vars <;> try contradiction
  · rw [add_zero,map_add,← sub_sub,sub_right_comm]
  · rw [add_zero,map_add,← sub_sub]
  · cases c <;> contradiction

lemma bud_page (c) :
    reNT (bud N c) (page i z N) =
      trim (reNT (par N) (page i z N)) i c (half i z N) := by
  rw [pull_page,pull_page,fee_bud,fee_bud]
  exact combine i (reNT (soil N ∘ par N) d)
    (pullFee i z N (par N) true) (pullFee i z N (par N) false) (half i z N) c

/-- Tree of simultaneous binary narrowings on one axis. -/
def feather : Garden x d N where
  n := page i z N
  roomy := roomy i z N
  le := le i z N
  top_eq := top_eq i z N
  fork := by
    rw [bud_page,bud_page]
    exact ⟨_, ((roomy i z N).pull (par N)).square i (half_nn i z N) (half_nn i z N)
      (fun _ => (add_halves _).le)⟩

lemma excess (l : Leaf N) :
    (x.pull (Garden.stem N)).excess (feather i z N).tipTwist i l =
      x.excess d i l.1 / 2^(N l.1) := by
  change ((x.pull (soil N)).pull (tip N)).excess
    ((page i z N).reindex (tip N) (.refl _)) i l = _
  rw [excess_pull]
  exact leftover i z N (tip N l)

end Feather
end Script

end BSD.P4.Context.Covers
end

/-! ## Trim -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tree

/-- Number of halvings. -/
def height (x : ℝ) : ℕ :=
  ⌈Real.log (max 1 x) * (Real.log 2)⁻¹⌉₊

lemma le_height (x) : x ≤ 2^(height x) := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (le_max_right 1 _).trans ((Real.log_le_log_iff (by positivity) (by positivity)).mp ?_)
  rw [Real.log_pow]
  exact (div_le_iff₀ p).mp (by rw [div_eq_mul_inv]; exact Nat.le_ceil _)

lemma height_lt {x} (h : 1 ≤ x) : 2^(height x) < 2 * x := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
  rw [← lt_div_iff₀ p, add_div, div_self p.ne', add_comm, height, max_eq_right h,
    ← div_eq_mul_inv]
  exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h) p.le)

lemma height_lin {f : I → ℝ} (h : ExpLin u f) : Lin u (fun j => height (f j)) := by
  have hl : Lin u (fun j => Real.log (max 1 (f j))) := by
    refine Lin.of_le' h (fun j => ?_)
    rw [abs_of_nonneg (Real.log_nonneg (le_max_left ..))]
    exact Real.log_le_log (by positivity) (max_le (by simp)
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
  refine ((hl.mul_const (Real.log 2)⁻¹).add (.const _ 1)).of_le' (fun j => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (mul_nonneg (Real.log_nonneg (le_max_left ..)) (by positivity))).le

namespace Roomy

variable {x : h.Script u} {d} (i : ↥s) (z : x.Roomy d)
variable (M : Memo h) (ε : I → ℝ)

/-- Narrow one axis. -/
lemma narrow (pos : ∀ j, 0 < ε j) (md : ExpLin u (fun j => (ε j)⁻¹))
    (test : ∀ {J : Type} (r : J → I) e (p : (x.pull r).Roomy e),
      e ≤ d.reindex r (.refl _) →
      (∀ j, (x.pull r).excess e i j ≤ ε (r j)) → M.Done p.token) :
    M.Done z.token := by
  let N j := height (x.excess d i j * (ε j)⁻¹)
  let y := Feather.feather i z N
  refine y.done z (height_lin ((x.excess d i).expLin.mul md)) M
    (test _ _ y.more y.less fun j => (Feather.excess i z N j).le.trans ?_)
  apply (div_le_iff₀' (by positivity)).mpr
  exact (div_le_iff₀ (pos _)).mp (by rw [div_eq_mul_inv]; exact le_height _)

variable {ε}

/-- Narrow across many axes. -/
lemma narrows (a : Finset ↥s) (pos : ∀ j, 0 < ε j) (md : ExpLin u (fun j => (ε j)⁻¹))
    (test : ∀ {J : Type} (r : J → I) e (p : (x.pull r).Roomy e),
      e ≤ d.reindex r (.refl _) →
      (∀ i ∈ a, ∀ j, (x.pull r).excess e i j ≤ ε (r j)) → M.Done p.token) :
    M.Done z.token := by
  induction a using Finset.induction_on generalizing I with
  | empty => exact test id d z le_rfl (by simp)
  | @insert i b _ ih =>
    refine z.narrow i M ε pos md ?_
    intro J r e p l ex
    refine ih p (ε := ε ∘ r) (fun _ => pos _) (md.comp r) ?_
    intro K q f s le rem
    refine test (r ∘ q) f s (le.trans ((reindexNT _ q (.refl _)).monotone l)) ?_
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hb
    · have h : ((x.pull r).pull q).excess f j ≤
          ((x.pull r).pull q).excess (e.reindex q (.refl _)) j :=
        sub_le_sub_right (Twist.width_mono le _) _
      rw [excess_pull] at h
      exact fun n => (h n).trans (ex _)
    · exact rem _ hb

end Roomy
end Script

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer

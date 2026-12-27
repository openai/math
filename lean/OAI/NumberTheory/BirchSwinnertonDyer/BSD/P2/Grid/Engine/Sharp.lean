module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Bridge


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

variable [SubobjectComplete C] [DecidableEq K]
  {F : Level} (L : Site F pens) (β : Tilt K)
  {a b : K → ℚ} {x y z : ℝ} {R : Subobject X} {f g : G.Op}

/-- Gain in score, tested at every level. -/
def Gain (f : G.Op) (b : K → ℚ) (z : ℝ) :=
  ∀ a x, f.act (G.band L β a x) ≤ G.band L β (a+b) (x+z)

namespace Gain

variable {G L β}

lemma zero (a x) : G.Gain L β 0 a x := fun _ _ ↦ by simp

lemma one : G.Gain L β 1 0 0 := fun _ _ ↦ by simp

lemma mul (hf : G.Gain L β f a x) (hg : G.Gain L β g b y) :
    G.Gain L β (f*g) (a+b) (x+y) := by
  intro _ _
  rw [mul_comm,Op.mul_act,← add_assoc,← add_assoc]
  exact (g.mono (hf _ _)).trans (hg _ _)

lemma le (hf : G.Gain L β f b z) (h : R ≤ G.band L β a x) :
    f.act R ≤ G.band L β (a+b) (x+z) :=
  (f.mono h).trans (hf _ _)

variable [SubobjectUpper C]

lemma mono (hf : G.Gain L β f a x) (h : y ≤ x) : G.Gain L β f a y :=
  fun _ _ ↦ (hf _ _).trans (G.band_anti L β (by gcongr))

lemma of_shift (h : G.Shift L.S f b z) : G.Gain L β f b z :=
  (bridge_shift h).map β

lemma stable (h : G.Cost f 0 0) : f.act (G.band L β a x) ≤ G.band L β a x := by
  simpa using of_shift (β := β) (L := L) (h.keep L.S) a x

lemma near (hg : G.Gain L β g a x) (h : G.Near f g) : G.Gain L β f a x :=
  fun _ _ ↦ h.le (fun _ ↦ stable) (hg _ _)

variable (G L β)

lemma U (k : K) {d} (hd : 0 ≤ d) : G.Gain L β (G.U L k d) (mark k d) (β k*d) := by
  refine fun a x ↦ G.band_left L β fun t ht ↦ ?_
  rw [Op.act,push_le_iff_le_pull]
  refine G.mesh_le L β (sub_lt_iff_lt_add.mpr ht) fun b hb ↦ ?_
  rw [← push_le_iff_le_pull,← Op.act]
  have h := (G.U_gen (a := a + mark k d) (x := t) L β hd hb).le.trans
    (G.gen_band L β (add_nonneg (mark_nonneg k hd) hb))
  simpa using h

end Gain

section
variable [SubobjectUpper C]

def bandForge (small : β.Small) : G.Forge L β 0 1 where
  good := G.Gain L β
  small := small
  μnn := zero_le_one
  mono := Gain.mono
  zero := Gain.zero _ _
  mul := Gain.mul
  basic h _ := Gain.of_shift (h.shift (L.S.touch_H _))
  cash h ne hr := by
    rw [one_mul]
    exact Gain.of_shift (G.exact_cash L.S h ne hr).shift
  U k _ hd := by simpa using Gain.U G L β k hd
  E k _ hd := by simpa using Gain.of_shift (β := β) (L := L) (G.shift_E L k hd)

variable {G L β} in
lemma reflect_shift (h : G.Exact L.S f z) (r : R ≤ G.D L.S a 0)
    (le : f.act R ≤ G.band L β a (x+z)) : R ≤ G.band L β a x :=
  (le_inf r (push_le_iff_le_pull.mp le)).trans
    ((bridge_shift h.shift).reflects β h.pull ..)

/-- Value shift lower bound on all scores, separately at each place. -/
theorem gain_T {s : Sec pens} (hs : Valid a s) (l : s.AtLevel F)
    (small : β.Small) (v : L.Value β s z) {r : ℚ} (hr : 0 ≤ r) :
    G.Gain L β (G.T s r) (r • a) (r*z) := by
  obtain rfl|hr' := hr.eq_or_lt
  · simpa using (Gain.one (G := G) (L := L) (β := β))
  refine fun b x ↦ G.band_left L β fun t ht ↦ ?_
  obtain ⟨c,q,hc,u,hq,g⟩ := (G.bandForge L β small).upgrade hs l v hr'
    (y := t-x) (by simp; linarith)

  refine reflect_shift (G.exact_unit hc u hq)
    ((Op.mono _ (G.band₀ L β ..)).trans ((G.shift_T L.S hs hr).le ..)) ?_
  rw [← Op.mul_act]
  exact Consume.act_sums g fun f (h : G.Gain L β f _ _) ↦ by simpa using h b x

end

/-! ## Exact score change -/

structure Tight (R : Subobject X) (a : K → ℚ) (x : ℝ) : Prop where
  le : R ≤ G.band L β a x
  max {y : ℝ} : R ≤ G.band L β a y → y ≤ x

namespace Tight

variable {G L β} {R : Subobject X}

lemma unique (h : G.Tight L β R a x) (h' : G.Tight L β R a y) :
    x = y := le_antisymm (h'.max h.le) (h.max h'.le)

lemma ne_bot (h : G.Tight L β R a x) : R ≠ ⊥ := by
  intro e
  obtain ⟨y,hy⟩ := exists_gt x
  exact hy.not_ge (h.max (e.le.trans bot_le))

lemma tight₀ (h : G.Tight L β R a x) : R ≤ G.D L.S a 0 :=
  h.le.trans (G.band₀ L β ..)

variable [SubobjectUpper C]

lemma tilt_diff {γ : Tilt K} (hx : G.Tight L β R a x)
    (hy : G.Tight L γ R a y) (h : ∀ k, β k ≤ γ k) :
    0 ≤ y-x ∧ y-x ≤ γ.cap a - β.cap a := by
  refine ⟨sub_nonneg.mpr (hy.max (hx.le.trans (G.band_tilt L h))),?_⟩
  have e := hx.max (hy.le.trans (G.band_diff L h))
  linarith


end Tight

section
variable [SubobjectUpper C]

lemma exists_tight {R : Subobject X} {p} (hp : L.S.Touch p 0)
    (hx : 0 ≤ x) (hw : p.width ≤ L.S.mass*x) (h : R ≤ G.W p a) (hr : R ≠ ⊥) :
    ∃ y ∈ Set.Icc 0 (x+β.cap a), G.Tight L β R a y := by
  let s := {y | R ≤ G.band L β a y}
  have h₀ : 0 ∈ s := h.trans ((G.W_le_D hp).trans (G.D_band L β _ _))
  have ub : x+β.cap a ∈ upperBounds s := by
    intro y (hy : R ≤ _)
    by_contra! hgt
    apply hr
    exact bot_unique (by
      rw [← G.W_inf_D_bot hp hx (by simpa using hw) (a := a)]
      exact le_inf h ((hy.trans (G.band_anti L β hgt.le)).trans
        (by simpa using G.band_D L β a (x+β.cap a))))
  have ne : s.Nonempty := ⟨_,h₀⟩
  refine ⟨sSup s,⟨le_csSup ⟨_,ub⟩ h₀,csSup_le ne ub⟩,
    G.band_left L β (fun y hy ↦ ?_),fun h' ↦ le_csSup ⟨_,ub⟩ h'⟩
  obtain ⟨z,hz,hgt⟩ := exists_lt_of_lt_csSup ne hy
  exact le_trans hz (G.band_anti L β hgt.le)



end

/-- Exact gain at finite scores. -/
def Echo (f : G.Op) (b : K → ℚ) (z : ℝ) :=
  ∀ ⦃a R x⦄, G.Tight L β R a x → G.Tight L β (f.act R) (a+b) (x+z)

namespace Echo

variable {G L β}

lemma one : G.Echo L β 1 0 0 := fun _ _ _ h ↦ by simpa

lemma mul (hf : G.Echo L β f a x) (hg : G.Echo L β g b y) :
    G.Echo L β (f*g) (a+b) (x+y) := by
  intro _ _ _ h
  rw [mul_comm,Op.mul_act,← add_assoc,← add_assoc]
  exact hg (hf h)

variable [SubobjectUpper C]

lemma near (hg : G.Echo L β g a x) (h : G.Near f g) : G.Echo L β f a x :=
  fun _ _ _ t ↦
    ⟨h.le (fun _ ↦ Gain.stable) (hg t).le,
      fun u ↦ (hg t).max (h.symm.le (fun _ ↦ Gain.stable) u)⟩

lemma exactShift (h : G.Exact L.S f z) : G.Echo L β f 0 z := by
  intro a R x t
  refine ⟨(Gain.of_shift h.shift).le t.le, fun {y} u ↦ ?_⟩
  refine sub_le_iff_le_add.mp (t.max (reflect_shift h t.tight₀ ?_))
  simpa using u

variable (G L β)

lemma U (k : K) {d} (hd : 0 ≤ d) :
    G.Echo L β (G.U L k d) (mark k d) (β k*d) := by
  intro a R x t
  refine ⟨(Gain.U G L β k hd).le t.le, fun {y} u ↦ ?_⟩
  have ha : Wide a := by
    by_contra he
    exact t.ne_bot (le_bot_iff.mp (t.tight₀.trans (G.D_empty he).le))
  have r := (G.checked L β).right (Part.add k (ha k).le hd) y
  rw [add_sub_cancel_right] at r
  refine sub_le_iff_le_add.mp (t.max (le_trans ?_ r))
  exact le_inf t.tight₀ (push_le_iff_le_pull.mp (u.trans le_sup_left))

lemma E (k : K) {d} (hd : 0 ≤ d) :
    G.Echo L β (G.E L k d) (mark k d) 0 := by
  intro a R x t
  refine ⟨(Gain.of_shift (G.shift_E L k hd)).le t.le, fun {y} u ↦ ?_⟩
  have ha : Wide a := by
    by_contra he
    exact t.ne_bot (le_bot_iff.mp (t.tight₀.trans (G.D_empty he).le))
  have r := (G.checked L β).left (Part.add k (ha k).le hd).swap y
  rw [add_sub_cancel_right] at r
  rw [add_zero]
  exact t.max ((le_inf t.tight₀ (push_le_iff_le_pull.mp (u.trans le_sup_left))).trans r)

end Echo

/-- Sharp section (at all nonnegative rational exponents). -/
structure Sharp (s : Sec pens) (b : K → ℚ) (z : ℝ) : Prop where
  valid : Valid b s
  echo {r} : 0 ≤ r → G.Echo L β (G.T s r) (r • b) (r*z)

namespace Sharp

variable [SubobjectUpper C] {s t : Sec pens}

lemma one : G.Sharp L β 1 0 0 where
  valid := .one
  echo hr := by
    rw [smul_zero, mul_zero]
    exact Echo.one.near (G.T_one hr)

variable {G L β}

lemma mul (hs : G.Sharp L β s a x) (ht : G.Sharp L β t b y) :
    G.Sharp L β (s*t) (a+b) (x+y) where
  valid := hs.valid.mul ht.valid
  echo hr := by
    rw [smul_add,mul_add]
    exact ((hs.echo hr).mul (ht.echo hr)).near (G.T_mul hs.valid ht.valid hr)

lemma pow (hs : G.Sharp L β s a x) (n : ℕ) :
    G.Sharp L β (s^n) ((n : ℚ) • a) (n*x) := by
  induction n with
  | zero => simpa using one G L β
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hs


lemma of_pow (hs : Valid a s) {n : ℕ} (hn : 0 < n)
    (h : G.Sharp L β (s^n) ((n : ℚ) • a) (n*x)) : G.Sharp L β s a x where
  valid := hs
  echo {r} hr := by
    have hq : 0 ≤ r/n := by positivity
    have e := (h.echo hq).near (G.T_pow hs n hq).symm
    rwa [mul_div_cancel₀ _ (by positivity),smul_smul,div_mul_cancel₀ _ (by positivity),
      ← mul_assoc,Rat.cast_div,Rat.cast_natCast,div_mul_cancel₀ _ (by positivity)] at e

lemma prod {ι : Type*} {u : Finset ι} {s : ι → Sec pens} {a : ι → K → ℚ} {x : ι → ℝ}
    (h : ∀ i ∈ u, G.Sharp L β (s i) (a i) (x i)) :
    G.Sharp L β (∏ i ∈ u, s i) (∑ i ∈ u, a i) (∑ i ∈ u, x i) := by
  classical induction u using Finset.induction_on <;> simp_all [one,mul]


variable (G L β) in
lemma scalar {c : Qbar} (hc : IntAt F c) (ne : c ≠ 0) :
    G.Sharp L β (algebraMap Qbar _ c) 0 (L.S.depth c) where
  valid := .scalar _ hc.2
  echo hr := by
    rw [smul_zero]
    exact Echo.exactShift (G.exact_cash L.S hc ne hr)

lemma smul {c : Qbar} (hs : G.Sharp L β s a x) (hc : IntAt F c) (hc0 : c ≠ 0) :
    G.Sharp L β (c • s) a (L.S.depth c + x) := by
  rw [Algebra.smul_def]
  simpa using (scalar G L β hc hc0).mul hs


variable (G L β)

lemma u (k) : G.Sharp L β (L.u k) (mark k (L.span k)) (β k * L.span k) where
  valid := L.valid_u k
  echo hr := by
    rw [G.T_u,← mark_smul,mul_left_comm,← Rat.cast_mul]
    exact Echo.U G L β k (mul_nonneg hr (L.span_pos k).le)

lemma e (k) : G.Sharp L β (L.e k) (mark k (L.span k)) 0 where
  valid := L.valid_e k
  echo hr := by
    rw [G.T_e,← mark_smul,mul_zero]
    exact Echo.E G L β k (mul_nonneg hr (L.span_pos k).le)

end Sharp

/-! ## Higher-order perturbation

If s+t is sharp at value x and we have the ordinary value-shift lower
bounds on s,t at values x,y with y strictly larger, s is sharp at x.

Double the exponent in the expansion. If s gains an extra ξ on a
vector, each term has extra gain at least
min(ξ, r/2 * (y-x)) - ε x. Choose ε small. -/

variable [SubobjectUpper C]

lemma sharpen {s t : Sec pens}
    (hs : Valid b s) (ht : Valid b t)
    (gs : ∀ r, 0 ≤ r → G.Gain L β (G.T s r) (r • b) (r*x))
    (gt : ∀ r, 0 ≤ r → G.Gain L β (G.T t r) (r • b) (r*y))
    (hst : G.Sharp L β (s+t) b x)
    (hlt : x < y) : G.Sharp L β s b x := by
  refine ⟨hs,?_⟩
  intro r hr a R z h
  obtain rfl|hr' := hr.eq_or_lt
  · simpa
  refine ⟨(gs _ hr).le h.le,?_⟩
  intro q hq
  by_contra! hx
  let ξ := q - (z+r*x)
  let η := min ξ ((r:ℝ)/2*(y-x))
  have hη : 0 < η := lt_min (sub_pos.mpr hx)
    (mul_pos (by positivity) (sub_pos.mpr hlt))
  obtain ⟨ε,hε,small⟩ := exists_small_at (half_pos hη) x
  let v := z + (r+r:ℚ)*x + η/2
  apply (show z + (r+r:ℚ)*x < v by unfold v; linarith).not_ge
  refine (hst.echo (add_nonneg hr hr) h).max ?_
  refine G.split hs ht (add_pos hr' hr') (lt_min hε (half_pos hr'))
    (fun f ↦ f.act R ≤ G.band L β (a+(r+r) • b) v)
    (by simp) (fun _ _ ↦ Op.add_act_le) ?_
  intro m n p f hm hn hp hp' eq hf
  have eq' : (m:ℝ) + n + p = (r:ℝ) + r := by exact_mod_cast eq
  specialize small p hp (le_min_iff.mp hp').1
  obtain ⟨w,hw,eff⟩ : ∃ w,
      (G.T s m).act R ≤ G.band L β (a+m • b) w ∧
      v ≤ w + n*y := by
    rcases le_total m r with hmr|hrm
    · refine ⟨_,(gs _ hm).le h.le,?_⟩
      have h₁ : η ≤ (r:ℝ)/2*(y-x) := min_le_right ..
      have h₂ : r/2 ≤ n := by linarith [(le_min_iff.mp hp').2]
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
        (show (r:ℝ)/2 ≤ n by exact_mod_cast h₂) (sub_nonneg.mpr hlt.le))
      unfold v
      push_cast
      linear_combination h₃ + small - x * eq'
    · obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hrm
      refine ⟨q+u*x, ?_, ?_⟩
      · refine (G.T_add hr hu).le (fun _ ↦ Gain.stable) ?_
        rw [mul_comm,Op.mul_act,add_smul,← add_assoc]
        exact (gs _ hu).le hq
      · have h₁ : η ≤ q-(z+r*x) := min_le_left ..
        have h₂ := mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ (n:ℝ) by positivity)
        unfold v
        push_cast at eq' ⊢
        linear_combination h₁ + h₂ + small - x * eq'
  have he := (Gain.of_shift (hf.shift (L.S.touch_H _))).le ((gt _ hn).le hw)
  rw [mul_comm,mul_comm (G.T s _),Op.mul_act,Op.mul_act]
  simp only [add_zero,add_assoc,← add_smul] at he
  rw [← add_assoc m,eq] at he
  exact he.trans (G.band_anti L β eff)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine

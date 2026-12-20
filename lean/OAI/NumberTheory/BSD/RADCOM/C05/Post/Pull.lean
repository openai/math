module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import Mathlib.Tactic.LinearCombination

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet OAI.NumberTheory.HeckeWeil.AR
open Sheet.Arr

variable {C : Sheet} [C.Length]

section square
variable {f g h k : C.Arr} {u v : C.Cut}

/-- Length splitting in a pullback. -/
theorem pull_eq (p : IsPullback f g h k)
    (hu : u ≤ h.src.full) (hv : v ≤ k.src.full) :
    len u + len v =
      len (f.comap u ⊓ g.comap v) + len (h.map u ⊔ k.map v) := by
  rwₒ [← Ob.len_box hu hv, ← comap_pair_box p.top p.bot, p.mono.len_comap,
    ← map_neg_arr h, ← map_copair_box (src_neg h) rfl, p.exact.eq, len_map,
    gap_eq, inf_comm _ (h.src.box _ _ _)]
  abel

theorem pull_le (p : IsPullback f g h k)
    (hu : u ≤ h.src.full) (hv : v ≤ k.src.full)
    {r w : C.Cut}
    (hr : f.comap u ⊓ g.comap v ≤ r)
    (hw : h.map u ≤ w) (kw : k.map v ≤ w) :
    len u + len v ≤ len r + len w := by
  rw [pull_eq p hu hv]
  exact add_le_add (len_mono hr) (len_mono (sup_le hw kw))

omit [C.Length] in
/-- Square mapping into a pullback: the kernels at two vertices
have joint preimage equal to the kernel at the initial vertex. -/
theorem kernel_joint_pre {a b c f' g' h' k' : C.Arr}
    (p : IsPullback f' g' h' k')
    (sq₁ : b ⊚ f = f' ⊚ a) (sq₂ : c ⊚ g = g' ⊚ a)
    (ha : a.tgt = f'.src) (hb : f.tgt = b.src) (hc : g.tgt = c.src) :
    f.comap b.ker ⊓ g.comap c.ker = a.ker := by
  rw [← ker_comp hb, ← ker_comp hc, sq₁, sq₂, ker_comp ha, ker_comp (ha.trans p.left),
    ← comap_inf, p.ker, comap_bot]

end square

namespace Fraction

/-- A pair of wall actions for each thickness, giving pullback squares. -/
structure Pencil (x : ℝ → C.Ob) (f g : ℝ → ℝ → C.Arr) : Prop where
  on_f {t} : 0 < t → ∀ a, f t a :ₒ x a ⟶ x (a + t)
  on_g {t} : 0 < t → ∀ a, g t a :ₒ x a ⟶ x (a + t)
  sq {t} : 0 < t → ∀ a, IsPullback (f t a) (g t a) (g t (a + t)) (f t (a + t))

/-- Stable family of cuts on the ray. -/
structure Stable (x : ℝ → C.Ob) (f g : ℝ → ℝ → C.Arr) (U : ℝ → C.Cut) : Prop where
  le : ∀ a, U a ≤ (x a).full
  f {t} : 0 < t → ∀ a, (f t a).map (U a) ≤ U (a + t)
  g {t} : 0 < t → ∀ a, (g t a).map (U a) ≤ U (a + t)

variable {x : ℝ → C.Ob} {f g : ℝ → ℝ → C.Arr} {t : ℝ}

/-- One-step lower bound for joint image length,
by induction on distance from a zero. -/
theorem step (P : Pencil x f g) (ht : 0 < t) (n : ℕ)
    {a : ℝ} (z : (x (a - n*t)).rk = 0) {u v : C.Cut}
    (hu : u ≤ (x a).full)
    (hf : (f t a).map u ≤ v) (hg : (g t a).map u ≤ v) :
    (n + 1 : ℝ) * len u ≤ n * len v := by
  induction n generalizing a u v with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero] at z
    rw [Nat.cast_zero, zero_add, one_mul, zero_mul]
    exact (len_mono hu).trans z.le
  | succ n ih =>
    let w := (f t (a-t)).comap u ⊓ (g t (a-t)).comap u
    have tf := P.on_f ht
    have tg := P.on_g ht
    have hw : w ≤ (x (a-t)).full := by wt
    have h₁ : (n + 1 : ℝ) * len w ≤ n * len u := by
      refine ih ?_ hw ?_ ?_
      · convert z using 3
        push_cast
        ring
      · rwₒ [map_le_iff_le_comap]
        exact inf_le_left
      · rwₒ [map_le_iff_le_comap]
        exact inf_le_right
    have h₂ : len u + len u ≤ len w + len v := by
      have sq := P.sq ht (a-t)
      rw [sub_add_cancel] at sq
      exact pull_le sq ((tg a).src.symm ▸ hu) ((tf a).src.symm ▸ hu) le_rfl hg hf
    rw [Nat.cast_succ]
    linear_combination (n + 1 : ℝ) * h₂ + h₁

variable {U : ℝ → C.Cut}

theorem steps (P : Pencil x f g) (H : Stable x f g U) (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) {a : ℝ} (z : (x (a - n*t)).rk = 0) (m : ℕ) :
    (n + m : ℝ) * len (U a) ≤ n * len (U (a + m*t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have z' : (x (a + m*t - ((n+m : ℕ) : ℝ)*t)).rk = 0 := by
      convert z using 3
      push_cast
      ring
    have h := step P ht (n+m) z' (H.le _) (H.f ht _) (H.g ht _)
    rw [Nat.cast_add] at h
    rw [Nat.cast_succ, add_mul _ _ t, one_mul, ← add_assoc a]
    have hpos : (0 : ℝ) < n + m := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    linear_combination ((n : ℝ) + m + 1) * ih + (n : ℝ) * h


/-- Quantitative growth from vanishing rank to the left. -/
theorem from_zero (P : Pencil x f g) (H : Stable x f g U)
    (a : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (z : ∀ y : ℝ, r ≤ y → (x (a - y)).rk = 0) :
    (r + d) * len (U a) ≤ r * len (U (a + d)) := by
  have ha := (U a).len_nonneg
  have hb := (U (a+d)).len_nonneg
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt (d * len (U (a+d)) / ((r+d)*len (U a) - r*len (U (a+d))))
  have hm₀ : (0 : ℝ) < m :=
    lt_of_le_of_lt (div_nonneg (by positivity) (sub_pos.mpr h).le) hm
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hm
  let n := ⌈r*m/d⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have lower : r*m ≤ n*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have upper : n*d ≤ r*m+d := by
    have hceil : (n : ℝ)-1 ≤ r*m/d := sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
    linear_combination (le_div_iff₀ hd).mp hceil
  have e : r ≤ n * (d / m) := by
    rwa [← mul_div_assoc, le_div_iff₀ hm₀]
  have k := steps P H (div_pos hd hm₀) hn (z _ e) m
  rw [mul_div_cancel₀ _ hm₀.ne'] at k
  apply hm.not_ge
  linear_combination len (U a) * lower + d * k + len (U (a+d)) * upper

/-- Along a ray of clipped linear growth, the fraction is increasing. -/
theorem mono (P : Pencil x f g) (H : Stable x f g U)
    (gr : ∃ s c : ℝ, 0 ≤ c ∧ ∀ a, (x a).rk = c * max (s+a) 0)
    {a b : ℝ} (h : a ≤ b) :
    len (U a) * (x b).rk ≤ len (U b) * (x a).rk := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨s,c,hc,e⟩ := gr
  rcases le_or_gt (s+a) 0 with h' | h'
  · have eq : (x a).rk = 0 := by rw [e, max_eq_right h', mul_zero]
    have l := len_mono (H.le a)
    rw [le_antisymm (l.trans eq.le) (U a).len_nonneg, eq, mul_zero, zero_mul]
  rw [e, e, max_eq_left h'.le, max_eq_left (h'.le.trans (by gcongr))]
  have z : ∀ y : ℝ, s+a ≤ y → (x (a-y)).rk = 0 := by
    intro y hy
    rw [e, max_eq_right (by linarith), mul_zero]
  have k := from_zero P H a h' (sub_pos.mpr h) z
  rw [add_sub_cancel] at k
  linear_combination c * k

end Fraction
end OAI.NumberTheory.BSD.RADCOM.C05.Post


namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open Sheet.Arr
open scoped Classical

variable {C : Sheet}

private theorem pull_lemma {f g h k a b d : C.Arr}
    (top : f.tgt = h.src) (bot : g.tgt = k.src)
    (match_ : a.tgt = d.src)
    (sq : h ⊚ f = k ⊚ g) (rt : b ⊚ h = d ⊚ a)
    (first : f.Mono ∧ Exact f a)
    (last : k.Mono ∧ Exact k b)
    (mono : d.Mono) :
    IsPullback f g h k := by
  have tb : h.tgt = b.src :=
    (show h.tgt = k.tgt by simpa only [tgt_comp] using congrArg Arr.tgt sq).trans last.2.mid
  have e : h.comap k.im = f.im := by
    rw [last.2.eq, ← ker_comp tb, rt, mono.ker_comp match_, first.2.eq]
  apply IsPullback.of_lift_el top bot sq (first.1.pair_left g)
  intro x y hx hy he
  have : x ∈ f.im := e ▸ mem_comap.mpr ⟨hx, he.symm ▸ k.apply_mem_im y⟩
  obtain ⟨z,hz,rfl⟩ := mem_im.mp this
  exact ⟨z, hz, rfl, last.1.inj (by wt) hy
    ((congrArg (fun u : C.Arr => u z) sq).symm.trans he)⟩

variable {T : Tower} {Z : Grid T C} {D : GridDom}
  {F : Face} {A : HMat ℕ} {p q : Wall ℤ}

theorem Cuts.from_src (cuts : Z.Cuts D) (cl : D.Closed)
    (f : D.Node F) (g : D.Node (insert p F)) (v : D.Valid A)
    (hp : D.Step p) (hpn : p ∉ F) :
    (Z.d F p A).Mono ∧ Exact (Z.d F p A) (Z.res F (insert p F) (A + p.wt)) := by
  simpa using cuts f g (cl.wall.step v hp) hp hpn

/-- Mixed-wall square: if allowed to cut first by p, then by q,
we have a pullback. Use the single cut sequences by p;
the right vertical (q acting on p restriction) is mono. -/
theorem Cuts.pull [C.Linear KB]
    (cuts : Z.Cuts D) (L : Z.Laws D) (cl : D.Closed)
    (f : D.Node F) (g : D.Node (insert p F)) (h : D.Node (insert q (insert p F)))
    (v : D.Valid A)
    (hp : D.Step p) (hq : D.Step q) (hpn : p ∉ F) (hqn : q ∉ insert p F) :
    IsPullback (Z.d F p A) (Z.d F q A) (Z.d F q (A+p.wt)) (Z.d F p (A+q.wt)) := by
  have vp := cl.wall.step v hp
  have vq := cl.wall.step v hq
  have ref := Face.refines_insert p F
  refine pull_lemma
    (((L.wall f).on v hp).tgt.trans ((L.wall f).on vp hq).src.symm)
    (((L.wall f).on v hq).tgt.trans ((L.wall f).on vq hp).src.symm)
    ((L.res_on f g ref vp).tgt.trans ((L.wall g).on vp hq).src.symm)
    ((L.wall f).comm v hp hq)
    (L.res_d f g ref vp hq)
    (cuts.from_src cl f g v hp hpn) ?_
    (cuts.from_src cl g h vp hq hqn).1
  rw [add_right_comm A p.wt]
  exact cuts.from_src cl f g vq hp hpn

open Post.Fraction OAI.NumberTheory.HeckeWeil.AR

theorem Stable.fraction_ray [C.Linear KB] [C.Length]
    {U : Face → HMat ℕ → C.Cut} (S : Z.Stable D U)
    (reg : Z.Regular D) (cl : D.Closed) (real : ∀ t, D.Scalar t)
    (node : D.Node F) (ha : D.Valid A)
    {v : QRow ℕ} (ray : D.Ray v)
    (gr : ∃ s c : ℝ, 0 ≤ c ∧ ∀ a, (Z.X F (A + a • v.sq)).rk = c * max (s+a) 0)
    {b : ℝ} (hb : 0 ≤ b) :
    len (U F A) * (Z.X F (A + b • v.sq)).rk ≤
    len (U F (A + b • v.sq)) * (Z.X F A).rk := by
  let w (a : ℝ) := A + a • v.sq
  have hw (a) : D.Valid (w a) := cl.wall.step' ha ray (real a)
  let x a := Z.X F (w a)
  let u a := U F (w a)
  let p (i : ℤ) (t : ℝ) : Wall ℤ := ⟨v,i,t⟩
  let f i t a := Z.d F (p i t) (w a)
  have hp i {t} (ht : 0 < t) : D.Step (p i t) := ⟨ray, real _, ht.le⟩
  have add (a t) : w (a + t) = w a + t • v.sq := by simp [w, add_smul, add_assoc]
  have on i {t} (ht : 0 < t) (a) : f i t a :ₒ x a ⟶ x (a+t) := by
    unfold x
    rw [add]
    exact (reg.wall node).on (hw a) (hp i ht)
  have stable i {t} (ht : 0 < t) (a) : (f i t a).map (u a) ≤ u (a+t) := by
    unfold u
    rw [add]
    exact S.map (.wall node (hw a) (hp i ht))
  have pen : Pencil x (f 0) (f 1) := by
    refine ⟨on 0, on 1, ?_⟩
    intro t ht a
    unfold f
    rw [add]
    exact reg.lex node (hw a) (hp 0 ht) (hp 1 ht) ⟨rfl, zero_ne_one⟩
  simpa only [x,u,w,zero_smul,add_zero] using
    (Post.Fraction.mono (U := u) pen
      ⟨fun a => S.le node (hw a), stable 0, stable 1⟩ gr hb)

end OAI.NumberTheory.BSD.RADCOM.C05.Grid

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Small

/-!
# Signed frames and blocks
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open scoped RealInnerProductSpace
open Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {α β x : V} {A : Set (Finset V)}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V} {g : V ≃ₗᵢ[ℝ] V}
variable {y z v : V} {s : ℝ}

/-- A root system presented via a signed frame. -/
structure Wheel (R : Finset V) where
  roots : Roots R
  irred : Irreducible R
  v : V
  s : ℝ
  small : Small R v s
  axis : ⟪v, v⟫ = s
  spokes : Finset V
  link (i : spokes) : Link R v i.val
  noNeg (i j : spokes) : i.val ≠ -j.val
  cover : ∀ ⦃x⦄, Link R v x → ∃ i : spokes, x = i.val ∨ x = -i.val

lemma wheel (r : Roots R) (ir : Irreducible R) (p : Small R v s)
    (eq : ⟪v, v⟫ = s) : ∃ w : Wheel R, w.v = v := by
  have := r.finite
  let := Fintype.ofFinite (W R)
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let S := (Finset.univ.image (fun g : W R => g.val v)).filter (fun x => x < -x)
  have mem (x) : x ∈ S ↔ Link R v x ∧ x < -x := by simp [S, Link]
  refine ⟨⟨r, ir, v, s, p, eq, S, fun i => ((mem _).mp i.property).1, ?_, ?_⟩, rfl⟩
  · intro i j e
    have h := ((mem _).mp i.property).2
    rw [e, neg_neg] at h
    exact h.not_gt ((mem _).mp j.property).2
  · intro x l
    rcases lt_trichotomy x (-x) with h | h | h
    · exact ⟨⟨x, (mem _).mpr ⟨l, h⟩⟩, .inl rfl⟩
    · have e := congrArg (fun y => ⟪x, y⟫) h
      change ⟪x, x⟫ = ⟪x, -x⟫ at e
      rw [inner_neg_right] at e
      exfalso; linarith [l.square, p.pos]
    · refine ⟨⟨-x, (mem _).mpr ⟨?_, by simpa⟩⟩, .inr (neg_neg x).symm⟩
      exact l.trans ((p.link r l).flip r (l.square.symm.trans eq))

namespace Wheel

variable (w : Wheel R) {i j : w.spokes}

lemma pos : 0 < w.s := w.small.spos

lemma sq (i : w.spokes) : ⟪i.val, i.val⟫ = w.s := (w.link i).square.symm.trans w.axis

lemma point (i : w.spokes) : Small R i.val w.s := w.small.link w.roots (w.link i)

lemma near (ne : i ≠ j) : Near w.s i.val j.val := by
  rcases (w.point i).trichotomy w.roots ((w.link i).symm.trans (w.link j)) with e | e | e
  · exact (ne (Subtype.ext e)).elim
  · exact e
  · exact (w.noNeg j i e.2).elim

lemma orth (ne : i ≠ j) : ⟪i.val, j.val⟫ = 0 := by rw [w.near ne, w.sq, sub_self]

def vector (t : w.spokes → ℝ) : V := ∑ i, (t i / w.s) • i.val

lemma vector_mem (t : w.spokes → ℝ) : w.vector t ∈ span R :=
  Submodule.sum_mem _ fun i _ => (span R).smul_mem _ (w.point i).mem

lemma inner_vector (i : w.spokes) (t : w.spokes → ℝ) :
    ⟪i.val, w.vector t⟫ = t i := by
  rw [vector, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, w.sq, div_mul_cancel₀ _ w.pos.ne']
  · intro j _ ne; rw [real_inner_smul_right, w.orth ne.symm, mul_zero]
  · simp

/-! ### Weyl permutations -/

lemma diff_reflect (i j : w.spokes) : refl (i.val - j.val) i.val = j.val := by
  rw [refl]
  apply Submodule.reflection_sub
  have eq := (w.sq i).trans (w.sq j).symm
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

lemma swap (i j k : w.spokes) :
    refl (i.val - j.val) k.val = (Equiv.swap i j k).val := by
  rcases eq_or_ne k i with rfl | ni
  · rw [w.diff_reflect, Equiv.swap_apply_left]
  rcases eq_or_ne k j with rfl | nj
  · rw [Equiv.swap_apply_right]
    have e := refl_refl (i.val - k.val) i.val
    rwa [w.diff_reflect] at e
  rw [Equiv.swap_apply_of_ne_of_ne ni nj]
  apply refl_fixed
  rw [inner_sub_left, w.orth ni.symm, w.orth nj.symm, sub_self]

lemma realize (σ : Equiv.Perm w.spokes) : ∃ g ∈ W R, ∀ i : w.spokes, g i.val = (σ i).val := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨_, (W R).one_mem, fun _ => rfl⟩
  | swap_mul σ i j ne ih =>
    obtain ⟨g, hg, he⟩ := ih
    have hd := (w.point i).root_near w.roots ((w.link i).symm.trans (w.link j)) (w.near ne)
    refine ⟨_, (W R).mul_mem (refl_mem hd) hg, fun k => ?_⟩
    change refl _ (g _) = _
    rw [he, w.swap]
    rfl

def blocks (S : Finset V) : Setoid w.spokes where
  r i j := Link S i.val j.val
  iseqv := ⟨fun _ => link_refl _, fun h => h.symm, fun h k => h.trans k⟩

lemma edge_iff (h : Full R S) (ne : i ≠ j) :
    (w.blocks S).r i j ↔ i.val - j.val ∈ S :=
  ⟨fun l => ((w.point i).restrict h).root_near h.roots l (w.near ne),
    fun e => ⟨_, refl_mem e, w.diff_reflect i j⟩⟩

lemma signs (h : Full R S) (a : x = i.val ∨ x = -i.val) : Link S i.val x := by
  rcases a with rfl | rfl
  · exact link_refl _
  · exact ((w.point i).restrict h).flip h.roots (w.sq i)

def color (S : Finset V) (i : w.spokes) : ℕ :=
  if i.val ∈ S then 1 else if (2 : ℝ) • i.val ∈ S then 2 else 0

lemma color_le (S : Finset V) (i : w.spokes) : w.color S i ≤ 2 := by
  unfold color; split_ifs <;> decide

lemma color_one : w.color S i = 1 ↔ i.val ∈ S := by
  unfold color; split_ifs <;> simp_all

lemma color_two (hr : Reduced S) :
    w.color S i = 2 ↔ (2 : ℝ) • i.val ∈ S := by
  by_cases h : i.val ∈ S
  · simp [color, h, hr _ h]
  · simp [color, h]

lemma color_block (r : Roots S) (h : (w.blocks S).r i j) :
    w.color S i = w.color S j := by
  obtain ⟨g, hg, e⟩ := h
  have a (x) : x ∈ S ↔ g x ∈ S :=
    apply_mem_act.symm.trans (by rw [r.stable hg])
  unfold color
  simp only [a i.val, a ((2 : ℝ) • i.val), map_smul, e]

lemma ambient_color (i j : w.spokes) : w.color R i = w.color R j :=
  w.color_block w.roots ((w.link i).symm.trans (w.link j))

lemma color_sub (h : Full R S) (red : Reduced R) (nz : w.color S i ≠ 0) :
    w.color S i = w.color R i := by
  have e := w.color_le S i
  rcases show w.color S i = 1 ∨ w.color S i = 2 from by omega with a | a <;> rw [a] <;> symm
  · exact w.color_one.mpr (h.sub (w.color_one.mp a))
  · exact (w.color_two red).mpr (h.sub ((w.color_two h.red).mp a))

lemma shape (ha : α ∈ R) :
    ∃ x, Link R w.v x ∧
      ((⟪α, α⟫ = w.s ∧ α = x) ∨
       (⟪α, α⟫ = 4 * w.s ∧ α = (2 : ℝ) • x) ∨
       (⟪α, α⟫ = 2 * w.s ∧ ∃ y, ⟪x, y⟫ = 0 ∧ refl α x = y ∧ α = x - y)) := by
  obtain ⟨x, l, ne⟩ := w.small.active w.roots w.irred ha
  let y := refl α x
  have e : refl α y = x := refl_refl _ _
  have ly : Link R x y := ⟨_, refl_mem ha, rfl⟩
  have px := w.small.link w.roots l
  have sx := l.square.symm.trans w.axis
  rcases (px.trichotomy w.roots ly).resolve_left ne with n | ⟨_, yn⟩
  · have o : ⟪x, y⟫ = 0 := by rw [n, sx, sub_self]
    have t : ⟪x - y, x - y⟫ = 2 * w.s := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, o, real_inner_comm x y, o,
        ← ly.square, sx]
      ring
    rcases px.move_near ha (y := y) rfl n with a | a
    · exact ⟨_, l, .inr (.inr ⟨by rwa [← a], y, o, rfl, a.symm⟩)⟩
    · rw [a, inner_neg_neg] at t
      refine ⟨_, l.trans ly, .inr (.inr ⟨t, x, (real_inner_comm ..).trans o, e, ?_⟩)⟩
      rw [← neg_sub, a, neg_neg]
  · obtain ⟨k, m, km, q⟩ := px.move_eq ha (y := y) rfl 2
      (by rw [yn, inner_neg_right, sx]; push_cast; ring)
    rw [yn, sub_neg_eq_add, ← two_smul ℝ] at q
    obtain ⟨z, lz, ez⟩ :
        ∃ z, Link R w.v z ∧ (2 : ℝ) • z = (|k| : ℤ) • α := by
      rcases le_total 0 k with ge | le
      · exact ⟨x, l, by rw [abs_of_nonneg ge, q, Int.cast_smul_eq_zsmul]⟩
      · exact ⟨y, l.trans ly, by rw [abs_of_nonpos le, yn, smul_neg, q,
          Int.cast_smul_eq_zsmul, neg_smul]⟩
    have k0 : k ≠ 0 := by rintro rfl; simp at km
    have lo := abs_pos.mpr k0
    have hi : |k| ≤ 2 := Int.le_of_dvd (by decide) (by rw [abs_dvd]; exact ⟨_, km.symm⟩)
    have sz := lz.square.symm.trans w.axis
    rw [← Int.cast_smul_eq_zsmul ℝ] at ez
    refine ⟨_, lz, ?_⟩
    rcases show |k| = 1 ∨ |k| = 2 from by omega with a | a <;>
      rw [a] at ez <;> push_cast at ez
    · rw [one_smul] at ez
      exact .inr (.inl ⟨by rw [← ez, real_inner_smul_left, real_inner_smul_right, sz]; ring, ez.symm⟩)
    · have t := (smul_right_injective V (show (2 : ℝ) ≠ 0 by norm_num)) ez
      exact .inl ⟨by rwa [← t], t.symm⟩

def body (S : Finset V) := S.filter (fun α => ⟪α, α⟫ = 2 * w.s)

lemma sq_signed (a : x = i.val ∨ x = -i.val) : ⟪x, x⟫ = w.s := by
  rcases a with rfl | rfl
  · exact w.sq i
  · rw [inner_neg_neg, w.sq]

lemma orth_signed (a : x = i.val ∨ x = -i.val) (b : y = j.val ∨ y = -j.val) :
    ⟪x, y⟫ = 0 ↔ i ≠ j := by
  have h : ⟪i.val, j.val⟫ = 0 ↔ i ≠ j := by
    rcases eq_or_ne i j with rfl | ne
    · simp only [w.sq, w.pos.ne', ne_eq, not_true_eq_false]
    · exact iff_of_true (w.orth ne) ne
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simpa using h

lemma mem_body (h : Full R S) :
    α ∈ w.body S ↔
      ∃ i j, i ≠ j ∧ (w.blocks S).r i j ∧
        ∃ x y, (x = i.val ∨ x = -i.val) ∧ (y = j.val ∨ y = -j.val) ∧ α = x - y := by
  rw [body, Finset.mem_filter]
  constructor
  · rintro ⟨ha, t⟩
    obtain ⟨x, l, a | a | a⟩ := w.shape (h.sub ha)
    · linarith [a.1, w.pos]
    · linarith [a.1, w.pos]
    obtain ⟨_, y, o, e, ae⟩ := a
    have ly : Link S x y := ⟨_, refl_mem ha, e⟩
    obtain ⟨i, hi⟩ := w.cover l
    obtain ⟨j, hj⟩ := w.cover (l.trans (ly.mono h.sub))
    exact ⟨i, j, (w.orth_signed hi hj).mp o,
      (w.signs h hi).trans (ly.trans (w.signs h hj).symm), x, y, hi, hj, ae⟩
  · rintro ⟨i, j, ne, (l : Link S _ _), x, y, a, b, rfl⟩
    have o := (w.orth_signed a b).mpr ne
    have p := ((w.point i).restrict h).link h.roots (w.signs h a)
    have ly := (w.signs h a).symm.trans (l.trans (w.signs h b))
    have n : Near w.s x y := by rw [Near, o, w.sq_signed a, sub_self]
    refine ⟨p.root_near h.roots ly n, ?_⟩
    rw [inner_sub_left, inner_sub_right, inner_sub_right, o, real_inner_comm x y, o,
      w.sq_signed a, w.sq_signed b]
    ring

def tip (S : Finset V) (i : w.spokes) : V := (w.color S i : ℝ) • i.val

lemma inner_tip (S : Finset V) (i : w.spokes) (t : w.spokes → ℝ) :
    ⟪w.tip S i, w.vector t⟫ = (w.color S i : ℝ) * t i := by
  rw [tip, real_inner_smul_left, w.inner_vector]

def tips (S : Finset V) := S.filter (fun α => ⟪α, α⟫ ≠ 2 * w.s)

lemma mem_tips (h : Full R S) :
    α ∈ w.tips S ↔ ∃ i, w.color S i ≠ 0 ∧ (α = w.tip S i ∨ α = -w.tip S i) := by
  rw [tips, Finset.mem_filter]
  have neg (x : V) (h' : -x ∈ S) : x ∈ S := by simpa using h.roots.neg h'
  constructor
  · rintro ⟨ha, n⟩
    obtain ⟨x, l, e⟩ := w.shape (h.sub ha)
    obtain ⟨i, t⟩ := w.cover l
    refine ⟨i, ?_⟩
    rcases e with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨q, _⟩
    · have c : w.color S i = 1 := by
        apply w.color_one.mpr; rcases t with rfl | rfl
        · exact ha
        · exact neg _ ha
      simpa [tip, c]
    · have c : w.color S i = 2 := by
        apply (w.color_two h.red).mpr; rcases t with rfl | rfl
        · exact ha
        · rw [smul_neg] at ha; exact neg _ ha
      rcases t with rfl | rfl <;> simp [tip, c]
    · contradiction
  · rintro ⟨i, nz, e⟩
    suffices p : w.tip S i ∈ S ∧ ⟪w.tip S i, w.tip S i⟫ ≠ 2 * w.s by
      rcases e with rfl | rfl
      · exact p
      · rw [inner_neg_neg]; exact ⟨h.roots.neg p.1, p.2⟩
    rw [tip, real_inner_smul_left, real_inner_smul_right, w.sq]
    have l := w.color_le S i
    rcases show w.color S i = 1 ∨ w.color S i = 2 from by omega with c | c <;>
      rw [c] <;> push_cast
    · rw [one_smul]; exact ⟨w.color_one.mp c, by linarith [w.pos]⟩
    · exact ⟨(w.color_two h.red).mp c, by linarith [w.pos]⟩

lemma cover_root (S : Finset V) : α ∈ S ↔ α ∈ w.body S ∨ α ∈ w.tips S := by
  simp only [body, tips, Finset.mem_filter]
  tauto

/-! ### Matching blocks -/

lemma map_body (a : Full R S) (b : Full R T)
    (σ : Equiv.Perm w.spokes) (m : ∀ i : w.spokes, g i.val = (σ i).val)
    (l : ∀ i j, (w.blocks S).r i j ↔ (w.blocks T).r (σ i) (σ j)) :
    act g (w.body S) = w.body T := by
  ext α
  obtain ⟨α, rfl⟩ := g.surjective α
  rw [apply_mem_act, w.mem_body a, w.mem_body b]
  refine σ.exists_congr fun i => σ.exists_congr fun j =>
    and_congr (by simp) (and_congr (l _ _) (g.toEquiv.exists_congr fun x =>
      g.toEquiv.exists_congr fun y => ?_))
  simp [← m, ← map_sub, ← map_neg]

lemma matched (a : Full R S) (b : Full R T)
    (σ : Equiv.Perm w.spokes)
    (l : ∀ i j, (w.blocks S).r i j ↔ (w.blocks T).r (σ i) (σ j))
    (c : ∀ i, w.color S i = w.color T (σ i)) : Conj R S T := by
  obtain ⟨f, hf, m⟩ := w.realize σ
  refine ⟨f, hf, ?_⟩
  ext α
  obtain ⟨α, rfl⟩ := f.surjective α
  rw [apply_mem_act, w.cover_root S, w.cover_root T, ← w.map_body a b σ m l, apply_mem_act,
    w.mem_tips a, w.mem_tips b]
  refine or_congr Iff.rfl (σ.exists_congr fun i => ?_)
  simp [← c, tip, ← m, ← map_smul, ← map_neg]

lemma edge_signed (b : Full R T) (a : x = i.val ∨ x = -i.val)
    (a' : y = j.val ∨ y = -j.val) (ne : i ≠ j) :
    (w.blocks T).r i j ↔ x - y ∈ T := by
  have diff : refl (x - y) x = y := by
    apply Submodule.reflection_sub
    have e := (w.sq_signed a).trans (w.sq_signed a').symm
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  constructor
  · intro h
    exact (Finset.mem_filter.mp ((w.mem_body b).mpr ⟨i, j, ne, h, x, y, a, a', rfl⟩)).1
  · intro h
    exact ((w.signs b a).trans ⟨_, refl_mem h, diff⟩).trans (w.signs b a').symm

lemma isomorphic (a : Full R S) (b : Full R T) (e : act g S = T)
    (p : ∀ i : w.spokes, ∃ j : w.spokes, g i.val = j.val ∨ g i.val = -j.val) :
    ∃ σ : Equiv.Perm w.spokes,
      (∀ i j, (w.blocks S).r i j ↔ (w.blocks T).r (σ i) (σ j)) ∧
      ∀ i, w.color S i = w.color T (σ i) := by
  choose f m using p
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply ((w.orth_signed (m i) (m j)).mp _ eq)
    rw [LinearIsometryEquiv.inner_map_map, w.orth ne]
  have im (x) : x ∈ S ↔ g x ∈ T := by rw [← e, apply_mem_act]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_, ?_⟩
  · intro i j
    rcases eq_or_ne i j with rfl | ne
    · exact iff_of_true (link_refl _) (link_refl _)
    change _ ↔ (w.blocks T).r (f i) (f j)
    rw [w.edge_iff a ne, w.edge_signed b (m i) (m j) (inj.ne ne), im, map_sub]
  · have neg (y : V) : -y ∈ T ↔ y ∈ T :=
      ⟨fun h => by simpa using b.roots.neg h, b.roots.neg⟩
    intro i
    change _ = w.color T (f i)
    unfold color
    rcases m i with h | h
    · simp only [im, map_smul, h]
    · simp only [im, map_smul, h, smul_neg, neg]

lemma matching (a : Full R S) (b : Full R T) (h : Conj R S T) :
    ∃ σ : Equiv.Perm w.spokes,
      (∀ i j, (w.blocks S).r i j ↔ (w.blocks T).r (σ i) (σ j)) ∧
      ∀ i, w.color S i = w.color T (σ i) := by
  obtain ⟨g, hg, e⟩ := h
  exact w.isomorphic a b e (fun i => w.cover ((w.link i).trans ⟨g, hg, rfl⟩))

/-! ### BC factors: splitting the lattice and moving by Weyl -/

lemma orth_of_spokes (h : ∀ i : w.spokes, ⟪i.val, x⟫ = 0) :
    x ∈ (span R)ᗮ := by
  have hx (y : V) (l : Link R w.v y) : ⟪y, x⟫ = 0 := by
    obtain ⟨i, rfl | rfl⟩ := w.cover l
    · exact h i
    · rw [inner_neg_left, h, neg_zero]
  apply orth_span
  intro α ha
  obtain ⟨y, l, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, z, _, e, ay⟩⟩ := w.shape ha
  · exact hx _ l
  · rw [real_inner_smul_left, hx _ l, mul_zero]
  · rw [ay, inner_sub_left, hx _ l, hx z (l.trans ⟨_, refl_mem ha, e⟩), sub_self]

def Both : Prop := w.v ∈ R ∧ (2 : ℝ) • w.v ∈ R

lemma both_spoke (both : w.Both) (i : w.spokes) :
    i.val ∈ R ∧ (2 : ℝ) • i.val ∈ R := by
  obtain ⟨g, hg, e⟩ := w.link i
  rw [← e, ← map_smul]
  exact ⟨w.roots.weyl hg both.1, w.roots.weyl hg both.2⟩

lemma both_conj (both : w.Both)
    (a : Full R S) (b : Full R T) (e : act g S = T) (st : act g R = R) :
    Conj R S T := by
  have p (i : w.spokes) : Link R w.v (g i.val) := by
    have m := apply_mem_act (g := g) |>.mpr (w.both_spoke both i).1
    rw [st] at m
    obtain ⟨x, l, h⟩ := w.shape m
    rw [LinearIsometryEquiv.inner_map_map, w.sq] at h
    rcases h with ⟨_, rfl⟩ | h | h
    · exact l
    · linarith [w.pos, h.1]
    · linarith [w.pos, h.1]
  obtain ⟨σ, l, c⟩ := w.isomorphic a b e (fun i => w.cover (p i))
  exact w.matched a b σ l c

lemma cart_two (x y : V) :
    cart ((2 : ℝ) • x) y = ⟪x, y⟫ / ⟪x, x⟫ := by
  rw [cart, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  field_simp

lemma splits [FiniteDimensional ℝ V] (both : w.Both) (int : Integral X R)
    (hx : x ∈ X) : (span R).starProjection x ∈ X := by
  let t (i : w.spokes) := ⟪i.val, x⟫
  have o : x - w.vector t ∈ (span R)ᗮ := by
    apply w.orth_of_spokes
    intro i
    rw [inner_sub_right, w.inner_vector, sub_eq_zero]
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero (w.vector_mem t)
    (fun y hy => (real_inner_comm ..).trans (o y hy))]
  apply AddSubgroup.sum_mem
  intro i _
  obtain ⟨k, e⟩ := int.integral (w.both_spoke both i).2 hx
  rw [cart_two, w.sq] at e
  rw [show t i / w.s = k from e, Int.cast_smul_eq_zsmul]
  exact X.zsmul_mem (int.character (w.both_spoke both i).1) _

end Wheel

lemma bc_wheel (r : Roots R) (ir : Irreducible R) (bc : ¬ Reduced R) :
    ∃ w : Wheel R, w.Both := by
  unfold Reduced at bc
  push Not at bc
  obtain ⟨v, hv, h2⟩ := bc
  have p : Small R v ⟪v, v⟫ := by
    refine ⟨mem_span hv, real_inner_self_pos.mpr (r.ne hv), le_rfl, ?_,
      fun _ h => mem_Z.mpr (r.integral h hv)⟩
    intro α h
    rw [real_inner_comm, ← Wheel.cart_two]
    exact mem_Z.mpr (r.integral h2 h)
  obtain ⟨w, e⟩ := wheel r ir p rfl
  exact ⟨w, by rw [Wheel.Both, e]; exact ⟨hv, h2⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

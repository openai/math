module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Flood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cabin


@[expose] public noncomputable section

/-! ## Separating the poles -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Recovery.Unpeel

variable {I G A : Type*} [DecidableEq I] [Monoid G] [AddCommGroup A]

/-- Index by subsets of coordinates ("poles allowed here"). Project
off one coordinate at a time. -/
def Filters (P : Finset I → AddSubgroup A) : Prop :=
  Monotone P ∧ ∀ i : I, ∃ p : A →+ A,
     ∀ t, i ∉ t →
       (∀ x ∈ P t, p x = x) ∧
       ∀ x ∈ P (insert i t), p x ∈ P t

variable [Fintype I] (card : 2 < Fintype.card I)
include card

private lemma other (i j : I) : ∃ k : I, i ≠ k ∧ j ≠ k := by
  have : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
    apply lt_of_le_of_lt (Finset.card_insert_le ..)
    simpa using card
  obtain ⟨k,-,h⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  exact ⟨k,by simpa [eq_comm] using h⟩

private lemma ordinary (P : AddSubgroup A) (r : I → I → A)
    (mem : ∀ ⦃i j⦄, i ≠ j → r i j ∈ P)
    (tri : ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k → r i k = r i j + r j k) :
    ∃ u : I → A, (∀ i, u i ∈ P) ∧ ∀ ⦃i j⦄, i ≠ j → r i j = u j - u i := by
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (Nat.lt_trans (by decide) card)
  refine ⟨fun i => if b = i then 0 else r b i, ?_, ?_⟩
  · intro i; dsimp; split
    · exact P.zero_mem
    · exact mem ‹_›
  intro i j hij; dsimp
  by_cases bi : b = i
  · simp [bi,hij]
  by_cases bj : b = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_right bi]
    obtain ⟨k,ik,bk⟩ := other card i b
    apply eq_sub_iff_add_eq.mpr
    apply add_right_cancel (b := r i k)
    rw [zero_add, add_assoc, ← tri bi bk ik, ← tri hij ik bk]
  rw [ite_eq_right bi, ite_eq_right bj, eq_sub_iff_add_eq', ← tri bi bj hij]

private lemma prism (P : Finset I → AddSubgroup A) (h : Filters P) (r : I → I → A)
    (mem : ∀ ⦃i j⦄, i ≠ j → r i j ∈ P {i,j})
    (tri : ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k → r i k = r i j + r j k) :
    ∃ u : I → A, (∀ i, u i ∈ P {i}) ∧ ∀ ⦃i j⦄, i ≠ j → r i j = u j - u i := by
  choose p proj using h.2
  have out (j) : ∃ q, ∀ ⦃i⦄, i ≠ j → r i j - p j (r i j) = q := by
    obtain ⟨k,jk,-⟩ := other card j j
    refine ⟨r k j - p j (r k j), fun i ij => ?_⟩
    by_cases e : i = k
    · subst k; rfl
    rw [tri e ij jk.symm, map_add,
      (proj j {i,k} (by simp [ij.symm,jk])).1 _ (mem e)]
    abel
  choose q pole using out
  have strip {i j} (ij : i ≠ j) : r i j - q j ∈ P {i} := by
    rw [← pole j ij, sub_sub_cancel]
    exact (proj j {i} (by simp [ij.symm])).2 _ (by simpa [Finset.pair_comm j i] using mem ij)

  have qp {i j} (ij : i ≠ j) : q j ∈ P {i,j} := by
    rw [← sub_sub_cancel (r i j) (q j)]
    exact sub_mem (mem ij) (h.1 (by simp) (strip ij))
  have qp' j : q j ∈ P {j} := by
    obtain ⟨i,ji,-⟩ := other card j j
    obtain ⟨k,ik,jk⟩ := other card i j
    rw [← (proj i {k,j} (by simp [ik,ji.symm])).1 _ (qp jk.symm)]
    exact (proj i {j} (by simp [ji.symm])).2 _ (qp ji.symm)
  let a i j := r i j - q j + q i
  have am {i j} (ij : i ≠ j) : a i j ∈ P {i} := add_mem (strip ij) (qp' i)
  have atc {i j k} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : a i k = a i j + a j k := by
    unfold a; rw [tri ij ik jk]; abel
  have am' {i j} (ij : i ≠ j) : a i j ∈ P ∅ := by
    obtain ⟨k,ik,jk⟩ := other card i j
    have ak : a i j ∈ P {k} := by
      rw [(eq_sub_iff_add_eq').mpr (atc ik.symm jk.symm ij).symm]
      exact sub_mem (am jk.symm) (am ik.symm)
    rw [← (proj i {k} (by simp [ik])).1 _ ak]
    exact (proj i ∅ (by simp)).2 _ (am ij)
  obtain ⟨b,bm,ab⟩ := ordinary card _ _ @am' @atc
  refine ⟨fun i => q i + b i, fun i => add_mem (qp' i) (h.1 (by simp) (bm i)), ?_⟩
  intro i j ij
  have := ab ij
  dsimp [a] at this
  rw [add_sub_add_comm,← this]
  abel

theorem prismColor (P : Finset I → AddSubgroup A) (h : Filters P)
    (g : G → A →+ A) (one : ∀ x, g 1 x = x) (mul : ∀ γ η x, g γ (g η x) = g (η * γ) x)
    (stable : ∀ γ t, ∀ x ∈ P t, g γ x ∈ P t)
    (r : I → I → G → A)
    (mem : ∀ ⦃i j⦄, i ≠ j → ∀ γ, r i j γ ∈ P {i,j})
    (tri : ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k → ∀ γ η,
      r i k (η * γ) = r i j γ + g γ (r j k η)) :
    ∃ (u : I → A) (v : G → A),
      (∀ i, u i ∈ P {i}) ∧ (∀ γ, v γ ∈ P ∅) ∧
      (∀ γ η, v (η*γ) = v γ + g γ (v η)) ∧
      ∀ ⦃i j⦄, i ≠ j → ∀ γ, r i j γ = v γ + (g γ (u j) - u i) := by
  obtain ⟨u,um,ur⟩ := prism card P h (fun i j => r i j 1)
    (fun _ _ e => mem e _) (by intro _ _ _ a b c; simpa [one] using tri a b c 1 1)
  let b i j γ := r i j γ - (g γ (u j) - u i)
  have b1 {i j} (ij : i ≠ j) : b i j 1 = 0 := by simp [b,one,ur ij]
  have bt {i j k} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) γ η :
      b i k (η * γ) = b i j γ + g γ (b j k η) := by
    unfold b
    rw [tri ij ik jk,map_sub,map_sub,mul]
    abel
  have bl {i j k} (ij : i ≠ j) (ik : i ≠ k) γ : b i j γ = b i k γ := by
    by_cases e : j = k
    · rw [e]
    simpa [b1 e] using (bt ij ik e γ 1).symm
  have br {i j k} (ij : i ≠ j) (kj : k ≠ j) γ : b i j γ = b k j γ := by
    by_cases e : i = k
    · rw [e]
    simpa [b1 e,one] using bt e ij kj 1 γ

  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.lt_trans (by decide) card)
  obtain ⟨j,ij,-⟩ := other card i i
  obtain ⟨k,ik,jk⟩ := other card i j
  let v := b i j
  have eqv {i' j'} (e : i' ≠ j') γ : v γ = b i' j' γ := by
    obtain ⟨k',a,d⟩ := other card i i'
    exact (bl ij a _).trans ((br a d _).trans (bl d e _))
  refine ⟨u, v, um, ?_, ?_, ?_⟩
  · intro γ
    have mem2 {i' j'} (e : i' ≠ j') : v γ ∈ P {i',j'} := by
      rw [eqv e]
      exact sub_mem (mem e γ) (sub_mem (h.1 (by simp) (stable γ _ _ (um j')))
        (h.1 (by simp) (um i')))
    have oj : v γ ∈ P {j} := by
      obtain ⟨p,pj⟩ := h.2 i
      rw [← (pj {j,k} (by simp [ij,ik])).1 _ (mem2 jk)]
      exact (pj {j} (by simp [ij])).2 _ (mem2 ij)
    obtain ⟨p,pj⟩ := h.2 j
    rw [← (pj {i,k} (by simp [ij.symm,jk])).1 _ (mem2 ik)]
    exact (pj ∅ (by simp)).2 _ oj
  · intro γ η
    rw [eqv ik (η*γ), eqv ij γ, eqv jk η, bt ij ik jk]
  · intro i' j' e γ
    rw [eqv e]
    unfold b
    abel

end BSD.P3.Recovery.Unpeel

/-! ## Masks from a full screen -/

namespace BSD.P3.Recovery.Unpeel

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM
open scoped NNReal

variable {C : Context} {B : Block C} {D : Sheet C} {v : Place ℚ} {M : FAb}

variable {E H : Sheet C}

lemma stretches (e : D ≤ E) (g : E ≤ H) (x : Thread D M) :
    stretch g (stretch e x) = stretch (e.trans g) x := by
  unfold stretch
  rw [← pap_comp, ← NatTrans.comp_app, Sheet.inc_inc]

lemma stretches_dye (e : D ≤ E) (x : Thread D M) (f : M ⟶ M) :
    dye f (stretch e x) = stretch e (dye f x) := by
  unfold dye stretch
  rw [← pap_comp,← NatTrans.naturality,pap_comp]

private lemma split_pin (P : Pole) (v : Place ℚ) (b : 0 < P.width) {h : ℝ} (hh : 0 < h) :
    ∃ z : Pole, 0 < z.width ∧
      Box.UnarySplit (P + h • Pole.atBase v) P z := by
  have : Nontrivial (Place ℚ) := ⟨.infinite ratInf, .finite (ratPlace ⟨_,Nat.prime_two⟩), by simp⟩
  obtain ⟨w,n⟩ := exists_ne v
  let Q := P + h • Pole.atBase v
  let z := Q - P.width • Pole.atBase w
  have wz : z.width = h := by simp [z,Q]
  refine ⟨z,wz.symm ▸ hh,Box.Geometry.split ?_ ?_⟩
  · -- Compare Pole.disjoint_smul_atBase in Tape.
    have i : (h • Pole.atBase v) ⊓ (P.width • Pole.atBase w) = 0 := by
      apply Pole.ext'
      · intro x
        by_cases e : x.base = v
        · simp [Pole.atBase_inl,e,n.symm,hh.le]
        by_cases f : x.base = w
        · simp [Pole.atBase_inl,f,n,b.le]
        simp [Pole.atBase_inl,e,f]
      · simp
    have l := sub_inf (h • Pole.atBase v) (P.width • Pole.atBase w) Q
    rw [i,sub_zero,show Q - h • Pole.atBase v = P by unfold Q; abel] at l
    exact l.symm
  · simp [Pole.mass_eq_width,wz]

variable {D₀ D₁ D₂ E₀ E₁ E₂ : Sheet C} {i : ℝ}

private def roll (s : Sheet.Split i D₀ D₁ D₂) : Thread D₀ M →+ Thread D₁ M :=
  (pap (s.W.fst.app M.obj)).toAddMonoidHom

private lemma roll_stretch (s : Sheet.Split i D₀ D₁ D₂) (x : Thread D₁ M) :
    roll s (stretch s.left x) = x := by
  change pap _ (pap _ _) = _
  rw [← pap_comp, ← NatTrans.comp_app, s.W.left_fst]
  simp

private lemma roll_comm (s : Sheet.Split i D₀ D₁ D₂) (t : Sheet.Split i E₀ E₁ E₂)
    (d : D₀ ≤ E₀) (l : D₁ ≤ E₁) (r : D₂ ≤ E₂) (x : Thread D₀ M) :
    roll t (stretch d x) = stretch l (roll s x) := by
  have e : Sheet.inc d ≫ t.W.fst = s.W.fst ≫ Sheet.inc l := by
    apply s.W.ext
    · rw [s.W.left_fst_assoc, Sheet.inc_inc_assoc,
          ← Sheet.inc_inc l t.left, Category.assoc, t.W.left_fst,
          Category.comp_id]
    · rw [s.W.right_fst_assoc, Sheet.inc_inc_assoc,
          ← Sheet.inc_inc r t.right, Category.assoc, t.W.right_fst, comp_zero, zero_comp]
  change pap _ (pap _ _) = pap _ (pap _ _)
  rw [← pap_comp, ← NatTrans.comp_app, e, NatTrans.comp_app, pap_comp]

structure Screen (B : Block C) where
  D : Sheet C
  v : Place ℚ
  h : ℝ≥0

namespace Screen

variable (S : Screen B)

/-- Full rectangle. -/
abbrev top := B.widen S.D S.v (fun _ => S.h)

def menu (t : Finset B.J) : B.Menu := fun i => if i ∈ t then S.h else 0

/-- Poles admitted on subset. -/
abbrev part (t : Finset B.J) := B.widen S.D S.v (S.menu t)

lemma part_mono : Monotone S.part := by
  intro t u tu
  apply B.widen_mono
  intro i
  by_cases e : i ∈ t
  · simp [menu,e,tu e]
  · rw [menu,ite_eq_right e]; exact bot_le

lemma part_le (t) : S.part t ≤ S.top :=
  B.widen_mono _ _ (fun i => by unfold menu; split; exact le_rfl; exact bot_le)

lemma part_top : S.part Finset.univ = S.top := by
  have : S.menu Finset.univ = (fun _ => S.h) := by ext; simp [menu]
  rw [part,this]

lemma part_none : S.part ∅ = S.D := by
  rw [part,show S.menu ∅ = 0 by ext; simp [menu], Block.widen_zero]

lemma part_two (i j) :
    S.part {i,j} = B.widen S.D S.v (Block.Menu.pair i j S.h) := by
  rw [part,show S.menu {i,j} = Block.Menu.pair i j S.h by
    ext; simp [menu,Block.Menu.pair]]

def mask (t : Finset B.J) : AddSubgroup (Thread S.top M) := (stretch (S.part_le t)).toAddMonoidHom.range

lemma mem_mask {t} {x : Thread S.top M} :
    x ∈ S.mask t ↔ ∃ y, stretch (S.part_le t) y = x := Iff.rfl

lemma mem_mask_as {t} (d : D ≤ S.top) (e : S.part t = D) (x : Thread S.top M) :
    x ∈ S.mask t ↔ ∃ y, stretch d y = x := by subst D; exact S.mem_mask

lemma coat (t) {x : Thread S.top M} (hx : x ∈ S.mask t) (f : M ⟶ M) : dye f x ∈ S.mask t := by
  obtain ⟨y,rfl⟩ := S.mem_mask.mp hx
  exact S.mem_mask.mpr ⟨_,(stretches_dye _ _ _).symm⟩

private lemma part_zero (h : S.h = 0) (t) : S.part t = S.top := by
  rw [part,show S.menu t = fun _ => S.h by ext; simp [menu,h]]

private lemma any_mask (h : S.h = 0) (t) (x : Thread S.top M) : x ∈ S.mask t :=
  (S.mem_mask_as le_rfl (S.part_zero h t) _).mpr ⟨x,by simp [stretch]⟩

private lemma off (i : B.J) (t) (k : ℝ) (e : k ≠ i) :
    S.part t k = S.part (insert i t) k := by
  unfold part
  by_cases m : k ∈ B.J
  · lift k to B.J using m
    have : k ≠ i := fun h => e (by rw [h])
    simp [Block.widen_at,menu,this]
  · simp [Block.widen_out,m]

theorem mask_filters : Filters (S.mask (M := M)) := by
  constructor
  · intro t u tu x hx
    obtain ⟨y,rfl⟩ := S.mem_mask.mp hx
    exact S.mem_mask.mpr ⟨_,stretches (S.part_mono tu) _ y⟩
  intro i
  rcases (bot_le (a := S.h)).eq_or_lt with zero | pos
  · exact ⟨AddMonoidHom.id _, fun t _ => ⟨fun _ _ => rfl, fun x _ => S.any_mask zero.symm t x⟩⟩
  obtain ⟨z,hz,uz⟩ := split_pin (S.D i) S.v (S.D.pos i) (h := S.h) pos
  let twin t := (S.part (insert i t)).update (i := i) (B.live i.property) hz
  have cuts t (hi : i ∉ t) :
      Sheet.Split i.val (S.part (insert i t)) (S.part t) (twin t) := by
    refine ⟨?_, S.off i t, fun j e => ?_⟩
    · simpa [twin,part,B.widen_at,menu,hi] using uz
    · simp [twin,e]
  let b := Finset.univ.erase i
  have cut : Sheet.Split i.val S.top (S.part b) (twin b) := by
    have := cuts b (by simp [b])
    rw [show insert i b = Finset.univ by simp [b], S.part_top] at this
    exact this
  refine ⟨(stretch cut.left).toAddMonoidHom.comp (roll cut), ?_⟩
  intro t hi
  have tb : t ≤ b := by intro j hj; simp [b,show j ≠ i by rintro rfl; exact hi hj]
  constructor
  · intro x hx
    change stretch cut.left (roll cut x) = x
    obtain ⟨y,rfl⟩ := S.mem_mask.mp hx
    rw [← stretches (S.part_mono tb) cut.left,roll_stretch]
  · intro x hx
    change stretch cut.left (roll cut x) ∈ S.mask t
    obtain ⟨y,rfl⟩ := S.mem_mask.mp hx
    have tw : twin t ≤ twin b := by
      intro j
      by_cases e : j = i
      · simp [twin,e]
      · simpa [twin,e] using S.part_mono (Finset.insert_subset_insert tb (a:=i)) j
    rw [roll_comm (cuts t hi) cut _ (S.part_mono tb) tw, stretches]
    exact S.mem_mask.mpr ⟨_,rfl⟩

end Screen
end BSD.P3.Recovery.Unpeel

/-! ## Lifting and peeling -/

namespace BSD.P3.Recovery.Unpeel

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM
open scoped NNReal

variable {C : Context} {B : Block C} {D : Sheet C} {v : Place ℚ} {M : FAb}

private lemma regularTap (x : Thread D M) (v : Place ℚ) (i : B.J) :
    Deep 0 (tap (B.vertex (n := .laur v) i) x) := by
  have : ∃ S, v ∈ Common.Splaces ℚ S := by
    cases v with
    | finite w => exact ⟨{w.p}, Finset.mem_singleton.mpr rfl⟩
    | infinite _ => exact ⟨∅,trivial⟩
  obtain ⟨S,hv⟩ := this
  have := (((stitches C).pixel (S := S) i).2 _).mpr ⟨x,rfl⟩ v hv
  rw [send_tap] at this
  exact this

namespace Screen
variable (S : Screen B)

private abbrev vertex (i : B.J) := B.vertex (n := .laur S.v) i

private lemma toTop : S.D ≤ S.top := B.le_widen _ _ _

private lemma wake (i : B.J) (x : Thread S.top M) (hx : x ∈ S.mask {i}) :
    ∃ y : Val S.D (S.vertex i) M,
      Deep (-(S.h : ℝ)) y ∧ grow S.toTop y = tap _ x := by
  obtain ⟨z,rfl⟩ := S.mem_mask.mp hx
  have r : RootLift S.D (S.part {i}) (S.vertex i).val (Finsupp.single S.v S.h) := by
    refine ⟨by simp, ?_, ?_⟩
    · change S.part {i} i = S.D i + _
      simp [part,B.widen_at,menu,Pole.uniform_single]
    · intro j ne
      change j ≠ i.val at ne
      by_cases hj : j ∈ B.J
      · lift j to B.J using hj
        have : j ≠ i := fun e => ne (by rw [e])
        simp [part,B.widen_at,menu,this]
      · simp [part,B.widen_out,hj]
  have surj : Function.Surjective (grow r.le (a := S.vertex i) (M := M)) := by
    have := r.inflate.isIso_move (a := S.vertex i) M
    exact surjective_pap _
  obtain ⟨y,hy⟩ := surj (tap _ z)
  refine ⟨y, ?_, ?_⟩
  · rw [Deep, ← r.depth_move (a := S.vertex i), Finsupp.single_eq_same,
        neg_add_cancel, asP_pull]
    change Deep 0 (grow r.le y)
    rw [hy]; exact regularTap ..
  · rw [← grow_grow _ r.le (S.part_le _),hy,grow_tap]

private lemma pin (p q : B.Menu) : ∀ i, (B.widen S.D S.v p i - B.widen S.D S.v q i).IsPin :=
  B.widen_pin _ _ _ _

private lemma pin' (p : B.Menu) : ∀ i, (B.widen S.D S.v p i - S.D i).IsPin := by
  simpa [B.widen_zero] using S.pin p 0

private lemma inj (i : B.J) : Function.Injective (stretch S.toTop (M:=M)) := by
  intro x y e
  apply tap_injective i S.v
  apply grow_injective S.toTop (S.pin' _)
  rw [grow_tap,grow_tap,e]

end Screen

open Block.Menu

variable {F : Level} {S : Horizon} {see : Sees (.glob S) F}
variable {z : Readings B D M see} (c : Campaign B D F v)

private abbrev canvas : Screen B := ⟨D,v,c.h⟩

/-- Two-step wire lift. On small at h; on large at k. -/
private lemma stitch (tz : Trim z)
    (s : Short (.glob S) c.large) {i j : B.J} (ij : i ≠ j) (γ : F.G)
    (a : Regular (grow (B.le_widen D v (pair i j c.h)) (z i j γ (s.of_le c.nest))))
    (b : Regular (grow (B.le_widen D v (pair i j c.k)) (z i j γ s))) :
    ∃ x : Thread (canvas c).top M, x ∈ (canvas c).mask {i,j} ∧
      tap _ x = grow (canvas c).toTop (z i j γ c.beat.short) := by
  let W t := B.widen D v (pair i j t)
  have f : W c.h ≤ W c.k := B.widen_mono _ _ (pair_mono _ _ c.le)
  have g : W c.k ≤ B.widen D v (fun _ => c.k) := B.widen_mono _ _ (pair_le _ _ _)
  have g' : W c.h ≤ (canvas c).top := B.widen_mono _ _ (pair_le _ _ _)

  have sm := s.of_le c.nest
  have pow := (c.strength γ).mono (B.bound_mono g)
  have pow' := (c.strength' γ).mono (B.bound_mono g)
  obtain ⟨x,hx⟩ := (((stitches C).strong see sm ij (pow.mono (B.bound_mono f))).2 _).mp a
  obtain ⟨y,hy⟩ := (((stitches C).strong see s ij pow').2 _).mp b

  have read {p} (le : p ≤ c.large) (t : Short (.glob S) p) :
      tap _ y = grow (B.le_widen D v (pair i j c.k)) (z i j γ t) := by
    rw [← tz ij γ t s le, ← step_grow, ← hy, step_tap]
  have xy : stretch f x = y := by
    apply ((stitches C).strong see sm ij pow).1
    rw [← grow_tap, hx, grow_grow, read c.nest sm]

  have new : tap _ x = grow (B.le_widen D v (pair i j c.h)) (z i j γ c.beat.short) := by
    apply grow_injective f (B.widen_pin _ _ _ _)
    rw [grow_tap, xy, grow_grow, read c.dominates c.beat.short]
  refine ⟨stretch g' x,
    ((canvas c).mem_mask_as g' ((canvas c).part_two ..) _).mpr ⟨x,rfl⟩, ?_⟩
  rw [← grow_tap,new,grow_grow]

private lemma dye_id (x : Thread D M) : dye (𝟙 M) x = x := by simp [dye]

private lemma dye_two (f g : M ⟶ M) (x : Thread D M) :
    dye g (dye f x) = dye (f ≫ g) x := by
  unfold dye
  rw [← pap_comp, ← D.W.map_comp]
  rfl

theorem solution (size : 4 ≤ B.J.card) (ρ : F.G → (M ⟶ M))
    (one : ρ 1 = 𝟙 M) (mul : ∀ γ η, ρ η ≫ ρ γ = ρ (η * γ))
    (z : Readings B D M see) (acc : Accord ρ z)
    (c : Campaign B D F v) (s : Short (.glob S) c.large)
    (a : ∀ ⦃i j⦄, i ≠ j → ∀ γ,
      Regular (grow (B.le_widen D v (pair i j c.h)) (z i j γ (s.of_le c.nest))))
    (b : ∀ ⦃i j⦄, i ≠ j → ∀ γ, Regular (grow (B.le_widen D v (pair i j c.k)) (z i j γ s))) :
    ∃ r : F.G → Thread D M,
      (∀ γ η, r (η*γ) = r γ + dye (ρ γ) (r η)) ∧
      ∃ u : ∀ i : B.J, Val D (B.vertex (n:=.laur v) i) M,
        (∀ i, Deep (-(c.h : ℝ)) (u i)) ∧
        ∀ ⦃i j⦄ (ij : i ≠ j) γ, send (Node.toLaur S v) (z i j γ c.beat.short) =
          tap _ (r γ) + (coeff (ρ γ) (step (tip ij) (u j)) - step (ltoe ..) (u i)) := by
  let K := canvas c
  choose! r adm lift using fun {i j} (ij : i ≠ j) γ => stitch c acc.trim s ij γ (a ij γ) (b ij γ)
  have stitches' : Threads (z.up K.toTop) (@r) c.beat.short := fun _ _ ij γ => lift ij γ
  have card : 2 < Fintype.card B.J := by rw [Fintype.card_coe]; omega
  have tri {i j k : B.J} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (γ η : F.G) :
      @r i k (η * γ) = @r i j γ + dye (ρ γ) (@r j k η) :=
    triangle_threads stitches' (acc.up _) c.beat.rich ij ik jk
      ((stitches C).pixel i).1 rfl
  obtain ⟨u,vv,um,vm,coc,rv⟩ := prismColor card K.mask K.mask_filters
    (fun γ => (dye (ρ γ)).toAddMonoidHom)
    (by intro x; rw [one]; exact dye_id _)
    (by intro γ η x; rw [← mul]; exact dye_two _ _ _)
    (fun _ _ _ h => K.coat _ h _)
    (@r) (@adm) (@tri)
  change ∀ γ η, vv (η * γ) = vv γ + dye (ρ γ) (vv η) at coc
  change ∀ ⦃i j⦄, i ≠ j → ∀ γ, @r i j γ = vv γ + (dye (ρ γ) (u j) - u i) at rv

  choose r' r'v using fun γ => (K.mem_mask_as K.toTop K.part_none _).mp (vm γ)
  choose x dep awake using fun i => K.wake i _ (um i)
  refine ⟨r', ?_, x, dep, ?_⟩
  · intro γ η
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.lt_trans (by decide) card)
    apply K.inj i
    rw [r'v,map_add,← stretches_dye,r'v,r'v,coc]
  · intro i j ij γ
    apply grow_injective K.toTop (K.pin' _)
    rw [grow_send, ← lift ij, send_tap, rv ij, map_add, map_sub, map_add, map_sub,
      grow_tap, r'v, ← coeff_grow, ← step_grow, ← step_grow,
      awake, awake, step_tap, step_tap, coeff_tap]

end BSD.P3.Recovery.Unpeel

end OAI.NumberTheory.BirchSwinnertonDyer

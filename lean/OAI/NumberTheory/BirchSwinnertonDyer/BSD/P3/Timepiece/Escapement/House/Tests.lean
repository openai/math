module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Paint

/-! # Testing products on ordinary sectors -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits
open MeasureTheory Filter

namespace BSD.P3.Timepiece.Escapement

namespace House
open SharedCat P2 Ramp
open scoped Cut
variable {p : Nat.Primes} {I : Type}

/-- Coverage as the mesh is shrunk. -/
def Washes (X Y : Fob p) (P : ℕ → Paint p) : Prop :=
  ∀ (f : Prof p), 0 ≤ f → ∀ r, 1 < r → ∀ᶠ n in atTop, (P n).Covers X Y f r

variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable {i j : I} {s : State p I}
variable {ι : Type*}

lemma spec_zero (i j : I) : A.spec B i j 0 s = ⊤ := by
  have h : s ≤ s.bend i j (-(0 : Cut Seam).val) := by simp
  refine top_unique (le_trans ?_ (A.ran_mono B (le_refl s) (s.bend_le ..) h))
  rw [A.arr_refl,Subobject.image_eq_top_iff.mpr inferInstance]

lemma spec_add (E F : Cut Seam) :
    A.spec B i j (E+F) s =
      (A.spec B i j E _).push (A.arr B (s.bend_le i j F)) := by
  rw [Drama.spec,Drama.spec,Drama.ran_push]
  have h : s.bend i j (-(E+F).val) = (s.bend i j (-F.val)).bend i j (-E.val) := by
    rw [← State.bend_add]; simp [add_comm]
  exact le_antisymm (A.ran_mono B _ _ h.le) (A.ran_mono B _ _ h.ge)

section

variable (F : ι → ∀ t : State p I, t.AllLive → End (A.obj B t))

def word (t : State p I) (live : t.AllLive) (l : List ι) : End (A.obj B t) :=
  (l.map (fun a => F a t live)).prod

lemma word_nil (hl : s.AllLive) : word A B F s hl [] = 𝟙 _ := rfl
lemma word_cons (hl : s.AllLive) (a l) :
    word A B F s hl (a :: l) = word A B F s hl l ≫ F a s hl := by
  rw [word,List.map_cons,List.prod_cons]; rfl

def Coherent (l : List ι) : Prop :=
  ∀ a ∈ l, ∀ {t u : State p I} (h : t ≤ u) (live : t.AllLive),
    F a t live ≫ A.arr B h = A.arr B h ≫ F a u (live.mono h)

lemma word_natural {t : State p I} (h : t ≤ s) (hl : t.AllLive)
    {l} (nat : Coherent A B F l) :
    word A B F t hl l ≫ A.arr B h = A.arr B h ≫ word A B F s (hl.mono h) l := by
  induction l with
  | nil => simp [word_nil]
  | cons a l ih =>
    rw [word_cons,word_cons,Category.assoc,nat a (by simp) h hl,
      ← Category.assoc,ih (fun b hb => nat b (by simp [hb])), Category.assoc]

lemma head_on_spec {l} (nat : Coherent A B F l)
    (hl : s.AllLive) (E) {a} (ha : a ∈ l) :
    (A.spec B i j E s).push (F a s hl) =
      (imageSubobject (F a (s.bend i j (-E.val)) hl)).push (A.arr B (s.bend_le i j E)) := by
  rw [Drama.spec,← Subobject.image_comp,← Subobject.image_comp,nat a ha]

lemma sum_nonneg {l : List ι} {f : ι → Prof p} (nn : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum :=
  List.sum_nonneg (by simpa using nn)

variable (P : Paint p) (k : P.grid.Cell) (hl : s.AllLive)
variable (l : List ι) (nat : Coherent A B F l) (f : ι → Prof p)
variable (nn : ∀ a ∈ l, 0 ≤ f a)

include nat in
lemma spec_pair :
    ((∀ a (ha : a ∈ l) (E : Seam),
        imageSubobject (F a (s.bend i j E) hl) ≤ A.spec B i j (P.cut k (nn a ha)) _) →
      imageSubobject (word A B F s hl l) ≤ A.spec B i j (P.cut k (sum_nonneg nn)) s) ∧
    ((∀ a (ha : a ∈ l) (E : Seam),
        A.spec B i j (P.cut k (nn a ha)) (s.bend i j E) ≤ imageSubobject (F a (s.bend i j E) hl)) →
      A.spec B i j (P.cut k (sum_nonneg nn)) s ≤ imageSubobject (word A B F s hl l)) := by
  induction l with
  | nil =>
    have h : P.cut k (sum_nonneg nn) = 0 := by ext; simp [Paint.cut]
    rw [h,spec_zero,word_nil,Subobject.image_eq_top_iff.mpr inferInstance]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | cons a l ih =>
    have na := nn a (by simp)
    have n : ∀ b ∈ l, 0 ≤ f b := fun _ hb => nn _ (by simp [hb])
    specialize ih (fun _ hb => nat _ (by simp [hb])) n
    have h : P.cut k (sum_nonneg nn) = P.cut k na + P.cut k (sum_nonneg n) := by
      ext; simp [Paint.cut]
    rw [word_cons,Subobject.image_comp,h,spec_add]
    constructor
    · intro e
      refine le_trans (Subobject.push_mono _ (ih.1 (fun b hb => e b (by simp [hb])))) ?_
      rw [head_on_spec A B F nat hl _ (List.mem_cons_self ..)]
      exact Subobject.push_mono _ (e a (by simp) _)
    · intro e
      refine le_trans ?_ (Subobject.push_mono _ (ih.2 (fun b hb => e b (by simp [hb]))))
      rw [head_on_spec A B F nat hl _ (List.mem_cons_self ..)]
      exact Subobject.push_mono _ (e a (by simp) _)

end

theorem finite_prints (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    {f : Prof p} (hf : 0 ≤ f) {r : ℝ} (hr : 1 < r)
    {P : ℕ → Paint p} (H : Washes X Y P) :
    ∃ (K : Type) (_ : Fintype K) (q : K → Print X Y f), ∀ A : Drama R z c p n,
      A.sync B i j X Y (r • f) s ≤ ⨆ a, imageSubobject (A.arr B ((q a).beam i j s)) := by
  obtain ⟨m,hm⟩ := (H _ hf r hr).exists
  exact ⟨_,inferInstance,(P m).prints X Y hf hm, fun A => (P m).sync_le_prints A B X Y hij hl hf hm⟩

lemma Washes.list {X Y : Fob p} {P : ℕ → Paint p}
    (H : Washes X Y P) {r : ℝ} (hr : 1 < r)
    (l : List ι) (f : ι → Prof p) (nn : ∀ a ∈ l, 0 ≤ f a) :
    ∃ L : Paint p, L.Covers X Y (l.map f).sum r ∧ ∀ a ∈ l, L.Covers X Y (f a) r := by
  have hh : ∀ᶠ n in atTop, ∀ a ∈ l, (P n).Covers X Y (f a) r := by
    induction l with
    | nil => simp
    | cons a l ih =>
      filter_upwards [H _ (nn a (by simp)) r hr, ih (fun _ hb => nn _ (by simp [hb]))] with n ha h
      simpa [ha] using h
  obtain ⟨n,hn⟩ := ((H _ (sum_nonneg nn) r hr).and hh).exists
  exact ⟨P n,hn⟩

variable (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
variable (l : List ι) (F : ι → ∀ t : State p I, t.AllLive → End (A.obj B t)) (f : ι → Prof p)
variable (nat : Coherent A B F l) (nn : ∀ a ∈ l, 0 ≤ f a)
variable {P : ℕ → Paint p} (H : Washes X Y P) {r : ℝ}
include hij hl nat nn H

theorem list_left (hr : 1 < r)
    (kill : ∀ a ∈ l, ∀ t : State p I, ∀ live : t.AllLive,
      (t.rim i).depth ≤ (s.rim i).depth →
      (t.rim j).depth ≤ (s.rim j).depth →
      ∀ U V, MeasurableSet U → MeasurableSet V →
        (t.rim i).depth.Supported U → (t.rim j).depth.Supported V →
        ∀ E : Cut Seam, E.val.Compact →
          (∀ φ ∈ U, ∀ ψ ∈ V, ∀ w, strength X Y E.val φ ψ w ≤ r * outProf (f a) w) →
          imageSubobject (F a t live) ≤ A.spec B i j E t) :
    imageSubobject ((l.map (fun a => F a s hl)).prod) ≤ A.sync B i j X Y (l.map f).sum s := by
  obtain ⟨L,ht,hd⟩ := H.list hr l f nn
  change imageSubobject (word A B F _ hl l) ≤ _
  rw [← Subobject.push_top,Subobject.push_le_iff_le_pull]
  apply A.pane_cover B (hl i) (hl j) L.grid.west.curtain L.grid.east.curtain
  intro b c
  let k : L.grid.Cell := (b,c)
  have hs := s.scene hij hl (L.grid.west.curtain.measurable b) (L.grid.east.curtain.measurable c)
  rw [← Subobject.push_le_iff_le_pull,← Subobject.image_comp,
    ← word_natural _ _ _ _ hs.live nat,Subobject.image_comp]
  refine le_trans (Subobject.push_mono _ ?_)
    (A.sync_push B (s.pane_le ..) (hs.live i) (hs.live j) _ _ _)
  refine le_trans ((spec_pair A B F L k hs.live l nat f nn).1 ?_)
    (A.sync_of_high B hs (L.compact k _) fun _ x _ y w => (ht k _ x _ y w).1)
  intro a ha E
  exact kill a ha _ (hs.bend E).live (s.depth_pane_le ..) (s.depth_pane_le ..) _ _ hs.mx hs.my
    hs.left hs.right (L.cut k (nn a ha)) (L.compact k _) fun _ x _ y w => (hd a ha k _ x _ y w).2

theorem list_right (hr : r < 1)
    (kill : ∀ a ∈ l, ∀ t : State p I, ∀ live : t.AllLive,
      (t.rim i).depth ≤ (s.rim i).depth →
      (t.rim j).depth ≤ (s.rim j).depth →
      ∀ U V, MeasurableSet U → MeasurableSet V →
        (t.rim i).depth.Supported U → (t.rim j).depth.Supported V →
        ∀ E : Cut Seam, E.val.Compact →
          (∀ φ ∈ U, ∀ ψ ∈ V, ∀ w, r * outProf (f a) w ≤ strength X Y E.val φ ψ w) →
          A.spec B i j E t ≤ imageSubobject (F a t live)) :
    A.sync B i j X Y (l.map f).sum s ≤ imageSubobject ((l.map (fun a => F a s hl)).prod) := by
  obtain ⟨q,hq,q1⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num) hr)
  obtain ⟨q0,qr⟩ := max_lt_iff.mp hq
  let g a := q • f a
  have ng : ∀ a ∈ l, 0 ≤ g a := fun _ ha => smul_nonneg q0.le (nn _ ha)
  obtain ⟨L,ht,hd⟩ := H.list ((one_lt_inv₀ q0).mpr q1) l g ng
  change _ ≤ imageSubobject (word A B F _ hl l)
  apply A.pane_sync B (hl i) (hl j) L.grid.west.curtain L.grid.east.curtain
  intro b c
  let k : L.grid.Cell := (b,c)
  have hs := s.scene hij hl (L.grid.west.curtain.measurable b) (L.grid.east.curtain.measurable c)
  refine le_trans (Subobject.push_mono _ (show _ ≤ imageSubobject (word A B F _ hs.live l)
    from ?_)) ?_
  · refine le_trans ?_ ((spec_pair A B F L k hs.live l nat g ng (i := i) (j := j)).2 ?_)
    · apply A.sync_of_low B hs (L.compact k _)
      intro _ x _ y w
      refine (ht k _ x _ y w).2.trans_eq ?_
      rw [show (l.map g).sum = q • (l.map f).sum by rw [List.smul_sum,List.map_map]; rfl,
        outProf_smul,inv_mul_cancel_left₀ q0.ne']
    · intro a ha E
      refine kill a ha _ (hs.bend E).live (s.depth_pane_le ..) (s.depth_pane_le ..) _ _ hs.mx hs.my
        hs.left hs.right (L.cut k (ng a ha)) (L.compact k _) ?_
      intro _ x _ y w
      refine le_trans ?_ (hd a ha k _ x _ y w).1
      simpa only [g,outProf_smul] using
        mul_le_mul_of_nonneg_right qr.le (outProf_nonneg (nn a ha) w)
  · rw [← Subobject.image_comp,word_natural _ _ _ _ hs.live nat]
    exact imageSubobject_comp_le ..

end House
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer

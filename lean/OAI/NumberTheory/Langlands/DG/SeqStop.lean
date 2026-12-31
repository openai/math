module

public import OAI.NumberTheory.Langlands.DG.SeqTri

/-!
# Stopping a sequence at a finite stage

Replacing a sequence X by the sequence following X up to n and
constant thereafter, we get a comparison with X and also with the
constant sequence on X(n).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {D : DGCat} {X Y Z : Diag seq D} {n : ℕ}

/-- Constant from n onward. -/
def Stops (n : ℕ) (X : Diag seq D) : Prop :=
  ∀ i, n ≤ i → IsIso (X.step i)

lemma Stops.mono (hx : Stops n X) {m : ℕ} (h : n ≤ m) : Stops m X :=
  fun i hi => hx i (h.trans hi)

lemma stop (n : ℕ) (X : Diag seq D) :
    ∃ Y, ∃ p : Y ⟶ X, ∃ q : Y ⟶ const (X.ob n),
      Stops n Y ∧
      (∀ i : ℕ, i ≤ n → IsIso (atV p i)) ∧
      (∀ i : ℕ, n ≤ i → IsIso (atV q i)) ∧
      atV p n = atV q n := by
  let Y := mk (fun i => X.ob (min i n)) (fun i => X.go (min_le_min_right n (Nat.le_succ i)))
  have ys (i : ℕ) : Y.step i = X.go (min_le_min_right n (Nat.le_succ i)) := mk_step ..
  obtain ⟨p,hp⟩ := full Y X (fun i => X.go (min_le_left i n))
    (fun i => by rw [ys, X.go_go, X.go_step])
  obtain ⟨q,hq⟩ := to_const Y _ (fun i => X.go (min_le_right i n))
    (fun i => by rw [ys, X.go_go])
  have iso {i j : ℕ} (h : i ≤ j) (k : j ≤ i) : IsIso (X.go h) := by
    obtain rfl := h.antisymm k
    rw [X.go_id]
    infer_instance
  refine ⟨Y,p,q,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,?_⟩
  · rw [ys]; exact iso _ (le_min ((min_le_right ..).trans hi) (min_le_right ..))
  · rw [hp]; exact iso _ (le_min le_rfl hi)
  · rw [hq]; exact iso _ (le_min hi le_rfl)
  · rw [hp,hq]

variable [Stable D]

/-- Agreement from a finite point onward detects colimits. -/
lemma null_cone {f : X ⟶ Y} {g : Y ⟶ Z} (t : (seq ⤇ D).triCat.tri f g)
    (h : ∃ n, ∀ i : ℕ, n ≤ i → IsIso (atV f i)) : IsNull Z := by
  obtain ⟨n,h⟩ := h
  apply ProZero.isNull
  intro i
  exact ⟨max i n,le_max_left ..,
    ((t.vertex _).iso₁_iff.mp (h _ (le_max_right ..))).eq_of_tgt ..⟩

lemma isColim_of_tail {f : X ⟶ Y} (hy : IsConst Y)
    (h : ∃ n, ∀ i : ℕ, n ≤ i → IsIso (atV f i)) : IsColim f := by
  obtain ⟨_,_,t⟩ := (seq ⤇ D).triCat.cone f
  exact (isColim_iff t).mpr ⟨hy,null_cone t h⟩

lemma Stops.orth (hx : Stops n X)
    (hy : ∀ i : ℕ, i ≤ n → IsZero (Y.ob i)) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨A,s⟩ := (seq ⤇ D).triCat.exists_loop Y
  have d : seqGraph.Detect X Y := by
    rw [seqGraph.detect_iff_right s, deltaSurj_iff]
    intro b
    have aux (i : ℕ) (u : X.ob i ⟶ A.ob i) : ∃ v, u ≫ A.step i - X.step i ≫ v = b i := by
      by_cases h : n ≤ i
      · have := hx i h
        exact ⟨inv (X.step i) ≫ (u ≫ A.step i - b i),by
          rw [IsIso.hom_inv_id_assoc, sub_sub_cancel]⟩
      · have z := (s.map (vert D (K := seq) (i+1)).exact).isZero_iff.mp (hy _ (by omega))
        exact ⟨0,z.eq_of_tgt ..⟩
    choose v k using aux
    let a (i : ℕ) : X.ob i ⟶ A.ob i := Nat.rec 0 v i
    exact ⟨a,fun i => k i (a i)⟩
  refine d _ (fun (i : ℕ) => ?_)
  induction i with
  | zero => exact (hy _ (Nat.zero_le _)).eq_of_tgt ..
  | succ i ih =>
    by_cases h : n ≤ i
    · have := hx i h
      rw [← cancel_epi (X.step i), naturality, ih, zero_comp, comp_zero]
    · exact (hy (i+1) (by omega)).eq_of_tgt ..

/-- The comparison from a stopped sequence to the original factors maps
from other stopped sequences. -/
lemma Stops.lift (hx : Stops n X)
    (g : Y ⟶ Z) (h : ∀ i : ℕ, i ≤ n → IsIso (atV g i)) (f : X ⟶ Z) :
    ∃ u, u ≫ g = f := by
  obtain ⟨_,_,t⟩ := (seq ⤇ D).triCat.cone g
  exact t.lift (hx.orth (fun i hi => (t.vertex i).iso₁_iff.mp (h i hi)) _)

lemma IsConst.atV_ext (hx : IsConst X) (hy : IsConst Y)
    {f g : X ⟶ Y} (h : atV f n = atV g n) : f = g := by
  refine (hx.bijective_zero _).1 ?_
  have := hy.go (Nat.zero_le n)
  exact (cancel_mono (Y.go (Nat.zero_le n))).mp (by rw [← go_naturality, h, go_naturality])

/-- If a cocone leg is invertible, that leg detects maps out of
the sequence to constant targets. -/
lemma IsColim.atV_ext {q : X ⟶ Z} (hq : IsColim q) (qn : IsIso (atV q n))
    (hy : IsConst Y) {f g : X ⟶ Y} (h : atV f n = atV g n) : f = g := by
  obtain ⟨a,rfl⟩ := (hq.universal _ hy).2 f
  obtain ⟨b,rfl⟩ := (hq.universal _ hy).2 g
  rw [atV_comp,atV_comp] at h
  rw [hq.isConst.atV_ext hy ((cancel_epi _).mp h)]

/-- Stall a double sequence in its inner direction, with stopping index
depending monotonically on the outer index. -/
lemma stall (F : Diag seq (seq ⤇ D)) {k : ℕ → ℕ} (hk : Monotone k) :
    ∃ G H, ∃ p : G ⟶ F, ∃ q : G ⟶ H,
      (∀ j, IsConst (H.ob j)) ∧
      (∀ j i : ℕ, i ≤ k j → IsIso (atV (atV p j) i)) ∧
      (∀ j i : ℕ, k j ≤ i → IsIso (atV (atV q j) i)) := by
  choose V p q s hp hq _ using fun j : ℕ => stop (k j) (F.ob j)
  have col (j : ℕ) : IsColim (q j) :=
    isColim_of_tail (isConst_const _) ⟨_,hq j⟩
  choose v hv using fun j =>
    ((s j).mono (hk (Nat.le_succ j))).lift (p _) (hp _) (p j ≫ F.step j)
  choose w hw using fun j =>
    ((col j).universal _ (isConst_const _)).2 (v j ≫ q (j+1))
  obtain ⟨P,e⟩ := full (mk _ v) F p (fun i => by rw [mk_step,hv])
  obtain ⟨Q,d⟩ := full (mk _ v) (mk _ w) q (fun i => by rw [mk_step,mk_step]; exact (hw i).symm)
  refine ⟨_,_,P,Q,fun _ => isConst_const _,?_,?_⟩
  · intro j i h
    rw [e]; exact hp j i h
  · intro j i h
    rw [d]; exact hq j i h

end OAI.NumberTheory.Langlands.DG.seq

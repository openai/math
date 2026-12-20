module

public import OAI.NumberTheory.BSD.C11.C.Gauge.Basic

/-!
# Two-column sampling crosses for interpolation

A cross consists of a `b × h` grid with a small `l × l` corner removed.
Thus it has determinant-many points for a symmetric integral form with
diagonal `b,h` and off-diagonal `±l`. Vanishing on this set forces full
vanishing by sharp curve MDS on both axes **and one diagonal**.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C11.Weave
open Finset
open scoped Classical

def rect (I J : Finset Tors) : Finset (Fin 2 → Tors) :=
  (I ×ˢ J).map ⟨fun p => ![p.1,p.2], by
    intro x y e; exact Prod.ext (congrFun e 0) (congrFun e 1)⟩

@[simp]
lemma mem_rect {I J : Finset Tors} {t} :
    t ∈ rect I J ↔ t 0 ∈ I ∧ t 1 ∈ J := by
  rw [rect, mem_map]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact mem_product.mp h
  · intro h
    refine ⟨(t 0,t 1), mem_product.mpr h, ?_⟩
    funext i
    fin_cases i <;> rfl

lemma card_rect (I J : Finset Tors) : #(rect I J) = #I * #J := by
  simp [rect]

def Level (A : Finset Tors) : Prop :=
  ∃ G : AddSubgroup Tors, ∀ x, x ∈ A ↔ x ∈ G

variable {A : Finset Tors}

lemma Level.zero (h : Level A) : 0 ∈ A := by
  obtain ⟨G,h⟩ := h; exact (h 0).mpr G.zero_mem

lemma Level.add (h : Level A) {x y} (hx : x ∈ A) (hy : y ∈ A) :
    x + y ∈ A := by
  obtain ⟨G,h⟩ := h
  exact (h _).mpr (G.add_mem ((h _).mp hx) ((h _).mp hy))

lemma Level.sub (h : Level A) {x y} (hx : x ∈ A) (hy : y ∈ A) :
    x - y ∈ A := by
  obtain ⟨G,h⟩ := h
  exact (h _).mpr (G.sub_mem ((h _).mp hx) ((h _).mp hy))

lemma Level.zsmul (h : Level A) (n : ℤ) {x} (hx : x ∈ A) :
    n • x ∈ A := by
  obtain ⟨G,h⟩ := h
  exact (h _).mpr (G.zsmul_mem ((h _).mp hx) _)

lemma Level.mem_walk (h : Level A) {t} (ht : t ∈ rect A A) (w) {r} (hr : r ∈ A) :
    walk t w r ∈ rect A A := by
  rw [mem_rect] at *
  exact ⟨h.add ht.1 (h.zsmul _ hr), h.add ht.2 (h.zsmul _ hr)⟩

lemma exists_level (S : Finset (Fin 2 → Tors)) (N : ℤ) :
    ∃ A : Finset Tors, Level A ∧ S ⊆ rect A A ∧ N < #A := by
  have common (I : Finset Tors) : ∃ n, 0 < n ∧ ∀ x ∈ I, x ∈ Tors.grid n := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨n,hn,hs⟩ := ih
      obtain ⟨m,hm,hx⟩ := Tors.exists_grid x
      refine ⟨m*n, mul_pos hm hn, fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact Tors.grid_le_grid (dvd_mul_right ..) hx
      · exact Tors.grid_le_grid (dvd_mul_left ..) (hs y hy)
  obtain ⟨big,hbig⟩ := Infinite.exists_subset_card_eq Tors (N.toNat + 1)
  obtain ⟨n,hn,h⟩ := common (big ∪ S.image (· 0) ∪ S.image (· 1))
  let : NeZero n := ⟨hn.ne'⟩
  let : Fintype ↥(Tors.grid n : Set Tors) := inferInstanceAs (Fintype (Tors.grid n))
  let A := (Tors.grid n : Set Tors).toFinset
  have mem (x) : x ∈ A ↔ x ∈ Tors.grid n := Set.mem_toFinset
  refine ⟨A,⟨_,mem⟩, fun t ht => ?_, ?_⟩
  · rw [mem_rect, mem, mem]
    exact ⟨h _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ht))),
      h _ (mem_union_right _ (mem_image_of_mem _ ht))⟩
  · have : #big ≤ #A := card_le_card fun x hx =>
      (mem x).mpr (h x (mem_union_left _ (mem_union_left _ hx)))
    omega

lemma exists_some {α : Type*} {I : Finset α} {d : ℤ} (hd : 0 ≤ d) (h : d ≤ #I) :
    ∃ K ⊆ I, (#K:ℤ) = d := by
  obtain ⟨K,hK,hc⟩ := exists_subset_card_eq (show d.toNat ≤ #I by omega)
  exact ⟨_,hK,by omega⟩

def Cross (b h l : ℤ) (S : Finset (Fin 2 → Tors)) : Prop :=
  ∃ I J K L : Finset Tors, K ⊆ I ∧ L ⊆ J ∧ (#I:ℤ) = b ∧ (#J:ℤ) = h ∧
    (#K:ℤ) = b-l ∧ (#L:ℤ) = h-l ∧ S = rect K J ∪ rect I L

lemma cross_full (I J : Finset Tors) :
    Cross (#I) (#J) 0 (rect I J) :=
  ⟨I,J,I,J,by simp⟩

variable {b h l : ℤ} {S : Finset (Fin 2 → Tors)}

lemma exists_cross (hl : 0 ≤ l) (hb : l ≤ b) (hh : l ≤ h) : ∃ S, Cross b h l S := by
  obtain ⟨I,hI⟩ := Infinite.exists_subset_card_eq Tors b.toNat
  obtain ⟨J,hJ⟩ := Infinite.exists_subset_card_eq Tors h.toNat
  obtain ⟨K,hK,k⟩ := exists_some (sub_nonneg.mpr hb) (show b-l ≤ #I by omega)
  obtain ⟨L,hL,l'⟩ := exists_some (sub_nonneg.mpr hh) (show h-l ≤ #J by omega)
  exact ⟨_,I,J,K,L,hK,hL,by omega,by omega,k,l',rfl⟩

lemma Cross.card (hs : Cross b h l S) : (#S:ℤ) = b*h-l^2 := by
  obtain ⟨I,J,K,L,hK,hL,hb,hh,hk,hl,rfl⟩ := hs
  have e : rect K J ∩ rect I L = rect K L := by
    ext t
    simp only [mem_inter, mem_rect]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h => ⟨⟨h.1,hL h.2⟩,⟨hK h.1,h.2⟩⟩⟩
  have hc := card_union_add_card_inter (rect K J) (rect I L)
  rw [e, card_rect, card_rect, card_rect] at hc
  apply_fun (Nat.cast : ℕ → ℤ) at hc
  push_cast at hc
  rw [hb, hh, hk, hl] at hc
  linarith

/-- Vanishing propagates along a line in a square level. -/
def Propagates (P : (Fin 2 → Tors) → Prop) (A : Finset Tors) (w : Fin 2 → ℤ) (d : ℤ) : Prop :=
  ∀ t ∈ rect A A, ∀ I : Finset Tors, I ⊆ A → (#I:ℤ) = d →
    (∀ r ∈ I, P (walk t w r)) → ∀ r ∈ A, P (walk t w r)

lemma walk_hor (y r : Tors) :
    walk ![0,y] ![1,0] r = ![r,y] := by
  ext i; fin_cases i <;> simp [walk]

lemma walk_ver (x r : Tors) :
    walk ![x,0] ![0,1] r = ![x,r] := by
  ext i; fin_cases i <;> simp [walk]

lemma walk_diag (y r : Tors) (e : ℤ) :
    walk ![0,y] ![1,e] r = ![r,y + e • r] := by
  ext i; fin_cases i <;> simp [walk]

/-- A cross detects, by propagating vanishing along axes and diagonals. -/
theorem Cross.fill {ε : ℤ} {P : (Fin 2 → Tors) → Prop} (hs : Cross b h l S)
    (hb : l < b) (hh : l < h) (hε : ε = 1 ∨ ε = -1)
    (hA : Level A) (sub : S ⊆ rect A A) (size : h + b*h ≤ #A)
    (hor : Propagates P A ![1,0] b)
    (ver : Propagates P A ![0,1] h)
    (diag : Propagates P A ![1,ε] (b+h-2*l))
    (p : ∀ t ∈ S, P t) : ∀ t ∈ rect A A, P t := by
  obtain ⟨I,J,K,L,hK,hL,ci,cj,ck,cl,rfl⟩ := hs
  have IK (x) (hx : x ∈ K) (y) (hy : y ∈ J) : ![x,y] ∈ rect K J ∪ rect I L :=
    mem_union_left _ (mem_rect.mpr ⟨hx,hy⟩)
  have JL (x) (hx : x ∈ I) (y) (hy : y ∈ L) : ![x,y] ∈ rect K J ∪ rect I L :=
    mem_union_right _ (mem_rect.mpr ⟨hx,hy⟩)
  have hI : I ⊆ A := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #L by omega)
    exact fun x hx => (mem_rect.mp (sub (JL x hx y hy))).1
  have hJ : J ⊆ A := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #K by omega)
    exact fun y hy => (mem_rect.mp (sub (IK x hx y hy))).2
  -- Propagate to b-l vertical and h-l horizontal lines.
  have Kvert (x) (hx : x ∈ K) (y) (hy : y ∈ A) : P ![x,y] := by
    rw [← walk_ver]
    refine ver _ (mem_rect.mpr ⟨hI (hK hx),hA.zero⟩) J hJ cj ?_ y hy
    intro r hr
    rw [walk_ver]
    exact p _ (IK x hx r hr)
  have Lhori (x) (hx : x ∈ A) (y) (hy : y ∈ L) : P ![x,y] := by
    rw [← walk_hor]
    refine hor _ (mem_rect.mpr ⟨hA.zero,hJ (hL hy)⟩) I hI ci ?_ x hx
    intro r hr
    rw [walk_hor]
    exact p _ (JL r hr y hy)
  -- There are enough diagonals avoiding double counting intersections.
  let bad := (I ×ˢ J).image (fun z => z.2 - ε • z.1)
  have enough : h ≤ #(A \ bad) := by
    have cardBad : #bad ≤ #I * #J := by
      rw [← card_product]; exact card_image_le
    rw [← ci, ← cj, ← Nat.cast_mul] at size
    have := le_card_sdiff bad A
    omega
  have good (s) (hg : s ∈ A \ bad) (x) (hx : x ∈ A) : P ![x,s + ε • x] := by
    obtain ⟨hs,hg⟩ := mem_sdiff.mp hg
    have inv (y : Tors) : s + ε • (ε • (y-s)) = y := by
      rcases hε with rfl|rfl <;> simp
    let g : Tors ↪ Tors := ⟨fun y => ε • (y-s), fun y y' h => by
      change ε • (y-s) = ε • (y'-s) at h
      rw [← inv y, h, inv]⟩
    have gyA (y) (hy : y ∈ L) : g y ∈ A :=
      hA.zsmul ε (hA.sub (hJ (hL hy)) hs)
    have dj : Disjoint K (L.map g) := by
      refine disjoint_left.mpr fun r hr hr' => ?_
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hr'
      exact hg (mem_image.mpr
        ⟨(g y,y), mem_product.mpr ⟨hK hr,hL hy⟩, sub_eq_iff_eq_add.mpr (inv y).symm⟩)
    rw [← walk_diag]
    refine diag _ (mem_rect.mpr ⟨hA.zero,hs⟩) (K ∪ L.map g) ?_ ?_ ?_ x hx
    · refine union_subset (hK.trans hI) (fun z hz => ?_)
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      exact gyA y hy
    · rw [card_union_of_disjoint dj, card_map]; omega
    · intro r hr
      rw [walk_diag]
      rcases mem_union.mp hr with hr|hr
      · exact Kvert r hr _ (hA.add hs (hA.zsmul _ (hI (hK hr))))
      · obtain ⟨y,hy,rfl⟩ := mem_map.mp hr
        rw [show s + ε • g y = y from inv y]
        exact Lhori _ (gyA y hy) y hy
  -- Finish each vertical using sufficiently many good diagonals.
  intro t ht
  obtain ⟨D,hD,cD⟩ := exists_some (by omega) enough
  let g : Tors ↪ Tors := ⟨fun s => s + ε • t 0, fun _ _ => add_right_cancel⟩
  obtain ⟨hx,hy⟩ := mem_rect.mp ht
  rw [show t = ![t 0,t 1] by ext i; fin_cases i <;> rfl, ← walk_ver]
  refine ver ![t 0,0] (mem_rect.mpr ⟨hx,hA.zero⟩) (D.map g) ?_ (by rwa [card_map]) ?_ _ hy
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hr
    exact hA.add (mem_sdiff.mp (hD hs)).1 (hA.zsmul _ hx)
  · intro r hr
    rw [walk_ver]
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hr
    exact good s (hD hs) _ hx

end OAI.NumberTheory.BSD.C11.Weave

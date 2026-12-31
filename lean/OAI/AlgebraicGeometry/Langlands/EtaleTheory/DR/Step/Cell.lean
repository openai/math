module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Studio.Exhibit

/-! # Čech representatives for single Hodge gradeds -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step

open CategoryTheory Canvas

variable {K : Type} [Field K] {X : Spc} (u : X ⟶ spec K) (P : Family X)

abbrev panel (p) := (canvas (spot p) u P).bix
abbrev cell (p i) := (panel u P p).X i p

variable {u P} {p i n : ℕ}

def δ : cell u P p i →+ cell u P p (i+1) :=
  ((panel u P p).d i).f p

@[simp] lemma δδ (x : cell u P p i) : δ (δ x) = 0 := (panel u P p).d_d ..

def put (e : i+p=n) : cell u P p i →+ (panel u P p).total.X n :=
  (panel u P p).single e

lemma off {q : ℕ} (h : q ≠ p) (x : (panel u P p).X i q) : x = 0 :=
  funext fun w => by
    by_contra m
    have z := active_on (I:=spot p) (P.base w ≫ u) (a:=x w) m
    change p ≤ q ∧ q < p+1 at z
    omega

lemma low (h : n < p) (x : (panel u P p).total.X n) : x = 0 :=
  (panel u P p).ext fun i j e => (off (by omega) _).trans (map_zero _).symm

lemma put_bij (u : X ⟶ spec K) (P : Family X) (e : i+p=n) :
    Function.Bijective (put (u:=u) (P:=P) e) := by
  let A := panel u P p
  refine ⟨Function.LeftInverse.injective (A.coord_single_same e),fun x => ⟨A.coord e x,?_⟩⟩
  refine A.ext fun r s w => ?_
  by_cases h : s = p
  · subst s
    have : r = i := by omega
    subst r; exact A.coord_single_same ..
  exact (off h _).trans (off h _).symm

lemma d_put (e : i+p=n) (x : cell u P p i) :
    (panel u P p).total.d n (put e x) = put (by omega) (δ x) := by
  rw [put, Bix.d_single, off (Nat.succ_ne_self p) (((panel u P p).col i).d p x),
    map_zero,smul_zero,add_zero]
  rfl

lemma closed (e : i+p=n) (x : cell u P p i) :
    (panel u P p).total.d n (put e x) = 0 ↔ δ x = 0 := by
  rw [d_put]
  exact (map_eq_zero_iff _ (put_bij u P _).1)

variable (d : Studio P)

def mark (d : Studio P) (e : i+p=n) (x : cell u P p i) (hx : δ x = 0) :
    H (spot p) (Over.mk u) n :=
  paint u _ d.cover n ((panel u P p).total.cls _ ((closed e x).mpr hx))

lemma mark_zero (d : Studio P) (e : i+p=n) :
    mark (u:=u) d e 0 (map_zero _) = 0 :=
  (congrArg _ (((panel u P p).total.cls_congr (map_zero _)).trans (Cx.cls_zero _))).trans
    (map_zero _)

lemma mark_add (e : i+p=n) (x y : cell u P p i) (hx : δ x = 0) (hy : δ y = 0) :
    mark d e (x+y) (by rw [map_add,hx,hy,add_zero]) =
      mark d e x hx + mark d e y hy := by
  unfold mark
  rw [← map_add,← Cx.cls_add]
  exact congrArg _ ((panel u P p).total.cls_congr (map_add ..))

lemma mark_congr (e : i+p=n) {x y : cell u P p i} {hx hy} (h : x = y) :
    mark d e x hx = mark d e y hy := by subst h; rfl

lemma mark_δ (e : i+1+p=n) (x : cell u P p i) :
    mark d e (δ x) (δδ _) = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have z : (panel u P p).total.cls _ ((closed e _).mpr (δδ x)) = 0 := by
    rw [← (panel u P p).total.cls_d (put (show i+p=m by omega) x)]
    exact Cx.cls_congr _ (d_put ..).symm
  rw [mark, z,map_zero]

variable [Entree]

lemma mark_surj (d : Studio P) (e : i+p=n) (x : H (spot p) (Over.mk u) n) :
    ∃ y h, mark d e y h = x := by
  obtain ⟨z,rfl⟩ := (d.paint_bij u _ _).2 x
  induction z using Cx.induction with
  | cls x h =>
    obtain ⟨y,rfl⟩ := (put_bij u P e).2 x
    exact ⟨y,(closed e y).mp h,rfl⟩

lemma mark_zero_inj (e : 0+p=n) (x : cell u P p 0) {hx} (h : mark d e x hx = 0) :
    x = 0 := by
  have k : (panel u P p).total.cls _ ((closed e x).mpr hx) = 0 :=
    (d.paint_bij u _ _).1 (h.trans (map_zero _).symm)
  apply (put_bij u P e).1
  rw [map_zero]
  cases n with
  | zero => exact Cx.eq_zero_of_cls _ k
  | succ n =>
    obtain ⟨y,g⟩ := Cx.exact_of_cls _ k
    rw [← g,low (by omega) y,map_zero]

lemma mark_exact (e : i+1+p=n) (x : cell u P p (i+1)) {hx}
    (h : mark d e x hx = 0) :
    ∃ y, δ y = x := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have k : (panel u P p).total.cls _ ((closed e x).mpr hx) = 0 :=
    (d.paint_bij u _ _).1 (h.trans (map_zero _).symm)
  obtain ⟨y,g⟩ := Cx.exact_of_cls _ k
  obtain ⟨z,rfl⟩ := (put_bij u P (show i+p=m by omega)).2 y
  exact ⟨z,(put_bij u P e).1 ((d_put ..).symm.trans g)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step

module

public import OAI.NumberTheory.BSD.C02.Rot.Twist.Deck
public import OAI.NumberTheory.BSD.C02.Rot.Addify.Estimate
public import OAI.NumberTheory.HeckeWeil.T.Norm.Toll
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement

/-! Value of twists: invariance, tensoring, and local operations. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Twist.Deck
open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable (D : Deck)
variable {E S K : Type} [Field K]
variable (page : E → Page) (o : S) (f : D.Col → E → S)
variable {A B : D.Col → Type}
variable [∀ c, Finite (A c)] [∀ c, Finite (B c)]
variable {d : S → S → ℝ} {C : Tariff K} {p : Book S K}
variable (h : General d C p)

/-- Slot sum (generic target to work with both real and bottom-valued entries). -/
def total {M : Type*} [AddCommMonoid M] (r : D.Col → M) : M :=
  ∑ c, ∑ _b : D.Box c, r c

section total
variable {M : Type*} [AddCommMonoid M]

lemma total_add (r s : D.Col → M) :
    D.total (fun c => r c + s c) = D.total r + D.total s := by
  simp only [total, Finset.sum_add_distrib]

lemma total_le [PartialOrder M] [IsOrderedAddMonoid M] {r s : D.Col → M}
    (h : ∀ c, r c ≤ s c) : D.total r ≤ D.total s :=
  Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun _ _ => h c

lemma total_nonneg {r : D.Col → ℝ} (h : ∀ c, 0 ≤ r c) : 0 ≤ D.total r :=
  Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun _ _ => h c

lemma total_coe (r : D.Col → ℝ) :
    (D.total (fun c => ↑(r c)) : WithBot ℝ) = ↑(D.total r) := by
  simp only [total, WithBot.coe_sum]

lemma total_mul_const (r : D.Col → ℝ) (s : ℝ) :
    D.total (fun c => r c * s) = D.total r * s := by
  simp only [total, Finset.sum_mul]

lemma total_const_mul (s : ℝ) (r : D.Col → ℝ) :
    D.total (fun c => s * r c) = s * D.total r := by
  simp only [total, Finset.mul_sum]

lemma copies_eq (l : D.Col → ℕ) : D.copies l = D.total (fun c => (l c : ℝ)) := by
  simp [total, copies]

lemma overhead_eq (l : D.Col → ℕ) :
    D.overhead l = D.total (fun c => Real.log (1 + l c)) := by
  simp [total, overhead]

lemma total_copies (l : D.Col → ℕ) (r : ℝ) :
    D.total (fun c => l c • (r : WithBot ℝ)) = ↑(D.copies l * r) := by
  simp only [← WithBot.coe_nsmul, total_coe, nsmul_eq_mul, copies_eq, total_mul_const]

end total

/-- Value of a twist. -/
def value (p : Book S K) (L : ∀ c, Layout E (A c)) (T : ∀ c, A c → K) : WithBot ℝ :=
  p.val (D.layout page o f L) (D.tensor T)

private lemma ord (h : General d C p) : Ordered C p := ⟨h.val_eq_bot, h.val_mv⟩

include h

lemma pull {L : ∀ c, Layout E (A c)} {M : ∀ c, Layout E (B c)}
    {i : ∀ c, A c → B c} (hi : ∀ c, (L c).Local (M c) (i c))
    (inj : ∀ c, Function.Injective (i c)) (T) :
    D.value page o f p L (fun c => T c ∘ i c) ≤ D.value page o f p M T := by
  let g (x : D.Index A) : D.Index B := (x.1,fun c b => i c (x.2 c b))
  change p.val _ (D.tensor T ∘ g) ≤ p.val _ (D.tensor T)
  apply (ord h).pull
  · exact fun _ _ _ r => ⟨r.1,fun c u e b => hi c u (r.2 c u e b)⟩
  · intro x y e
    exact Prod.ext (congrArg (fun z : D.Index B => z.1) e)
      (funext fun c => funext fun b => inj c (congrArg (fun z : D.Index B => z.2 c b) e))

lemma iso {L : ∀ c, Layout E (A c)} {M : ∀ c, Layout E (B c)} {T U}
    (g : ∀ c, A c ≃ B c) (hg : ∀ c, (L c).Local (M c) (g c))
    (he : ∀ c x, T c x = U c (g c x)) :
    D.value page o f p L T = D.value page o f p M U := by
  apply le_antisymm
  · rw [funext fun c => funext (he c)]
    exact D.pull page o f h hg (fun c => (g c).injective) U
  · have : U = fun c => T c ∘ (g c).symm := by ext; simp [he]
    rw [this]
    exact D.pull page o f h (fun c => (hg c).symm) (fun c => (g c).symm.injective) T

lemma tmul_le (L : ∀ c, Layout E (A c)) (M : ∀ c, Layout E (B c)) (T U) :
    D.value page o f p (fun c => (L c).prod (M c)) (fun c => tmul (T c) (U c)) ≤
      D.value page o f p L T + D.value page o f p M U := by
  let g (x : D.Index (fun c => A c × B c)) : D.Index A × D.Index B :=
    ((x.1, fun c b => (x.2 c b).1), (x.1, fun c b => (x.2 c b).2))
  have e : D.tensor (fun c => tmul (T c) (U c)) = tmul (D.tensor T) (D.tensor U) ∘ g := by
    ext; simp [tensor, tmul, g, Finset.prod_mul_distrib]
  unfold value
  rw [e, ← h.val_tmul]
  apply (ord h).pull
  · exact fun _ _ _ r => ⟨⟨r.1,fun c u e b => (r.2 c u e b).1⟩,
      r.1,fun c u e b => (r.2 c u e b).2⟩
  · exact Function.LeftInverse.injective
      (g := fun (z : D.Index A × D.Index B) => (z.1.1, fun c b => (z.1.2 c b, z.2.2 c b)))
      (fun _ => rfl)

/-- Exact tensoring by a one-page factor: it factors straight out,
without an extra tag or constraint. -/
lemma tmul_page {L : ∀ c, Layout E (A c)} (M : ∀ c, Layout E (B c))
    (T : ∀ c, A c → K) (U) (a : Page)
    (ha : ∀ c, ∀ u ∈ (L c).supp, page u = a) :
    D.value page o f p (fun c => (L c).prod (M c)) (fun c => tmul (T c) (U c)) =
      D.total (fun c => p.val ((L c).map (f c)) (T c)) + D.value page o f p M U := by
  let g : D.Index (fun c => A c × B c) ≃ (∀ c, D.Box c → A c) × D.Index B :=
    { toFun x := ((fun c b => (D.read x a c b).1), x.1, fun c b => (x.2 c b).2)
      invFun y := (y.2.1, fun c b => (y.1 c (D.perm y.2.1 a c b), y.2.2 c b))
      left_inv _ := by simp [read]
      right_inv _ := by simp [read] }
  let L' := Layout.pi (fun c => Layout.pi (fun _ : D.Box c => (L c).map (f c)))
  let T' := tpi (fun c => tpi (fun _ : D.Box c => T c))
  have e : D.total (fun c => p.val ((L c).map (f c)) (T c)) = p.val L' T' := by
    simp only [L', T', h.val_tpi, total]
  unfold value
  rw [e, ← h.val_tmul]
  apply (ord h).iso g
  · intro s x y r
    refine ⟨?_,r.1,fun c u e b => (r.2 c u e b).2⟩
    intro c b u eu
    change (L c).rel u (D.read x a c b).1 (D.read y a c b).1
    by_cases eu' : page u = a
    · rw [← eu']; exact (r.2 c u eu b).1
    by_contra ne
    exact eu' (ha c u ⟨_,_,ne⟩)
  · intro x
    simp only [g, T', Equiv.coe_fn_mk, tensor, read, tmul, tpi, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun c _ =>
      ((D.perm x.1 a c).symm.prod_comp (fun b => T c (x.2 c b).1)).symm

omit h

omit [∀ c, Finite (A c)] in
lemma tensor_eq (T : ∀ c, A c → K) :
    D.tensor T = tmul (1 : D.Tag → K) (tpi fun c => tpi fun _ : D.Box c => T c) :=
  funext fun _ => (one_mul _).symm

lemma mass_bound (C : Tariff K) (T : ∀ c, A c → K) :
    C.mass (D.tensor T) ≤ D.total (fun c => C.mass (T c)) + ↑(C.c * D.logTag) := by
  rw [add_comm]
  simp only [D.tensor_eq, C.mass_tmul, C.mass_pi]
  exact add_le_add (by simpa only [Nat.card_eq_fintype_card, logTag] using
    (C.mass_one_bound (X := D.Tag))) le_rfl

omit [∀ c, Finite (A c)] in
lemma tensor_ne {T : ∀ c, A c → K} (hT : ∀ c, T c ≠ 0) : D.tensor T ≠ 0 := by
  choose x hx using fun c => Function.ne_iff.mp (hT c)
  refine Function.ne_iff.mpr ⟨(Classical.ofNonempty, fun c _ => x c), ?_⟩
  exact Finset.prod_ne_zero_iff.mpr fun c _ => Finset.prod_ne_zero_iff.mpr fun _ _ => hx c

lemma fee_pi (C : Tariff K) {I : Type} [Fintype I] {A B : I → Type}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)] (P : ∀ i, Matrix (B i) (A i) K) :
    C.feeOp (tpiMat P) = ∑ i, C.feeOp (P i) := by
  simp only [C.feeOp_eq]
  simpa only [Pi.zero_apply, Finset.sum_const_zero] using!
    C.toll_pi (fun _ => 0) (fun _ => 0) P

open scoped Kronecker

private def mixer (P : ∀ c, Matrix (B c) (A c) K) : Matrix (D.Index B) (D.Index A) K :=
  (1 : Matrix D.Tag D.Tag K) ⊗ₖ (tpiMat fun c => tpiMat fun _ : D.Box c => P c)

variable {L : ∀ c, Layout E (A c)} {M : ∀ c, Layout E (B c)}
variable {P : ∀ c, Matrix (B c) (A c) K}

omit [∀ c, Finite (A c)] [∀ c, Finite (B c)] in
/-- Local matrices applied bundlewise give a local mixing matrix on twists. -/
private lemma mixer_local (hP : ∀ c, IsLocal (L c) (M c) (P c)) :
    IsLocal (D.layout page o f L) (D.layout page o f M) (D.mixer P) := by
  let N := (D.layout page o f M).prod (D.layout page o f L)
  have factor (c : D.Col) : ∃ g, N.Pure g ∧ ∀ y x, y.1 = x.1 →
      g (y,x) = ∏ b, P c (y.2 c b) (x.2 c b) := by
    obtain ⟨s,r,a,ha,e⟩ := (hP c).raw
    refine ⟨fun z => (∏ _ : D.Box c, r) * ∏ u ∈ s, ∏ b,
      a u (D.read z.1 (page u) c b, D.read z.2 (page u) c b), ?_, ?_⟩
    · refine (N.pure_const _).mul (Layout.pure_prod fun u _ =>
        Layout.pure_prod fun b _ => Layout.At.pure (s := f c u) ?_)
      intro z w h
      exact ha u _ _ ⟨h.1.2 c u rfl b, h.2.2 c u rfl b⟩
    · intro y x eq
      have e' i j : P c i j = _ := e (i,j)
      simp only [e', read, eq, Finset.prod_mul_distrib]
      congr 1
      conv_rhs => rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun u _ => (D.perm x.1 (page u) c).symm.prod_comp
        (fun b => a u (y.2 c b, x.2 c b))
  choose g hg e using factor
  let tag : Matrix D.Tag D.Tag K := 1
  have ht : N.At o (fun z => tag z.1.1 z.2.1) := fun _ _ r =>
    congrArg₂ tag (r.1.1 rfl) (r.2.1 rfl)
  refine (ht.pure.mul (Layout.pure_prod (s := Finset.univ) (fun c _ => hg c))).congr ?_
  rintro ⟨y,x⟩
  change tag y.1 x.1 * ∏ c, g c (y,x) =
    tag y.1 x.1 * ∏ c, ∏ b, P c (y.2 c b) (x.2 c b)
  by_cases eq : y.1 = x.1
  · exact congrArg (_ * ·) (Finset.prod_congr rfl (fun c _ => e c y x eq))
  · simp [tag, eq]

include h

lemma mv_le (hP : ∀ c, IsLocal (L c) (M c) (P c)) (T) :
    D.value page o f p M (fun c => mv (P c) (T c)) ≤
      D.value page o f p L T + D.total (fun c => C.feeOp (P c)) := by
  have one : mv (1 : Matrix D.Tag D.Tag K) 1 = 1 := by
    ext; simp [mv_apply, Matrix.one_apply]
  have eq : D.tensor (fun c => mv (P c) (T c)) = mv (D.mixer P) (D.tensor T) := by
    rw [tensor_eq, tensor_eq, mixer, mv_kron_tmul, one]
    simp only [mv_pi]
  unfold value
  rw [eq]
  refine (h.val_mv (D.mixer_local page o f hP) _).trans (add_le_add le_rfl ?_)
  apply (C.feeOp_kron ..).trans
  simp only [fee_pi]
  exact add_le_of_nonpos_left C.feeOp_one

omit h

lemma log_pi {I : Type} [Fintype I] (A : I → Type) [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] :
    Real.log (Nat.card (∀ i, A i)) = ∑ i, Real.log (Nat.card (A i)) := by
  rw [Nat.card_pi, Nat.cast_prod]
  exact Real.log_prod fun _ _ => Nat.cast_ne_zero.mpr (Nat.card_pos.ne')

lemma log_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    Real.log (Nat.card (X × Y)) = Real.log (Nat.card X) + Real.log (Nat.card Y) := by
  rw [Nat.card_prod, Nat.cast_mul]
  apply Real.log_mul <;> exact Nat.cast_ne_zero.mpr (Nat.card_pos.ne')

omit [∀ c, Finite (A c)] in
lemma of_supp_layout {s : S} (hs : s ∈ (D.layout page o f L).supp) :
    o = s ∨ ∃ c u, u ∈ (L c).supp ∧ f c u = s := by
  obtain ⟨x,y,r⟩ := hs
  by_contra! h
  exact r ⟨fun e => (h.1 e).elim,fun c u e b => of_not_not fun g =>
    h.2 c u ⟨_,_,g⟩ e⟩

variable {r : ℝ}
include h

lemma radius {X : Type} [Finite X] {L : Layout S X}
    (hr : ∀ s ∈ L.supp, d o s ≤ r) (T) :
    p.val L T ≤ C.mass T + ↑(r * Real.log (Nat.card X)) := by
  refine (h.upper o L T).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  apply Finset.sum_le_sum
  exact fun s hs => mul_le_mul_of_nonneg_right
    (hr s (L.finite_supp.mem_toFinset.mp hs)) (log_natCard_nonneg _)

lemma upper [∀ c, Nonempty (A c)]
    (ho : d o o ≤ r) (hr : ∀ c, ∀ u ∈ (L c).supp, d o (f c u) ≤ r) (T) :
    D.value page o f p L T ≤
      D.total (fun c => C.mass (T c)) + ↑(C.c * D.logTag) +
        ↑(r * (D.logTag + D.total (fun c => Real.log (Nat.card (A c))))) := by
  have eq : Real.log (Nat.card (D.Index A)) =
      D.logTag + D.total (fun c => Real.log (Nat.card (A c))) := by
    rw [Index, log_prod, Nat.card_eq_fintype_card]
    simp only [log_pi, total, logTag]
  rw [← eq]
  refine (radius o h ?_ (D.tensor T)).trans (add_le_add (D.mass_bound ..) le_rfl)
  intro s hs
  rcases D.of_supp_layout page o f hs with rfl|⟨c,u,hu,rfl⟩
  · exact ho
  · exact hr c u hu

end OAI.NumberTheory.BSD.C02.Rot.Twist.Deck

/-! Moving a leg through twists; summing in-bundle choices with local labels. -/

namespace OAI.NumberTheory.BSD.C02.Rot.Twist.Deck
open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable (D : Deck)
variable {E S K : Type} [Field K]
variable (page : E → Page) (o : S) (f : D.Col → E → S)
variable {A B : D.Col → Type}
variable [∀ c, Finite (A c)] [∀ c, Finite (B c)]
variable {d : S → S → ℝ} {C : Tariff K} {p : Book S K}
variable (h : General d C p)

open ExtendedRiemannHypothesis (View)

lemma relax {Y : Type} [Finite Y] {V W : View S Y} {r r' : ℝ}
    (h : Change p V W r) (e : r ≤ r') : Change p V W r' :=
  fun B T => (h B T).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr e))

section flash

variable {Y : Type} [Finite Y] (g : Y → D.Index A) (a : Page) (w : D.Col → S)

/-- Report one page of output labels; send to one site per color. -/
def flash : View S Y :=
  Finset.univ.sup fun c => Finset.univ.sup fun b => View.copy (w c) (fun y => D.read (g y) a c b)

omit [Finite Y] [∀ c, Finite (A c)] in
lemma rel_flash (s : S) (x y : Y) : (D.flash g a w).rel s x y ↔
    ∀ c b, s = w c → D.read (g x) a c b = D.read (g y) a c b := by
  simp [flash, View.rel_finset_sup]

omit [Finite Y] [∀ c, Finite (A c)] in
lemma flash_const (hw : ∀ c, w c = o) {s : S} {x y : Y}
    (he : s = o → (g x).1 = (g y).1) :
    (D.flash g a w).rel s x y ↔ (s = o → (g x).2 = (g y).2) := by
  rw [rel_flash]
  by_cases hs : s = o
  · simp [hw, hs, read, he hs, funext_iff]
    exact ⟨fun e c b => by simpa using e c (D.perm (g y).1 a c b), fun e c b => e c _⟩
  · simp [hw, hs]

def bits (A : D.Col → Type) := D.total (fun c => Real.log (Nat.card (A c)))

include h

lemma drop_flash : Change p (D.flash g a w) ⊥ (C.c * D.bits A) := by
  have z := Change.finset_sup Finset.univ _ _ _ (fun c _ =>
    Change.finset_sup Finset.univ _ _ _ (fun b _ =>
      h.drop_copy (w c) (fun y => D.read (g y) a c b)))
  rw [bits, ← total_const_mul]
  simpa [flash, total] using z

lemma change_flash (w' : D.Col → S) {r : ℝ} (hw : ∀ c, d (w c) (w' c) ≤ r) :
    Change p (D.flash g a w) (D.flash g a w') (r * D.bits A) := by
  rw [bits, ← total_const_mul]
  exact Change.finset_sup _ _ _ _ fun c _ => Change.finset_sup _ _ _ _ fun b _ =>
    relax (h.change_copy _ _ _) (mul_le_mul_of_nonneg_right (hw c) (log_natCard_nonneg _))

end flash

section movement

variable (L : ∀ c, Layout E (B c)) (T : ∀ c, A c × B c → K)
variable {u v : E}

private abbrev left (x : D.Index (fun c => A c × B c)) : D.Index A :=
  (x.1,fun c b => (x.2 c b).1)
private abbrev right (x : D.Index (fun c => A c × B c)) : D.Index B :=
  (x.1,fun c b => (x.2 c b).2)

include h

private lemma peel (u : E) :
    D.value page o f p (fun c => (Layout.atom u (A c)).prod (L c)) T =
      p.vval (D.flash D.left (page u) (fun c => f c u) ⊔
        (D.layout page o f L).view.comap D.right) (D.tensor T) := by
  rw [value, ← h.vval_view]
  congr 1
  ext s x y
  rw [View.rel_sup, rel_flash]
  constructor
  · intro r
    exact ⟨fun c b e => (r.2 c u e.symm b).1 rfl, r.1, fun c w e b => (r.2 c w e b).2⟩
  · rintro ⟨r,t⟩
    refine ⟨t.1,fun c w e b => ⟨?_,t.2 c w e b⟩⟩
    rintro rfl
    exact r c b e.symm

lemma move_page (e : page u = page v) {r : ℝ} (hr : ∀ c, d (f c u) (f c v) ≤ r) :
    D.value page o f p (fun c => (Layout.atom v (A c)).prod (L c)) T ≤
      D.value page o f p (fun c => (Layout.atom u (A c)).prod (L c)) T + ↑(r * D.bits A) := by
  rw [D.peel page o f h L T, D.peel page o f h L T, e]
  exact D.change_flash h _ _ _ _ hr _ _

lemma move_wall (w : S) (hu : ∀ c, f c u = w) (hv : ∀ c, f c v = w) :
    D.value page o f p (fun c => (Layout.atom v (A c)).prod (L c)) T ≤
      D.value page o f p (fun c => (Layout.atom u (A c)).prod (L c)) T +
        ↑((d o w + C.c) * D.logTag) := by
  rw [D.peel page o f h L T, D.peel page o f h L T]
  let X := D.Index (fun c => A c × B c)
  let tag (x : X) := x.1
  let V z : View S X := D.flash D.left (page z) (fun c => f c z) ⊔
    (D.layout page o f L).view.comap D.right
  have eq : View.copy w tag ⊔ V u = View.copy w tag ⊔ V v := by
    ext s x y
    simp only [V, View.rel_sup, View.rel_copy]
    apply and_congr_right
    intro t
    rw [D.flash_const w _ _ _ hu t, D.flash_const w _ _ _ hv t]
  have ec : View.copy o tag ⊔ V u = V u := by
    ext s x y
    exact ⟨And.right, fun r => ⟨fun e => r.2.1 e.symm, r⟩⟩
  have g := h.change_copy o w tag (V u) (D.tensor T)
  have k := h.drop_copy w tag (V v) (D.tensor T)
  rw [eq, ec, Nat.card_eq_fintype_card] at g
  rw [bot_sup_eq, Nat.card_eq_fintype_card] at k
  rw [add_mul, WithBot.coe_add, ← add_assoc]
  exact k.trans (add_le_add g le_rfl)

end movement

section patterns

abbrev Pattern (I : D.Col → Type) := ∀ c, D.Box c → I c

variable {I : D.Col → Type} [∀ c, Fintype (I c)]

lemma logPattern [∀ c, Nonempty (I c)] :
    Real.log (Nat.card (D.Pattern I)) = D.bits I := by simp only [Pattern, log_pi, bits, total]

omit [∀ c, Finite (A c)] in
lemma expand (T : ∀ c, I c → A c → K) (x : D.Index A) :
    D.tensor (fun c => ∑ i, T c i) x =
      ∑ k : D.Pattern I, ∏ c, ∏ b, T c (k c b) (x.2 c b) := by
  simp only [tensor, Finset.sum_apply, Fintype.prod_sum]

include h

/-- Sum of choices in each bundle, obtained by relabelings which depend on the
choice only on the site set s. Flash choice labels to all sites requiring them;
this commutes with shuffling because labels are sent at the output bundles. -/
lemma sum_choices [∀ c, Nonempty (I c)] {L : ∀ c, Layout E (A c)} {M : ∀ c, Layout E (B c)}
    {s : Finset E} (hs : s.Nonempty) {r : ℝ} (hr : ∀ c, ∀ u ∈ s, d o (f c u) ≤ r)
    (T : ∀ c, I c → A c → K) (U : ∀ c, B c → K) (e : ∀ c, I c → A c ≃ B c)
    (he : ∀ c u i j x y, (u ∈ s → i = j) →
      ((L c).rel u x y ↔ (M c).rel u (e c i x) (e c j y)))
    (ht : ∀ c i x, T c i x = U c (e c i x)) :
    D.value page o f p L (fun c => ∑ i, T c i) ≤ D.value page o f p M U +
      ↑((C.c + s.card * (r + C.c)) * D.bits I) := by
  -- Input indices: label pattern, tag, per-bundle indices.
  let Y := D.Pattern I × D.Index A
  let : Fintype (D.Index A) := Fintype.ofFinite _
  let R (x : Y) := ∏ c, ∏ b, T c (x.1 c b) (x.2.2 c b)
  let g (x : Y) : D.Index I := (x.2.1, x.1)
  let E' : Y ≃ D.Pattern I × D.Index B :=
    { toFun x := (x.1, x.2.1, fun c b => e c (x.1 c b) (x.2.2 c b))
      invFun x := (x.1, x.2.1, fun c b => (e c (x.1 c b)).symm (x.2.2 c b))
      left_inv _ := by simp
      right_inv _ := by simp }
  let V : View S Y := (D.layout page o f L).view.comap Prod.snd
  let W := (D.layout page o f M).view.comap (fun x => (E' x).2)
  let F := s.sup fun u => D.flash g (page u) (fun c => f c u)
  let G := s.sup fun u => D.flash g (page u) (fun _ => o)
  -- With labels flashed, both index views agree.
  have eq : F ⊔ V = F ⊔ W := by
    ext a x y
    rw [View.rel_sup, View.rel_sup]
    refine and_congr_right fun t => ?_
    simp only [F, View.rel_finset_sup, rel_flash] at t
    constructor
    · intro z
      refine ⟨z.1,fun c u eu b => ?_⟩
      exact (he c u _ _ _ _ (fun hu => t u hu c b eu.symm)).mp (z.2 c u eu b)
    · intro z
      refine ⟨z.1,fun c u eu b => ?_⟩
      exact (he c u _ _ _ _ (fun hu => t u hu c b eu.symm)).mpr (z.2 c u eu b)
  -- Erase labels: sum over choices.
  have eV : p.vval V R = D.value page o f p L (fun c => ∑ i, T c i) := by
    have e : View.push Prod.snd R = D.tensor (fun c => ∑ i, T c i) := by
      ext x
      rw [View.push_apply, Fintype.sum_prod_type, expand]
      simp [R]
    rw [value, ← e]
    exact h.vval_encode _ (fun _ _ _ => .rfl) _
  -- All labels at origin: product price.
  let N := Layout.atom o (D.Pattern I)
  have eW : p.vval (G ⊔ W) R = p.val N 1 + D.value page o f p M U := by
    rw [value, ← h.val_tmul, ← h.vval_view]
    apply h.vval_iso E'
    · intro a x y
      rw [View.rel_sup]
      change _ ↔ (a = o → x.1 = y.1) ∧ W.rel a x y
      apply and_congr_left
      intro t
      dsimp only [G]
      rw [View.rel_finset_sup]
      have eq u : (D.flash g (page u) (fun _ => o)).rel a x y ↔ (a = o → x.1 = y.1) :=
        D.flash_const o g _ _ (fun _ => rfl) (fun e => t.1 e.symm)
      obtain ⟨u,hu⟩ := hs
      exact ⟨fun z => (eq u).mp (z u hu), fun z u _ => (eq u).mpr z⟩
    · intro x
      simp [R, E', tmul, tensor, ht]
  have send := Change.finset_sup s _ _ _ (fun u hu =>
    D.change_flash h g (page u) (fun _ => o) (fun c => f c u)
      (fun c => hr c u hu)) W R
  have drop := Change.finset_sup s _ _ _ (fun u _ =>
    D.drop_flash h g (page u) (fun c => f c u)) V R
  simp only [Finset.sum_const, nsmul_eq_mul] at send drop
  rw [eW, ← eq] at send
  rw [Finset.sup_bot, bot_sup_eq, eV] at drop
  have atom : p.val N 1 ≤ ↑(C.c * D.bits I) := by
    rw [← D.logPattern]
    exact (h.atom_upper o _).trans C.mass_one_bound
  rw [add_mul, mul_assoc, add_mul, mul_add, WithBot.coe_add, WithBot.coe_add,
    ← add_assoc, add_comm (D.value _ _ _ _ M _), ← add_assoc]
  exact drop.trans (add_le_add (send.trans (add_le_add (add_le_add atom le_rfl) le_rfl)) le_rfl)

end patterns

end OAI.NumberTheory.BSD.C02.Rot.Twist.Deck

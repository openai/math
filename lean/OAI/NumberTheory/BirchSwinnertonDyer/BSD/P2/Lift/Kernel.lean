module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal
open Grid Ops
open BirchSwinnertonDyer.CategoryTheory.Subobject (push pull push_mono push_comp push_sup push_le_iff_le_pull)

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  {X Y : C}
  {d : Type} {P : Presentation d} {D : Finset d}
  {K M : Realization P D X} {N : Realization P D Y}


/-- Short exact sequence of realizations. For the "subrealization" we
use the *same* ambient as in the middle term, not a subobject. -/
structure SES (K M : Realization P D X) (N : Realization P D Y)
    (q : X ⟶ Y) : Prop where
  incl : Intertwines K M (𝟙 X)
  map : Intertwines M N q
  left (B) : K.W B = M.W B ⊓ kernelSubobject q
  right (B) : push q (M.W B) = N.W B


lemma SES.freeze [DecidableEq d] {q : X ⟶ Y} (h : SES K M N q)
    {T : Finset d} (hT : T ⊆ D) (F : Box d) :
    SES (K.freeze hT F) (M.freeze hT F) (N.freeze hT F) q where
  incl := h.incl.freeze ..
  map := h.map.freeze ..
  left _ := h.left _
  right _ := h.right _

/-! ## Boxwise inclusion reflects inside larger boxes -/

/-- Intersect with a fixed M-box B. When we split a K-box into F and G,
with G separated from B and F, we may discard G. -/
private lemma discard (h : ∀ T, K.W T ≤ M.W T) {B A F G : Box d}
    (s : K.W F ⊔ K.W G = K.W A)
    (sep : M.W (B ⊔ F) ⊓ M.W G = ⊥) :
    M.W B ⊓ K.W A ≤ M.W B ⊓ K.W F := by
  rw [← s]
  refine (inf_le_inf le_rfl (sup_le_sup le_rfl (h _))).trans ?_
  exact ((subGauge X).inf_sup_disjoint (M.fin_W _) (M.fin_W _) sep
    (M.W_mono le_sup_left) ((h _).trans (M.W_mono le_sup_right))).le

lemma mixed_inf (h : ∀ T, K.W T ≤ M.W T) (B A : Box d) :
    M.W B ⊓ K.W A ≤ K.W B := by
  classical
  let F (s : Finset d) := Box.mix s (A.clip B) A
  have aux (s : Finset d) (hs : s ⊆ D) : M.W B ⊓ K.W A ≤ M.W B ⊓ K.W (F s) := by
    induction s using Finset.induction_on with
    | empty =>
      have : F ∅ = A := by funext i; simp [F]
      rw [this]
    | @insert i s hi ih =>
      obtain ⟨hD, hs'⟩ := Finset.insert_subset_iff.mp hs
      let A' := (F s).high i (B i).fst
      have : F (insert i s) = A'.low i (B i).snd := by
        funext k
        by_cases e : k = i
        · subst k; simp [F,A',Box.low,Box.high,Box.clip,clipInto,hi]
        · simp [F,A',Box.low,Box.high,Box.mix,e]
      rw [this]
      refine (ih hs').trans (le_trans (b := M.W B ⊓ K.W A') ?_ ?_)
      · refine discard h ((sup_comm ..).trans (K.model.W_low_high hD _ _)) ?_
        rw [inf_comm]
        refine M.W_separate hD ?_
        simp only [A', Pi.sup_apply, NonemptyInterval.fst_sup,
          Box.low, Box.high, Box.put_same]
        exact lePart_snd.trans (le_inf le_rfl gePart_fst)
      · refine discard h (K.model.W_low_high hD _ _) (M.W_separate hD ?_)
        simp only [Pi.sup_apply, NonemptyInterval.snd_sup,
          Box.low, Box.high, Box.put_same]
        exact (sup_le le_rfl lePart_snd).trans gePart_fst
  refine (aux D le_rfl).trans (inf_le_of_right_le (K.W_compare fun i hi => ?_))
  simp only [F, Box.mix_mem hi]
  exact Box.clip_le i


lemma rat_push {A L : Type*} [Ring A] [Lattice L] [OrderBot L]
    (g : Gauge A L) (f : ℚ →+* A) (r : ℚ) {x} (hx : g.fin x) :
    g.push (f r) x ≤ x := by
  have nat (n : ℕ) : g.push (f n) x ≤ x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, map_add, map_one]
      exact (g.push_add ..).trans (sup_le ih (g.push_one _).le)
  have int (n : ℤ) : g.push (f n) x ≤ x := by
    cases n with
    | ofNat n => simpa using nat n
    | negSucc n =>
      rw [show ((Int.negSucc n : ℤ) : ℚ) = -↑(n+1 : ℕ) by simp, map_neg, g.push_neg]
      exact nat _
  have un : IsUnit (f r.den) := IsUnit.map f (isUnit_iff_ne_zero.mpr (by exact_mod_cast r.den_nz))
  have e : g.push (f r.den) x = x := g.eq_of_size (nat _) hx (g.size_push un hx).ge
  calc
    g.push (f r) x = g.push (f r) (g.push (f r.den) x) := by rw [e]
    _ = g.push (f r.num) x := by rw [← g.push_mul, ← map_mul, Rat.mul_den_eq_num]
    _ ≤ x := int _


lemma rsize_kernel (q : X ⟶ Y) {T : Subobject X} (h : esize T ≠ ∞) :
    rsize (T ⊓ kernelSubobject q) + rsize (push q T) = rsize T := by
  rw [rsize, rsize, ← ENNReal.toReal_add (roof_down inf_le_left h) (roof_push q h),
    esize_inf_add_esize_push, rsize]

section Union

variable [SubobjectComplete C] (K)

/-- Union of K-boxes. -/
def flux : Subobject X := ⨆ B, K.W B

private def masked : P.Poly →+* End X :=
  K.eval.comp (P.mask D).toRingHom

private lemma stable (p : P.Poly) :
    push (masked K p) (flux K) ≤ flux K := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [flux, Subobject.push_iSup]
    exact iSup_mono fun B => rat_push (subGauge X) ((masked K).comp MvPolynomial.C) r (K.fin_W B)
  | add _ _ ih jh =>
    rw [map_add]
    exact (Subobject.push_add_le ..).trans (sup_le ih jh)
  | mul_X _ i ih =>
    rw [map_mul, End.mul_def, push_comp]
    refine (push_mono _ ?_).trans ih
    change push (K.eval (P.mask D _)) _ ≤ _
    by_cases h : P.Live D i
    · rw [Presentation.mask_X h, flux, Subobject.push_iSup]
      exact iSup_le fun B => (K.bounds_X h B).trans (le_iSup ..)
    · rw [Presentation.mask_X_dead h, map_zero]
      exact ((subGauge X).push_zero _).trans_le bot_le


private def descended : P.Poly →+* End (flux K).quot where
  toFun p := Subobject.quotMap _ (stable K p)
  map_one' := by
    erw [← cancel_epi (flux K).proj, Subobject.proj_quotMap, map_one]; simp
  map_mul' p q := by
    erw [← cancel_epi (flux K).proj, Subobject.proj_quotMap, map_mul, End.mul_def, End.mul_def]
    simp
  map_zero' := by
    erw [← cancel_epi (flux K).proj, Subobject.proj_quotMap, map_zero, zero_comp, comp_zero]
  map_add' p q := by
    erw [← cancel_epi (flux K).proj, Subobject.proj_quotMap, map_add,
      Preadditive.add_comp, Preadditive.comp_add, Subobject.proj_quotMap, Subobject.proj_quotMap]

private lemma natural (p) :
    (flux K).proj ≫ descended K p = K.eval (P.mask D p) ≫ (flux K).proj :=
  Subobject.proj_quotMap _ (stable K p)


variable {K} [SubobjectUpper C]

lemma inf_flux (h : ∀ T, K.W T ≤ M.W T) (B) :
    M.W B ⊓ flux K = K.W B := by
  refine le_antisymm ?_ (le_inf (h _) (le_iSup K.W B))
  rw [flux, Subobject.inf_iSup_of_directed _ _ K.W_mono.directed_le]
  exact iSup_le (mixed_inf h B)


theorem exists_ses (h : ∀ T, K.W T ≤ M.W T) (e : K.eval = M.eval) :
    ∃ (Y : C) (N : Realization P D Y) (q : X ⟶ Y), SES K M N q := by
  let q := (flux K).proj
  let T (B) := push q (M.W B)
  have fT (B) : esize (T B) ≠ ∞ := roof_push q (M.fin_W B)
  have mT : Monotone T := fun _ _ h => push_mono q (M.W_mono h)
  have ker (B) : M.W B ⊓ kernelSubobject q = K.W B :=
    by rw [Subobject.kernel_proj, inf_flux h]
  have size (B) : rsize (T B) = (M.density - K.density) * B.volOn D := by
    rw [sub_mul, ← M.size_W, ← K.size_W, eq_sub_iff_add_eq, add_comm, ← ker]
    exact rsize_kernel _ (M.fin_W B)
  have nat {l} (hl : P.Live D l) :
      M.eval (MvPolynomial.X l) ≫ q = q ≫ descended K (MvPolynomial.X l) := by
    rw [natural, Presentation.mask_X hl, e]
  let N : Realization P D (flux K).quot := {
    density := M.density - K.density
    W := T
    eval := descended K
    density_nonneg := by
      simpa [size, Box.cube_volOn] using rsize_nonneg (T (Box.cube 1))
    W_compare h := push_mono q (M.W_compare h)
    fin_W := fT
    size_W := size
    W_separate {A B i} hi hab := by
      let G := A ⊔ B
      let F := G.low i (A i).snd
      let H := G.high i (A i).snd

      have s : T F ⊔ T H = T G := (push_sup ..).symm.trans
        (congrArg (push q) (M.model.W_low_high hi G (A i).snd))
      have d : T F ⊓ T H = ⊥ := by
        have r := rsize_modular (fT F) (fT H)
        rw [s, size, size, size, ← mul_add, Box.volOn_parts hi] at r
        exact (eq_of_rsize bot_le (roof_down inf_le_left (fT F)) (by
          rw [rsize_bot]
          exact (add_eq_right.mp r).le)).symm
      apply bot_unique
      refine (inf_le_inf (mT ?_) (mT ?_)).trans d.le
      · exact (Box.low_self le_rfl).symm.trans_le (Box.low_mono le_sup_left)
      · exact (Box.high_self hab).symm.trans_le (Box.high_mono le_sup_right)
    eval_rel h := by
      apply (cancel_epi q).mp
      erw [natural, Presentation.mask_rel h, K.eval_rel h, zero_comp, comp_zero]
    bounds_X hl B := by
      dsimp only [T]
      rw [← push_comp, ← nat hl, push_comp]
      exact push_mono _ (M.bounds_X hl B) }
  exact ⟨_, N, q, ⟨fun B => by rw [Subobject.push_id]; exact h B,
      fun _ => by rw [e, Category.comp_id, Category.id_comp]⟩,
    ⟨fun _ => le_rfl, fun h => nat h⟩, fun B => (ker B).symm, fun _ => rfl⟩

end Union


/-- Ingredients for an included subrealization, before knowing its density. -/
structure Slice (M : Realization P D X) where
  S : Box d → Subobject X
  le (B) : S B ≤ M.W B
  compare {A B} : (∀ i ∈ D, A i ≤ B i) → S A ≤ S B
  shift {l} : P.Live D l → ∀ B,
    push (M.eval (MvPolynomial.X l)) (S B) ≤ S (B + P.shift l)
  split (B : Box d) {i} : i ∈ D → ∀ {s t : NonemptyInterval ℝ}, s.snd = t.fst →
    S (B.put i (s ⊔ t)) = S (B.put i s) ⊔ S (B.put i t)

namespace Slice

variable (Z : Slice M)

lemma fin (B) : esize (Z.S B) ≠ ∞ := roof_down (Z.le B) (M.fin_W B)

lemma separate {A B i} (hi : i ∈ D) (h : (A i).snd ≤ (B i).fst) :
    Z.S A ⊓ Z.S B = ⊥ :=
  bot_unique ((inf_le_inf (Z.le _) (Z.le _)).trans (M.W_separate hi h).le)

lemma volume (p : Points P) (B) :
    rsize (Z.S B) = rsize (Z.S (Box.cube 1)) * B.volOn D := by
  refine Box.mass_eq D (fun B => rsize (Z.S B)) ?_ (fun _ => rsize_nonneg _) ?_ ?_ B
  · intro A B h
    exact congrArg _ (le_antisymm (Z.compare fun i hi => (h i hi).le)
      (Z.compare fun i hi => (h i hi).ge))

  · intro A i hi a
    have aux (B b) :
        rsize (Z.S B) ≤ rsize (Z.S (B + Box.only i (NonemptyInterval.pure b))) := by
      rw [← p.shift_point]
      refine le_trans ?_ (rsize_mono (Z.shift (p.live_point hi b) B) (Z.fin _))
      exact ((subGauge X).size_push (p.isUnit_point M.model hi b) (Z.fin B)).ge
    refine le_antisymm ?_ (aux _ _)
    refine (aux _ (-a)).trans ?_
    have : NonemptyInterval.pure a + NonemptyInterval.pure (-a) = 0 := by ext <;> simp
    rw [add_assoc, Box.only_add_only, this, Box.only_zero, add_zero]
  · intro B i hi s t h
    rw [Z.split B hi h]
    exact (subGauge X).size_disjoint (Z.fin _) (Z.fin _)
      (Z.separate hi (by simpa using h.le))

def realize (p : Points P) : Realization P D X where
  density := rsize (Z.S (Box.cube 1))
  W := Z.S
  eval := M.eval
  density_nonneg := rsize_nonneg _
  W_compare := Z.compare
  fin_W := Z.fin
  size_W := Z.volume p
  W_separate := Z.separate
  eval_rel := M.eval_rel
  bounds_X := Z.shift

end Slice


/-! ## Local labels -/

variable (C) in
abbrev Rule (P : Presentation d) (D : Finset d) :=
  ∀ ⦃X : C⦄, Realization P D X → Subobject X

structure Profile (top : Box d) (x : ℝ) (F : Rule C P D) : Prop where
  le {X : C} (M : Realization P D X) : F M ≤ M.W top
  push_le {X Y : C} {M : Realization P D X} {N : Realization P D Y} {f : X ⟶ Y} :
    Intertwines M N f → push f (F M) ≤ F N
  mass {X : C} (M : Realization P D X) :
    rsize (F M) = rsize (M.W top) * x

structure Good (top : Box d) (x : ℝ) (F : Rule C P D) : Prop extends Profile top x F where
  reflect {X Y : C} {K M : Realization P D X} {N : Realization P D Y} {q : X ⟶ Y} :
    SES K M N q → F M ⊓ kernelSubobject q ≤ F K

def Weight (top : Box d) (x : ℝ) (F : Rule C P D) :=
  ∀ ⦃X : C⦄ (M : Realization P D X), rsize (F M) = rsize (M.W top) * x

variable {top : Box d} {x y : ℝ} {F G : Rule C P D} {q : X ⟶ Y}


lemma SES.add (s : SES K M N q) (B) :
    rsize (K.W B) + rsize (N.W B) = rsize (M.W B) := by
  rw [s.left, ← s.right, rsize_kernel _ (M.fin_W _)]

namespace Profile
variable (h : Profile top x F)
include h

lemma weight : Weight top x F := fun _ M => h.mass M

lemma fin (M : Realization P D X) : esize (F M) ≠ ∞ :=
  roof_down (h.le M) (M.fin_W _)

lemma left (s : SES K M N q) : F K ≤ F M ⊓ kernelSubobject q := by
  refine le_inf (by simpa using h.push_le s.incl) ((h.le _).trans ?_)
  rw [s.left]
  exact inf_le_right

lemma iff (s : SES K M N q) :
    F M ⊓ kernelSubobject q ≤ F K ↔ push q (F M) = F N := by
  have e : rsize (F M ⊓ kernelSubobject q) + rsize (push q (F M)) =
      rsize (F K) + rsize (F N) := by
    rw [rsize_kernel _ (h.fin _), h.mass, h.mass, h.mass, ← add_mul, s.add]
  constructor
  · intro hle
    rw [le_antisymm hle (h.left s)] at e
    exact eq_of_rsize (h.push_le s.map) (h.fin _) (add_left_cancel e).ge
  · intro eq
    rw [eq] at e
    exact (eq_of_rsize (h.left s) (roof_down inf_le_left (h.fin _)) (add_right_cancel e).le).ge

end Profile

namespace Good

lemma push_eq (h : Good top x F) (s : SES K M N q) :
    push q (F M) = F N :=
  (h.iff s).mp (h.reflect s)


lemma inf (f : Good top x F) (g : Good top y G)
    {z} (w : Weight top z (fun ⦃_⦄ M => F M ⊓ G M)) :
    Good top z (fun ⦃_⦄ M => F M ⊓ G M) where
  le _ := inf_le_of_left_le (f.le _)
  push_le h := le_inf ((push_mono _ inf_le_left).trans (f.push_le h))
    ((push_mono _ inf_le_right).trans (g.push_le h))
  mass M := w M
  reflect h := le_inf ((inf_le_inf inf_le_left le_rfl).trans (f.reflect h))
    ((inf_le_inf inf_le_right le_rfl).trans (g.reflect h))

lemma sup (f : Good top x F) (g : Good top y G)
    {z} (w : Weight top z (fun ⦃_⦄ M => F M ⊔ G M)) :
    Good top z (fun ⦃_⦄ M => F M ⊔ G M) := by
  have p : Profile top z (fun ⦃_⦄ M => F M ⊔ G M) := {
    le _ := sup_le (f.le _) (g.le _)
    push_le h := (push_sup ..).trans_le (sup_le_sup (f.push_le h) (g.push_le h))
    mass M := w M }
  exact ⟨p, fun s => (p.iff s).mpr ((push_sup ..).trans
    (congrArg₂ _ (f.push_eq s) (g.push_eq s)))⟩

lemma sup_of_inf (f : Good top x F) (g : Good top y G)
    {z} (w : Weight top z (fun ⦃_⦄ M => F M ⊓ G M)) :
    Good top (x+y-z) (fun ⦃_⦄ M => F M ⊔ G M) := by
  apply f.sup g
  intro X M
  rw [mul_sub, eq_sub_iff_add_eq', mul_add, ← w M, ← f.mass, ← g.mass]
  exact rsize_modular (f.fin _) (g.fin _)


lemma bot : Good top 0 (fun ⦃_⦄ _ => ⊥ : Rule C P D) where
  le _ := bot_le
  push_le _ := (Subobject.push_bot _).le
  mass _ := by rw [mul_zero, rsize_bot]
  reflect _ := inf_le_left

lemma extend [DecidableEq d] (f : Good top x F) {D' : Finset d} (h : D ⊆ D') :
    Good top x (fun ⦃_⦄ M => F (M.freeze h top) : Rule C P D') where
  le M := (f.le _).trans (by rw [Realization.freeze_W, Box.mix_self])
  push_le e := f.push_le (e.freeze ..)
  mass M := by rw [f.mass, Realization.freeze_W, Box.mix_self]
  reflect s := f.reflect (s.freeze ..)

theorem slice [SubobjectComplete C] [SubobjectUpper C] (f : Good top x F)
    (p : Points P) (Z : Slice M) :
    rsize (F M ⊓ Z.S top) = rsize (Z.S top) * x := by
  let K := Z.realize p
  obtain ⟨Y, N, q, s⟩ := exists_ses (K := K) (M := M) Z.le rfl
  change rsize (F M ⊓ K.W top) = rsize (K.W top) * x
  rw [← f.mass, s.left, ← inf_assoc, inf_eq_left.mpr (f.le _),
    le_antisymm (f.reflect s) (f.left s)]

end Good

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift

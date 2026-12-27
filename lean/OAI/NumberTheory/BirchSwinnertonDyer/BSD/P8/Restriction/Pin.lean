module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.FiniteBlocks

/-!
# Literal restriction in the all-levels model

Data for restricting to the fixed lanes, using an auxiliary gauge t
where the static fixed-locus test 1−b can be emitted with the gauge s
as source. Also supply the ambient recurrence at s and t, and
its masked recurrence at s. This file defines the fixed lane
model `small` and compares it to the masked one via a run-up,
hence homotopy equivalence in any additive reading. This part
is purely manipulation of emissions; there is also a determinant
comparison under nuclearity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P8.Restriction
open Depth P3 P3.Vol P3.Paired P4.Spec.SD

variable {P : Probe} [P.Saturated]

structure Pin where
  Q : Pair (EntCat (Ban ℂ P)) ℤ
  b : Q ⟶ Q
  idem : b ≫ b = b
  still : ∀ n, (EntCat.static _).map ((EntCat.head _).map (b.f n)) = b.f n
  s : ∀ n, Radius (Q.R n)
  t : ∀ n, Radius (Q.R n)
  le : ∀ n, s n ≤ t n
  paper : ∀ n, stage (Q.R n) ⟶ stage (Q.R n)
  paper_spec : ∀ n, Play (𝟙 _ - b.f n) (s n) (t n) (paper n)
  ambient : Blocks (fun n => stage (Q.R n))
  covered : Blocks (fun n => stage (Q.R n))
  higher : Blocks (fun n => stage (Q.R n))
  ambient_diff : IsDiff ambient
  covered_diff : IsDiff covered
  ambient_spec : ∀ u n, Play (Q.blocks.get u n) (s n) (s _) (ambient.get u n)
  covered_spec : ∀ u n, Play ((Q.mask b idem).blocks.get u n) (s n) (s _) (covered.get u n)
  higher_spec : ∀ u n, Play (Q.blocks.get u n) (t n) (t _) (higher.get u n)

namespace Pin

variable (l : Pin (P := P))

abbrev M := l.Q.mask l.b l.idem
abbrev X (n : ℤ) := stage (l.Q.R n)
abbrev full : Pair (Entire (Ban ℂ P)) ℤ := ⟨_, l.ambient, l.ambient_diff⟩
abbrev masked : Pair (Entire (Ban ℂ P)) ℤ := ⟨_, l.covered, l.covered_diff⟩

/-- Fixed subspace (kernel at constant coefficient). -/
def fix (n : ℤ) : (l.X n).base.Space := Ban.ker ((l.paper n).series 0)

abbrev J (n : ℤ) := Entire.of (l.fix n).obj

/-- Lane inclusion. -/
def incl (n : ℤ) : l.J n ⟶ l.X n :=
  Entire.const (Tame.of_ocost_zero (l.fix n).ocost_ι)

theorem incl_series (n : ℤ) : (l.incl n).series = Formal.const (l.fix n).ι := rfl

theorem incl_eval (n : ℤ) (z : ℂ) : (Entire.eval z).map (l.incl n) = (l.fix n).ι :=
  Entire.eval_const z _

-- Uniqueness of the emitted coefficients gives zero in each positive degree.
lemma paper_static (n : ℤ) :
    (l.paper n).series = Formal.const ((l.paper n).series 0) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [Formal.const_apply_succ]
    refine ((l.paper_spec n).emits.coeff (i+1)).unique_of_eq Emits.zero ?_
    rw [← l.still n]
    have h : 𝟙 (l.Q.R n) = (EntCat.static _).map
        (𝟙 ((EntCat.head _).obj (l.Q.R n))) := by rw [CategoryTheory.Functor.map_id]
    erw [h, ← Functor.map_sub]
    rfl

instance (n : ℤ) : Mono (l.incl n) := by
  constructor
  intro Z f g h
  apply Entire.ext
  have he := congrArg Entire.Hom.series h
  rw [Entire.comp_series, Entire.comp_series, incl_series] at he
  funext i
  rw [← cancel_mono (l.fix n).ι, ← Formal.comp_const_apply, ← Formal.comp_const_apply, he]

lemma killed (n : ℤ) : l.incl n ≫ l.paper n = 0 := by
  apply Entire.ext
  rw [Entire.comp_series, incl_series, paper_static, ← Formal.const_comp,
    show (l.fix n).ι ≫ _ = 0 from Ban.ker_ι_comp _, Formal.const_zero, Entire.zero_series]

lemma lifts {n : ℤ} {Z} (w : Z ⟶ l.X n) (h : w ≫ l.paper n = 0) :
    ∃ k : Z ⟶ l.J n, k ≫ l.incl n = w := by
  have hc (i) : w.series i ≫ (l.paper n).series 0 = 0 := by
    rw [← Formal.comp_const_apply, ← paper_static, ← Entire.comp_series, h]
    rfl
  refine ⟨⟨fun i => Ban.kerLift _ _ (hc i), fun c =>
    (w.isEntire c).of_ocost_le (fun i t => (Ban.ocost_kerLift _ _ _ _).le)⟩, ?_⟩
  apply Entire.ext
  funext i
  rw [Entire.comp_series, incl_series, Formal.comp_const_apply]
  exact Ban.kerLift_ι _ _ (hc i)

variable (u : Tag) (n : ℤ)

/-- Masked perturbation block. -/
abbrev W : l.X n ⟶ l.X (u.dst n) :=
  (l.masked.blocks - .basic _).get u n

private lemma basic (r : ∀ i, Radius (l.Q.R i)) :
    Play ((Blocks.basic l.Q.R).get u n) (r n) (r _) ((Blocks.basic l.X).get u n) := by
  cases u
  · exact Play.zero
  · exact Play.zero
  · exact Play.zero
  · exact Play.id

private lemma covered_sub :
    Play ((l.M.blocks - .basic _).get u n) (l.s n) (l.s _) (l.W u n) := by
  rw [W, Blocks.sub_get, Blocks.sub_get]
  exact (l.covered_spec u n).sub (l.basic u n l.s)

lemma lifts_W : ∃ k : l.X n ⟶ l.J (u.dst n), k ≫ l.incl (u.dst n) = l.W u n := by
  apply l.lifts
  refine ((l.covered_sub u n).comp (l.paper_spec _)).eq Play.zero ?_
  dsimp only [M]
  rw [Pair.mask_sub_get]
  have h := (l.b.comm.sub_blocks (Blocks.basic_inter _)).get u n
  erw [h, Category.assoc, Preadditive.comp_sub, Category.comp_id, l.Q.idem_f _ l.idem,
    sub_self, comp_zero]

/-- The lift of the perturbation to the fixed subspace. -/
def K := (l.lifts_W u n).choose

lemma K_incl : l.K u n ≫ l.incl (u.dst n) = l.W u n :=
  (l.lifts_W u n).choose_spec

lemma agree :
    l.incl n ≫ (l.full.blocks - .basic _).get u n =
      l.incl n ≫ l.W u n := by
  let i := u.dst n
  let r := widen _ (l.le i)
  let p := (l.higher - Blocks.basic _).get u n
  have hr : Play (𝟙 _) (l.s i) (l.t i) r := emits_widen _
  have ha : Play ((l.Q.blocks - .basic _).get u n) (l.s n) (l.s i)
      ((l.full.blocks - .basic _).get u n) := by
    rw [Blocks.sub_get, Blocks.sub_get]
    exact (l.ambient_spec u n).sub (l.basic u n l.s)
  have hp : Play ((l.Q.blocks - .basic _).get u n) (l.t n) (l.t i) p := by
    rw [Blocks.sub_get, show p = _ from Blocks.sub_get ..]
    exact (l.higher_spec u n).sub (l.basic u n l.t)
  have h : ((l.full.blocks - .basic _).get u n - l.W u n) ≫ r =
      l.paper n ≫ p := by
    refine ((ha.sub (l.covered_sub u n)).comp hr).eq ((l.paper_spec n).comp hp) ?_
    dsimp only [M]
    rw [Pair.mask_sub_get, Category.comp_id, Preadditive.sub_comp, Category.id_comp]
  rw [← sub_eq_zero, ← Preadditive.comp_sub, ← cancel_mono r, Category.assoc,
    h, ← Category.assoc, killed, zero_comp, zero_comp]

def smallBlocks : Blocks l.J :=
  Blocks.of (fun t i => l.incl i ≫ l.K t i) + .basic _

lemma small_delta :
    (l.smallBlocks - .basic _).get u n = l.incl n ≫ l.K u n := by
  rw [smallBlocks, add_sub_cancel_right, Blocks.of_apply]

lemma smallBlocks_inter : Paired.Inter l.smallBlocks l.full.blocks l.incl := by
  suffices h : Paired.Inter (l.smallBlocks - .basic _) (l.full.blocks - .basic _) l.incl from by
    simpa using h.add_blocks (Blocks.basic_inter (S := l.full.R) _)
  apply Paired.Inter.of_get
  intro t i
  rw [small_delta, Category.assoc, K_incl, agree]

/-- Restricted recurrence on the fixed lanes. -/
abbrev small : Pair (Entire (Ban ℂ P)) ℤ :=
  ⟨_, _, l.full.isDiff.of_mono l.smallBlocks_inter⟩

lemma inter : Paired.Inter l.small.blocks l.full.blocks l.incl :=
  l.smallBlocks_inter

lemma unique {x : Blocks l.J} (h : Paired.Inter x l.full.blocks l.incl) :
    x = l.small.blocks := by
  apply Blocks.get_ext
  intro t i
  rw [← cancel_mono (l.incl (t.dst i)), ← h.get, ← l.inter.get]

theorem inter_mask : Paired.Inter l.small.blocks l.masked.blocks l.incl := by
  suffices h : Paired.Inter (l.small.blocks - .basic _) (l.masked.blocks - .basic _) l.incl from by
    simpa using h.add_blocks (Blocks.basic_inter (S := l.masked.R) (R := l.small.R) _)
  apply Paired.Inter.of_get
  intro u n
  exact (l.agree u n).symm.trans ((l.inter.sub_blocks (Blocks.basic_inter _)).get u n)


abbrev inclusion : l.small ⟶ l.masked := ⟨l.incl,l.inter_mask⟩

/-- Comparison on a pivot by rotation: a smoothing run-up
of length one. -/
lemma runup :
    Nonempty (Runup (l.small.blocks.p n) (l.masked.blocks.p n) (l.incl n)) := by
  let k : l.X n ⟶ l.J n := l.K .p n
  have L : l.incl n ≫ (-k) = 𝟙 _ - l.small.blocks.p n := by
    rw [Preadditive.comp_neg, ← neg_sub]
    exact congrArg Neg.neg (l.small_delta .p n).symm
  have R : (-k) ≫ l.incl n = 𝟙 _ - l.masked.blocks.p n := by
    rw [Preadditive.neg_comp, ← neg_sub]
    exact congrArg Neg.neg (l.K_incl .p n)
  exact ⟨{
    comm := (l.inter_mask.p n).symm
    j := 𝟙 _
    k := 𝟙 _
    slide := by simp
    head := -k
    echo := -k
    head_left := by rwa [Category.comp_id]
    head_right := by rwa [Category.comp_id]
    echo_left := by rwa [Category.id_comp]
    echo_right := by rwa [Category.id_comp]
  }⟩

end Pin

section Rotation
open P3.Det
variable {A B : Ban ℂ P}

-- Dual of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.D_column`.
private lemma D_row {p : A ⟶ B} {q : B ⟶ A}
    (e : q ≫ p = 𝟙 _) (hp : ocost p 0 = 0) (hq : ocost q 0 = 0)
    {k : A ⟶ B} (hk : Nuclear k) :
    D (𝟙 _ + k ≫ q) = D (𝟙 _ + q ≫ k) := by
  let a := p ≫ q ≫ k ≫ q
  let b := k ≫ q - a
  have ha : Nuclear a := ((hk.comp _).precomp _).precomp _
  have hb : Nuclear b := (hk.comp _).sub ha
  have hz : q ≫ b = 0 := by simp [b,a, reassoc_of% e]
  have hab : a ≫ b = 0 := by simp [a,hz]
  have hsq : b ≫ b = 0 := by
    change (k ≫ q - a) ≫ b = 0
    simp [hz,hab]
  have hd := D_id_add_of_sq_zero _ hsq
  have hi := (D_ne_bot_iff (𝟙 _ + b)).mp (by rw [hd]; simp)
  have hf : 𝟙 _ + k ≫ q = (𝟙 _ + a) ≫ (𝟙 _ + b) := by
    simp [hab]
    simp [b]
  rw [hf, D_comp_right ((pivot_id_add _).mpr ha) ((pivot_id_add _).mpr hb),
    hd, add_zero, ← D_extend e hp hq (𝟙 _ + q ≫ k), add_sub_cancel_left, Category.assoc q]

open P3.Vol.Ban

private lemma sylvester {e : A ⟶ B} (he : ocost e 0 = 0)
    {k : B ⟶ A} (hk : Nuclear k) :
    D (𝟙 _ + e ≫ k) = D (𝟙 _ + k ≫ e) := by
  have hr := D_row (lift_fst (𝟙 _) e) ocost_fst (ocost_lift_eq_zero.mpr
    ⟨ocost_id _ le_rfl,he⟩) (hk.precomp (snd A B))
  have hc := D_column (inr_snd (X := A) (Y := B)) ocost_snd ocost_inr
    (hk.comp (lift (𝟙 _) e))
  rw [Category.assoc, ← Category.assoc (lift ..), lift_snd] at hr
  rw [Category.assoc, lift_snd] at hc
  exact hr.symm.trans hc

end Rotation


namespace Pin
open P3.Det P3.Jensen

variable (l : Pin (P := P))

theorem determinant (n : ℤ) (z : ℂ)
    (h : Pivot ((Entire.eval z).map (l.covered.p n))) :
    Pivot ((Entire.eval z).map (l.small.blocks.p n)) ∧
      ld (l.small.blocks.p n) z = ld (l.covered.p n) z := by
  let k : l.X n ⟶ l.J n := l.K .p n
  have hs : l.small.blocks.p n = 𝟙 _ + l.incl n ≫ k := by
    rw [← sub_eq_iff_eq_add']
    exact l.small_delta .p n
  have hm : l.covered.p n = 𝟙 _ + k ≫ l.incl n := by
    rw [← sub_eq_iff_eq_add']
    exact (l.K_incl .p n).symm
  rw [hm, Functor.map_add, CategoryTheory.Functor.map_id, pivot_id_add, Functor.map_comp,
    incl_eval] at h
  have hk : Nuclear ((Entire.eval z).map k) := by
    obtain ⟨q,hq⟩ := h
    refine ⟨q, fun t ht => ?_⟩
    rw [← (l.fix n).ocost_comp_ι]
    exact hq t ht
  constructor
  · rw [hs, Functor.map_add, CategoryTheory.Functor.map_id, pivot_id_add, Functor.map_comp]
    exact hk.precomp _
  rw [ld, ld, hs, hm, Functor.map_add, Functor.map_add, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Functor.map_comp, Functor.map_comp, incl_eval]
  exact sylvester (l.fix n).ocost_ι hk

section
variable {n m : ℤ} {f : l.J n ⟶ l.J m} {g : l.X n ⟶ l.X m}

-- Apply to the individual blocks via `inter` or `inter_mask`,
-- and to the perturbations by subtracting the basic blocks.

lemma cost_coeff (h : l.incl n ≫ g = f ≫ l.incl m) (j : ℕ) (t : ℝ) :
    ocost (f.series j) t ≤ ocost (g.series j) t := by
  rw [← (l.fix m).ocost_comp_ι, ← Formal.comp_const_apply, ← incl_series,
    ← Entire.comp_series, ← h, Entire.comp_series, incl_series, Formal.const_comp_apply]
  exact (l.fix n).ocost_ι_comp _ _

lemma cost_eval (h : l.incl n ≫ g = f ≫ l.incl m) (z : ℂ) (t : ℝ) :
    ocost ((Entire.eval z).map f) t ≤ ocost ((Entire.eval z).map g) t := by
  rw [← (l.fix m).ocost_comp_ι, ← l.incl_eval m z, ← Functor.map_comp, ← h,
    Functor.map_comp, incl_eval]
  exact (l.fix n).ocost_ι_comp _ _

end

end Pin
end BSD.P8.Restriction

end OAI.NumberTheory.BirchSwinnertonDyer

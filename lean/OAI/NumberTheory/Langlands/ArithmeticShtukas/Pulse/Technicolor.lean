module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Patent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Premiere
import OAI.NumberTheory.Langlands.Digit.DAExact
import OAI.NumberTheory.Langlands.EN.Erase
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Merge
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cofinal
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad

/-!
# Stereoscopy

For `pulse:short` (Paper 5). `rush`, like `film` but for more general
bases: after local block augmentation by the auxiliary coordinates
of `Patent`, get exact prints in an enlarged period with an independent
auxiliary watcher. At each of our two sites, in the local model, this
tensor-products the print we want and some auxiliary answer. By
recognition already tensor in the generic model. Extract by erasure,
then `premiere` to get tracking on a fixed message simultaneously
for all sites.

## Direct sums on periods
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

open Matrix LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {p : ℕ} [Fact p.Prime] (g : GL ι ℚ_[p]) (h : GL κ ℚ_[p])
  (b : GL ι ℚ_[p]) (c : GL κ ℚ_[p]) (Λ : Period ι) (Λ' : Period κ)

section
variable {R : Type} [Semiring R] (x : GL ι R) (y : GL κ R)

lemma val : (blockGL x y).val = fromBlocks x.val 0 0 y.val := rfl

lemma inv : (blockGL x y)⁻¹ = blockGL x⁻¹ y⁻¹ := rfl

lemma one : blockGL (1 : GL ι R) (1 : GL κ R) = 1 :=
  Units.ext fromBlocks_one

lemma mul (X : GL ι R) (Y : GL κ R) :
    blockGL x y * blockGL X Y = blockGL (x * X) (y * Y) := by
  apply Units.ext
  simp [val, fromBlocks_multiply]

lemma mv (z) : (blockGL x y).val *ᵥ z =
    Sum.elim (x.val *ᵥ z ∘ Sum.inl) (y.val *ᵥ z ∘ Sum.inr) := by
  simp [val, fromBlocks_mulVec]

end

lemma mem {g : GL ι ℚ_[p]} {h : GL κ ℚ_[p]} {x : ι ⊕ κ → ℚ_[p]} :
    x ∈ lat (blockGL g h) ↔ x ∘ Sum.inl ∈ lat g ∧ x ∘ Sum.inr ∈ lat h := by
  simp only [mem_lat, lin_symm, lin_apply, inv, mv, pi_norm_le_iff_of_nonneg zero_le_one,
    Sum.forall, Sum.elim_inl, Sum.elim_inr]

def splitLat : lat (blockGL g h) ≃ₗ[ℤ_[p]] lat g × lat h where
  toFun x := (⟨_, (mem.mp x.property).1⟩, ⟨_, (mem.mp x.property).2⟩)
  invFun z := ⟨Sum.elim z.1.val z.2.val, mem.mpr ⟨z.1.property, z.2.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (funext (by rintro (_|_) <;> rfl))
  right_inv _ := rfl

def process : lat (blockGL g h) →ₗ[ℤ_[p]] Rel g b × Rel h c :=
  ((digit g b).prodMap (digit h c)).comp (splitLat g h).toLinearMap

lemma onto : Function.Surjective (process g h b c) := by
  rintro ⟨x, y⟩
  obtain ⟨x, rfl⟩ := digit_surjective x
  obtain ⟨y, rfl⟩ := digit_surjective y
  exact ⟨(splitLat g h).symm (x, y), rfl⟩

lemma ker :
    (lat (blockGL b c)).comap (lat (blockGL g h)).subtype = (process g h b c).ker := by
  ext x
  rw [Submodule.mem_comap, mem, LinearMap.mem_ker, Prod.ext_iff]
  change _ ↔ digit g b _ = 0 ∧ digit h c _ = 0
  rw [digit_eq_zero, digit_eq_zero]
  rfl

def splitRel : Rel (blockGL g h) (blockGL b c) ≃+ Rel g b × Rel h c :=
  ((Submodule.quotEquivOfEq _ _ (ker g h b c)).trans
    ((process g h b c).quotKerEquivOfSurjective (onto g h b c))).toAddEquiv

lemma rel_digit (x : lat (blockGL g h)) :
    splitRel g h b c (digit _ _ x) =
      (digit g b (splitLat g h x).1, digit h c (splitLat g h x).2) :=
  rfl

variable {g h b c}

lemma lat_mono (X : lat g ≤ lat b) (Y : lat h ≤ lat c) :
    lat (blockGL g h) ≤ lat (blockGL b c) := by
  intro x
  rw [mem, mem]
  exact fun z => ⟨X z.1, Y z.2⟩

lemma lat_one (X : lat g = lat 1) (Y : lat h = lat 1) : lat (blockGL g h) = lat 1 := by
  rw [← one]
  exact le_antisymm (lat_mono X.le Y.le) (lat_mono X.ge Y.ge)

def period : Period (ι ⊕ κ) where
  real := blockGL Λ.real Λ'.real
  fin p _ := blockGL (Λ.fin p) (Λ'.fin p)
  restricted := by
    filter_upwards [Λ.restricted, Λ'.restricted] with p x y _
    exact lat_one x y

lemma mem_rat {x : ι ⊕ κ → ℚ} :
    x ∈ (period Λ Λ').rat ↔ x ∘ Sum.inl ∈ Λ.rat ∧ x ∘ Sum.inr ∈ Λ'.rat := by
  exact ⟨fun h => ⟨fun p _ => (mem.mp (h p)).1, fun p _ => (mem.mp (h p)).2⟩,
    fun h p _ => mem.mpr ⟨h.1 p, h.2 p⟩⟩

def splitRat : (period Λ Λ').rat ≃+ Λ.rat × Λ'.rat where
  toFun x := (⟨_, ((mem_rat Λ Λ').mp x.property).1⟩, ⟨_, ((mem_rat Λ Λ').mp x.property).2⟩)
  invFun z :=
    ⟨Sum.elim z.1.val z.2.val, (mem_rat Λ Λ').mpr ⟨z.1.property, z.2.property⟩⟩
  map_add' _ _ := rfl
  left_inv _ := Subtype.ext (funext (by rintro (_|_) <;> rfl))
  right_inv _ := rfl

lemma cofinal (g : GL ι ℚ_[p]) (h : GL κ ℚ_[p]) (d : GL (ι ⊕ κ) ℚ_[p]) :
    ∃ b c, lat b ≤ lat g ∧ lat c ≤ lat h ∧ lat (blockGL b c) ≤ lat d := by
  have u : uniform p (ι ⊕ κ) = blockGL (uniform p ι) (uniform p κ) := by
    apply Units.ext
    rw [val, uniform_val, uniform_val, uniform_val]
    ext (_|_) (_|_) <;> simp [Matrix.natCast_apply]
  have pow (n : ℕ) : uniform p (ι ⊕ κ) ^ n =
      blockGL (uniform p ι ^ n) (uniform p κ ^ n) := by
    induction n with
    | zero => simp [one]
    | succ _ ih => rw [pow_succ, ih, u, mul, pow_succ, pow_succ]
  obtain ⟨n, k⟩ := (eventually_lat_uniform_pow (blockGL g h) d).exists
  rw [pow, mul] at k
  exact ⟨_, _, lat_uniform_pow g n, lat_uniform_pow h n, k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

/-!
## Stereoscopy: local frames and digit paths
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

open Matrix LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {p : ℕ} [Fact p.Prime] (g : GL ι ℚ_[p]) (h : GL κ ℚ_[p])
  (b : GL ι ℚ_[p]) (c : GL κ ℚ_[p])

open Fr Digit

lemma rat_block :
    Fr.rat (blockGL g h) = blockGL (Fr.rat g) (Fr.rat h) := by
  apply Units.ext
  change (blockGL g h).val.map (algebraMap _ _) = _
  rw [val, val]
  ext (_|_) (_|_)
  · rfl
  · exact map_zero (algebraMap ℚ_[p] (FrameC p))
  · exact map_zero (algebraMap ℚ_[p] (FrameC p))
  · rfl

lemma sub {x X : Fr p ι} {y Y : Fr p κ} {d : ℝ} (hx : SubAt d x X) (hy : SubAt d y Y) :
    SubAt d (blockGL x y) (blockGL X Y) := by
  rw [SubAt, inv, mul, val]
  rintro (_|_) (_|_)
  · exact hx _ _
  · exact isInt_zero
  · exact isInt_zero
  · exact hy _ _

lemma col_val (i : ι) (j : ι) : (ratCol g i).val j = g.val j i := by
  simp [ratCol, lin_apply]

lemma col_l (i : ι) : splitLat g h (ratCol _ (.inl i)) = (ratCol g i, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;> funext j
  · exact (col_val (blockGL g h) (.inl i) (.inl j)).trans (col_val g i j).symm
  · exact col_val (blockGL g h) (.inl i) (.inr j)

lemma col_r (i : κ) : splitLat g h (ratCol _ (.inr i)) = (0, ratCol h i) := by
  apply Prod.ext <;> apply Subtype.ext <;> funext j
  · exact col_val (blockGL g h) (.inr i) (.inl j)
  · exact (col_val (blockGL g h) (.inr i) (.inr j)).trans (col_val h i j).symm

lemma expansion {D : Type} [AddCommGroup D] (f : Rel g b →+ D) (a) :
    DA.loc p f (dp g b a) =
      ∑ i, a i • inc p _ (DA.ι p (f (digit g b (ratCol g i)))) := by
  rw [dp, LinearMap.comp_apply, DA.loc_inc, present, Module.Basis.constr_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp

lemma split_dp (a) :
    DA.loc p (splitRel g h b c).toAddMonoidHom (dp _ _ a) =
      DA.loc p (AddMonoidHom.inl (Period.Rel g b) (Period.Rel h c)) (dp g b (a ∘ Sum.inl)) +
        DA.loc p (AddMonoidHom.inr (Period.Rel g b) (Period.Rel h c)) (dp h c (a ∘ Sum.inr)) := by
  simp only [expansion, Fintype.sum_sum_type]
  simp [rel_digit, col_l, col_r, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]

variable (x : Fr p ι) (y : Fr p κ) (d : ℝ)

lemma cols_block (a) :
    cols (blockGL x y).val a =
      Sum.elim (cols x.val (a ∘ Sum.inl)) (cols y.val (a ∘ Sum.inr)) := by
  rw [cols_apply, cols_apply, cols_apply, mv]
  rfl

lemma mem_cols (a) :
    cols (Fr.rat (blockGL g h)).val a ∈ span d (blockGL x y) ↔
      cols (Fr.rat g).val (a ∘ Sum.inl) ∈ span d x ∧
      cols (Fr.rat h).val (a ∘ Sum.inr) ∈ span d y := by
  rw [mem_span, mem_span, mem_span, rat_block, cols_block, inv, mv, Sum.forall]
  rfl

variable {X : ℝ → Fr p ι} {Y : ℝ → Fr p κ} {Z : ℝ → Fr p (ι ⊕ κ)}

def Superimposed (X : ℝ → Fr p ι) (Y : ℝ → Fr p κ) (Z : ℝ → Fr p (ι ⊕ κ)) : Prop :=
  ∀ u d, SubAt d (Z u) (blockGL (X u) (Y u)) ∧ SubAt d (blockGL (X u) (Y u)) (Z u)

lemma Superimposed.split (s : Superimposed X Y Z) (t : ℝ) :
    project (splitRel g h b c).toAddMonoidHom (path _ _ Z t) =
      direct (path g b X t) (path h c Y t) := by
  funext u
  let d := t * Real.exp (-u)
  have e := le_antisymm (s u d).1.span (s u d).2.span
  unfold direct project path raw
  rw [e]
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, m, rfl⟩, rfl⟩
    obtain ⟨l, r⟩ := (mem_cols ..).mp m
    apply Submodule.mem_sup.mpr
    exact ⟨_, ⟨_, ⟨_, l, rfl⟩, rfl⟩, _, ⟨_, ⟨_, r, rfl⟩, rfl⟩, (split_dp ..).symm⟩
  · intro _ m
    obtain ⟨_, ⟨_, ⟨a, l, rfl⟩, rfl⟩, _, ⟨_, ⟨q, r, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.mp m
    exact ⟨_, ⟨Sum.elim a q, (mem_cols ..).mpr ⟨l, r⟩, rfl⟩, split_dp ..⟩

variable {g h b c}

lemma Superimposed.bounds (s : Superimposed X Y Z) {t : ℝ}
    (hz : Inside (blockGL g h) Z) (hx : Bounds g b X t) (hy : Bounds h c Y t) :
    Bounds (blockGL g h) (blockGL b c) Z t := by
  refine ⟨hz.step, lat_mono hx.le hy.le, fun u hu => ?_, hz.upper _⟩
  rw [rat_block]
  exact (sub (hx.lower u hu) (hy.lower u hu)).trans (s u _).2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

/-!
## Stereoscopy: catalyst product
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

open EN Lab ArithmeticIntersections Meters

variable {A B : Lab finiteKit} {C D E : ALab finiteKit} {G : Geo finiteKit} {t : ℝ}
variable {x : State G C.lab} {y : State G D.lab} {z : State G E.lab}
variable {a : A → C} {b : B → D} {c : A.prod B → E} {u : State G A} {v : State G B}

abbrev shift (a : A → C) : Gate (A.prod C.lab) (A.prod C.lab) :=
  (shear C ⟨a, True.intro⟩).symm

lemma heard (hx : Heard C a t x u) (hy : Heard D b t y v)
    (e : E ≃+ C.prod D) (he : ∀ i, e (c i) = (a i.1, b i.2))
    (hz : push (isoGate e) z = x ⊗ₑ y) :
    Heard E c t z (u ⊗ₑ v) := by
  let g := (Gate.prod (.refl (A.prod B)) (isoGate e)).trans (.shuffle A B C.lab D.lab)
  have braid : (shift c).trans g = g.trans ((shift a).prod (shift b)) := by
    refine Gate.ext fun i => ?_
    let j := i.1
    let w : E := i.2
    change ((j.1, (e (w + -c j)).1), (j.2, (e (w + -c j)).2)) =
      ((j.1, (e w).1 + -a j.1), (j.2, (e w).2 + -b j.2))
    rw [map_add, map_neg, he]
    rfl
  have stack (i : State G A) (j : State G B)
      (k : State G E.lab) (l : State G C.lab) (m : State G D.lab)
      (h : push (isoGate e) k = l ⊗ₑ m) :
      push g ((i ⊗ₑ j) ⊗ₑ k) = (i ⊗ₑ l) ⊗ₑ j ⊗ₑ m := by
    unfold g
    rw [push_trans, push_prod, push_refl, h]
    exact push_shuffle ..
  have s : push g (listen E c z) = listen C a x ⊗ₑ listen D b y := by
    change push g (push (shift c) _) = _
    rw [← push_trans, braid, push_trans, ← zero_tens_zero, stack _ _ _ _ _ hz, push_prod]
    rfl
  unfold Heard at *
  apply push_injective g
  let p := Piece.prod (Piece.snd A C.lab) (Piece.snd B D.lab)
  have hot := (push_anchor G (isoGate e) t).trans (anchor_prod G C.lab D.lab t)
  rw [stack _ _ _ _ _ hot, push_heat g _ p, s]
  · unfold p
    rw [heat_prod, hx, hy]
  · intro i j
    exact e.injective.eq_iff.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

/-!
## Stereoscopy: paired watches
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

open EN Lab ArithmeticIntersections Meters LatticeModifications Period _root_.Filter Fr

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {Λ : Period ι} {Λ' : Period κ}
variable {A B : Lab finiteKit}

def watch (x : Watch Λ A) (y : Watch Λ' B) : Watch (period Λ Λ') (A.prod B) :=
  ⟨fun i => (splitRat Λ Λ').symm (x.read i.1, y.read i.2)⟩

variable {x : Watch Λ A} {y : Watch Λ' B}
variable (Λ Λ') in
def left : Λ.rat →+ (period Λ Λ').rat :=
  (splitRat Λ Λ').symm.toAddMonoidHom.comp (AddMonoidHom.inl ..)

variable (Λ Λ') in
def right : Λ'.rat →+ (period Λ Λ').rat :=
  (splitRat Λ Λ').symm.toAddMonoidHom.comp (AddMonoidHom.inr ..)

lemma combine (a b) :
    left Λ Λ' a + right Λ Λ' b = (splitRat Λ Λ').symm (a, b) := by
  change (splitRat Λ Λ').symm (a, 0) + (splitRat Λ Λ').symm (0, b) = _
  rw [← map_add]
  exact congrArg _ (Prod.ext (add_zero _) (zero_add _))

lemma read (x : Watch Λ A) (y : Watch Λ' B) (i) :
    (watch x y).read i = left Λ Λ' (x.read i.1) + right Λ Λ' (y.read i.2) :=
  (combine ..).symm

lemma bits (hx : x.Bits) (hy : y.Bits) : (watch x y).Bits := by
  let S := AddSubgroup.closure {z | (watch x y).Bit z}
  have l : ⊤ ≤ S.comap (left Λ Λ') := by
    rw [← hx]
    rw [AddSubgroup.closure_le]
    rintro z ⟨f, k, h⟩
    apply AddSubgroup.subset_closure
    refine ⟨fun i => (f i.1, i.2), fun _ => Prod.ext (k _) rfl, ?_⟩
    rintro ⟨a, b⟩
    simp only [read, add_sub_add_right_eq_sub, ← map_sub]
    rcases h a with e|e
    · left; rw [e]
    · right; rw [e, map_neg]
  have r : ⊤ ≤ S.comap (right Λ Λ') := by
    rw [← hy]
    rw [AddSubgroup.closure_le]
    rintro z ⟨f, k, h⟩
    apply AddSubgroup.subset_closure
    refine ⟨fun i => (i.1, f i.2), fun _ => Prod.ext rfl (k _), ?_⟩
    rintro ⟨a, b⟩
    simp only [read, add_sub_add_left_eq_sub, ← map_sub]
    rcases h b with e|e
    · left; rw [e]
    · right; rw [e, map_neg]
  refine top_unique (fun z _ => ?_)
  obtain ⟨⟨a, b⟩, rfl⟩ := (splitRat Λ Λ').symm.surjective z
  rw [← combine]
  exact S.add_mem (@l a trivial) (@r b trivial)

variable {p : ℕ} [Fact p.Prime] (b : GL ι ℚ_[p]) (c : GL κ ℚ_[p])
variable (Λ Λ') in
abbrev lens : Period.Rel ((period Λ Λ').fin p) (blockGL b c) ≃+
    Period.Rel (Λ.fin p) b × Period.Rel (Λ'.fin p) c :=
  splitRel _ _ b c

lemma view (x : Watch Λ A) (y : Watch Λ' B) (i) :
    lens Λ Λ' b c ((watch x y).view (blockGL b c) i) =
      (x.view b i.1, y.view c i.2) := rfl

variable {b c}

lemma even (hx : x.Even b) (hy : y.Even c) : (watch x y).Even (blockGL b c) := by
  intro d
  obtain ⟨f, hf⟩ := hx (lens Λ Λ' b c d).1
  obtain ⟨g, hg⟩ := hy (lens Λ Λ' b c d).2
  exact ⟨f.prodCongr g, fun i => (lens Λ Λ' b c).injective (by
    rw [view, map_add, view]
    exact Prod.ext (hf _) (hg _))⟩

variable (Λ Λ') in
def paired : Filter (Stock (period Λ Λ')) :=
  atTop.bind fun x : Stock Λ =>
    atTop.map fun y : Stock Λ' => ⟨_, watch x.z y.z⟩

lemma paired_iff {Q : Stock (period Λ Λ') → Prop} :
    (∀ᶠ z in paired Λ Λ', Q z) ↔
      ∀ᶠ x : Stock Λ in atTop, ∀ᶠ y : Stock Λ' in atTop, Q ⟨_, watch x.z y.z⟩ := by
  simp only [paired, eventually_bind, eventually_map]

variable (Λ Λ') in
lemma rich : Stock.Rich (paired Λ Λ') where
  bits := paired_iff.mpr ((Stock.bits _).mono fun _ hx => (Stock.bits _).mono fun _ => bits hx)
  even {p} _ {d} _ :=
    let ⟨_, _, l, r, h⟩ := cofinal (Λ.fin p) (Λ'.fin p) d
    paired_iff.mpr ((Stock.even _ l).mono fun _ hx =>
      (Stock.even _ r).mono fun _ hy => (even hx hy).larger h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

/-!
## Stereoscopy: extracting prints through a direct summand
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

open EN Lab ArithmeticIntersections Meters LatticeModifications Period _root_.Filter Fr

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {E : GField}
variable {Λ : Period ι} {Λ' : Period κ} {D : Arena E} {j : Post E}
variable {A B : Lab finiteKit}

open Arena
variable [D.Good]

lemma preserve {hor : D.Zone} (s : D.Stable hor) {z : State D.gen (A.prod B)} (h : hor _ z) :
    hor _ (erase z) := by
  have it (n) : hor _ (Erase.iter z n) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have k := s.push (.assoc A (Erase.copies B n) (Erase.copies B n)) (s.tens ih (s.zero _))
      exact s.interp k (s.push _ k) _ (by constructor <;> norm_num)
  refine s.erase fun ε he => ?_
  obtain ⟨n, k⟩ := ((Erase.tendsto z).eventually_le_const he).exists
  exact ⟨_, _, it n, k⟩

lemma extract {z : State D.gen (A.prod B)}
    {x : ℝ → State (D.loc j) A} {y : ℝ → State (D.loc j) B}
    (h : ∀ t, 0 < t → D.send j t z = x t ⊗ₑ y t) :
    ∀ t, 0 < t → D.send j t (erase z) = x t := by
  -- shuffle two copies: after specializing it's fixed, thus fixed generically.
  have k := erase_shuffle z (push (.swap A B) z)
  have rot : push (.shuffle ..) (z ⊗ₑ push (.swap A B) z) = z ⊗ₑ push (.swap A B) z := by
    apply dist_le_zero.mp
    apply Good.recognize j
    intro t ht
    change dist (D.send ..) (D.send ..) ≤ _
    rw [send_push, send_tens, send_push, h t ht, push_swap, push_shuffle, dist_self, mul_zero]
  rw [rot, erase_tens] at k
  intro t ht
  have e := congrArg (D.send j t) k
  rw [h t ht, send_tens] at e
  exact (tens_inj.mp e).1.symm

open Digit

lemma realize {C C' C'' : ALab finiteKit}
    [PPower j.1.val C] [PPower j.1.val C'] [PPower j.1.val C'']
    (e : C ≃+ C'.prod C'') {w x y}
    (hw : (physical j.1.val C).valid w)
    (hx : (physical j.1.val C').valid x)
    (hy : (physical j.1.val C'').valid y)
    (h : project e w = direct x y) :
    push (isoGate e) ((D.meter j).read C w) =
      (D.meter j).read C' x ⊗ₑ (D.meter j).read C'' y := by
  have v := (Good.player (D := D) j).model
  exact (v.project _ _ e hw).symm.trans
    ((congrArg _ h).trans (v.direct _ _ hx hy))

variable [Panel]
variable {X : Track Λ j} {Y : Track Λ' j} {Z : Track (period Λ Λ') j}

lemma window {b} {t : ℝ} (ht : 0 ≤ t) (h : X.through b t) :
    (physical j.1.val (Period.Rel X.top b)).valid (path _ _ X.path t) :=
  ((Fr.API.path_ray h).window ⟨ht, le_rfl⟩).valid

variable [Fr.Observation]
variable {x : Watch Λ A} {y : Watch Λ' B}

lemma takeLeft (s : Superimposed X.path Y.path Z.path)
    (hx : D.Got X x) (hy : D.Got Y y) {z} (hz : D.Printed Z (watch x y) z) :
    D.Printed X x (erase z) := by
  refine ⟨hx, ((D.laws x j).dir_iff hx).mpr ?_⟩
  refine extract (x := (D.pick x j).Z X.path) (y := (D.pick y j).Z Y.path) fun t ht => ?_
  obtain ⟨b, hb⟩ := available (P := X) hx.toInside t
  obtain ⟨c, hc⟩ := available (P := Y) hy.toInside t
  have k : Z.through (blockGL b c) t := s.bounds hz.got.toInside hb hc
  have l := (D.laws x j).heard hx ht.le hb le_rfl
  have r := (D.laws y j).heard hy ht.le hc le_rfl
  refine (hz.heard ht k).unique ?_
  refine heard l r (lens Λ Λ' b c) (view b c x y) ?_
  exact (realize (C := (Z.env (blockGL b c)).lab) (C' := (D.pick x j).D b)
    (C'' := (D.pick y j).D c) (D := D) (j := j)
    (lens Λ Λ' b c) (window ht.le k) (window ht.le hb) (window ht.le hc)
    (s.split _ _ b c t) :)

variable {k : Post E} {X' : Track Λ k} {Y' : Track Λ' k} {Z' : Track (period Λ Λ') k}
variable {hor : D.Zone}

lemma duplicate (h : D.Stable hor)
    (hx : X.Inside) (hy : Y.Inside) (s : Superimposed X.path Y.path Z.path)
    (hx' : X'.Inside) (hy' : Y'.Inside) (s' : Superimposed X'.path Y'.path Z'.path)
    (p : ∀ᶠ a in paired Λ Λ',
      ∃ z, hor _ z ∧ D.Printed Z a.z z ∧ D.Printed Z' a.z z) :
    ∀ᶠ a : Stock Λ in atTop,
      ∃ z, hor _ z ∧ D.Printed X a.z z ∧ D.Printed X' a.z z := by
  filter_upwards [paired_iff.mp p, received (D := D) (Stock.rich _) hx,
    received (D := D) (Stock.rich _) hx'] with a q x x'
  obtain ⟨_, y, y', z, v, l, r⟩ := ((received (D := D) (Stock.rich _) hy).and
    ((received (D := D) (Stock.rich _) hy').and q)).exists
  exact ⟨erase z, preserve h v, takeLeft s x y l, takeLeft s' x' y' r⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Stereo

/-!
## Stereoscopic premiere
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period _root_.Filter Fr

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField} {Λ : Period ι} {D : Arena E}

open Arena

variable [D.Good] [Panel] [Source E] [Fr.Observation] [FilmAlbum]
variable {hor : D.Zone} (lev : D.Level hor) (ins : D.Installed)

include lev ins in
lemma film_pair {z : FilmStrip ι E} (hz : z.Valid) (l r : z.Eye D.P)
    (e : z.Λ = Λ) {F : Filter (Stock Λ)} (rich : Stock.Rich F) :
    ∀ᶠ a in F, ∃ x, hor _ x ∧
      D.Printed (j := l.j) ⟨z.path l.l⟩ a.z x ∧ D.Printed (j := r.j) ⟨z.path r.l⟩ a.z x := by
  subst Λ
  exact (prints lev ins (FilmAlbum.pieced _ _ hz) rich).simultaneous l r

namespace Celluloid

variable {F : Celluloid ι E} {P : PlaceTower}

abbrev Eye.site (i : F.Eye P) : Post E := ⟨i.p, i.v⟩

abbrev album (F : Celluloid ι E) (P : PlaceTower) :
    Album F.Λ (Eye.site (F := F) (P := P)) :=
  fun i => ⟨F.path i.l⟩

variable [Patent]

include lev ins

lemma pair (hf : F.Valid) (i k : F.Eye D.P) :
    (F.album D.P i).Inside ∧ ∀ᶠ a : Stock F.Λ in atTop, ∃ x, hor _ x ∧
      D.Printed (F.album D.P i) a.z x ∧ D.Printed (F.album D.P k) a.z x := by
  obtain ⟨κ, _, _, dev⟩ := Patent.develop hf i k
  let M := std κ
  have ctr (u : F.Eye D.P) : u.Centered (Stereo.period F.Λ M) :=
    Stereo.lat_one u.good.lat (show lat (M.fin u.p.val) = lat 1 from rfl)
  obtain ⟨z, e, hz, ⟨xi, gi, yi, hi, si⟩, xk, gk, yk, hk, sk⟩ := dev _ (ctr i) (ctr k)
  exact ⟨xi, Stereo.duplicate (Λ' := M)
    (X := F.album D.P i) (X' := F.album D.P k)
    (Z := ⟨z.path i.l⟩) (Z' := ⟨z.path k.l⟩)
    (Y := ⟨yi⟩) (Y' := ⟨yk⟩) lev.toStable xi hi si xk hk sk
    (film_pair lev ins hz ⟨i.site, i.l, gi⟩ ⟨k.site, k.l, gk⟩ e (Stereo.rich ..))⟩

lemma run (hf : F.Valid) : D.Run hor (F.album D.P) atTop where
  inside i := (pair lev ins hf i i).1
  simultaneous i k := (pair lev ins hf i k).2

end Celluloid

open Compression

theorem rush {B : Base} {N : Sky finiteKit B.R} {H : House B N E} {hor : Region N}
    [H.D.Good] [EncoderAPI] [BraidAPI] [RealAPI] [Patent]
    (act : Activation H) (lev : H.D.Level hor) (ins : H.D.Installed)
    (wide : ∀ (ι : Type) [Fintype ι], Nonempty (Width ι)) (f : H.D.Fuse) :
    RushAPI B N E H.P H.meter hor H.w := by
  constructor
  intro ι _ _ _ F hf _ hm
  obtain ⟨W⟩ := wide ι
  obtain ⟨_, a, h⟩ := premiere lev f W hm (Celluloid.run lev ins hf)
  exact ⟨_, a, fun {p v} l g => act.bound hm (h ⟨p, v, l, g⟩)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

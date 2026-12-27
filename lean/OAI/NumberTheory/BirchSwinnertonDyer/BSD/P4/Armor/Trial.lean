module

public import OAI.NumberTheory.BirchSwinnertonDyer.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Facets: joint tests of many precisions

For comparing Laurent data we use families with fuel controlling
reading bandwidth and allowable precisions across primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Ports
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
open scoped Weights

structure Trial (I : Type) where
  /-- Fuel. -/
  f : I → ℤ
  one (i) : 1 ≤ f i
  /-- Precisions p^n tested. -/
  see : I → Nat.Primes → ℕ → Prop

namespace Trial

variable {I J : Type} (T : Trial I)

abbrev u (i) := ell (T.f i)

/-- Linear in fuel. -/
def lin (x : I → ℤ) : Prop := ∃ c : ℝ, ∀ i, |(x i : ℝ)| ≤ c * T.f i

section
variable {T} {x y : I → ℤ}

lemma one_real (T : Trial I) (i) : 1 ≤ (T.f i : ℝ) := by
  exact_mod_cast T.one i

lemma lin_iff : T.lin x ↔ Lin (fun i => (T.f i : ℝ)) (fun i => (x i : ℝ)) := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨|c|, abs_nonneg _, fun i => (hc i).trans ?_⟩
    have := T.one_real i
    gcongr
    · exact le_abs_self _
    · linarith [le_abs_self (T.f i : ℝ)]
  · rintro ⟨c,hc,h⟩
    refine ⟨c*2, fun i => (h i).trans ?_⟩
    have := T.one_real i
    rw [mul_assoc, abs_of_nonneg (by linarith : 0 ≤ (T.f i : ℝ))]
    gcongr
    linarith

lemma lin_f (T : Trial I) : T.lin T.f := lin_iff.mpr (.refl _)

lemma lin_const (T : Trial I) (c : ℤ) : T.lin (fun _ => c) := lin_iff.mpr (.const _ _)

lemma lin.of_le (hx : T.lin x) (h : ∀ i, |y i| ≤ |x i|) : T.lin y :=
  lin_iff.mpr ((lin_iff.mp hx).of_le fun i => by exact_mod_cast h i)

lemma lin.of_le' (hx : T.lin x) (h : ∀ i, |y i| ≤ x i) : T.lin y :=
  hx.of_le fun i => (h i).trans (le_abs_self _)

lemma lin.neg (hx : T.lin x) : T.lin (fun i => -x i) := hx.of_le (by simp)

lemma lin.abs (hx : T.lin x) : T.lin (fun i => |x i|) := hx.of_le (by simp)

lemma lin.add (hx : T.lin x) (hy : T.lin y) : T.lin (fun i => x i + y i) := by
  rw [lin_iff] at *
  push_cast
  exact hx.add hy

lemma lin.sub (hx : T.lin x) (hy : T.lin y) : T.lin (fun i => x i - y i) := by
  rw [lin_iff] at *
  push_cast
  exact hx.sub hy

lemma lin.max (hx : T.lin x) (hy : T.lin y) : T.lin (fun i => max (x i) (y i)) := by
  rw [lin_iff] at *
  push_cast
  exact hx.max hy

lemma lin.min (hx : T.lin x) (hy : T.lin y) : T.lin (fun i => min (x i) (y i)) := by
  rw [lin_iff] at *
  push_cast
  exact hx.min hy

lemma lin.const_mul (hx : T.lin x) (c : ℤ) : T.lin (fun i => c * x i) := by
  rw [lin_iff] at *
  push_cast
  exact hx.const_mul _

lemma lin.moderate (hx : T.lin x) : Moderate T.u (fun i => (x i : ℝ)) := by
  obtain ⟨c,hc⟩ := hx
  have hf : Moderate T.u (fun i => (T.f i : ℝ)) := Poly.refl T.u
  exact ((.const T.u c : Moderate ..).mul hf).of_le' hc

lemma lin.moderate_comp_le (hx : T.lin x) (r : J → I) {z : J → ℤ}
    (h : ∀ i, |z i| ≤ x (r i)) :
    Moderate (fun i => T.u (r i)) (fun i => (z i : ℝ)) :=
  (hx.moderate.comp r).of_le' fun i => by exact_mod_cast h i

lemma lin.moderate_comp_mem (hx : T.lin x) (hy : T.lin y) (r : J → I) {z : J → ℤ}
    (h : ∀ i, z i ∈ Set.Ico (x (r i)) (y (r i))) :
    Moderate (fun i => T.u (r i)) (fun i => (z i : ℝ)) :=
  (hx.abs.max hy.abs).moderate_comp_le r fun i =>
    abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans (h i).1),
      le_max_of_le_right ((h i).2.le.trans (le_abs_self _))⟩

lemma poly_of_exp_le {r : I → ℝ} (hr : ∀ i, Real.exp |r i| ≤ T.f i) : Poly T.u r := by
  refine (Poly.refl T.u).of_le' fun i => Real.exp_le_exp.mp ((hr i).trans ?_)
  rw [u, exp_ell]
  linarith [le_abs_self (T.f i : ℝ)]

end

/-! ## Families of generalized tape elements -/

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

abbrev Beam (G : I → Grain C.R) (X : I → Reel C D) :=
  ∀ i p n, (G i).red p n ⟶ (X i).tape p n

variable {G : I → Grain C.R} {X Y : I → Reel C D}

abbrev Beam.post (x : Beam G X) (f : ∀ i p n, (X i).tape p n ⟶ (Y i).tape p n) : Beam G Y :=
  fun i p n => x i p n ≫ f i p n

def Bounded (x : Beam G X) : Prop :=
  ∃ k, T.lin k ∧ ∀ i p n, T.see i p n → Deep (k i) (x i p n)

/-- Through this width, can find joint tame integral lifts of entries. -/
def Clear (x : Beam G X) (d : I → ℤ) : Prop :=
  ∀ (J : Type) (r : J → I) (j : ∀ i, (X (r i)).ι),
    (∀ i, |(X (r i)).d (j i)| ≤ d (r i)) →
    ∃ F : ∀ i, (G (r i)).Map ((X (r i)).slot (j i)),
      Weight (fun i => T.u (r i)) (fun _ => 0) (fun i => (F i).arch) ∧
      ∀ i p n, T.see (r i) p n →
        x (r i) p n ≫ (X (r i)).read p n (j i) = (F i).red p n

/-- Joint integral lifts through every width linear in fuel
(no assertion here on coherence *between* lifts). -/
def Faceted (x : Beam G X) : Prop := ∀ d, T.lin d → T.Clear x d

variable {T} {x : Beam G X}

lemma Faceted.lift (hx : T.Faceted x) (j : ∀ i, (X i).ι)
    (hd : T.lin (fun i => (X i).d (j i))) :
    ∃ F : ∀ i, (G i).Map ((X i).slot (j i)),
      Weight T.u (fun _ => 0) (fun i => (F i).arch) ∧
      ∀ i p n, T.see i p n → x i p n ≫ (X i).read p n (j i) = (F i).red p n :=
  hx _ hd.abs _ id j (fun _ => le_rfl)

lemma Faceted.of_approx
    (h : ∀ d, T.lin d → ∃ y : Beam G X, T.Faceted y ∧
      ∀ i p n, T.see i p n → Deep (d i) (x i p n - y i p n)) :
    T.Faceted x := by
  intro d hd J r j hj
  obtain ⟨y,hy,hdiff⟩ := h _ (hd.add (T.lin_const 1))
  obtain ⟨F,hw,he⟩ := hy d hd J r j hj
  refine ⟨F,hw, fun i p n hn => ?_⟩
  rw [← he i p n hn, ← sub_eq_zero, ← Preadditive.sub_comp]
  exact hdiff _ p n hn _ (((le_abs_self _).trans (hj i)).trans_lt (lt_add_one _))

lemma Faceted.reduce (hx : T.Faceted x) {i p m n} (h : m ≤ n)
    (hn : T.see i p n) (hm : T.see i p m) :
    x i p n ≫ (X i).reduce p h = (G i).cut p h ≫ x i p m := by
  apply Reel.separates
  intro j
  obtain ⟨F,-,he⟩ := hx _ (T.lin_const |(X i).d j|) Unit (fun _ => i)
    (fun _ => j) (fun _ => le_rfl)
  rw [Category.assoc, Reel.reduce_read, ← Category.assoc, he () p n hn,
    Category.assoc, he () p m hm]
  exact Grain.Map.red_cut (F ()) p h

lemma faceted_one (T : Trial I) (X : I → Reel C D) (j : ∀ i, (X i).ι) :
    T.Faceted (X := X) (G := fun i => (X i).slot (j i))
      (fun i p n => Armor.one (X i) p n (j i)) := by
  intro d _ J r j' _
  have single (U : Reel C D) (a b : U.ι) :
      ∃ g : (U.slot a).Map (U.slot b), ocost g.arch 0 = 0 ∧
        ∀ p n, Armor.one U p n a ≫ U.read p n b = g.red p n := by
    by_cases h : a = b
    · subst b
      exact ⟨Grain.Map.id _,ocost_id _ le_rfl,fun _ _ => same _⟩
    · exact ⟨0,ocost_zero _,fun _ _ => diff h⟩
  choose F hw he using fun i => single (X (r i)) (j (r i)) (j' i)
  exact ⟨F,ScaledWeight.of_ocost_zero hw,fun i p n _ => he i p n⟩

/-! ## Learning a linear combination from facets -/

/-- Boundedly many slots per depth. -/
def Sparse (X : I → Reel C D) : Prop :=
  ∃ M : ℕ, ∀ i d, Nonempty ({j // (X i).d j = d} ↪ Fin M)

lemma Sparse.of_emb {V : Type} [Fintype V]
    (h : ∀ i d, Nonempty ({j // (X i).d j = d} ↪ V)) :
    Sparse X :=
  ⟨Fintype.card V, fun i d => (h i d).map fun e => e.trans (Fintype.equivFin V).toEmbedding⟩

lemma Sparse.of_injective (h : ∀ i, Function.Injective (X i).d) : Sparse X :=
  ⟨1, fun i _ => ⟨⟨fun _ => 0, fun j j' _ => Subtype.ext (h i (j.2.trans j'.2.symm))⟩⟩⟩

variable {a b d : I → ℤ}

lemma Sparse.card (hs : Sparse X) (ha : T.lin a) (hb : T.lin b) :
    Moderate T.u (fun i => ((window (X i) (a i) (b i)).card : ℝ)) := by
  obtain ⟨M,hM⟩ := hs
  apply ((Moderate.const T.u (M : ℝ)).mul
    ((hb.moderate.sub ha.moderate).max (.const T.u 0))).of_le'
  intro i
  have hc : (window (X i) (a i) (b i)).card ≤ M * (Finset.Ico (a i) (b i)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := (X i).d)
      (fun _ h => Finset.mem_Ico.mpr (mem_window.mp h)) M (fun d _ => ?_)
    obtain ⟨e⟩ := hM i d
    rw [← Fintype.card_coe, ← Fintype.card_fin M]
    exact Fintype.card_le_of_embedding
      ((Function.Embedding.subtype _).codRestrict _ (fun j =>
        show (X i).d j.1 = d from (Finset.mem_filter.mp j.property).2) |>.trans e)
  rw [Int.card_Ico] at hc
  rw [abs_of_nonneg (by positivity)]
  replace hc := Int.ofNat_le.mpr hc
  rw [Int.natCast_mul, Int.toNat_eq_max] at hc
  exact_mod_cast hc

/-- Sum reads from facets in a linear window using an integral matrix.
Cost estimate may be charged after a specified scaling. -/
lemma Faceted.learn (hx : T.Faceted x) (ha : T.lin a) (hb : T.lin b)
    (hs : Sparse X) (r : J → I) {Z : J → Grain C.R}
    (F : ∀ i t, ((X (r i)).slot t).Map (Z i)) (c : J → ℝ)
    (hw : ∀ (K : Type) (s : K → J) (t : ∀ i, (X (r (s i))).ι),
      (∀ i, (X (r (s i))).d (t i) ∈ Set.Ico (a (r (s i))) (b (r (s i)))) →
      Weight (fun i => T.u (r (s i))) (fun _ => 0)
        (fun i => c (s i) • (F (s i) (t i)).arch)) :
    ∃ g : ∀ i, (G (r i)).Map (Z i),
      Weight (fun i => T.u (r i)) (fun _ => 0) (fun i => c i • (g i).arch) ∧
      ∀ i p n, T.see (r i) p n →
        (g i).red p n =
          ∑ t ∈ window (X (r i)) (a (r i)) (b (r i)),
            x (r i) p n ≫ (X (r i)).read p n t ≫ (F i t).red p n := by
  let W i := window (X (r i)) (a (r i)) (b (r i))
  let K := Σ i, ↥(W i)
  have hbnd (i : K) :
      (X (r i.1)).d i.2 ∈ Set.Ico (a (r i.1)) (b (r i.1)) := mem_window.mp i.2.property
  obtain ⟨H,hwH,heH⟩ := hx _ (ha.abs.max hb.abs) K (fun i => r i.1) (fun i => i.2)
    (fun i => abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans
      ((neg_abs_le _).trans (hbnd i).1),
      le_max_of_le_right ((hbnd i).2.le.trans (le_abs_self _))⟩)
  refine ⟨fun i => ∑ t : W i, H ⟨i,t⟩ ≫₉ F i t, ?_, fun i p n hn => ?_⟩
  · simp only [Grain.Map.arch_sum, Finset.smul_sum, Grain.Map.arch_chain, ← Linear.comp_smul]
    apply ScaledWeight.sum
    · simpa only [Fintype.card_coe] using (hs.card ha hb).comp r
    · simpa only [zero_add] using hwH.comp (hw K Sigma.fst (fun i => i.2) hbnd)
  · rw [Grain.Map.red_sum]
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun t _ => by
      rw [Grain.Map.red_chain, ← heH ⟨i,t⟩ p n hn, Category.assoc]

lemma Faceted.clear_window {y : Beam G Y}
    (hx : T.Faceted x) (ha : T.lin a) (hb : T.lin b) (hs : Sparse X)
    (F : ∀ i j t, ((X i).slot t).Map ((Y i).slot j))
    (hw : ∀ (J : Type) (r : J → I) (j : ∀ i, (Y (r i)).ι) (t : ∀ i, (X (r i)).ι),
       (∀ i, |(Y (r i)).d (j i)| ≤ d (r i)) →
       (∀ i, (X (r i)).d (t i) ∈ Set.Ico (a (r i)) (b (r i))) →
       Weight (fun i => T.u (r i)) (fun _ => 0) (fun i => (F (r i) (j i) (t i)).arch))
    (he : ∀ i j, |(Y i).d j| ≤ d i → ∀ p n, T.see i p n →
       y i p n ≫ (Y i).read p n j =
         ∑ t ∈ window (X i) (a i) (b i), x i p n ≫ (X i).read p n t ≫ (F i j t).red p n) :
    T.Clear y d := by
  intro J r j hj
  obtain ⟨g,hwg,heg⟩ := hx.learn ha hb hs r (fun i => F (r i) (j i))
    (fun _ => 1) (fun K s t ht => by
      simpa only [one_smul] using hw K (fun i => r (s i)) (fun i => j (s i)) t (fun i => hj _) ht)
  simp only [one_smul] at hwg
  exact ⟨g,hwg,fun i p n hn => (he _ _ (hj i) _ _ hn).trans (heg i p n hn).symm⟩

end Trial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

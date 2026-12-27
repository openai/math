module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Tally
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

/-!
# Comparing generators along the two compact-support sequences

Form the diagram of six-term parity exact sequences (after fraction functor)
induced by the rational comparison. Add prices around this diagram.
The compact support contribution is zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Socket
open _root_.CategoryTheory CategoryTheory Limits Parity SharedCat P3.Vol _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {B : Probe.{0}} {p : ℕ}

local notation "Q" => Frac.functor (some p) (C := B.RAb)
local notation "𝒬" => CategoryTheory.Functor.obj Q
local notation "♭" => CategoryTheory.Functor.map Q

lemma inverseSq {A : Type*} [Category* A] {X Y X' Y' : A}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (s : CommSq a f g b) [IsIso a] [IsIso b] : CommSq (inv a) g f (inv b) :=
  CommSq.horiz_inv (f := asIso a) (i := asIso b) s

section

variable {X Y Z X' Y' Z' : B.RAb}
  {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
  {a : Frac.obj (some p) X ⟶ Frac.obj (some p) X'}
  {b : Frac.obj (some p) Y ⟶ Frac.obj (some p) Y'}
  {c : Frac.obj (some p) Z ⟶ Frac.obj (some p) Z'}

/-- Comparison induced on the kernel. -/
private def cap (s : CommSq a (♭ f) (♭ f') b) :
    𝒬 (kernel f) ⟶ 𝒬 (kernel f') :=
  ((ExactPair.kernel f').map Q).lift (♭ (kernel.ι f) ≫ a) (by
    rw [Category.assoc, s.w, ← Category.assoc, ← Functor.map_comp, kernel.condition,
      Functor.map_zero, zero_comp])

private lemma cap_ι (s : CommSq a (♭ f) (♭ f') b) :
    cap s ≫ ♭ (kernel.ι f') = ♭ (kernel.ι f) ≫ a :=
  ((ExactPair.kernel f').map Q).lift_f ..

private lemma split_kernel (e : ExactPair f g) :
    IsSES (kernel.ι f) (kernel.lift g f e.zero) := by
  refine ⟨?_, inferInstance, (ShortComplex.exact_iff_epi_kernel_lift _).mp e.exact⟩
  rw [← exactPair_comp_mono_iff (kernel.ι g), kernel.lift_ι]
  exact .kernel _

variable [B.Saturated]

private lemma compare (ha : Comparable a) (hb : Comparable b)
    (s : CommSq a (♭ f) (♭ f') b) : Comparable (cap s) := by
  have := ha.isIso
  have := hb.isIso
  refine ⟨ha.left.kernel hb.left _, ha.right.kernel hb.right _, cap (inverseSq s), ?_, ?_⟩
  · rw [← cancel_mono (♭ (kernel.ι f)), Category.assoc, cap_ι, ← Category.assoc,
      cap_ι, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (♭ (kernel.ι f')), Category.assoc, cap_ι, ← Category.assoc,
      cap_ι, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private lemma split_index (e : ExactPair f g) (e' : ExactPair f' g')
    (ha : Comparable a) (hb : Comparable b) (hc : Comparable c)
    (s : CommSq a (♭ f) (♭ f') b) (t : CommSq b (♭ g) (♭ g') c) :
    index a = index (cap s) + index (cap t) := by
  refine index_exact (split_kernel e) (split_kernel e')
    (compare ha hb s) ha (compare hb hc t) (cap_ι s) ?_
  rw [← cancel_mono (♭ (kernel.ι g')), Category.assoc, ← Functor.map_comp,
    kernel.lift_ι, Category.assoc, cap_ι, ← Category.assoc, ← Functor.map_comp,
    kernel.lift_ι, s.w]

end

local notation:max "H" X:max => (fun i => homology X i)
local notation:max "τ" f:max => tot.map (fun i => homologyMap f i)

variable (S : Socket B.RAb)

abbrev around (i j : ZMod 2) (e : i+1=j) := tot.shift S.ses.δ' i j e

section
variable [B.Saturated]

private lemma ec (i j e) : ExactPair (S.around i j e) (τ S.ck j) :=
  tot.exact_shift_left S.ses.exact₁
private lemma ek (i) : ExactPair (τ S.ck i) (τ S.kf i) :=
  tot.exact_map S.ses.exact₂
private lemma ef (i j e) : ExactPair (τ S.kf i) (S.around i j e) :=
  tot.exact_shift_right S.ses.exact₃

end

variable (p) in
/-- Commutative comparison of the two rational six-term sequences. -/
structure Goes (T : Socket B.RAb) where
  c (i : ZMod 2) : 𝒬 (tot (H S.C) i) ⟶ 𝒬 (tot (H T.C) i)
  k (i : ZMod 2) : 𝒬 (tot (H S.K) i) ⟶ 𝒬 (tot (H T.K) i)
  f (i : ZMod 2) : 𝒬 (tot (H S.F) i) ⟶ 𝒬 (tot (H T.F) i)
  ck i : CommSq (c i) (♭ (τ S.ck i)) (♭ (τ T.ck i)) (k i)
  kf i : CommSq (k i) (♭ (τ S.kf i)) (♭ (τ T.kf i)) (f i)
  fc i j e : CommSq (f i) (♭ (S.around i j e)) (♭ (T.around i j e)) (c j)

variable {S} {T U : Socket B.RAb}


variable (p) in
abbrev Hom.goes (a : Hom S T) : Goes p S T where
  c i := ♭ (τ a.C i)
  k i := ♭ (τ a.K i)
  f i := ♭ (τ a.F i)
  ck i := ⟨by
    rw [← Functor.map_comp, ← Functor.map_comp, ← tot.map_comp, ← tot.map_comp]
    simp only [← homologyMap_comp, a.ck]⟩
  kf i := ⟨by
    rw [← Functor.map_comp, ← Functor.map_comp, ← tot.map_comp, ← tot.map_comp]
    simp only [← homologyMap_comp, a.kf]⟩
  fc i j e := ⟨by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ (tot.ext fun n hn => ?_)
    simp only [around, Category.assoc, tot.shift_π, tot.shift_π_assoc, tot.map_π,
      tot.map_π_assoc, S.ses.δ'_natural T.ses _ _ _ a.ck a.kf]⟩

namespace Goes
variable (a : Goes p S T)

lemma five [B.Saturated]
    (hc : ∀ i, IsIso (a.c i)) (hf : ∀ i, IsIso (a.f i)) (i) : IsIso (a.k i) :=
  let j := i-1
  have e : j + 1 = i := sub_add_cancel ..
  ((S.ec j i e).map Q).five ((S.ek i).map Q) ((S.ef i _ rfl).map Q)
    ((T.ec j i e).map Q) ((T.ek i).map Q) ((T.ef i _ rfl).map Q)
    _ _ _ _ _ (a.fc j i e).w (a.ck i).w (a.kf i).w (a.fc i _ rfl).w
    (by infer_instance) (hc _) (hf _) (by infer_instance)


abbrev via (b : Goes p S U)
    [∀ i, IsIso (a.c i)] [∀ i, IsIso (a.k i)] [∀ i, IsIso (a.f i)] : Goes p T U where
  c i := inv (a.c i) ≫ b.c i
  k i := inv (a.k i) ≫ b.k i
  f i := inv (a.f i) ≫ b.f i
  ck i := (inverseSq (a.ck i)).horiz_comp (b.ck i)
  kf i := (inverseSq (a.kf i)).horiz_comp (b.kf i)
  fc i j e := (inverseSq (a.fc i j e)).horiz_comp (b.fc i j e)

lemma price [B.Saturated]
    (hc : ∀ i, Comparable (a.c i)) (hk : ∀ i, Comparable (a.k i))
    (hf : ∀ i, Comparable (a.f i)) :
    index (a.k 0) - index (a.k 1) =
    (index (a.c 0) - index (a.c 1)) +
    (index (a.f 0) - index (a.f 1)) := by
  have sc i := split_index (S.ek i) (T.ek i) (hc _) (hk _) (hf _) (a.ck i) (a.kf i)
  have sk i j e := split_index (S.ef i j e) (T.ef i j e) (hk _) (hf _) (hc _) (a.kf i) (a.fc i j e)
  have sf i j e := split_index (S.ec i j e) (T.ec i j e) (hf _) (hc _) (hk _) (a.fc i j e) (a.ck j)
  rw [sc 0, sc 1, sk 0 1 rfl, sk 1 0 rfl, sf 0 1 rfl, sf 1 0 rfl]
  abel

end Goes


variable {X Y Z : CochainComplex B.RAb ℤ}

variable (p) in
/-- A charge from the X generator to the Y generator.
Both endpoints, but not necessarily Z, have admissible totals. -/
structure Toll (l : Z ⟶ X) (r : Z ⟶ Y) (d : ℝ) : Prop where
  left i : IsIso (♭ (τ l i))
  total : ∃ u : ∀ i, 𝒬 (tot (H X) i) ⟶ 𝒬 (tot (H Y) i),
    (∀ i, ♭ (τ l i) ≫ u i = ♭ (τ r i)) ∧ (∀ i, Comparable (u i)) ∧
    index (u 0) - index (u 1) = d

variable {l : Z ⟶ X} {r : Z ⟶ Y} {d : ℝ}

lemma Toll.right (t : Toll p l r d) (i) : IsIso (♭ (τ r i)) := by
  obtain ⟨u, hu, c, -⟩ := t.total
  have := (c i).isIso
  have := t.left i
  rw [← hu]
  infer_instance

variable [B.Saturated] {W : B.RAb}


lemma Toll.based (t : Toll p l r d) (hw : Adm p W)
    [IsIso (homologyMap l 1)] (q : H X 1 ⟶ H Y 1)
    (fac : homologyMap l 1 ≫ q = homologyMap r 1)
    (x : 𝒬 W ⟶ 𝒬 (H X 1))
    (hy : Based (H Y) (x ≫ ♭ q)) :
    Based (H X) x ∧ nu (H X) x - nu (H Y) (x ≫ ♭ q) = d := by
  obtain ⟨u, hu, c, e⟩ := t.total
  let z := x ≫ inv (♭ (homologyMap l 1))
  have left : z ≫ ♭ (homologyMap l 1) = x := by simp [z]
  have w : odd (H X) x ≫ u 1 = odd (H Y) (x ≫ ♭ q) := by
    rw [← odd_map (fun i => homologyMap l i) left, Category.assoc, hu]
    exact odd_map _ (by rw [← fac, Functor.map_comp, ← Category.assoc, left])
  have : ∀ i, IsIso (u i) := fun i => (c i).isIso
  have hx : Based (H X) x := by
    refine ⟨⟨hy.even.of_mono (u 0), ?_⟩, fun i => (c i).left⟩
    rw [← isIso_comp_right_iff _ (u 1), w]
    exact hy.iso
  exact ⟨hx, (nu_sub hw hx hy _ w).trans e⟩


variable {N : B.RAb} {n : N ⟶ H S.P 1} {g : H S.F 1 ⟶ N}

private lemma concentrated (hz : ∀ i, i ≠ 1 → IsZero (H X i))
    (ha : Adm p (H X 1)) : Sums p (H X) := by
  intro i
  rcases (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl
  · exact .of_isZero (tot.isZero _ fun i hi => hz i (by rintro rfl; contradiction))
  · have := tot.isIso_ι (i := 1) 1 (by simp) (fun i _ => hz i)
    exact ha.iso (asIso (tot.ι (H X) 1 _))

namespace Span
variable (h : S.Span p n g) [Mono n]
include h


/-- Equality of the generator differences under rational comparison. -/
lemma charges (hc : Sums p (H S.C))
    (hk : Sums p (H S.K)) (hk' : Sums p (H (S.sat n).K))
    (hf : Sums p (H S.F)) (hf' : Sums p (H (S.sat n).F)) :
    ∃ d, Toll p S.left.K h.right.K d ∧ Toll p S.left.F h.right.F d := by
  let l := S.left.goes p
  let r := h.right.goes p
  have hl (i) : l.c i = 𝟙 _ := by
    change ♭ (τ S.left.C i) = _
    simp only [left_C, homologyMap_id, tot.map_id, CategoryTheory.Functor.map_id]
  have hr (i) : r.c i = 𝟙 _ := by
    change ♭ (τ h.right.C i) = _
    simp only [right_C, homologyMap_id, tot.map_id, CategoryTheory.Functor.map_id]
  have tz (i) (hi : i ∉ ({1} : Finset ℤ)) : IsZero (𝒬 (H S.trunc.F i)) :=
    (Q).map_isZero (h.outside_trunc i (by simpa using hi))
  have ht := concentrated h.outside_trunc
    ((hf.member 1).iso (asIso (homologyMap S.left.F 1)).symm)
  have cl (i) : IsIso (l.c i) := by rw [hl]; infer_instance
  have cr (i) : IsIso (r.c i) := by rw [hr]; infer_instance
  have fl (i) : IsIso (l.f i) :=
    (comparable_total _ tz ht hf (fun j => (h.leftF j).rational) i).isIso
  have fr (i) : IsIso (r.f i) :=
    (comparable_total _ tz ht hf' (fun j => (h.rightF j).rational) i).isIso
  have kl := l.five cl fl
  have kr := r.five cr fr
  let v := l.via r
  have ck (i) : Comparable (v.k i) :=
    ⟨hk i, hk' i, inferInstanceAs (IsIso (inv (l.k i) ≫ r.k i))⟩
  have cf (i) : Comparable (v.f i) :=
    ⟨hf i, hf' i, inferInstanceAs (IsIso (inv (l.f i) ≫ r.f i))⟩
  have cc (i) : v.c i = 𝟙 _ := by
    apply (cancel_epi (l.c i)).mp
    rw [Category.comp_id]
    exact (IsIso.hom_inv_id_assoc ..).trans ((hr i).trans (hl i).symm)
  have ac (i) : Comparable (v.c i) := ⟨hc i, hc i, by rw [cc]; infer_instance⟩
  refine ⟨_, ⟨kl, v.k, fun i => IsIso.hom_inv_id_assoc (l.k i) (r.k i), ck, ?_⟩,
    fl, v.f, fun i => IsIso.hom_inv_id_assoc (l.f i) (r.f i), cf, rfl⟩
  rw [v.price ac ck cf, cc, cc, (hc _).index_self, (hc _).index_self, sub_self, zero_add]


open Probe

lemma charge (hc : Sums p (H S.C))
    (hk : Sums p (H S.K)) (hk' : Sums p (H (S.sat n).K))
    (hf : Sums p (H S.F)) (hn : Adm p N)
    (hw : Adm p W) {f : 𝒬 W ⟶ 𝒬 (H S.F 1)} (iso : IsIso f) :
    Based (H S.F) f ∧
      Toll p S.left.K h.right.K (nu (H S.F) f - index (f ≫ ♭ g)) := by
  let i := (Clip.isoH n).symm
  have a := hn.iso i
  have hs := concentrated h.outside_sat a
  obtain ⟨d, k, t⟩ := h.charges hc hk hk' hf hs
  have := h.power.rational
  have c : Comparable (f ≫ ♭ g) := ⟨hw, hn, by infer_instance⟩
  let y := (f ≫ ♭ g) ≫ ♭ i.hom
  have by' : Based (H (S.sat n).F) y :=
    hs.based (by unfold y; infer_instance) fun j hj => (Q).map_isZero (h.outside_sat j hj)
  have cost : nu (H (S.sat n).F) y = index (f ≫ ♭ g) := by
    have ci : Comparable (♭ i.hom) := ⟨hn, a, by infer_instance⟩
    rw [nu123 (fun j hj => h.outside_sat j (by omega)) hw by',
      index_comp c ci, hn.index_iso,
      RAb.entropy_eq_zero.mpr (h.outside_sat 2 (by decide)),
      RAb.entropy_eq_zero.mpr (h.outside_sat 3 (by decide))]
    simp
  have eq : y = f ≫ ♭ (loc S (n := n) g) := by
    rw [loc, CategoryTheory.Functor.map_comp, ← Category.assoc]; rfl
  rw [eq] at by' cost
  obtain ⟨bf, e⟩ := t.based hw _ h.left_loc f by'
  exact ⟨bf, by rw [← cost, e]; exact k⟩

end Span
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Socket

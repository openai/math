module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Rapid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.NoEscape
import Mathlib.CategoryTheory.Abelian.CommSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol
open scoped ENNReal

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {P : Probe.{0}} {p : ℕ}

/-- Generator in coordinates for the ambient rationalization. -/
def value (p : ℕ) {X : P.RAb} (U : Subobject X) : ℝ :=
  generator p (U:P.RAb) - logDet ((F p).map U.arrow)

variable {R : ℤ → P.RAb} {U V : ∀ n, Subobject (R n)}

abbrev HasValue (p : ℕ) (U V : ∀ n, Subobject (R n)) (i : ZMod 2) : ℝ → Prop :=
  HasSum (fun n : Idx i => value p (U n)-value p (V n))

def altSum (p : ℕ) (U V : ∀ n, Subobject (R n)) : ℝ :=
  (∑' n : Idx 0, (value p (U n)-value p (V n))) -
  (∑' n : Idx 1, (value p (U n)-value p (V n)))

variable [P.Saturated]

open Subobject

lemma adm_kernel_to_local {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z} [Mono f]
    (a : Adm p Y) (r : Frac.IsLocal (some p) Z) (lz : LC Z)
    (e : ExactPair f g) : Adm p X := by
  let q := factorThruImageSubobject g
  have i := tf_adm (tf_sub r _) (a.compact.imageSub lz g)
    (finite_coker_of_epi a.finite_cokernel q)
  apply a.of_exact i (g := q) (f := f)
  rw [← exactPair_comp_mono_iff (imageSubobject g).arrow]
  simpa [q] using e

lemma Rapid.inf (h : Rapid p U) (k : Rapid p V) : Rapid p (fun n => U n ⊓ V n) := by
  apply h.replace <;> intro n <;> have b := inf_isPullback (U n) (V n)
  · exact @adm_kernel_to_local _ _ _ _ _ _ _ _ b.mono_shortComplex'_f
      ((h.adm n).biprod (k.adm n)) (h.rational n) (h.lc n)
      b.exact_shortComplex'.pair
  · have := h.span n
    have := (b.map (F p)).isIso_fst_of_isIso (k.span n)
    rw [← ofLE_arrow (inf_le_left (a := U n)), Functor.map_comp]
    infer_instance

omit [P.Saturated] in
private lemma length_le {X : P.RAb} {A B : Subobject X}
    (e : A ≤ B) {n : ℕ} (c : Adic.scale p n B ≤ A) :
    (cokernel (ofLE _ _ e)).entropy ≤ n * toll p (B:P.RAb) := by
  rw [Adic.scale_nat] at c
  change MapsTo _ _ _ at c
  have w : (p^n • 𝟙 (B:P.RAb)) ≫ 𝟙 _ = c.restrict ≫ ofLE _ _ e := by
    rw [← cancel_mono B.arrow]
    simp
  exact (price_coker_le w).trans (price_coker_power_le ..)

private lemma index_mono {X Y : P.RAb} {f : X ⟶ Y} [Mono f]
    (h : Comparable ((F p).map f)) :
    index ((F p).map f) = (cokernel f).entropy.toReal := by
  rw [index_map h, RAb.entropy_eq_zero.mpr (isZero_kernel_of_mono _),
      ENNReal.toReal_zero, sub_zero]

private lemma map_index {A B : ℤ → P.RAb}
    (a : Sums p A) (b : Sums p B) (f : ∀ n, A n ⟶ B n) (m : ∀ n, Mono (f n))
    (h : ∀ n, Comparable ((F p).map (f n)))
    (fin : ∑' n, (cokernel (f n)).entropy < ⊤) (i : ZMod 2) :
    Comparable ((F p).map (tot.map f i)) ∧
      HasSum (fun n : Idx i => index ((F p).map (f n)))
        (index ((F p).map (tot.map f i))) := by
  let Z n := cokernel (f n)
  have fin (j) : (tot Z j).entropy ≠ ⊤ := ((entropy_tot_le _ _).trans_lt fin).ne
  have s : Sums p Z := fun j => Adm.of_finite (fin j)
  have z (n) : IsZero (Q p (Z n)) := by
    have := (h n).isIso
    have e := (IsSES.cokernel (f n)).map (F p)
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((F p).map (cokernel.π (f n))), comp_id, comp_zero]
    exact e.epi_iff.mp (by infer_instance)
  have t := tot.ses_map (i:=i) (fun n => IsSES.cokernel (f n))
  have := t.mono
  have := (t.map (F p)).epi_iff.mpr ((s.zero z i).eq_of_tgt ..)
  have c : Comparable ((F p).map (tot.map f i)) :=
    ⟨a _, b _, isIso_of_mono_of_epi _⟩
  refine ⟨c, ?_⟩
  have finz n : (Z n).entropy ≠ ⊤ := (h n).lengths.2.1
  have e : cokernel (tot.map f i) ≅ tot Z i :=
    (cokernelIsCokernel _).coconePointUniqueUpToIso t.isCokernel
  rw [index_mono c, RAb.entropy_iso e, entropy_tot, ENNReal.tsum_toReal_eq (fun _ => finz _)]
  specialize fin i
  rw [entropy_tot] at fin
  simp_rw [index_mono (h _)]
  exact ENNReal.hasSum_toReal fin

private def Compare (p : ℕ) (U V : ∀ n, Subobject (R n)) (i : ZMod 2) : Prop :=
  ∃ f : Q p (tot (jar U) i) ⟶ Q p (tot (jar V) i),
    f ≫ (F p).map (enter V i)=(F p).map (enter U i) ∧
    Comparable f ∧ HasValue p U V i (index f)

lemma Rapid.compare_inclusion (h : Rapid p U) (k : Rapid p V) (e : ∀ n, U n ≤ V n)
    (b : ℤ → ℕ) (hb : Bound.Poly (fun n:ℤ => (n:ℝ)) (fun n => (b n:ℝ)))
    (c : ∀ n, n ≠ 0 → Adic.scale p (b n) (V n) ≤ U n)
    (i : ZMod 2) :
    let g := (F p).map (tot.map (fun n => ofLE _ _ (e n)) i)
    Comparable g ∧ HasValue p U V i (index g) := by
  let f n := ofLE _ _ (e n)
  have w n : (F p).map (f n) ≫ (F p).map (V n).arrow = (F p).map (U n).arrow := by
    rw [← Functor.map_comp, ofLE_arrow]
  have m n : Comparable ((F p).map (f n)) := by
    have := k.span n
    have : IsIso ((F p).map (f n) ≫ (F p).map (V n).arrow) := (w n).symm ▸ h.span n
    exact ⟨h.adm n, k.adm n, IsIso.of_isIso_comp_right _ ((F p).map (V n).arrow)⟩
  have fin : ∑' n, (cokernel (f n)).entropy < ⊤ := by
    rw [ENNReal.tsum_eq_add_tsum_ite 0]
    refine ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (m 0).lengths.2.1, ?_⟩
    refine lt_of_le_of_lt ?_ (k.speed b hb)
    apply ENNReal.tsum_le_tsum
    intro n; split
    · exact bot_le
    · exact length_le _ (c _ ‹_›)
  obtain ⟨comp, sums⟩ := map_index h.total k.total f (by intro; infer_instance) m fin i
  refine ⟨comp, sums.congr_fun (fun n => ?_)⟩
  have := k.span n
  have := (m n).isIso
  rw [value, value, index, ← w, (h.adm n).rational.logDet_comp]
  abel

private lemma compare_mono (h : Rapid p U) (k : Rapid p V) (e : ∀ n, U n ≤ V n)
    (b : ℤ → ℕ) (hb : Bound.Poly (fun n:ℤ => (n:ℝ)) (fun n => (b n:ℝ)))
    (c : ∀ n, n ≠ 0 → Adic.scale p (b n) (V n) ≤ U n)
    (i : ZMod 2) : Compare p U V i := by
  refine ⟨_, ?_, h.compare_inclusion k e b hb c i⟩
  rw [← Functor.map_comp, enter, ← tot.map_comp]
  simp_rw [ofLE_arrow]
  rfl

private lemma Compare.sub {W : ∀ n, Subobject (R n)} {i : ZMod 2}
    (a : Compare p W U i) (b : Compare p W V i) : Compare p U V i := by
  obtain ⟨f, ef, cf, sf⟩ := a
  obtain ⟨g, eg, cg, sg⟩ := b
  have := cf.isIso
  have := cg.isIso
  have c : Comparable (inv f ≫ g) := ⟨cf.right, cg.right, inferInstance⟩
  refine ⟨_, ?_, c, ?_⟩
  · rw [assoc, eg, ← ef, IsIso.inv_hom_id_assoc]
  · have w : index (inv f ≫ g) = index g - index f := by
      rw [eq_sub_iff_add_eq, add_comm, ← index_comp cf c, IsIso.hom_inv_id_assoc]
    rw [w]
    exact (HasSum.sub sg sf).congr_fun fun _ => by abel

private lemma via_inf (h : Neighbors p U V) (i : ZMod 2) : Compare p U V i := by
  obtain ⟨l, r, b, hb, c⟩ := h
  refine Compare.sub (compare_mono (l.inf r) l (fun _ => inf_le_left) b hb ?_ i)
    (compare_mono (l.inf r) r (fun _ => inf_le_right) b hb ?_ i)
  · exact fun n hn => le_inf (Adic.scale_le _ (by simp) _) (c n hn).1
  · exact fun n hn => le_inf (c n hn).2 (Adic.scale_le _ (by simp) _)

variable {s : Paired.Sums R} {L M : Jars s}

lemma Neighbors.compare (h : Neighbors p L M) (i) :
    ∃ e : Q p (jars_tot s L i) ≅ Q p (jars_tot s M i),
      (∀ n hn, e.hom ≫ (F p).map (test s M n hn) = (F p).map (test s L n hn)) ∧
      HasValue p L M i (index e.hom) := by
  obtain ⟨f, ef, cf, sf⟩ := via_inf h i
  have := cf.isIso
  refine ⟨asIso f, fun n hn => ?_, sf⟩
  rw [asIso_hom, ← enter_π, ← enter_π, Functor.map_comp, Functor.map_comp, ← assoc, ef]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

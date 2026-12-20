module

public import OAI.NumberTheory.BSD.C06.Formation.Finite
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.Cat.Mat.Reindex

/-!
# Formation: symmetrize

Apply placement families and take finite sums. Each pattern
eventually realizes with scores; renamings eventually have symmetry,
in each layer by permutation of summands.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Frame.FormationProof

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage
open Pattern
open Filter

variable {E : Geo} {R : RankStage} {A : R.C.Obj}
variable {u v : Pattern Unit} {r : ℝ}

section stack

open Obj Copy

variable {I J : Type} [Fintype I] [Finite J]

def stack (p : I → Profile A) : Profile (R.C.copies I A) where
  cut e r := (piSwap (fun _ _ => A)).hom.comap (Cut.pi fun i => (p i).cut e r)

lemma mem_stack (p : I → Profile A) (e : Edge) (r : Row J)
    (x : R.C.copies J (R.C.copies I A)) :
    x ∈ (stack p).cut e r ↔ ∀ i, (fun j => x j i) ∈ (p i).cut e r := .rfl

def perm (σ : Equiv.Perm I) : R.C.copies I A ≅ₒ R.C.copies I A :=
  copiesEquiv σ A

lemma match_stack (σ : Equiv.Perm I) {p q : I → Profile A} (h : ∀ i, p i = q (σ i)) :
    (stack p).Matches (perm σ).hom (stack q) := by
  apply Profile.matches_of_cut
  intro j _ e r
  ext x
  rw [mem_stack, Hom.mem_comap, mem_stack]
  conv_rhs => rw [← σ.forall_congr_right]
  refine forall_congr' fun i => ?_
  rw [h]
  have hx : (fun k => (arrow j (perm σ).hom) x k (σ i)) = (fun k => x k i) := by
    funext k
    change x k (σ.symm (σ i)) = x k i
    rw [σ.symm_apply_apply]
  rw [hx]

variable (m : I → Model E R u.scope A)

def sum : Model E R u.scope (R.C.copies I A) where
  lex := LexMod.pi fun i => (m i).lex
  ad := u.allDiv
  pd := LexMod.GoodPD.pi fun i => (m i).pd
  lin := LexMod.IsLinear.pi fun i => (m i).lin
  point := Iso.pi fun i => (m i).point

lemma sum_euler [EP.EulerAPI] : (sum m).euler = ∑ i, (m i).euler := by
  apply EP.Poly.On.ext_tail (sum m).lex.volEuler_on ((EP.space u.scope).sum_mem fun i _ => (m i).lex.volEuler_on)
  filter_upwards [EP.eventually_goodWidthIn u.scope, EP.eventually_pd u.scope] with W hw pd
  rw [EP.Poly.sum_apply, (sum m).lex.volEuler_eval ((sum m).pd W hw pd)]
  refine (vol_pi _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact ((m i).lex.volEuler_eval ((m i).pd W hw pd)).symm

lemma row_sum (r : Row J) (U V : Width)
    (x : R.C.copies J ((sum m).lex.eval U)) (i : I) :
    r.arrow (sum m).lex U V x i =
      r.arrow (m i).lex U V (fun j => x j i) := by
  let := Fintype.ofFinite J
  rw [Row.arrow, Hom.descPi_apply, Row.arrow, Hom.descPi_apply]
  exact Finset.sum_apply ..

lemma kernel_sum (r : Row J) (x : R.C.copies J (R.C.copies I A)) :
    x ∈ (sum m).kernel r ↔ ∀ i, (fun j => x j i) ∈ (m i).kernel r := by
  simp only [Model.kernel, Row.ker, Hom.mem_comap, Hom.mem_ker]
  constructor
  · intro h i
    have e := congrFun h i
    rw [row_sum] at e
    exact e
  intro h
  funext i
  rw [row_sum]
  exact h i

lemma profile_sum (e : Edge) : (sum m).profile e = stack (fun i => (m i).profile e) := by
  ext j inst a r x
  rw [mem_stack]
  by_cases h : a.a.color = e.a.color ∧ r.Ok E a.scope
  · simp only [Model.profile_cut _ h.1 h.2]
    exact kernel_sum ..
  · simp [Model.profile_cut_bad _ h]
    exact fun _ => Cut.mem_top

end stack

public structure Layers {A : ℕ → R.C.Obj} (T : ∀ n, Tape E R Unit (A n)) (r : ℝ) : Prop where
  model (u : Pattern Unit) : ∀ᶠ n in atTop, ∃ m : Model E R u.scope (A n),
    Ideal r u 1 m.euler ∧ (T n).Fits u m
  symmetry {u : Pattern Unit} {f} : Renames u.scope f →
    ∃ a : ∀ n, A n ≅ₒ A n,
      (∀ e ∈ u.bare, ∀ᶠ n in atTop,
        ((T n).profile () e).Matches (a n).hom ((T n).profile () (e.rename f))) ∧
      ∃ s : Scope, ∀ e : Edge, Disjoint e.scope s → ∀ᶠ n in atTop,
        ((T n).profile () e).Matches (a n).hom ((T n).profile () e)

variable {B : ℕ → Pattern Unit} (P : Placements B)

def seat (n : ℕ) (i : P.I n) (e : Edge) : Edge :=
  e.rename (P.f n i (single e ()))

lemma seat_eq {e : Edge} (he : e ∈ u.bare) (n : ℕ) (i : P.I n) :
    seat P n i e = e.rename (P.f n i u) :=
  Edge.rename_congr (by
    have h := P.mono n i (single_le.mpr (unit_bare.mp he))
    rwa [scope_single] at h)

variable {Z : ℕ → R.C.Obj} (m : ∀ n, Model E R (B n).scope (Z n))

def patch (n : ℕ) : Tape E R Unit (R.C.copies (P.I n) (Z n)) where
  profile _ e := stack fun i => (m n).profile (seat P n i e)

lemma patch_match (n : ℕ) (σ : Equiv.Perm (P.I n)) {e b : Edge}
    (h : ∀ i, seat P n i e = seat P n (σ i) b) :
    ((patch P m n).profile () e).Matches (perm σ).hom ((patch P m n).profile () b) :=
  match_stack σ (fun i => congrArg (m n).profile (h i))

variable [Maker] [EP.EulerAPI]

lemma patched
    (hm : ∀ n, Ideal r (B n) ((Fintype.card (P.I n) : ℝ)⁻¹) (m n).euler) :
    Layers (patch P m) r where
  model u := by
    filter_upwards [P.places u] with n hn
    choose p ideal fit using fun i => (hm n).position (hn i).1 (hn i).2
    refine ⟨sum p, ?_, ?_⟩
    · rw [sum_euler]
      have h := Ideal.sum (fun i (_ : i ∈ Finset.univ) => ideal i)
      rwa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_inv_cancel₀ (by positivity)] at h
    intro e _ he
    rw [profile_sum]
    refine congrArg stack (funext fun i => ?_)
    rw [seat_eq P (unit_bare.mpr he)]
    exact fit i e (scope_sub he)
  symmetry {u f} hf := by
    obtain ⟨σ, hσ, ht⟩ := P.symmetry hf
    refine ⟨fun n => perm (σ n), ?_, u.scope ∪ (u.rename f).scope, ?_⟩
    · intro e he
      filter_upwards [hσ, P.places (u.rename f)] with n h pn
      apply patch_match
      intro i
      rw [seat_eq P he, seat_eq P (renamed_mem hf he)]
      have hg := (pn (σ n i)).1
      rw [scope_rename hf] at hg
      rw [← Edge.rename_comp (hf.mono (bare_scope he))
        (hg.mono (Finset.image_subset_image (bare_scope he)))]
      exact Edge.rename_congr ((h i).symm.mono (bare_scope he))
    intro e d
    rw [Finset.disjoint_union_right] at d
    have hs := ht (single e ()) (by rw [scope_single]; exact d.1) (by rw [scope_single]; exact d.2)
    filter_upwards [hs] with n h
    refine patch_match P m n _ (fun i => Edge.rename_congr ?_)
    simpa only [scope_single] using (h i).symm

public lemma symmetrize (h : Input E R) :
    ∃ r, r < 1 ∧ ∃ (A : ℕ → R.C.Obj) (T : ∀ n, Tape E R Unit (A n)), Layers T r := by
  obtain ⟨r, hr, b⟩ := blocks h
  choose B rich card using fun n : ℕ => b (2 ^ n)
  obtain ⟨P⟩ := exists_placements B card
  choose Z m hm using fun n => (rich n).scale ((Fintype.card (P.I n) : ℝ)⁻¹) (by positivity)
  exact ⟨r, hr, _, _, patched P m hm⟩

end OAI.NumberTheory.BSD.C06.Frame.FormationProof

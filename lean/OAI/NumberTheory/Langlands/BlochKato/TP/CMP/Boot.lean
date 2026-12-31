module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Venue
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Venue.Count
import OAI.NumberTheory.Langlands.BlochKato.TP.Euler
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Lower bound by a small Tate examination

For Tate of order p^n, the defect (length in H² minus length in H¹)
is bounded by n times the defect for Tate of order p, by the long
exact sequence. The boot condition gives examples with defect at
least (log p − ε)n.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

section Filtration

variable {S : Finset VPlace}

open Polynomial in
private lemma all_roots {M : Coef} (φ : M → AlgClosure ℚ)
    (inj : Injective φ) (zero : φ 0 = 1)
    (add : ∀ x y, φ (x+y) = φ x * φ y)
    {k : ℕ} (card : Nat.card M = k) (z) :
    z ^ k = 1 ↔ ∃ x, φ x = z := by
  have pos : 0 < k := card ▸ Nat.card_pos
  let := Fintype.ofFinite M.carrier
  have eq : univ.image φ = nthRootsFinset k 1 := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,-,rfl⟩ := mem_image.mp hz
      have pow (i : ℕ) : φ x ^ i = φ (i • x) := by
        induction i with
        | zero => simp [zero]
        | succ i ih => rw [pow_succ, ih, succ_nsmul, add]
      rw [mem_nthRootsFinset pos, pow, ← card, Nat.card_eq_fintype_card, card_nsmul_eq_zero, zero]
    · rw [card_image_of_injective _ inj, card_univ, ← Nat.card_eq_fintype_card, card]
      exact (Multiset.toFinset_card_le _).trans (card_nthRoots k 1)
  rw [← mem_nthRootsFinset pos, ← eq]
  simp

private lemma step {C A : Coat S} {p n : ℕ} (hp : 0 < p)
    (t : A.dye.Tate p 1) (u : C.dye.Tate p (n+1)) :
    ∃ D : Coat S, ∃ i : D.M →+ C.M, ∃ f : C.M →+ A.M,
      D.dye.Tate p n ∧ D.dye.Maps C.dye i ∧ C.dye.Maps A.dye f ∧
        Injective i ∧ Exact i f ∧ Surjective f := by
  obtain ⟨φ,inj,zero,add,gal⟩ := u.root
  obtain ⟨ψ,inj',zero',add',gal'⟩ := t.root
  have card : Nat.card A.M = p := t.card.trans (pow_one p)
  have r := all_roots φ inj zero add (u.card.trans (pow_succ p n))
  have s := all_roots ψ inj' zero' add' card
  have lift (x) := (s (φ x ^ (p^n))).mp (by rw [← pow_mul]; exact (r _).mpr ⟨x,rfl⟩)
  choose f e using lift
  let f : C.M →+ A.M :=
    ⟨⟨f,inj' (by rw [e,zero,one_pow,zero'])⟩,
      fun x y => inj' (by rw [e,add, mul_pow, add', e, e])⟩
  have e : ∀ x, ψ (f x) = φ x ^ (p^n) := e
  have maps : C.dye.Maps A.dye f := by
    intro g x
    apply inj'
    rw [e, gal, gal', e, map_pow]
  have surj : Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ψ y) (pow_pos hp n)
    obtain ⟨x,hx⟩ := (r z).mp (by rw [pow_mul, hz]; exact (s _).mpr ⟨y,rfl⟩)
    exact ⟨x,inj' (by rw [e,hx,hz])⟩
  let M := Coef.of f.ker
  let i : M →+ C.M := f.ker.subtype
  let a : Dye M := fun g => ((C.dye g).comp i).codRestrict _ (by
    intro x
    change f (C.dye g x.val) = 0
    rw [maps, show f x.val = 0 from x.property, map_zero])
  have good : a.Good S := {
    locallyConstant := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp C.good.locallyConstant g] with h eq
      exact DFunLike.ext _ _ (fun x => Subtype.ext (DFunLike.congr_fun eq x.val))
    one x := Subtype.ext (C.good.one _)
    mul _ _ x := Subtype.ext (C.good.mul _ _ _)
    unram q hq g hg x := Subtype.ext (C.good.unram q hq g hg _) }
  refine ⟨⟨M,a,good⟩, i, f, ⟨?_,?_⟩, fun _ _ => rfl, maps, Subtype.val_injective, ?_, surj⟩
  · have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
    rw [u.card, pow_succ', Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective f surj).toEquiv, card] at h
    exact Nat.eq_of_mul_eq_mul_left hp h.symm
  · exact ⟨fun x => φ x.val, inj.comp Subtype.val_injective, zero,
      fun _ _ => add _ _, fun _ _ => gal _ _⟩
  · intro x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩

end Filtration

section Defect

variable {E : Point}

def delta12 (X : DC E.R) : ℝ :=
  (E.length (X.H 2)).toReal - (E.length (X.H 1)).toReal

private lemma subadd {X Y Z : DC E.R}
    {f : X ⟶d Y} {g : Y ⟶d Z} (s : Short f g)
    (van : Z.Van 0)
    (hx : ∀ n : ℕ, X.betti n ≠ ⊤)
    (hy : ∀ n : ℕ, Y.betti n ≠ ⊤)
    (hz : ∀ n : ℕ, Z.betti n ≠ ⊤) :
    delta12 Y ≤ delta12 X + delta12 Z := by
  have zero : s.δrank 0 = 0 := by
    have e := E.length_range_add_length_ker (s.δ 0 _ rfl)
    exact (add_eq_zero.mp (e.trans (betti_zero van))).1
  have le : X.betti 1 + Z.betti 1 + Y.betti 2 ≤ X.betti 2 + Z.betti 2 + Y.betti 1 := by
    rw [s.betti_eq, s.betti_eq]
    norm_num
    rw [zero, zero_add, add_comm _ (Y.betti 1), add_assoc, add_comm _ (Y.betti 2)]
    exact add_le_add le_rfl (add_le_add le_rfl le_self_add)
  have sum {a b : ℝ≥0∞} : a ≠ ⊤ → b ≠ ⊤ → a+b ≠ ⊤ :=
    fun h k => ENNReal.add_ne_top.mpr ⟨h,k⟩
  have r := ENNReal.toReal_mono (sum (sum (hx 2) (hz 2)) (hy 1)) le
  erw [ENNReal.toReal_add (sum (hx 1) (hz 1)) (hy 2),
    ENNReal.toReal_add (sum (hx 2) (hz 2)) (hy 1),
    ENNReal.toReal_add (hx 1) (hz 1), ENNReal.toReal_add (hx 2) (hz 2)] at r
  have aux {x z y x' z' y' : ℝ} (h : x + z + y' ≤ x' + z' + y) :
      y' - y ≤ (x' - x) + (z' - z) := by linarith only [h]
  exact aux r

end Defect

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {S : Finset VPlace} {h : ℝ}
variable (V : Venue B) (c : Scene S h)
variable [SysAPI]

private lemma tiny (C : Coat S) (card : Nat.card C.M = 1) : delta12 (V.geo c C) = 0 := by
  have : Subsingleton C.M := (Nat.card_eq_one_iff_unique.mp card).1
  have m : C.dye.Maps C.dye (AddMonoidHom.id _) := fun _ _ => rfl
  have ex : Exact (AddMonoidHom.id C.M) (AddMonoidHom.id C.M) :=
    fun i => ⟨fun _ => ⟨i,rfl⟩, fun _ => Subsingleton.elim _ _⟩
  have s := V.map_short c C C C _ _ m m injective_id ex surjective_id
  have z (i) (x : V.geo c C) : (V.geo c C).p i x = 0 := by
    let y : (V.geo c C).part i := ⟨_,(V.geo c C).pp_self i x⟩
    have h : (V.map c C C _ m).part i y = y := Subtype.ext (V.map_id c C m _)
    have e : y = 0 := h.symm.trans (((s.part i).ex y).mpr ⟨y,h⟩)
    exact congrArg Subtype.val e
  have b (i) := betti_zero ((V.geo c C).van_of i (z i))
  simp only [DC.betti] at b
  rw [delta12, b, b, sub_self]

variable [JoinAPI] {p : ℕ}

private lemma bound (hp : 0 < p) (A : Coat S) (t : A.dye.Tate p 1)
    (C : Coat S) (n : ℕ) (u : C.dye.Tate p n) :
    delta12 (V.geo c C) ≤ n * delta12 (V.geo c A) := by
  induction n generalizing C with
  | zero =>
    rw [V.tiny c C (u.card.trans (pow_zero _)), Nat.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨D,i,f,t',m,k,inj,ex,surj⟩ := step hp t u
    rw [Nat.cast_succ, add_mul, one_mul]
    have s := V.map_short c D C A i f m k inj ex surj
    have z := (V.geo c A).van_of 0 ((V.reel c).zero A)
    exact (subadd s z (V.finite c _) (V.finite c _) (V.finite c _)).trans
      (add_le_add (ih D t') le_rfl)

omit [SysAPI] [JoinAPI] in
private lemma small {X : DC E.R} (T : Coef) (scale : W.Scale)
    (fin : E.length (X.H 2) ≠ ⊤)
    (f : W.val T →ₗ[E.R] X.H 2)
    {r : ℝ} (hr : 0 ≤ r)
    (cost : E.length (X.H 1) + E.length f.ker ≤ ENNReal.ofReal r) :
    logCard T ≤ delta12 X + r := by
  have e : ENNReal.ofReal (logCard T) + E.length (X.H 1) ≤
      E.length (X.H 2) + ENNReal.ofReal r := by
    rw [← scale.length, ← E.length_range_add_length_ker f, add_assoc, add_comm _ (E.length (X.H 1))]
    exact add_le_add (E.length_submodule_le _) cost
  have z := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.ofReal_ne_top⟩) e
  have b := (lt_of_le_of_lt cost ENNReal.ofReal_lt_top).ne
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mp b).1,
      ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at z
  unfold delta12
  have pos : 0 ≤ logCard T := Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := T.carrier))
  rw [ENNReal.toReal_ofReal pos] at z
  linarith only [z]

lemma boot_lower (hp : 0 < p) (boot : B.Boot p S) (A : Coat S) (t : A.dye.Tate p 1) :
    Real.log p ≤ delta12 (V.geo c A) := by
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨n,pos,M,T,a,l,v,J,k,c',many,g,hl,u,card,cost⟩ := boot ε ep
  let C : Coat S := ⟨M,a,g⟩
  have lower : n * Real.log p ≤ logCard T := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast card)
  have upper := small T V.scale (show E.length ((V.geo c C).H 2) ≠ ⊤ from V.finite c C 2)
    (V.obstacle c C v l hl) (show 0 ≤ ε * n by positivity)
    ((V.count c C v l hl J c' many).ge.trans cost)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [mul_add, mul_comm _ ε]
  exact (lower.trans upper).trans (add_le_add (V.bound c hp A t C n u) le_rfl)

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

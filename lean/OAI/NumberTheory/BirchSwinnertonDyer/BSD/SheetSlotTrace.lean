module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lens
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Single-wire detection of shifts

Any wire whose width exceeds the shift width detects every saturated arrow.
If the shift width is negative, every arrow is zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3

open P2 Rect SharedCat

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]

namespace Lens

/-- Probe lens: the presentation wire lies in `q`, and shifting `p` gives a
second critical presentation. -/
structure Traces (S : Lens P) (p d q : P) : Prop where
  start : S.Fits p
  top : S.top ≤ q
  finish : S.Fits (q + d)
  hit : S.Matches (p+d)
  width : mass (p+d) = mass S.depth

variable [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C] [Preadditive C]
variable {V W : P ⥤ C} {p d q : P}
variable (hV : Binary 0 V) (hW : Binary 0 W)

include hV hW in
/-- Express one evaluation of a shifted arrow through another. -/
lemma tracing (f : Sat V W d) {S : Lens P} (h : S.Traces p d q) :
    f.app p _ le_rfl =
      S.read V p ≫ V.go h.top ≫ f.app q _ le_rfl ≫ S.read W (q+d) ≫
        (Lens.readIso hW h.hit h.width).inv := by
  have blind {x : P} (hx : S.Fits (x+d)) : S.Blind (x - S.depth + d) := by
    rw [sub_add_eq_add_sub]
    exact hx.blind_sub
  have ha : S.CanAct S d := by
    have hs := h.finish.mono (add_le_add_left h.top d)
    exact ⟨hs, blind hs⟩
  have act : V.go h.top ≫ S.send f q = S.act S f := S.go_send hW f h.top h.finish
  unfold send at act
  rw [← Category.assoc (f.app ..) (S.read W _), ← Category.assoc (V.go _), act,
    read_act_assoc hV hW f ha h.start h.hit.fits (blind h.hit.fits),
    send, Category.assoc, ← readIso_hom hW h.hit h.width, Iso.hom_inv_id, Category.comp_id]

variable [Flexible P]

lemma exists_traces (h : 0 ≤ mass (p+d)) (hw : mass (p+d) ≤ mass q) :
    ∃ S : Lens P, S.Traces p d q := by
  obtain ⟨z, hz, hm, _⟩ := Flexible.fresh (0 : P) le_rfl _ (sub_nonneg.mpr hw)
  let x := q - z
  have hx : mass x = mass (p+d) := by rw [map_sub, hm, sub_sub_cancel]
  let a := p - x
  let b := q + d - x
  let c := p + d - x
  let e := x - (p + d)
  let t := (a ⊔ b ⊔ c ⊔ e)⁺
  obtain ⟨u, hu, hm, off⟩ := Flexible.fresh t (posPart_nonneg _) _ h
  refine ⟨⟨x, u, hu, hx.trans hm.symm⟩, ?_⟩
  have step (y : P) (hy : y ≤ a ⊔ b ⊔ c ⊔ e) : y⁺ ⊓ u = 0 :=
    ((inf_le_inf (posPart_mono hy) le_rfl).trans off.le).antisymm
      (le_inf (posPart_nonneg _) hu)
  exact ⟨step a (le_sup_of_le_left (le_sup_of_le_left le_sup_left)),
    sub_le_self _ hz, step b (le_sup_of_le_left (le_sup_of_le_left le_sup_right)),
    ⟨step c (le_sup_of_le_left le_sup_right), step e le_sup_right⟩, hm.symm⟩

include hV hW in
lemma vanish_through (f : Sat V W d) (hq : f.app q _ le_rfl = 0)
    (hw : mass (p+d) ≤ mass q) : f.app p _ le_rfl = 0 := by
  rcases le_total 0 (mass (p+d)) with h | h
  · obtain ⟨S,s⟩ := exists_traces h hw
    rw [tracing hV hW f s, hq]
    simp
  · exact (hW.zero _ (by simpa using h)).eq_of_tgt _ _

include hV

lemma split_width (p : P) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ mass p) :
    ∃ x y, ∃ (h : x ≤ p) (g : y ≤ p),
      mass x = w ∧ mass y = mass p - w ∧ Duo (V.go h) (V.go g) := by
  obtain ⟨z,hz,mz,_⟩ := Flexible.fresh (0 : P) le_rfl _ (sub_nonneg.mpr hw')
  obtain ⟨u,hu,mu,off⟩ := Flexible.fresh z hz _ hw
  have hm : mass (p-z) = w := by rw [map_sub, mz, sub_sub_cancel]
  let S : Lens P := ⟨p-z, u, hu, hm.trans mu.symm⟩
  have hs : S.Fits p := by
    show (p - (p-z))⁺ ⊓ u = 0
    rw [sub_sub_cancel, posPart_eq_self.mpr hz, off]
  exact ⟨_, _, sub_le_self _ hz, sub_le_self _ hu, hm, by rw [map_sub, mu],
    duo hV hs (sub_le_self _ hz)⟩

lemma small_detect {X : C} {δ : ℝ} (hδ : 0 < δ) (f : V.obj p ⟶ X)
    (hf : ∀ q (h : q ≤ p), mass q ≤ δ → V.go h ≫ f = 0) : f = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (mass p / δ)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing p with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    exact (hV.zero _ (by simpa using hn.le)).eq_of_src _ _
  | succ n ih =>
    rcases le_total (mass p) δ with h | h
    · simpa using hf p le_rfl h
    obtain ⟨x,y,hx,hy,mx,my,i,j,d⟩ := split_width hV p hδ.le h
    have fx := hf x hx mx.le
    have fy : V.go hy ≫ f = 0 := by
      apply ih
      · intro q g w
        rw [V.go_go_assoc, hf q _ w]
      · rwa [my, sub_lt_iff_lt_add, ← add_one_mul, ← Nat.cast_succ]
    rw [← Category.id_comp f, ← d.total, Preadditive.add_comp,
      Category.assoc, Category.assoc, fx, fy, comp_zero, comp_zero, add_zero]

end Lens

end BSD.P3

namespace BSD.SharedCat.Sat

open P2 Rect P3

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]
variable [IsOrderedAddMonoid P] [Flexible P]
variable {C : Type*} [Category* C] [Preadditive C]
variable {V W : P ⥤ C} (hV : Binary 0 V) (hW : Binary 0 W)
variable {d q : P}

include hV hW

lemma eq_zero_of_wire (f : Sat V W d) (hw : mass d < mass q)
    (h : f.app q _ le_rfl = 0) : f = 0 := by
  apply ext'
  intro p
  rw [zero_app]
  apply Lens.small_detect hV (sub_pos.mpr hw)
  intro x g hx
  have van := Lens.vanish_through (p := x) hV hW f h
    (by rwa [map_add, ← le_sub_iff_add_le])
  rw [Functor.go, f.pre,
    ← f.post le_rfl (homOfLE (add_le_add_left g d)), van, zero_comp]

lemma ext_wire {f g : Sat V W d} (hw : mass d < mass q)
    (h : f.app q _ le_rfl = g.app q _ le_rfl) : f = g := by
  rw [← sub_eq_zero]
  exact eq_zero_of_wire hV hW _ hw (by rw [sub_app, h, sub_self])

lemma eq_zero_of_mass_neg (f : Sat V W d) (hw : mass d < 0) : f = 0 :=
  eq_zero_of_wire hV hW f (q := 0) (by simpa) ((hV.zero 0 (by simp)).eq_of_src _ _)

end BSD.SharedCat.Sat

end OAI.NumberTheory.BirchSwinnertonDyer

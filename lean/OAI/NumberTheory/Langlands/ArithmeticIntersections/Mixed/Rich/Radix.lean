module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Fresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.Base.TransportAPI
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.PlaceBasics

/-!
# Moving-place construction of spare places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich
open Arith Filter
open scoped Topology

private theorem varying (α : Type*) [Infinite α] :
    ∃ f : ℝ → ℕ → α, (∀ x a, ∀ᶠ n in UFrame.omega.f, f x n ≠ a) ∧
      Pairwise fun x y => ∀ᶠ n in UFrame.omega.f, f x n ≠ f y n := by
  let i : ℕ × ℚ ↪ α := Function.Embedding.trans
    ⟨Encodable.encode, Encodable.encode_injective⟩ (Infinite.natEmbedding _)
  have ex (x : ℝ) : ∃ s : ℕ → ℚ, Tendsto (fun n => (s n : ℝ)) atTop (𝓝 x) := by
    obtain ⟨y,hy,h⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    choose s hs using hy
    exact ⟨s, h.congr fun n => (hs n).symm⟩
  choose s hs using ex
  refine ⟨fun x n => i (n,s x n), fun x a => ?_, fun x y h => ?_⟩
  · have inj : Function.Injective (fun n => i (n,s x n)) :=
      fun _ _ e => (Prod.mk.inj (i.injective e)).1
    apply UFrame.omega_le_atTop
    rw [← Nat.cofinite_eq_atTop]
    exact inj.tendsto_cofinite.eventually (show ∀ᶠ b in cofinite, b ≠ a from
      (Set.finite_singleton a).compl_mem_cofinite)
  · apply UFrame.omega_le_atTop
    filter_upwards [((hs x).sub (hs y)).eventually_ne (sub_ne_zero.mpr h)] with n ne
    exact fun e => ne (sub_eq_zero.mpr (by rw [(Prod.mk.inj (i.injective e)).2]))

open scoped Ac in
theorem link_lim {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
    {v w : ∀ i, (R i).Place} {x y : S.Place}
    (f : PlaceBridge p v x) (g : PlaceBridge p w y) (L : ∀ i, (v i).Link (w i))
    (hv : ∀ i, (v i).weight = x.weight) (hw : ∀ i, (w i).weight = y.weight) :
    Nonempty (x.Link y) := by
  let j {a b} (h : x.weight * a = y.weight * b) (i) :=
    (L i).iso (a := a) (b := b) (by rw [hv, hw, h])
  refine ⟨⟨fun {a b} h => (f.line a).morIso (g.line b) (j h), ?_, ?_⟩⟩
  · intro h
    change (f.line 0).mor (g.line 0) (fun i => (j h i).hom) ≫ₐ _ = _
    erw [← f.mor_lineUnit, ← g.mor_lineUnit, ← Bridge.mor_seq]
    exact congrArg _ (funext fun i => (L i).zero _)
  · intro a b c a' b' c' h h' ha hb hc
    change _ ≫ₐ (f.line c).mor (g.line c') (fun i => (j hc i).hom) =
      ((f.line a).mor (g.line a') (fun i => (j ha i).hom) ⊗ₐ
        (f.line b).mor (g.line b') (fun i => (j hb i).hom)) ≫ₐ _
    erw [← f.mor_lineMul, ← g.mor_lineMul, ← Bridge.mor_tMap, ← Bridge.mor_seq, ← Bridge.mor_seq]
    exact congrArg _ (funext fun i => (L i).mul h h' ..)

open Cardinal

theorem spare [PlaceBridgeAPI] [Base.HaveHome] (B : Base) [B.Valid]
    (L : ∀ a b, Nonempty ((B.rat a).Link (B.rat b))) :
    ∃ v, Spare B v := by
  obtain ⟨r⟩ := B.nonempty_home UFrame.omega (by simp; exact aleph0_le_continuum)
  obtain ⟨f,hf,hg⟩ := varying (Place ℚ)
  let u x n := B.rat (f x n)
  have hw x : Tendsto (fun n => (u x n).weight) UFrame.omega.f (𝓝 1) := by
    simp [u]
  choose v g using fun x => PlaceBridgeAPI.paired r.p (u x) zero_lt_one (hw x)
  let b x := (g x).some
  let a y := r.place ⊥ (botPlace y)
  have cop {x y} (h : x ≠ y) : (v x).Coprime (v y) := PlaceBridgeAPI.coprime (b x) (b y)
    ((hg h).mono fun n hn => Base.Regular.coprime _ (botPlace_injective.ne hn))
  refine ⟨v, ?_, fun x => tendsto_nhds_unique (b x).weight (hw x), @cop, ?_, ?_⟩
  · intro x y h
    by_contra hn
    have c := cop hn
    rw [h] at c
    have t := (v y).isLocal_window 0 1
    have q := B.R.deg_eq_zero.mpr (c.isZero t t)
    rw [(v y).deg_window] at q
    have w := (v y).weight_pos
    simp [width, w.ne'] at q
  · exact fun x y => PlaceBridgeAPI.coprime (b x) (a y)
      ((hf x y).mono fun n hn => Base.Regular.coprime _ (botPlace_injective.ne hn))
  · intro x y
    exact link_lim (b x) (a y) (fun n => (L (f x n) y).some)
      (fun _ => by simp [u, tendsto_nhds_unique (b x).weight (hw x)]) (fun _ => rfl)

private theorem under_eq {R : Arith} {v w : R.Place} (h : v.Under w)
    (e : v.weight = w.weight) : v = w := by
  have q t (ht : 0 ≤ t) : v.twist t = w.twist t := by
    apply Twist.ext
    change v.path t = w.path t
    by_contra ne
    have l := Form.deg_strictMono (lt_of_le_of_ne (h t ht) ne)
    rw [v.path_deg, w.path_deg, e] at l
    exact lt_irrefl _ l
  have p : v.path = w.path := by
    ext1 t
    suffices v.twist t = w.twist t from congrArg Twist.form this
    rcases le_total 0 t with ht | ht
    · exact q t ht
    · simpa using q (-t) (neg_nonneg.mpr ht)
  cases v; cases w; cases p; cases e; rfl

/-- Any ordinary weight-one reference is among those in `Spare`. -/
theorem eq_rat (B : Base) [B.Regular] {F : LField} (v : Place F)
    (h : (B.place F v).weight = 1) :
    B.place F v = B.rat (v.restrict (algebraMap ℚ F)) :=
  under_eq ((B.groups_rat F _).under ⟨v, rfl⟩) (h.trans (B.weight_rat_place _).symm)

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

module
public import OAI.NumberTheory.Beal.Cone.Batch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y : Type} [Finite X]
variable {t u : Fam L.K X} {b c : Body L X}

/-- A simulation gives a (possibly non-strict) price decrease for totals. -/
theorem val_le_of_sim (h : t.Sim L.int u) :
    L.price.val u.lay u.total ≤ L.price.val t.lay t.total := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite t.idx
  obtain ⟨k,hk,e⟩ := Fam.sim_iff.mp h
  apply L.price.mono_kernel (hk.hom L.int.subtype) (fun i => (k i).property)
  intro j
  simp only [Fam.total_apply,e,Finset.sum_mul]
  exact Finset.sum_comm

theorem ord_eq (h : b.Gen t) : b.ord = L.price.real t.lay t.total :=
  congrArg (WithBot.unbotD 0) <| le_antisymm
    (val_le_of_sim (h.sim b.out_gen.mem))
    (val_le_of_sim (b.out_gen.sim h.mem))

theorem sep_sim_view (h : b.Gen t) (hb : b.Sep) :
    ∃ V : View Plane X, V.Separates ∧ t.Sim L.int (Fam.view L.K V) := by
  obtain ⟨V,hb,hV⟩ := hb
  exact ⟨V,fun _ _ => hV _ _,
    ((view_gen ..).le_iff h).mp ((le_add_of_nonneg_left b.nonneg).trans hb)⟩

/-- Separation ensures totals are nonzero. -/
theorem total_ne_zero [Nonempty X] (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0 := by
  let := Fintype.ofFinite X
  obtain ⟨V,hV,hs⟩ := sep_sim_view h hb
  intro he
  have hle := val_le_of_sim hs
  rw [L.price.val_eq_bot.mpr he, le_bot_iff, L.price.val_eq_bot] at hle
  have := congrFun hle (V.encode (Classical.arbitrary X))
  simp [Fam.total_apply, Fam.view, Fam.basis, hV.injective.eq_iff] at this

theorem val_ord [Nonempty X] (h : b.Gen t) (hb : b.Sep) :
    L.price.val t.lay t.total = ↑b.ord := by
  rw [ord_eq h]
  exact L.price.val_eq_real _ (total_ne_zero h hb)

theorem ord_mono [Nonempty X] (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord := by
  rw [← WithBot.coe_le_coe, ← val_ord b.out_gen hb]
  exact (val_le_of_sim ((b.out_gen.le_iff c.out_gen).mp h)).trans (L.price.val_le_real ..)

theorem ord_equiv [Finite Y] (b : Body L Y) (e : X ≃ Y) :
    (b.comap e).ord = b.ord := by
  have et : (b.out.comap e).total = b.out.total :=
    funext fun i => finsum_comp_equiv e (f := fun x => b.out.coeff x i)
  rw [ord_eq (b.out_gen.comap e), et]
  rfl

theorem ord_shift (b : Body L X) (a : Plane) : (b.shift a).ord = b.ord :=
  (ord_eq (b.out_gen.map (· + a))).trans (L.price.translation ..)

theorem ord_prod [Finite Y] [Nonempty X] [Nonempty Y] {c : Body L Y}
    (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have et : ((b.out.comap Prod.fst).tmul (c.out.comap Prod.snd)).total =
      tmul b.out.total c.out.total := by
    funext i
    rw [Fam.total_apply, Fintype.sum_prod_type, tmul_apply, Fam.total_apply, Fam.total_apply,
      Finset.sum_mul_sum]
  rw [ord_eq ((b.out_gen.comap Prod.fst).add (c.out_gen.comap Prod.snd)), et]
  exact L.price.real_tmul _ _ (total_ne_zero b.out_gen hb) (total_ne_zero c.out_gen hc)

theorem ord_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord := by
  let (i : ι) := Fintype.ofFinite (X i)
  have et : (Fam.tpi fun i => (b i).out.comap (fun x : ∀ i, X i => x i)).total =
      tpi fun i => (b i).out.total := by
    funext p
    simp only [tpi,Fam.total_apply,Fintype.prod_sum]
  rw [ord_eq (gen_sum (fun i => (b i).out_gen.comap (fun x : ∀ i, X i => x i))), et]
  exact L.price.real_tpi _ (fun i => total_ne_zero (b i).out_gen (hb i))

theorem ord_taps (L : PriceModel) (X : Type) [Finite X] [Nonempty X]
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S (id : X → X)).ord = Flat.width S * Real.log (Nat.card X) := by
  let := Fintype.ofFinite X
  let V : View Plane X := .copies S id
  have hg : (taps L S (id : X → X)).Gen (Fam.view L.K V) := view_gen ..
  have et : (Fam.view L.K V).total =
      ∑ x : X, fun i => if i = V.encode x then (1 : L.K) else 0 := by
    funext i
    rw [Fam.total_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  rw [← WithBot.coe_eq_coe, ← val_ord hg (sep_taps hs), et]
  refine (L.price.val_label_soft (L := V.layout) hs ?_ ?_).trans ?_
  · rw [V.supp_layout]; exact View.supp_copies ..
  · exact fun a ha _ _ h => (V.rel_layout_encode ..).mp h ha
  · rw [soft_const,zero_add,Nat.card_eq_fintype_card]

end OAI.NumberTheory.Beal.Cone.Proof

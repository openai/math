module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Braid
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Parts
import OAI.NumberTheory.Langlands.Cuts.SplitCutsIdem
import OAI.NumberTheory.Langlands.TriSum
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Deficit

/-!
# Pay relation for graded pairs

From idempotent braid → frame on columns → towers on cones →
deficit bound. We package the conclusion in `Pay`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

open scoped Ac
open Mor

section actions

variable {Λ R : Type} [Finite Λ] [Ring R] {P : Panel Λ R}

private def diagonal (v : P.Action) : R →+* Mor (bipro P.J) (bipro P.J) where
  toFun r := bipro.map (fun i => v.target i r)
  map_zero' := bipro.ext_in (by simp)
  map_one' := bipro.ext_in (by simp [one_def])
  map_add' x y := bipro.ext_in (by simp [seq_add, add_seq])
  map_mul' x y := bipro.ext_in (by simp [mul_def])

private def wraps (v : P.Action) : Wraps P.column where
  src := v.source
  tgt := diagonal v
  add x y := by apply bipro.ext_in; simp [Panel.column, ←v.plays, add_seq]
  roll x p q := by
    change _ = _ ≫ₐ _ ≫ₐ bipro.map _
    apply bipro.ext_in
    simp [Panel.column, ←v.plays, mul_def, v.natural]
    intro i
    rw [← seq_assoc (v.source (x i)), v.natural, seq_assoc]

end actions

open CategoryTheory Limits

section triangles

variable {C : TriCat.{0}} {X Y U V : C.ac}

private def cap (f : Mor X Y) : C := C.coneObj f.untri

private lemma change_cap (f : Mor X Y) (g : Mor U V)
    (s : IsoA X U) (t : IsoA Y V)
    (h : f ≫ₐ t.hom = s.hom ≫ₐ g) :
    Nonempty (cap f ≅ cap g) := by
  obtain ⟨k, hk⟩ := C.coneObj_tri f.untri
  have : C.tri g.untri (t.untri.inv ≫ k) :=
    hk.of_iso s.untri t.untri (.refl _) h
  exact ⟨(this.cone_iso (C.coneObj_tri g.untri).choose_spec).choose⟩

private lemma mathblock {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V) :
    (biprod.fst ≫ f) ≫ biprod.inl +
      (biprod.snd ≫ g) ≫ biprod.inr = biprod.map f g := by
  apply biprod.hom_ext' <;> simp [Preadditive.comp_add]

private lemma block (f : Mor X Y) (g : Mor U V) :
    Nonempty (cap (bip.map f g) ≅ cap f ⊞ cap g) := by
  have h : (bip.map f g).untri = biprod.map f.untri g.untri :=
    mathblock _ _
  unfold cap
  rw [h]
  exact ⟨((C.coneObj_tri _).choose_spec.cone_iso
    ((C.coneObj_tri _).choose_spec.biprod_map (C.coneObj_tri _).choose_spec)).choose⟩

private lemma dead (X : C.ac) : IsZero (cap (aid X)) :=
  (C.coneObj_tri (𝟙 _)).choose_spec.iso₁_iff.mp inferInstance

private def shear (w : Mor U Y) : IsoA (bip Y U) (bip Y U) where
  hom := aid _ + bip.snd ≫ₐ w ≫ₐ bip.inl
  inv := aid _ - bip.snd ≫ₐ w ≫ₐ bip.inl
  hom_inv := by simp [add_seq, seq_sub]
  inv_hom := by simp [seq_add, sub_seq]

private lemma fold (f : Mor X Y) (g : Mor U V) (w : Mor U Y) :
    C.ext (cap f) (cap (corner f g w)) (cap g) := by
  let a := bip.map f (aid U)
  let b := bip.map (aid Y) g
  let s := shear w
  have e := (change_cap a (a ≫ₐ s.hom) (.refl _) s (by simp)).some
  have l := (C.biprod_tri (cap f) _).ext.iso₁ (dead U)
  have r := (C.biprod_tri _ (cap g)).ext.iso₂ (dead Y)
  have fact : corner f g w = (a ≫ₐ s.hom) ≫ₐ b := by
    apply bip.ext_out <;>
      simp [corner, a, b, s, shear, seq_add, add_seq, add_comm]
  rw [fact]
  exact (C.coneObj_oct (a ≫ₐ s.hom).untri b.untri).of_iso
    (e.symm ≪≫ (block _ _).some ≪≫ l.some.symm) (.refl _)
    ((block _ _).some ≪≫ r.some)

private lemma tower (p : Price C) {f g : Mor X Y} (h : Frame f g) :
    ∃ m, C.Layers (cap f) m ∧ C.Layers (cap g) m ∧
      (m.map p.mass).sum = p.mass (cap g) := by
  induction h with
  | same => exact ⟨_, .single _, .single _, by simp⟩
  | iso _ s t u v ha hb ih =>
    obtain ⟨m, j, k, e⟩ := ih
    have l := (change_cap _ _ s u ha).some
    have r := (change_cap _ _ t v hb).some
    exact ⟨m, j.of_iso l, k.of_iso r, e.trans (p.mass_iso r)⟩
  | @step _ _ _ _ a b _ z w ih =>
    obtain ⟨m, j, k, e⟩ := ih
    have iso := (block b z).some
    refine ⟨_, .step (fold _ _ _) j,
      (.of_iso (.step (C.biprod_tri _ _).ext k) iso.symm), ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, e, p.mass_iso iso, p.mass_biprod, add_comm]

end triangles

/-! ## Deficit relation -/

open scoped Real

@[expose] public section

def Pay (K : ℝ) (x y : Score) : Prop :=
  x.1 ≤ y.1 ∧ ∀ b, ‖x.2 b - y.2 b‖ ≤ 2 * K * √(y.1 * (y.1 - x.1))

lemma Pay.eq {K : ℝ} {x y : Score} (h : Pay K x y) (e : x.1 = y.1) :
    x = y :=
  Prod.ext e (funext fun b => by simpa [e, sub_eq_zero] using h.2 b)

lemma pays {Λ R : Type} [Finite Λ] [Ring R] {P : Panel Λ R}
    {K a : ℝ} (act : P.Active K a)
    {x y : Λ → R} (h : Graded x y) :
    Pay K (P.score x) (P.score y) := by
  have cut : Cuttable P.C.ac := by
    intro W e he
    obtain ⟨Z, i, p, hi, hp⟩ := P.price.idempotent (e := e.untri) he
    exact ⟨P.C.pack Z, ⟨i, p, hp⟩, hi⟩
  have frame := (wraps act.action.some).graded h cut
  obtain ⟨m, j, k, e⟩ := tower P.price frame
  change P.C.Layers (P.cone x) m at j
  change P.C.Layers (P.cone y) m at k
  change _ = P.price.mass (P.cone y) at e
  refine ⟨(P.price.mass_layers j).trans_eq e, fun b => ?_⟩
  have d := act.capped.deficit (1/2) b j
  have d' := act.capped.deficit (1/2) b k
  rw [e] at d d'
  simp only [sub_self, mul_zero, Real.sqrt_zero, norm_le_zero_iff, sub_eq_zero] at d'
  rw [d'] at d
  have charge (z) : P.y (P.C.unpack (bipro P.J)) =
      P.y (P.C.unpack P.W) + P.y (P.cone z) :=
    act.capped.charge (P.C.coneObj_ext (P.column z).untri)
  simp only [Panel.score, measure]
  rw [add_left_cancel ((charge x).symm.trans (charge y)), sub_sub_sub_cancel_left]
  exact d

open Filter Topology

lemma pay_limit {I : Type} {F : Filter I} [F.NeBot] {K : ℝ}
    {x y : I → Score} {X Y : Score}
    (hx : Tendsto x F (𝓝 X)) (hy : Tendsto y F (𝓝 Y))
    (h : ∀ᶠ i in F, Pay K (x i) (y i)) : Pay K X Y :=
  ⟨le_of_tendsto_of_tendsto hx.fst_nhds hy.fst_nhds (h.mono fun _ e => e.1),
   fun b => le_of_tendsto_of_tendsto
    (((tendsto_pi_nhds.mp hx.snd_nhds b).sub (tendsto_pi_nhds.mp hy.snd_nhds b)).norm)
    ((hy.fst_nhds.mul (hy.fst_nhds.sub hx.fst_nhds)).sqrt.const_mul _)
    (h.mono fun _ e => e.2 b)⟩

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

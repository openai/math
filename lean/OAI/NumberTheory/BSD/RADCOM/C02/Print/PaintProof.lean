module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Victory
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.PushesGets

/-!
# Laws of rational-box points

Derive from printer deck computation rules on raw inputs. In particular
free box conversion (over the rationals) implies order, because the
matrix gives conversions in the coefficient fields at cost tending to zero.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil G AR T
open Filter Layout Stamp
open scoped Classical

variable {τ : Type} {K : Type} [Field K] {I : Type 1}

namespace QBox
open Print
variable {A E : Type}

public theorem near_toGen (x : QBox A E) (K : Type) [Field K] (u : Ultrafilter I) :
    Near u (fun _ => x.toGen K) := by
  refine fun ε hε => .of_forall fun _ p hp => ?_
  rw [show p = 0 from x.supp_toGen K hp, norm_zero]
  exact hε.le

private theorem sumView_center {J : Type} [Finite J] (x : J → QBox A E) :
    Gen.sumView ∅ (fun j => (x j).toGen K) = OAI.NumberTheory.ExtendedRiemannHypothesis.View.atom 0 _ := by
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext ?_
  rintro p ⟨i,c⟩ ⟨j,d⟩
  constructor
  · rintro h rfl
    obtain ⟨e, hd⟩ := h (.inl rfl)
    change j = i at e
    subst j
    obtain rfl : c = d := hd rfl
    rfl
  · intro h hp
    have hp0 : p = 0 := by
      rcases hp with h|h|h
      · exact h
      · simp at h
      obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
      exact (x j).supp_toGen K h
    cases h hp0
    exact ⟨rfl, fun _ => rfl⟩

@[instance_reducible] private def sigma (x : Bool → QBox A E) : QBox A E where
  C := Σ i, (x i).C
  s c := (x c.1).s c.2
  col c := (x c.1).col c.2

private theorem toGen_sigma (x : Bool → QBox A E) :
    (sigma x).toGen K = Gen.concat ∅ (fun i => (x i).toGen K) := by
  unfold toGen sigma Gen.concat
  congr 1
  exact (sumView_center x).symm

private theorem toGen_stack (k : Slots) (x : k → QBox A E) :
    (stack k x).toGen K = stackGenY k (fun i => (x i).toGen K) := by
  unfold toGen stack stackGenY stackGen Gen.rows
  congr 1
  · exact (sumView_center x).symm
  · ext ⟨⟨i,a⟩,u⟩ ⟨j,c⟩
    simp
    split <;> simp

private theorem toGen_prod [CharZero K] {B F : Type} (x : QBox A E) (y : QBox B F) :
    (x.prod y).toGen K = ((x.toGen K).prod (y.toGen K)).rows (Equiv.prodProdProdComm ..) := by
  unfold toGen prod Gen.prod Gen.rows
  congr 1
  · refine OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext ?_
    rintro p ⟨a,b⟩ ⟨c,d⟩
    simp [imp_and]
  · ext ⟨⟨a,b⟩,⟨i,j⟩⟩ ⟨c,d⟩
    exact Rat.cast_mul ..

end QBox

namespace Print.Printer

variable [Nonempty I] [CharZero K] {S : Setup K I} {D : Decor τ} (F : Printer S D) [F.Ink]

public theorem tint_mono [Gen.GetsRules] [WidthRules]
    {L : Layout τ} {i : Slots} {x y : QBox i (D.Let L)} (h : x ≤ y) :
    F.tint L i x ≤ F.tint L i y := by
  exact (Ink.deck_le_iff (F := F) (A := D.rows (Rows.copy I i) L)
    (x.near_toGen K S.u) (y.near_toGen K S.u)).mpr (by
    have h' : x ≤ y.shift 0 := h.trans <| QBox.le_of_columns fun c =>
      ((y.shift 0).column c).down (add_zero (y.s c)).ge
    intro ε hε
    filter_upwards [QBox.eventually_push S h' hε] with j hj
    exact ⟨∅, by simp, hj.gets (S.na j)⟩)

public theorem tint_units (L : Layout τ) (i : Slots) :
    F.tint L i (QBox.units ..) = (F.Y _ L).o := by
  simp_rw [tint, QBox.toGen_units]
  exact Ink.deck_wire ..

public theorem tint_shift (L : Layout τ) (i : Slots) (x : QBox i (D.Let L)) (s : ℝ) :
    F.tint L i (x.shift s) = (F.Y _ L).lift (F.tint L i x) s :=
  Ink.deck_shift (F := F) (A := D.rows (Rows.copy I i) L)
    (x.near_toGen K S.u) s

private theorem tint_sigma (L : Layout τ) (i : Slots) (x : Bool → QBox i (D.Let L)) :
    F.tint L i (QBox.sigma x) = F.tint L i (x false) ⊔ F.tint L i (x true) := by
  simp_rw [tint, QBox.toGen_sigma]
  exact Ink.deck_concat (F := F) (A := D.rows (Rows.copy I i) L)
    (fun i _ => (x i).toGen K) (fun i => (x i).near_toGen K S.u)

public theorem tint_concat [Gen.GetsRules] [WidthRules]
    (L : Layout τ) (i : Slots) (x y : QBox i (D.Let L)) :
    F.tint L i (x.concat y) = F.tint L i x ⊔ F.tint L i y := by
  refine le_antisymm ?_ (sup_le (F.tint_mono (x.le_concat_left y))
    (F.tint_mono (x.le_concat_right y)))
  let z := QBox.sigma (fun b => cond b y x)
  rw [← show F.tint L i z = F.tint L i x ⊔ F.tint L i y from F.tint_sigma ..]
  refine F.tint_mono (QBox.concat_le ?_ ?_)
  · exact QBox.le_of_columns fun c => z.column ⟨false,c⟩
  · exact QBox.le_of_columns fun c => z.column ⟨true,c⟩

private theorem tint_deck {L : Layout τ} {i : Slots} (x : QBox i (D.Let L))
    {A : Rows I} (g : A.Gate (D.rows (Rows.copy I i) L))
    (y : ∀ a, Gen K (A a)) (h : ∀ a, x.toGen K = (y a).rows (g a).symm) :
    F.tint L i x = F.perm g (F.deck A y) := by
  have hx := x.near_toGen K S.u
  unfold tint
  rw [funext h] at hx ⊢
  exact Ink.deck_perm g (show Near S.u y from hx)

public theorem tint_reindex (L M : Layout τ) (i j : Slots) (x : QBox i (D.Let L))
    (e : i ≃ j) (h : Hom L M) :
    F.tint M j ((x.perm e).relabel (h.relabel _)) =
      F.permY (fun _ => e) h (F.tint L i x) :=
  F.tint_deck _ _ _ (fun _ => rfl)

public theorem tint_prod (L M : Layout τ) (i j : Slots)
    (x : QBox i (D.Let L)) (y : QBox j (D.Let M)) :
    F.tint (L ++ₗ M) (i.prod j) ((x.prod y).relabel (pack L M D.alpha)) =
      F.prodY (F.tint L i x) (F.tint M j y) := by
  unfold prodY tint
  rw [← Ink.deck_prod]
  · refine F.tint_deck _ _ _ fun _ => ?_
    change ((x.prod y).toGen K).rows
      (Equiv.prodCongr (Equiv.refl _) (pack L M D.alpha).symm) = _
    rw [QBox.toGen_prod]
    rfl
  · exact x.near_toGen K S.u
  · exact y.near_toGen K S.u

public theorem tint_stack (L : Layout τ) (k i : Slots) (x : k → QBox i (D.Let L)) :
    F.tint L (k.prod i) (QBox.stack k x) =
      F.stkY k (fun a => F.tint L i (x a)) := by
  unfold stkY tint
  rw [← Ink.deck_stack]
  · exact F.tint_deck _ _ _ (fun _ => QBox.toGen_stack ..)
  · exact fun _ => QBox.near_toGen _ _ _

open Mark

private abbrev u := Slots.of Unit
private abbrev addU (i : Slots) := (Equiv.prodPUnit i).symm

private theorem tint_mix (L : Layout τ) (i : Slots) (x : QBox i (D.Let L)) (g : i.GLQ) :
    F.tint L (i.prod u) ((x.mix g).perm (addU i)) =
      F.mixY i g (A := Rows.unit I) (F.tint L (i.prod u) (x.perm (addU i))) := by
  let z := x.perm (addU i)
  have he (v : i → ℚ) (a : i) :
      g v a = ∑ j, entry i g a j * v j := by
    have hv : v = ∑ j, v j • Pi.single j 1 := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp [entry, mul_comm]
  unfold mixY tint
  rw [← Ink.deck_perm, ← Ink.deck_mix]
  · refine F.tint_deck _ _ _ fun _ => ?_
    unfold Gen.rows QBox.toGen QBox.perm QBox.mix mixGen
    congr 1
    ext ⟨⟨a,⟨⟩⟩,b⟩ c
    change (g (fun j => x.col c j b) a : K) =
      ∑ j, (entry i g a j : K) * (x.col c j b : K)
    simp [he]
  · exact z.near_toGen K S.u
  · exact z.near_toGen K S.u

variable [F.Warm] [F.Core]

private theorem paint_reindex (L M : Layout τ) (i j : Slots) (x : QBox i (D.Let L))
    (e : i ≃ j) (h : Hom L M) (hx : x.Good) :
    F.paint M j ((x.perm e).relabel (h.relabel _)) =
      ((Rows.frame I).perm i j e ⌣ₘ h) ▷ᵍ F.paint L i x := by
  rw [paint, tint_reindex]
  exact Core.pt_perm _ _ (F.tint_hot _ _ _ hx)

private theorem paint_cancel (L : Layout τ) (i : Slots) (x : QBox i (D.Let L))
    (hx : x.Good) :
    (cancel (Rows.frame I) i L)⁻¹ᵍ ▷ᵍ F.paint L i x =
      F.paint L (i.prod u) (x.perm (addU i)) :=
  (F.paint_reindex L L i (i.prod u) x (addU i) (.refl L) hx).symm

public theorem paint_prod (L M : Layout τ) (i j : Slots)
    (x : QBox i (D.Let L)) (y : QBox j (D.Let M)) (hx : x.Good) (hy : y.Good) :
    F.paint (L ++ₗ M) (i.prod j) ((x.prod y).relabel (pack L M D.alpha)) =
      F.paint L i x ⊗ᵍ F.paint M j y := by
  rw [paint, tint_prod]
  exact Core.pt_prod (F.tint_hot _ _ _ hx) (F.tint_hot _ _ _ hy)

public theorem paintLaws [Gen.GetsRules] [WidthRules] : Enlarge.BoxLaws F.paint where
  mono _ _ _ _ hx hy h :=
    Core.pt_mono (F.tint_hot _ _ _ hx) (F.tint_hot _ _ _ hy) (F.tint_mono h)
  units _ _ := by rw [paint, tint_units]; exact Core.pt_o ..
  shift _ _ _ _ hx := by rw [paint, tint_shift]; exact Core.pt_shift (F.tint_hot _ _ _ hx) _
  perm L i j e x hx := F.paint_reindex L L i j x e (.refl L) hx
  stack L k i x hx := by
    rw [paint, tint_stack]
    refine (Core.pt_stk _ _ (fun a => F.tint_hot _ _ _ (hx a))).trans ?_
    exact (F.W.act_id _).symm
  mix L i g x hx := by
    rw [F.paint_cancel _ _ _ (hx.mix g), F.paint_cancel _ _ _ hx, paint, tint_mix]
    exact Core.pt_mix i g (A := Rows.unit I)
      (F.tint_hot _ (i.prod u) _ (hx.perm (addU i)))
  relabel L M i h x hx := F.paint_reindex L M i i x (.refl _) h hx
  prod L M i j x y hx hy := by
    rw [F.paint_prod _ _ _ _ _ _ hx hy]
    exact (F.W.act_id _).symm

end Print.Printer

public theorem Print.paintLawsAPI [GetsAPI] [WidthAPI] :
    Print.PaintLawsAPI where
  paintLaws F _ _ _ := F.paintLaws

end OAI.NumberTheory.BSD.RADCOM

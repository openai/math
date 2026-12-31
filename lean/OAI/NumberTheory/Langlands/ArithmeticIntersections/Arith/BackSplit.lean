module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackWire
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.IsoA.MapFlag
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# Bringing a splitting back
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open Cardinal Filter

variable {G : Type} [MeasurableSpace G] [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  [StandardBorelSpace G]

variable {R S : Arith} [R.NeutralTensor] {X : R.N} {p : R.wires.Label (X ⊗ₒ X) G}

@[expose] def ClearSplits (p : R.wires.Label (X ⊗ₒ X) G) : Prop :=
  ∃ u, R.wires.Splits X p u ∧ ∀ D, R.wireDeg (u.cell D) = 0

private theorem bring [Coherent R] (n : Map R R)
    (b : IsoA (n.c (R.ofN X).obj) (R.ofN X).obj)
    (e : IsoA (n.g (R.nGen X)) (R.nGen X))
    (f : IsoA (n.g (R.nGen (X ⊗ₒ X))) (R.nGen (X ⊗ₒ X)))
    (hb : (n.bundle (R.ofN X)).map (R.ofN X) b.hom = e.hom)
    (hf : (n.gT.mul (R.nGen X) (R.nGen X)).hom ≫ₐ f.hom = e.hom ⊗ₐ e.hom)
    (fixed : ∀ D, MeasurableSet D → f.hom.push (n.g.sub (p.cell D)) = p.cell D)
    (hp : n.SplitAway p) :
    ClearSplits p := by
  obtain ⟨u, hu, hd⟩ := hp
  let v : R.wires.Label X G := u.push e.rankHom
  refine ⟨v, ?_, fun D => ?_⟩
  · have c : (u.cyl X).push f.rankHom = v.cyl X := by
      refine Meter.ext fun D _ => ?_
      change f.hom.push (n.away.ten.cyl X (u.cell D)) = R.wires.ten.cyl X (e.hom.push _)
      rw [n.away_cyl, R.wires_cyl, ← Mor.seq_push, hf, ← Sb.tensor_top,
        Sb.push_tensor, Mor.push_top, e.hom_epic.range, Sb.tensor_top]
      rfl
    have d : (u.lcyl X).push f.rankHom = v.lcyl X := by
      refine Meter.ext fun D _ => ?_
      change f.hom.push (n.away.ten.lcyl X (u.cell D)) = R.wires.ten.lcyl X (e.hom.push _)
      rw [n.away_lcyl, R.wires_lcyl, ← Mor.seq_push, hf, ← Sb.top_tensor,
        Sb.push_tensor, Mor.push_top, e.hom_epic.range, Sb.top_tensor]
      rfl
    have k : (n.leave.label p).push f.rankHom = p := by
      refine Meter.ext fun D hD => ?_
      change f.hom.push (n.leave (p.cell D)) = p.cell D
      rw [n.leave_app]
      exact fixed D hD
    have h := (u.hasMul_cross u).push f.rankHom
    change n.leave.label p = u.cross u at hu
    rw [Meter.push_inv, c, d, ← hu, k] at h
    exact h.eq.symm
  · change (R.ofN X).d (e.hom.push (u.cell D)) = 0
    rw [← hb]
    exact ((n.bundle (R.ofN X)).d_iso _ b _).trans (hd D)

open MeasurableSpace in
theorem card_sets {α : Type} [MeasurableSpace α] [StandardBorelSpace α] :
    #{D : Set α | MeasurableSet D} ≤ 𝔠 := by
  obtain ⟨s, hs, e⟩ := CountablyGenerated.isCountablyGenerated (α := α)
  rw [e]
  apply cardinal_measurableSet_le_continuum
  exact (mk_le_aleph0_iff.mpr hs).trans aleph0_lt_continuum.le

theorem EC.backSplit [Full S] (m : Map R S)
    {Λ} (ec : EC R Λ) (hm : m.Strong) (ht : Trimmed S) (hs : S.SizeLE Λ)
    (hp : m.SplitAway p) : ClearSplits p := by
  have := ec.full
  obtain ⟨b⟩ := ec.returns m hm ht hs
  have := b.neBot
  have := b.inter
  have hd : ∀ᶠ r in b.l, ∀ D ∈ {D : Set G | MeasurableSet D},
      (r.backG (R.nGen (X ⊗ₒ X))).push ((m.seq r.toMap).g.sub (p.cell D)) = p.cell D :=
    (eventually_cardinal_ball (card_sets.trans_lt ec.large.cof_gt)).mpr fun D _ =>
      b.round_cut _
  suffices ∀ᶠ _ in b.l, ClearSplits p from this.exists.choose_spec
  filter_upwards [hd, b.isoC (R.ofN X).obj, b.isoG (R.nGen X),
      b.isoG (R.nGen (X ⊗ₒ X)), b.round_square (R.ofN X), b.mulG (R.nGen X) (R.nGen X)]
    with r hfix hc hg hg' hr hu
  exact bring (m.seq r.toMap) hc.iso hg.iso hg'.iso hr
    (by rw [← Mor.seq_assoc] at hu; exact hu)
    hfix (m.splitAway_seq _ r.strong hp)

open Function Set

omit [R.NeutralTensor] in
private theorem cut_req (n : Map R S) (inj : Injective n.token) {Y : R.G}
    (x : Sb (n.g Y)) (h : Token.arr .g x.incl ∈ range n.token) :
    x ∈ range n.g.sub := by
  suffices ∀ (Z : S.G) (f : Mor Z (n.g Y)), Token.arr .g f ∈ range n.token →
      f.range ∈ range n.g.sub by
    have w := this _ x.incl h
    rwa [Sb.range_incl] at w
  rintro Z f ⟨t, ht⟩
  cases t <;> try contradiction
  rename_i s Z' Y' f'
  rw [Map.token] at ht
  cases (Token.arr.inj ht).1
  have he : Y' = Y := n.obj_inj inj .g (eq_of_heq (Token.arr.inj ht).2.2.1)
  subst Y'
  cases ht
  exact ⟨_, n.exactG.sub_range f'⟩

theorem EC.clearSplits_of_splitAway [HullAPI] [Full S] [Trimmed S]
    (factor : ∀ {T} (n : Map R T) (k : Map T S) (m : Map R S),
      (∀ t, k.token (n.token t) = m.token t) → n.seq k = m)
    (m : Map R S) {Λ} (ec : EC R Λ) (hm : m.Strong)
    (hp : m.SplitAway p) :
    ClearSplits p := by
  obtain ⟨u, hu, hd⟩ := hp
  let req (D : {D : Set G | MeasurableSet D}) : S.Token :=
    Token.arr .g (Sb.incl (u.cell D))
  have hc := ec.large.continuum_lt.le
  have hi := aleph0_lt_continuum.le.trans hc
  have hs : #(range m.token ∪ range req : Set _) ≤ Λ :=
    (mk_union_le _ _).trans (add_le_of_le hi
      (mk_range_le.trans (ec.size.token hi))
      (mk_range_le.trans (card_sets.trans hc)))
  obtain ⟨T, hf, ht, hsize, k, hk, inj, covers, lift⟩ :=
    HullAPI.hull S Λ hc ec.large.power_aleph0 _ hs
  obtain ⟨n, hn, he⟩ := lift m hm (subset_union_left.trans covers)
  obtain rfl := factor n k m he
  apply ec.backSplit n hn ht hsize
  exact n.splitAway_of_range k hk hu hd fun D hD =>
    cut_req k inj (Y := n.g (R.nGen X)) _
      (covers (Or.inr ⟨⟨D, hD⟩, rfl⟩))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

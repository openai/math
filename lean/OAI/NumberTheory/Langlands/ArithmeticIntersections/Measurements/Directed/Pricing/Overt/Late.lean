module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.AgentUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer.Gather
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Y-step estimate via the one internal prefix
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

open CategoryTheory.Langlands

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

private abbrev trio {V H : Type} (h : H) (A B D : Block I) : Rack I V H :=
  ((A.rack h).pair (B.rack h)).pair (D.rack h)

section
variable {A B D : Block I} (a : A.Valid w.t) (b : B.Valid w.t) (d : D.Valid w.t) (h : H)

include a b d

private def fuse : Link w (trio h A B D) (((A.prod B).prod D).rack h) :=
  ((Link.fuse w a b h).tensor (.refl (A := D.rack h) d)).trans (Link.fuse w (a.prod b) d h)

private lemma fuse_map (i) : (fuse a b d h).map i = aid _ := by
  change (aid _ ⊗ₐ aid _) ≫ₐ aid _ = aid _
  rw [Mor.seq_aid, tMap_aid]
end

private lemma clean3 {A B D A' B' D' : Block I} {h} {f}
    (s : w.Safe (trio h A B D) (trio h A' B' D') f)
    (p : ∀ i, Box.Pure (((A.prod B).prod D).box i) (((A'.prod B').prod D').box i) (f i)) :
    w.b.clean _ _ f := by
  let x := fuse s.src.fst.fst s.src.fst.snd s.src.snd h
  let y := fuse s.tgt.fst.fst s.tgt.fst.snd s.tgt.snd h
  refine (congrFun (x.call_eq y (g := f) s ⟨x.tgt,y.tgt,s.balance,s.temp⟩
    (.of_forall fun i => by
      erw [fuse_map,fuse_map,Mor.seq_aid,Mor.aid_seq])) 0).trans ?_
  exact w.clean_pure x.tgt y.tgt s.balance h _ p

omit [Zero H] in
private lemma pure_sum {L : Type} [Finite L] {A B} {f : L → Mor (Box.obj C A) (Box.obj C B)}
    (p : ∀ l, Box.Pure A B (f l)) : Box.Pure A B (∑ᶠ l, f l) := by
  let := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  exact Box.Pure.sum fun l _ => p l

variable {J K : Label I} {U V : Duo I} {h : H} {a b : ℝ}
variable {d : Tape J K} {p : Stroke J K U V}

lemma clean (s : w.Safe (together C h a b d p).src (together C h a b d p).tgt
    (together C h a b d p).total) :
    w.b.clean (together C h a b d p).src (together C h a b d p).tgt
      (together C h a b d p).total :=
  clean3 s fun _ => pure_sum fun _ => Box.Pure.tensor
    (pure_sum fun _ => Box.Pure.tensor ⟨_,rfl⟩ ⟨_,rfl⟩) ⟨_,rfl⟩

section
variable (C h a b d p)

private abbrev early (i) (s : p.S i) (j) :=
  ((p.left.map C i (p.A i s j)) ▷ₐ U.B.obj C i) ⊗ₐ d.left.map C i (d.A i j)

private abbrev late (i) (s : p.S i) (k) :=
  (V.A.obj C i ◁ₐ p.right.map C i (p.B i s k)) ⊗ₐ d.right.map C i (d.B i k)

omit [Zero H] in
private lemma cut (i) :
    (together C h a b d p).total i =
      ∑ᶠ s, ((∑ᶠ j, early C d p i s j) ≫ₐ (∑ᶠ k, late C d p i s k)) := by
  change (∑ᶠ l, p.step C i l ⊗ₐ (d.offer C h a b).run i l) = _
  simp only [Stroke.step,finsum_tMap]
  rw [flip_finsum]
  refine finsum_congr fun _ => ?_
  rw [finsum_prod,Mor.finsum_seq]
  refine finsum_congr fun _ => ?_
  rw [Mor.seq_finsum]
  refine finsum_congr fun _ => ?_
  rw [early, late, ← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq]
  exact congrArg _ (Box.mat_mul C _ _ _ _ _)
end

lemma too_late {ε} (hd : d.Valid w.t) (hp : p.Valid w.t ε) (ab : a ≤ b) :
    ¬ (together C h a b d p).Win w ((b-a)*ε) := by
  intro win
  let src := (together C h a b d p).src
  let mid : Rack I C H := trio h V.A U.B d.mid
  have l := legal C h a b hd hp w.k
  have s := l.safe win.balance
  have rate : Rate w.t (mid.energy - src.energy) (p.rateA+d.rateA) := by
    change Rate _ (V.A.energy + U.B.energy + d.mid.energy -
      (U.A.energy + U.B.energy + d.src.energy)) _
    rw [add_sub_add_comm, add_sub_add_right_eq_sub]
    exact hp.left.rate.add hd.left.rate
  have v : w.Valid mid := ⟨⟨hp.left.tgt,hp.right.src⟩,hd.left.tgt⟩
  have bound := v.healthy.sized.expBound.by_rate rate
  rw [zero_add] at bound
  have k := w.rank_cut_many s (.of_forall fun i => ⟨_,cut C h a b d p i,
    fun _ => through_middle ..⟩) hp.small bound win.pos
  have lt : (b-a)*ε < p.bill a b + d.bill a b := by
    simpa only [zero_add] using win.lt l (clean s)
  have total : p.rateA+p.rateB + (d.rateA+d.rateB) = 0 :=
    l.toValid.rate_zero win.balance
  unfold Stroke.bill Tape.bill at lt
  linarith [mul_nonneg (sub_nonneg.mpr ab) k, congrArg (b*·) total]

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

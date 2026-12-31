module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cableway
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! Renderings upstairs.
Generic motor send and local harbor send are compatible
at any place v under consideration. `Harbor.lit`:
the sent generic arrow is visible; sending then showing
agrees with showing then sending. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}
  {D : ∀ i, (R i).Twist} {E : S.Twist} {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}
  {a : Bridge p A X} {b : Bridge p B Y}

theorem eventuallyWitness {ι : Type} {X : ι → Type} [∀ i, Nonempty (X i)]
    {F : Filter ι} {P : ∀ i, X i → Prop} (h : ∀ᶠ i in F, ∃ x, P i x) :
    ∃ g : (∀ i, X i), ∀ᶠ i in F, P i (g i) := by
  choose! g hg using fun i (hi : ∃ x, P i x) => hi
  exact ⟨g, h.mono hg⟩

variable [∀ i, (v i).Central] [w.Central] [GoodModelAPI]
  {br : PlaceBridge p v w}
  {f : ∀ i, Mor (A i).gen (B i).gen} {g : Mor X.gen Y.gen}

private theorem weir {y : w.Lhom X Y} {C Z} (c : Bridge p C Z)
    (l : br.LMaps a b (fun i => (v i).showing (A i) (B i) (f i)) y)
    (m : a.GenMor b f g)
    (d : ∀ i, Mor (B i).obj (C i).obj)
    (e : ∀ᶠ i in U.f, (v i).Visible (A i) (B i) (f i) ∧
      (A i).Integral (C i) (f i ≫ₐ (B i).map (C i) (d i)))
    (hg : w.Visible X Y g)
    (k : (loc w Y Z (b.mor c d)).IsIso) :
    w.showing X Y g = y := by
  obtain ⟨u, hu⟩ := eventuallyWitness (e.mono fun _ h => h.2)
  have H := br.LMaps_mor a c u
  have sq := (m.seq (b.GenMor_mor c d)).unique ((a.GenMor_mor c u).congr hu)
  apply k.cancel_right.mp
  rw [scene hg sq]
  refine H.unique ((l.seq (br.LMaps_mor b c d)).congr ?_)
  filter_upwards [e, hu] with i hv h
  exact scene hv.1 h.symm

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
theorem vessel [p.PairTwistRules]
    (l : br.LMaps a b (fun i => (v i).showing (A i) (B i) (f i)) y)
    (m : a.GenMor b f g)
    (t : p.PairTwist D E)
    (d : ∀ i, 0 ≤ D i) {s} (d' : ∀ i, (D i).Split (v i) s)
    (e : E.Split w s)
    (h : ∀ᶠ i in U.f, (A i).Budget (B i) (f i) (D i)) :
    w.Visible X Y g ∧ w.showing X Y g = y := by
  obtain ⟨g', m', b'⟩ := Passage.PairTwistRules.budget t a b f h
  cases m.unique m'
  have hg := w.visible_of_split b' e
  obtain ⟨c, mk⟩ := Passage.PairTwistRules.twist t b
  refine ⟨hg, weir c l m (fun i => (B i).grow (d i)) ?_ hg ?_⟩
  · filter_upwards [h] with i hi
    refine ⟨(v i).visible_of_split hi (d' i), ?_⟩
    rw [Bundle.map_grow]
    erw [Mor.seq_aid]; exact hi
  · rw [reaches_of_gen mk _ _ (Eventually.of_forall fun _ => Bundle.map_grow ..)
      (Y.map_grow (pier_nonneg t d))]
    exact loc_grow e _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {W : Set A.Place}
variable {v : A.Place} [v.Central] {w : S.Place} [w.Central]
  [∀ i, (lock c v i).Central]
  [SlopeTensor A] [∀ i, SlopeTensor (ebb A c i)]
  [BandAPI A]

variable (hv : v ∈ W) {X Y : Arbor c (genKit W)} {f : Arr X.obj Y.obj}

omit [∀ i, (lock c v i).Central] [∀ i, SlopeTensor (ebb A c i)] in
theorem lit_safe (hf : SafeMap X Y f) :
    SafeMap (k := localKit v) X Y (fun i => (v.showT hv).map (f i)) := by
  obtain ⟨e, d, hd⟩ := hf
  refine ⟨e, GenCap.bound ⟨v, hv⟩ d, hd.mono fun i hi => ?_⟩
  rw [← map_nsmul]
  exact showT_pays v hv hi

namespace Harbor

variable {b : Spring J p F} (h : Harbor b v w)

omit [w.Central] in
private theorem lit_raft {D t} (k : 0 ≤ D) (d : D.Split v t)
    (e : Spring.Fees X Y f D) :
    ∀ᶠ i in c.U.f,
      h.raft X Y (fun i => (v.showT hv).map (f i)) i =
        (lock c v i).showing (pool J X i) (pool J Y i) (Spring.sea J X Y (fun i => (f i).val) i) := by
  filter_upwards [e] with i hi
  erw [raft]
  erw [Ribbon.Tie.shower _ _ v hv (f i)]
  exact (h.wheel i).showing (Ribbon.Tie.wave_budget _ _ hi) (n_split d _) (nsmul_nonneg k _)

theorem lit [GoodModelAPI] [p.PairTwistRules] {g : Gush W b.brook}
    (hg : b.Sound g) (hf : SafeMap X Y f) :
    w.Visible (b.bed X) (b.bed Y) (g.send X Y f) ∧
    w.showing (b.bed X) (b.bed Y) (g.send X Y f) =
      h.send X Y (fun i => (v.showT hv).map (f i)) := by
  obtain ⟨_, _, k, d, e⟩ := Spring.fees_split hf ⟨v, hv⟩
  obtain ⟨_, t⟩ := Towed.effective p k
  have l := (h.sends (lit_safe hv hf)).congr (h.lit_raft hv k d e)
  exact vessel l (hg X Y f hf) t (cable_nonneg k) (cable_split d)
    (t.split h.br d) e.budget

end Harbor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

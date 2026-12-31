module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.CompatBridge

/-!
# Assembling charged compatibility

Take an integer bundle of probes. We decompose its degree with charges
into a sum over A and individual B probes; its cost decomposes into
compatible costs for the pairs, so we get the claimed rectangle on
integer bundles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal
open scoped NNReal

universe u

namespace Join
open Chart

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
  {ι : Type} [Fintype ι]
  {a b : Chart L ι} {D : (ι → ℤ) → Degree L}
  {κ : Fin 2 → ℝ} {e : Form (Test ι)}
  (h : Pairing a b D κ e)

include h

lemma warmA {x} (hx : x ∈ tests ι) : Warm a.reg (a.d x) := by
  obtain ⟨_,_,ha,_⟩ := h.pureA
  exact ha.toBaseAX.warm hx

lemma relatedB (x y : ι → ℤ) :
    Related (D x) (D y) (e (probeB x) (probeB y)) := by
  refine ⟨?_, h.finite x,h.finite y⟩
  have hc := h.compat x y Empty.elim Empty.elim Empty.elim Empty.elim
    (fun i => Empty.elim i) (fun i => Empty.elim i)
  simpa [bonusDeg,sideCost,tailCost] using hc

lemma relatedMix {x} (hx : x ∈ interior (tests ι)) {A}
    (hm : Models a.reg (a.d x) A) (y) :
    Related A (D y) (e (focus 0 x) (probeB y)) :=
  ⟨h.mixed x hx A hm y,hm.warm_iff.mp (warmA h (interior_subset hx)),h.finite y⟩

namespace Bundle

variable {I J : Type} [Fintype I] [Fintype J]
  {X : Probes ι I} {Y : Probes ι J}
  (f : Bundle a b D X) (g : Bundle a b D Y)

lemma finite_part (i) : (f.part i).hn.L2 := by
  cases i with
  | none => exact f.model.warm_iff.mp (warmA h X.mem)
  | some _ => exact h.finite _

include f in
lemma warm : Warm (a.plus b).reg ((a.plus b).d X.test) := by
  exact (f.modelTotal h).warm_iff.mpr (finite_sum (f.finite_part h))

variable {K : Type} [Fintype K] {u : K → L}

def pieceD (u : K → L) (s : K → Option I → ℝ≥0) (i : Option I) : Degree L :=
  f.part i + bonusDeg u (fun k => s k i)

lemma finite_piece (u : K → L) (s) (i) : (f.pieceD u s i).hn.L2 :=
  finite_add (f.finite_part h i) (finite_bonus ..)

lemma model_pieces (u : K → L) (s : K → Option I → ℝ≥0) {t : K → ℝ}
    (hs : ∀ k, (∑ i, (s k i : ℝ)) = t k) :
    Models (a.plus b).reg ((a.plus b).d X.test + bill u t)
      (∑ i, f.pieceD u s i) := by
  have ht : t = (fun k => ((∑ i, s k i : ℝ≥0) : ℝ)) := by ext k; simp [←hs]
  unfold pieceD
  rw [sum_bonus, ht]
  exact (f.modelTotal h).add_bonus _ _

variable [CompatSymmetry.{u}]

lemma charge_aux (r : K → Lor (I × J))
    (s : K → Option I → ℝ≥0) (t : K → Option J → ℝ≥0)
    (hu : ∀ k, (a.plus b).reg (u k))
    {i j} (hz : X.deduction Y (a.plus b) κ u r i j = 0)
    (hc : Related (f.part i) (g.part j) (e (X.piece i) (Y.piece j))) :
    Related (f.pieceD u s i) (g.pieceD u t j)
      (X.cost Y (a.plus b) κ e u r s t i j) := by
  rw [Probes.cost,hz,sub_zero]
  exact hc.charge (fun k => f.part_on h i (hu k))
    (fun k => g.part_on h j (hu k)) _ _

variable [AxialCriterion.{u}]

lemma pieces_related (r : K → Lor (I × J))
    (s : K → Option I → ℝ≥0) (t : K → Option J → ℝ≥0)
    (hu : ∀ k, (a.plus b).reg (u k))
    (hh : ∀ k, X.head.Allowed Y.head (X.headRate Y (r k) (s k) (t k)))
    (hf : ∀ k i j, X.footTail Y (r k) i j ^ 2 ≤
      (s k (some i) : ℝ) * t k (some j)) (i j) :
    Related (f.pieceD u s i) (g.pieceD u t j)
      (X.cost Y (a.plus b) κ e u r s t i j) := by
  cases i <;> cases j
  · obtain ⟨κ',e',ha,hk,he⟩ := h.pureA
    refine Related.mono ?_ (costA h r s t hu (he _ X.mem _ Y.mem) hk)
    exact ha.related_charge (f.modelHead h) (g.modelHead h)
      (fun k => (hu k).1) hh (fun _ => rfl) (fun _ => rfl)
  · apply f.charge_aux h g r s t hu rfl
    rw [g.probe]
    exact relatedMix h f.pd f.model _
  · apply f.charge_aux h g r s t hu rfl
    rw [f.probe,e.sym]
    exact (relatedMix h g.pd g.model _).sym
  · rename_i i j
    rw [f.costB h g r s t hu]
    exact ⟨h.compat _ _ _ _ _ _ (fun k => (hu k).2) (fun k => hf k i j),
      f.finite_piece h ..,g.finite_piece h ..⟩

include f g in
lemma rect : (a.plus b).Rect κ e X Y := by
  intro K _ u r hu hr
  choose s t hs ht hh hf using (fun k => X.rates Y _ (hr k))
  refine Packet.rect_of_related (D:=∑ i, f.pieceD u s i)
    (E:=∑ j, g.pieceD u t j) ?_ ?_ ?_
  · rw [packet_charge_a]; exact f.model_pieces h u s hs
  · rw [packet_charge_b]; exact g.model_pieces h u t ht
  · rw [←X.cost_sum Y _ _ _ u r s t hs ht hr]
    exact Related.both (f.finite_piece h u s) (g.finite_piece h u t)
      (f.pieces_related h g r s t hu hh hf)

end Bundle

lemma closed : (a.plus b).Closed := by
  obtain ⟨_,_,hZ,hb⟩ := deck h
  apply closed_integer hZ
  intro I _ X hx hp
  obtain ⟨f⟩ := hb X hx hp
  exact ⟨_,f.modelTotal h⟩

variable [CompatSymmetry.{u}] [AxialCriterion.{u}]

lemma ax : AX (a.plus b) κ e := by
  obtain ⟨_,_,hZ,hb⟩ := deck h
  apply of_integer hZ h.coeff h.sym
  · intro I _ X hx hp
    obtain ⟨f⟩ := hb X hx hp
    exact (f.warm h).finite
  · intro I J _ _ X Y hx hp hy hq
    obtain ⟨f⟩ := hb X hx hp
    obtain ⟨g⟩ := hb Y hy hq
    exact f.rect h g

namespace Bundle

variable {I : Type} [Fintype I] {X : Probes ι I} (f : Bundle a b D X)

lemma compatible_A {x} (hx : x ∈ interior (tests ι)) {F}
    (hm : Models a.reg (a.d x) F) :
    Compatible f.total F := by
  obtain ⟨_,_,ha,_⟩ := h.pureA
  refine Compatible.sym (Compatible.sum (hm.warm_iff.mp (warmA h (interior_subset hx)))
    (F:=f.part) (fun i => ?_))
  cases i
  · exact ⟨_,ha.related (interior_subset hx) X.mem hm f.model⟩
  · exact ⟨_,relatedMix h hx hm _⟩

omit [AxialCriterion] in
lemma compatible_D (y) : Compatible f.total (D y) := by
  refine Compatible.sym (Compatible.sum (h.finite y) (F:=f.part) (fun i => ?_))
  cases i
  · exact ⟨_,(relatedMix h f.pd f.model y).sym⟩
  · exact ⟨_,relatedB h _ _⟩

omit [AxialCriterion] in
lemma compatible_B {x} (hx : x ∈ interior (tests ι)) :
    ∃ F, Models b.reg (b.d x) F ∧ Compatible f.total F := by
  obtain ⟨_,_,hZ,hb⟩ := deck h
  refine interior_models hZ _ (fun hi hj => Compatible.add hi hj)
    (fun _ _ hi => Compatible.smul hi _) ?_ hx
  intro J _ Y hy hp
  obtain ⟨g⟩ := hb Y hy hp
  exact ⟨_,g.modelB h,Compatible.sum (finite_sum (f.finite_part h))
    (fun i => f.compatible_D h (g.z i))⟩

end Bundle

structure Blocker (a b : Chart L ι) (D : (ι → ℤ) → Degree L) (E : Degree L) : Prop where
  domain (v) : E v ≠ ⊥ ↔ (a.plus b).reg v
  left {x} (hx : x ∈ interior (tests ι)) : ∃ F, Models a.reg (a.d x) F ∧ Compatible F E
  right {x} (hx : x ∈ interior (tests ι)) : ∃ F, Models b.reg (b.d x) F ∧ Compatible F E
  integer (y) : Compatible (D y) E

lemma blocker : ∃ E, Blocker a b D E := by
  classical
  obtain ⟨_,Z,hZ,hb⟩ := deck h
  obtain ⟨X,hX⟩ := Probes.exists_eq (interior_subset (one_interior (ι:=ι)))
  have hp : X.test ∈ interior (tests ι) := by rw [hX,sym_one]; exact one_interior
  obtain ⟨s,hs⟩ := (X.eventually_augment_pd Z hp).exists
  obtain ⟨f⟩ := hb _ (X.augment_carries Z hZ s) hs
  refine ⟨f.total, fun _ => (f.modelTotal h).ne_bot, ?_, ?_,
    fun y => (f.compatible_D h y).sym⟩
  · intro x hx
    obtain ⟨_,hm⟩ := h.closedA x hx
    exact ⟨_,hm,(f.compatible_A h hx hm).sym⟩
  · intro x hx
    obtain ⟨_,hm,hc⟩ := f.compatible_B h hx
    exact ⟨_,hm,hc.sym⟩

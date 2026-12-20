module
public import OAI.NumberTheory.BSD.C08.Split.Represented
public import OAI.NumberTheory.BSD.C08.Split.RepairGap
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.C04.RLim.Basic
import OAI.NumberTheory.BSD.C08.Split.Seven
import OAI.NumberTheory.BSD.C08.Split.Lift
import OAI.NumberTheory.BSD.C08.Split.Open
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C06.Split.TransportAction
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Ops
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Extract commuting edge tests

We pass from lifting one finite measurement to commuting edge tests
representing exactly the prescribed cocycle in the rank ultralimit.
Here RepairGap applies in a fixed auxiliary ultrapower. Every finite
list of basis-set constraints with positive gap tolerance is addressed,
*after* determining measurement accuracy from repair.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage HeckeWeil.AR Filter Metric TopologicalSpace
open scoped Topology

private theorem partition (K : Type) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] {r : ℝ} (hr : 0 < r) :
    ∃ (L : ℕ) (f : K → Fin L) (val : Fin L → K), 0 < L ∧ Measurable f ∧
      ∀ x, dist (val (f x)) x < r := by
  classical
  obtain ⟨S, _, hf, h⟩ := (isCompact_univ (X := K)).finite_cover_balls hr
  have c (x : K) : ∃ y : S, x ∈ ball y.val r := by
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hx⟩
  have : Nonempty S := (c (Classical.ofNonempty)).nonempty
  let := hf.fintype
  obtain ⟨g, hg⟩ := exists_surjective_nat S
  have hex (x : K) : ∃ n, x ∈ ball (g n).val r := by
    obtain ⟨y, hx⟩ := c x
    obtain ⟨n, rfl⟩ := hg y
    exact ⟨n, hx⟩
  let e := Fintype.equivFin S
  refine ⟨_, fun x => e (g (Nat.find (hex x))), fun j => (e.symm j).val,
    Fintype.card_pos, ?_, fun x => ?_⟩
  · exact (measurable_of_countable (e ∘ g)).comp (measurable_find hex
      (fun _ => isOpen_ball.measurableSet))
  · dsimp only
    rw [e.symm_apply_apply, dist_comm]
    exact Nat.find_spec (hex x)

variable {I : Type} {u : Ultrafilter I}

private theorem saturate [UFree u] {A : Type} [Countable A] {W : I → Type*}
    (hw : ∀ i, Nonempty (W i)) (R : ∀ i, W i → A → Prop)
    (h : ∀ S : Finset A, ∀ᶠ i in (u : Filter I), ∃ w, ∀ a ∈ S, R i w a) :
    ∃ w : ∀ i, W i, ∀ a, ∀ᶠ i in (u : Filter I), R i (w i) a := by
  classical
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop (α := Finset A))
  obtain ⟨d, hd, he⟩ := UFree.diagonal (fun n => h (S n))
  choose! w hw using fun (i) (hi : ∃ w, ∀ a ∈ S (d i), R i w a) => hi
  refine ⟨w, fun a => ?_⟩
  filter_upwards [he, (hS.comp hd).eventually (eventually_ge_atTop {a})] with i hi hs
  exact hw i hi a (hs (Finset.mem_singleton_self a))

variable {K : Type} [Group K] [MetricSpace K] [MeasurableSpace K]
variable {C D : Stage} [C.Tensor] [D.Full] [D.Tensor]
variable {f : AddFun C D} [f.Monoidal]

/-- Repair witness at a single index. -/
private structure Test (K : Type) [Group K] [MeasurableSpace K] (Y : D.Obj) where
  V : D.Obj
  W : D.Obj
  p : Slot Y V
  R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K
  hV : V.vol = 1
  hW : W.vol = 1
  edge : IsEdgeTest R

omit [MetricSpace K] in
private theorem trivial_test {Y : D.Obj} (hY : Y.vol = 1) : Nonempty (Test K Y) := by
  refine ⟨⟨Y, Y, .id _, .const 1, hY, hY, ?_⟩⟩
  intro B _ ι κ s i j k i' j' k' h h' _
  have e : s.read (.const (1 : K)) i' j' k' h' = .const 1 :=
    ((s.edge i' j' k' h').rel_label _).unique (AddFun.Link.rel_const _ _)
  rw [e]; exact Label.comm_const _ _

private def Test.solves {Y : D.Obj} (w : Test K Y)
    (U : (Y ⊗ₒ Y).Cut) (B : Set K) (r : ℝ) : Prop :=
  gap (((Slot.left _ w.W).comp (w.p.tens w.p)).cut U)
    (w.R.ev (thickening r B)) ≤ r

private abbrev sq (f : AddFun C D) [f.Monoidal] (X : C.Obj) :=
  (f.root X).tens (f.root X)

variable {J : Transport (fun _ : ℕ => C) D} [J.Exact] [J.Monoidal]
variable {a : J.Accompanies f (fun _ => AddFun.id C)}

omit [D.Full] [Group K] [MetricSpace K] [MeasurableSpace K] in
private theorem diag_event (ha : a.IsMonoidal) {L : ℕ} {T : C.Obj}
    (t : Target T L K) (S : Set (Fin L)) :
    (t.diag (a.app T)).event S = (sq f T).cut (t.event S) := by
  have h := ha.tens (a.compat_app T) (a.compat_app T)
  exact h.relCut (fun _ => by
    change ((AddFun.Link.id T).tens (.id T)).relCut _ (t.event S)
    rw [AddFun.Link.tens_id]
    exact AddFun.Link.id_cut _) ((sq f T).rel_cut (t.event S))

variable [C.Full] [C.TensorVol] [C.TensorFlat]
variable [D.TensorVol] [D.TensorFlat]
variable [f.Exact] [f.Vol]

/-- A repaired measurement, through the diagonal, gives a valid
witness whenever the measurement approximately covers the test cut. -/
private theorem of_repaired (ha : a.IsMonoidal)
    {X T : C.Obj} (p : Slot X T) (hT : T.vol = 1)
    {L : ℕ} (t : Target T L K) {ε : ℝ}
    {c : K → Fin L} (hval : ∀ x, dist (t.val (c x)) x < ε)
    (h : Repaired (t.diag (a.app T)) ε) :
    ∃ w : Test K (f.obj X), ∀ (U : (X ⊗ₒ X).Cut) (B : Set K) (r : ℝ),
      ε + ε ≤ r →
      gap ((p.tens p).cut U) (t.event (c '' B)) ≤ ε →
      w.solves ((sq f X).cut U) B r := by
  obtain ⟨V, W, q, R, hV, hW, he, hw⟩ := h
  refine ⟨⟨V, W, q.comp (f.slot p), R, hV, hW, he⟩, fun U B r hr hg => ?_⟩
  let s := (Slot.left _ W).comp (q.tens q)
  have hs : s.aux.vol = 1 := by simpa [hT, hV, hW] using s.vol.symm
  have hu := ((f.root_rel_slot p).tens (f.root_rel_slot p)).cut ((sq f X).rel_cut U)
  dsimp only [Test.solves]
  rw [Slot.tens_comp, ← Slot.comp_assoc, Slot.comp_cut, ← hu.eq]
  refine (gap_triangle _ (s.cut ((t.diag (a.app T)).event (c '' B))) _).trans
    ((add_le_add ?_ ?_).trans hr)
  · rw [s.gap_cut, hs, mul_one, diag_event ha, AddFun.Link.gap_cut]
    exact hg
  refine (gap_anti_right _ (R.ev_mono ?_)).trans (hw (c '' B))
  have hsub : t.val '' (c '' B) ⊆ thickening ε B := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact mem_thickening_iff.mpr ⟨x, hx, hval x⟩
  exact (thickening_subset_of_subset _ hsub).trans
    ((thickening_thickening_subset ..).trans (thickening_mono hr _))

variable {C' : Stage} [C'.Full] [C'.Tensor] [C'.TensorVol] [C'.TensorFlat]
variable {P : Transport (fun _ : I => C) C'} [P.Exact] [P.Monoidal]
variable {X : I → C.Obj} {x : C'.Obj} {l : P.Link X x}
variable {z : Label (x ⊗ₒ x).Cut K}

omit [Group K] [MetricSpace K] [C.TensorFlat] in
private theorem eventually_gap (hP : P.Ultra u)
    {T : I → C.Obj} {t : C'.Obj} {m : P.Link T t}
    {p : ∀ i, Slot (X i) (T i)} {q : Slot x t} (hq : l.relSlot m p q)
    {L : ℕ} (M : ∀ i, Measurement (T i ⊗ₒ T i) L K)
    {c : K → Fin L}
    (hm : ∀ j, (q.tens q).cut (z.ev (c ⁻¹' {j})) ≤ (m.tens m).cut
      (fun i => ((M i).p j).range))
    {U : ∀ i, (X i ⊗ₒ X i).Cut} {B : Set K} (hU : (l.tens l).relCut U (z.ev B))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (u : Filter I),
      gap (((p i).tens (p i)).cut (U i)) ((M i).target.event (c '' B)) ≤ ε := by
  let S := c '' B
  let V := fun i => (M i).target.event S
  have hc : B ⊆ ⋃ j : S, c ⁻¹' {j.val} :=
    fun y hy => Set.mem_iUnion.mpr ⟨⟨c y, y, hy, rfl⟩, rfl⟩
  have hl : (q.tens q).cut (z.ev B) ≤ (m.tens m).cut V := by
    refine ((q.tens q).cut_mono (z.ev_mono hc)).trans ?_
    rw [z.ev_iUnion, Slot.cut_iSup]
    exact iSup_le fun j => (hm j.val).trans ((m.tens m).cut_mono fun i =>
      le_iSup₂_of_le j.val j.property le_rfl)
  have hlim := hP.toLimit.tendsto_gap_one ((hq.tens hq).cut hU) ((m.tens m).rel_cut V)
  rw [gap_of_le hl] at hlim
  exact hlim.eventually (ge_mem_nhds hε)

variable [CompactSpace K] [BorelSpace K] [IsTopologicalGroup K]
variable [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]
variable [C.Rational] [MRP.Catalyst C] [D.Rational]
variable [UFree u]
variable [_root_.OAI.NumberTheory.BSD.C08.Split.RepairGap]

variable {v : Ultrafilter ℕ} (hv : (v : Filter ℕ) ≤ atTop) (hJ : J.Ultra v)
variable (ha : a.IsMonoidal) (hC : ∀ r : ℝ, 0 < r → ∃ X : C.Obj, X.vol = r)
variable (hP : P.Ultra u) (hX : ∀ i, (X i).vol = 1) (hz : z.IsCocycle)
include hv hJ ha hC hP hX hz

/-- Solve countably many constraints by saturating. -/
private theorem extract {A : Type} [Countable A] (B : A → Set K)
    (U : A → ∀ i, (X i ⊗ₒ X i).Cut) (hU : ∀ j, (l.tens l).relCut (U j) (z.ev (B j)))
    (r : A → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ w : ∀ i, Test K (f.obj (X i)), ∀ j, ∀ᶠ i in (u : Filter I),
      (w i).solves ((sq f _).cut (U j i)) (B j) (r j) := by
  refine saturate (fun i => trivial_test (by simp [hX]))
    (fun i w j => w.solves ((sq f _).cut (U j i)) (B j) (r j)) (fun S => ?_)
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ∀ j ∈ S, ε + ε ≤ r j := by
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨j, _, hj⟩ := S.exists_min_image r hn
    exact ⟨_, half_pos (hr j), fun k hk => (add_halves _).trans_le (hj k hk)⟩
  obtain ⟨δ, hδ, repair⟩ := RepairGap.exists_repair K ε hε
  obtain ⟨L, c, val, hL, hc, hval⟩ := partition K (lt_min hδ hε)
  obtain ⟨α, hα, repair'⟩ := repair L hL
  obtain ⟨T, t, m, p, q, M, hT, hq, hMv, hm⟩ := lift_measurement hP l hX z hL val hc
  have hg := eventually_good7 hP.toLimit m hT M _ (hz.slot q) hc
    (fun y => (lt_min_iff.mp (hval y)).1.le) hMv (fun j => by rw [Slot.ev_label]; exact hm j) hα
  filter_upwards [hg, (eventually_all_finset S).mpr
    (fun j _ => eventually_gap hP hq M hm (hU j) hε)] with i hi he
  have rep := repair' C D J v hv hJ hC (T i) (hT i) _ (a.app _) (M i) hi
  have hMv' (y) : dist ((M i).target.val (c y)) y < ε := by
    change dist ((M i).val _) _ < _
    rw [hMv]
    exact (lt_min_iff.mp (hval y)).2
  obtain ⟨w, hw⟩ := of_repaired ha (p i) (hT i) _ hMv' rep
  exact ⟨w, fun j hj => hw _ _ _ (hsmall j hj) (he j hj)⟩

variable {D' : Stage} [D'.Full] [D'.Tensor] [D'.TensorVol]
variable {Q : Transport (fun _ : I => D) D'} [Q.Exact] [Q.Monoidal]
variable {F : AddFun C' D'} [F.Monoidal] [F.Exact] [F.Vol]
variable {σ : Transport.Square id (fun _ => f) F P Q}

/-- Representation by edge tests. Here `J` is the auxiliary transport,
`f` its diagonal, `P` and `Q` outer ultrapowers, `σ` over `f`.
We start with a cocycle on `x` with representatives `X` of volume 1.
After the map of ultrapowers it is represented (up to spectators)
as a limit of commuting edge tests. -/
public theorem testRepresented (l : P.Link X x)
    (hQ : Q.Ultra u) (hσ : σ.IsMonoidal) {y : D'.Obj} (g : F.Link x y) :
    TestRepresented Q ((g.tens g).label z) := by
  obtain ⟨B, hbc, _, hB⟩ := exists_countable_basis K
  obtain ⟨r, _, hr0, hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have := hbc.to_subtype
  choose U hU using fun j : B × ℕ => hP.cut_surj (l.tens l) (z.ev j.1)
  obtain ⟨w, hw⟩ := extract (l := l) hv hJ ha hC hP hX hz (fun j : B × ℕ => j.1) U hU
    (fun j => r j.2) (fun j => hr0 j.2)
  let b := σ.bottom (fun i => f.root (X i)) g l
  have hb := σ.compat_bottom (fun i => f.root (X i)) g l
  have hy := limit_vol hQ.toLimit b (fun i => by simp [hX])
  obtain ⟨_, m, _⟩ := get_link hQ (fun i => (w i).hV)
  obtain ⟨_, n, _⟩ := get_link hQ (fun i => (w i).hW)
  obtain ⟨p, hp⟩ := hQ.exists_relSlot b m (fun i => (w i).p) (by rw [hy]; exact one_pos)
  refine ⟨_, _, _, _, m, n, p, fun i => (w i).R,
    fun i => (w i).hV, fun i => (w i).hW, fun i => (w i).edge, ?_⟩
  -- Every constraint on a basis event passes to the limit.
  let k := (m.tens m).tens n
  apply Label.relUltra_of_gap k.cutTransfer hB hbc hr
  intro S hS N
  rw [Slot.ev_label, AddFun.Link.ev_label]
  let j : B × ℕ := (⟨S, hS⟩, N)
  have h₁ : (b.tens b).relCut (fun i => (sq f _).cut (U j i)) ((g.tens g).cut (z.ev S)) :=
    ((hσ.tens hb hb).relCut (hU j) (fun i => (sq f _).rel_cut _)).mp ((g.tens g).rel_cut _)
  have h₂ := (((m.tens m).relSlot_left n).comp (hp.tens hp)).cut h₁
  exact le_of_tendsto (hQ.toLimit.tendsto_gap_one h₂ (k.rel_cut _)) (hw j)

end OAI.NumberTheory.BSD.C08.Split

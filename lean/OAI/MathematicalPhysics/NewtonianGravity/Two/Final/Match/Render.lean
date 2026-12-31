module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Shape
public import OAI.MathematicalPhysics.NewtonianGravity.Reverse
public import OAI.MathematicalPhysics.NewtonianGravity.Two.FSpec
import OAI.MathematicalPhysics.NewtonianGravity.JoinConv
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Shore
import OAI.MathematicalPhysics.NewtonianGravity.Two.FromEscape

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Set Metric Triple
open scoped Topology ContDiff FastNormed Pair PortCache

variable {d : ℕ}

@[expose] public section

/-- Receiving? Use the reversed center coordinates. -/
def orient (d) (b : Bool) : Center d →L[ℝ] Center d :=
  bif b then Center.back d else .id ℝ _

lemma orient_orient (b : Bool) (x : Center d) : orient d b (orient d b x) = x := by
  cases b
  · rfl
  · exact Center.back_back x

lemma norm_orient (b : Bool) (x : Center d) : ‖orient d b x‖ = ‖x‖ := by
  cases b
  · rfl
  · exact Center.norm_back x

abbrev Disk (d : ℕ) := ℝ × Tang d

/-- At fixed scalar `w`, the profile `f` is rendered near `t`
by these shots. It is the oriented center component of a disk in
full port coordinates; the shot readings converge in C¹ to that
disk. -/
def RenderAt (P : Plant d) (b : Bool) (H : Harbor)
    (w : ℝ) (f : Tang d → Center d) (S : ℕ → Shot d) (t : Tang d) : Prop :=
  (∀ᶠ z in atTop ×ˢ 𝓝 (w, t), (S z.1).Valid P b H z.2) ∧
  ∃ U : Disk d → Port d, CConv 1 atTop (w, t) (fun i => (S i).tip) U ∧
    ∀ᶠ u in 𝓝 t, orient d b (U (w, u)).1 = f u

/-- Sequence of rendered profiles on a common neighborhood. -/
def Rendered (P : Plant d) (b : Bool) (H : Harbor)
    (w : ℝ) (f : ℕ → Tang d → Center d) : Prop :=
  ∃ S : ℕ → ℕ → Shot d, ∀ᶠ z in atTop ×ˢ 𝓝 0, RenderAt P b H w (f z.1) (S z.1) z.2

end

/-- Shrink in the second argument. -/
lemma shrink {I E : Type*} [TopologicalSpace E]
    {l : Filter I} {x : E} {p : I × E → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, p (z.1, y) := by
  obtain ⟨a, ha, b, hb, he⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr
    ⟨a, ha, _, hb.eventually_nhds, fun i _ v => v.mono fun _ => he i⟩

variable {P : Plant d} {b : Bool} {H : Harbor} {w : ℝ} {S : ℕ → Shot d}

lemma build {x : Disk d} (h : ∀ᶠ z in atTop ×ˢ 𝓝 x,
    ContDiffAt ℝ 1 (S z.1).x z.2 ∧
    ContDiffAt ℝ 1 (S z.1).tip z.2 ∧
    ContinuousAt (S z.1).fee z.2 ∧
    Arrives P b H ((S z.1).x z.2) ((S z.1).tip z.2) ((S z.1).fee z.2) ∧
    ((S z.1).tip z.2).2.1 = z.2.1) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, (S z.1).Valid P b H z.2 :=
  (shrink h).mono fun _ hz =>
    have s := hz.self_of_nhds
    ⟨s.1, s.2.1, s.2.2.1, hz.mono fun _ h => h.2.2.2⟩

namespace RenderAt

variable {f : Tang d → Center d}

lemma eventually {t} (h : RenderAt P b H w f S t) :
    ∀ᶠ u in 𝓝 t, RenderAt P b H w f S u := by
  obtain ⟨hv, U, hc, he⟩ := h
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.mp hv
  have ht := (tendsto_const_nhds (x := w)).prodMk_nhds (continuous_id'.tendsto t)
  filter_upwards [ht.eventually hq.eventually_nhds, ht.eventually hc.eventually, he.eventually_nhds]
    with _ a c e
  exact ⟨eventually_prod_iff.mpr ⟨p, hp, q, a, h⟩, U, c, e⟩

/-- Start a sequence at scale `zoom`. -/
public lemma begin (h : RenderAt P b H w f S 0) :
    Rendered P b H w (fun i t => f (0 + zoom i • t)) := by
  let g (i : ℕ) (t : Tang d) := 0 + zoom i • t
  let G i (x : Disk d) := (x.1, g i x.2)
  refine ⟨fun i n => ⟨(S n).x ∘ G i, (S n).tip ∘ G i, (S n).fee ∘ G i⟩, ?_⟩
  refine (((Focus.model (0 : Tang d)).plain.tendsto).eventually h.eventually).mono ?_
  rintro ⟨i, t⟩ ⟨hv, U, hc, he⟩
  have hg : ContDiff ℝ 1 (g i) := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hG : ContDiff ℝ 1 (G i) := contDiff_fst.prodMk (hg.comp contDiff_snd)

  have c : CConv 1 atTop (w, t) (fun _ : ℕ => G i) (G i) :=
    cConv_fixed (.of_forall fun _ => hG.contDiffAt)
  refine ⟨?_, U ∘ G i, c.post hc, (hg.continuous.tendsto t).eventually he⟩
  filter_upwards [c.tendsto_nhds.eventually hv] with z h
  exact ⟨h.narrow.comp _ hG.contDiffAt, h.reading.comp _ hG.contDiffAt,
    h.cost.comp hG.continuous.continuousAt, hG.continuous.continuousAt.eventually h.through⟩

end RenderAt

/-! ## Choosing diagonals -/

section Diagonal
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  {x : E} {f : ℕ → E → F} {p : E → F}
  {g : ℕ → ℕ → E → F}

-- For a germ limit f_n → p, we can replace f_n with sufficiently
-- good approximants over a common neighborhood.
private lemma diagonal_set (hf : CConv 1 atTop x f p) {U : Set E}
    (ho : IsOpen U) (hx : x ∈ U) {q : ℕ → ℕ → Prop}
    (hg : ∀ᶠ n in atTop, CConvOn 1 atTop U (g n) (f n) ∧ ∀ᶠ i in atTop, q n i) :
    ∃ k : ℕ → ℕ, CConv 1 atTop x (fun n => g n (k n)) p ∧ ∀ᶠ n in atTop, q n (k n) := by
  classical
  let good n := CConvOn 1 atTop U (g n) (f n) ∧ ∀ᶠ i in atTop, q n i
  let diff n := if good n then fun i t => g n i t - f n t else fun _ _ => 0
  have conv n : CConvOn 1 atTop U (diff n) 0 := by
    unfold diff
    split
    next h =>
      intro t ht
      have a := h.1 t ht
      have c := a.sub (cConv_fixed (a.eventually.mono fun _ h => h.contDiffAt))
      exact c.congr (.of_forall fun _ => rfl) (.of_forall fun _ => (sub_self _).symm)
    · exact fun _ _ => cConv_zero
  obtain ⟨k, hq, hc⟩ := CConvOn.diagonal (fun _ _ => cConv_zero) ho conv
    (P := fun n i => good n → q n i) fun n => eventually_imp_distrib_left.mpr fun h => h.2

  refine ⟨k, ((hc x hx).add hf).congr ?_ (.of_forall fun _ => (zero_add _).symm), hg.mono hq⟩
  filter_upwards [tendsto_fst.eventually hg] with z hz
  unfold diff
  rw [ite_eq_left (show good z.1 from hz), sub_add_cancel]

-- On a compact neighborhood one can also retain validity of the approximants.
private lemma diagonal (hf : CConv 1 atTop x f p) {q : ℕ → ℕ → E → Prop}
    (hg : ∀ᶠ z in atTop ×ˢ 𝓝 x, CConv 1 atTop z.2 (g z.1) (f z.1) ∧
      ∀ᶠ w in atTop ×ˢ 𝓝 z.2, q z.1 w.1 w.2) :
    ∃ k : ℕ → ℕ, CConv 1 atTop x (fun n => g n (k n)) p ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 x, q z.1 (k z.1) z.2 := by
  obtain ⟨I, hI, U, hU, h⟩ := mem_prod_iff.mp hg

  let := FiniteDimensional.proper_real E
  have hu := mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨K, hK, hk, hsub⟩ := exists_compact_subset isOpen_interior hu
  obtain ⟨k, hc, hq⟩ := diagonal_set (q := fun n i => ∀ t ∈ K, q n i t)
    (g := g) hf isOpen_interior hu (by
      filter_upwards [hI] with n hn
      refine ⟨fun t ht => (@h (n, t) ⟨hn, interior_subset ht⟩).1,
        (eventually_prod_principal_iff (p := fun z => q n z.1 z.2)).mp ?_⟩
      apply Eventually.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet)
      exact hK.mem_prod_nhdsSet_of_forall fun t ht =>
        (@h (n, t) ⟨hn, interior_subset (hsub ht)⟩).2)
  exact ⟨k, hc, eventually_prod_iff.mpr
    ⟨_, hq, (· ∈ K), mem_interior_iff_mem_nhds.mp hk, fun h _ => h _⟩⟩

end Diagonal

/-- From rendered profiles in focus, choose diagonal shots. -/
public theorem Rendered.to_shots {f : ℕ → Tang d → Center d} {c} {L : Tang d →L[ℝ] Center d}
    (h : Rendered P b H w f)
    (hf : Focus f (orient d b c) (fun t => orient d b (L t))) :
    ∃ S, Shots P b H w c L S := by
  obtain ⟨S, h⟩ := h
  have hc := hf.post (orient d b).contDiff.contDiffAt
  simp only [ContinuousLinearMap.fderiv, orient_orient] at hc
  let g n i t := (zoom n)⁻¹ • (((S n i).tip (w, t)).1 - c)
  obtain ⟨k, hc, hv⟩ := diagonal (g := g) hc.conv
    (q := fun n i t => (S n i).Valid P b H (w, t)) (by
      refine h.mono ?_
      rintro ⟨n, t⟩ ⟨v, U, hc, he⟩
      have ins : CConv 1 atTop t (fun _ : ℕ => Prod.mk w) (Prod.mk w) :=
        (cConv_const tendsto_const_nhds).prodMk cConv_id
      refine ⟨?_, ins.tendsto_nhds.eventually v⟩
      have hv : CConv 1 atTop t (fun i u => ((S n i).tip (w, u)).1)
          (fun u => orient d b (f n u)) := by
        refine (ins.post hc).fst.congr (.of_forall fun _ => rfl) ?_
        exact he.mono fun _ he => (congrArg _ he).symm.trans (orient_orient ..)
      exact (cConv_const tendsto_const_nhds).smul (hv.sub (cConv_const tendsto_const_nhds)))
  exact ⟨fun n => S n (k n), hv, hc⟩

/-! ## Pushing a disk -/

namespace Push

variable {K : Harbor} {F : Cross d} {δ : Port d → Pair}

private structure Entry (p : Param) (H K : Harbor) (F : Cross d)
    (δ : Port d → Pair) (z : Port d) : Prop where
  cont : ContDiffAt ℝ 1 F z
  cost : ContinuousAt δ z
  src : safe H p (F.src z)
  dst : safe K p (F.dst z)
  hop : Hop p.mass (-1 / 2) (shore true H p (F.src z)) (shore false K p (F.dst z)) (δ z)
  pos : 0 < (δ z).1

private lemma entry {p : Param} {l : Filter (Port d)}
    (h : F.Passes H K p.mass (-1 / 2) p.1 1 l) :
    ∃ δ, ∀ᶠ z in l, Entry p H K F δ z := by
  obtain ⟨δ, hδ⟩ := h.path.flow
  refine ⟨δ, ?_⟩
  filter_upwards [h.smooth, h.path.safe, hδ] with z h s d
  simp only [portScale_one] at s d
  exact ⟨h.of_le (by simp), d.1, s.1, s.2, d.2.1, d.2.2⟩

private def turn (b : Bool) : Port d →L[ℝ] Port d :=
  bif b then Port.back d else .id ℝ _

private lemma turn_center (b) (x : Port d) : (turn b x).1 = orient d b x.1 := by
  cases b <;> rfl

private lemma turn_binding (b) (x : Port d) : (turn b x).2.1 = x.2.1 := by
  cases b <;> rfl

private def sign (b : Bool) : Pair →L[ℝ] Pair :=
  bif b then -(.id ℝ _) else .id ℝ _

/-- Extend a shot trajectory in a forward frame. If receiving,
carry the extension backwards after reversal. -/
private lemma extend {X a u v c} (ha : Arrives P b H X u a)
    (hv : safe K P.p v)
    (hc : Hop P.p.mass (-1 / 2) (shore false H P.p (turn b u)) (shore false K P.p v) c)
    (pos : 0 < c.1) :
    Arrives P b K X (turn b v) (a + sign b c) := by
  have hm := (K.slice hv .future).pos
  have hd := (K.slice hv .future).hd
  cases b
  · exact ⟨ha.1, ha.2.src, hv, ha.2.hop.trans hc hm hd, add_pos ha.2.strict pos⟩
  · have hr := (hc.back hm hd).symm hm hd
    have hu := H.safe_back ha.2.dst
    change Hop _ _ (backR (H.shore d .future _ _ (_, Port.back d u)))
      (backR (K.shore d .future _ _ _)) _ at hr
    rw [← K.shore_back hv, ← H.shore_back hu, Port.back_back] at hr
    refine ⟨ha.1, ha.2.src, K.safe_back hv, ha.2.hop.trans hr hm hd, ?_⟩
    exact neg_pos.mpr (add_neg (neg_pos.mp ha.2.strict) (neg_neg_of_pos pos))

private def par (P : Plant d) (H : Harbor) := H.par P.p.mass (-1 / 2)

private def duration (P : Plant d) (H : Harbor) (x : Port d) : Pair :=
  (H.duration d (P.p.mass, -1 / 2, P.p.1, x), 0)

/-- Extend by a wind and a crossed passage. -/
private lemma link {X a u z} (ha : Arrives P b H X u a)
    (hs : H.IsSeam) (hz : Entry P.p H K F δ z)
    (hc : Wind.Connects (par P H) (turn b u) (F.src z)) :
    Arrives P b K X (turn b (F.dst z)) (a + sign b (duration P H (turn b u) + δ z)) ∧
    ContinuousAt (duration P H) (turn b u) := by
  have hu := (hs.safe_connects hc).mp hz.src
  constructor
  · have s := H.slice hu .future
    exact extend ha hz.dst
      ((hs.wind_connects hu hc).hop.trans hz.hop s.pos s.hd)
      (add_pos (hs.duration_pos hu hc.pos) hz.pos)
  · have h := hs.continuousAt hu hc.pos
    exact (h.tendsto.comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds tendsto_id)))).prodMk_nhds tendsto_const_nhds

/-- Argument for the crossed passage: `x` on the new disk,
`y` on the old one with port values `u`. -/
private def arg (u : Disk d → Port d) (x y : Disk d) : Port d :=
  ((u y).1, y.1, x.1)

/-- Phase gap between disk and crossed passage. -/
private def delta (F : Cross d) (u : Disk d → Port d) (x : Disk d) (a : ℝ) :=
  (F (arg u x (a, x.2))).2.1 - (u (a, x.2)).2.2

/-- Adjust the binding to make the link. -/
private def adjust (p : Pair) (F : Cross d) (i : ℕ) (u : Disk d → Port d) (x : Disk d) : Disk d :=
  (Wind.solve p (Wind.mesh i) (delta F u x), x.2)

private lemma joins {p η : Pair} (hm : Wind.IsMesh η)
    {u : Disk d → Port d} {x : Disk d} {a : ℝ}
    (h : Wind.Matches p η a (delta F u x a))
    (he : (u (a, x.2)).2.1 = a) :
    Wind.Connects p (u (a, x.2)) (F.src (arg u x (a, x.2))) := by
  refine ⟨rfl, he.symm, ?_, ?_⟩ <;> rw [he]
  · exact h.pos hm
  · exact h.phase hm

/-- Join across this angle (working in the forward frame).
Take excursion index equal to shot approximation index, and
solve the implicit wind equation including in the limit;
thus we get an actual neighborhood of joining. -/
private lemma adjustment {p : Pair} (hp : Wind.Pos p) {x : Disk d} {u U}
    (hu : CConv 1 (atTop : Filter ℕ) (0, x.2) u U)
    (hf : ContDiffAt ℝ 1 F (arg U x (0, x.2))) :
    CConv 1 atTop x (fun i => adjust p F i (u i)) (fun t => (0, t.2)) ∧
    ∀ᶠ z in atTop ×ˢ 𝓝 x,
      let y := adjust p F z.1 (u z.1) z.2
      (u z.1 y).2.1 = y.1 → Wind.Connects p (u z.1 y) (F.src (arg (u z.1) z.2 y)) := by
  have i := cConv_id (l := (atTop : Filter ℕ)) (k := 1) (x := (x, (0 : ℝ)))
  have old := (i.snd.prodMk i.fst.snd).post hu
  have new := (old.fst.prodMk (i.snd.prodMk i.fst.fst)).comp_left (hf.eventually (by simp))
  have s := Wind.solveConv (x := x) (g := delta F U) (g' := fun i => delta F (u i)) le_rfl
    (cConv_const (tendsto_const_nhds (x := p))) (cConv_const Wind.tendsto_mesh)
    (new.snd.fst.sub old.snd.snd) hp rfl
  constructor
  · have c := s.conv
    simp only [Wind.solve_zero] at c
    exact c.prodMk cConv_id.snd
  · filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0), s.root]
      with _ hi h using joins (Wind.isMesh_mesh hi) h.joins

private def next (P : Plant d) (b : Bool) (H : Harbor)
    (F : Cross d) (δ : Port d → Pair) (S : ℕ → Shot d) (i : ℕ) : Shot d :=
  let u x := turn b ((S i).tip x)
  let y := adjust (par P H) F i u
  let z x := arg u x (y x)
  ⟨(S i).x ∘ y,
   fun x => turn b (F.dst (z x)),
   fun x => (S i).fee (y x) + sign b (duration P H (u (y x)) + δ (z x))⟩

/-- Pushing a profile along one passage (`next` gives the
shots witnessing the new rendering). -/
private lemma passage (hs : H.IsSeam) {f t}
    (h : RenderAt P b H 0 f S t)
    (he : ∀ᶠ z in 𝓝 (f t, 0, w), Entry P.p H K F δ z) :
    RenderAt P b K w (fun r => (F (f r, 0, w)).1) (next P b H F δ S) t := by
  obtain ⟨hv, U₀, hc, hU⟩ := h
  let u i x := turn b ((S i).tip x)
  let U x := turn b (U₀ x)
  have c : CConv 1 atTop (0, t) u U := hc.clm _
  have e : ∀ᶠ r in 𝓝 t, (U (0, r)).1 = f r :=
    hU.mono fun _ h => (turn_center ..).trans h
  rw [← e.self_of_nhds] at he
  have hf := he.self_of_nhds
  obtain ⟨cy, hj⟩ := adjustment (x := (w, t)) (hs.pos hf.src) c hf.cont
  -- After adjusting, go straight through the crossed passage.
  have old := cy.post c
  have cz := old.fst.prodMk (cy.fst.prodMk cConv_id.fst)
  have cf := cz.comp_left (he.mono fun _ h => h.cont)

  have tip := (cf.fst.prodMk (cConv_id.fst.prodMk cf.snd.snd)).clm (turn b)
  refine ⟨build ?_, _, tip, ?_⟩
  · filter_upwards [cy.tendsto_nhds.eventually hv, cz.tendsto.eventually he,
      cy.eventually_contDiffAt, old.eventually_contDiffAt, cz.eventually_contDiffAt,
      tip.eventually_contDiffAt, hj] with z v hz y' o' z' t' j
    obtain ⟨a, e⟩ := v.through.self_of_nhds
    obtain ⟨a, d'⟩ := link a hs hz (j ((turn_binding ..).trans e))
    refine ⟨v.narrow.comp _ y', t', ?_, a, turn_binding ..⟩
    have extra := (d'.tendsto.comp o'.continuousAt.tendsto).add
      (hz.cost.tendsto.comp z'.continuousAt.tendsto)
    exact (v.cost.tendsto.comp y'.continuousAt.tendsto).add
      (((sign b).continuous.tendsto _).comp extra)
  · filter_upwards [e] with r hr
    rw [turn_center, orient_orient, ← hr]

end Push

public lemma select {I E : Type*} {l : Filter I} [Nonempty E] {p : I → E → Prop}
    (h : ∀ᶠ i in l, ∃ x, p i x) : ∃ f : I → E, ∀ᶠ i in l, p i (f i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

namespace Rendered
open Push

variable {K : Harbor} {f : ℕ → Tang d → Center d}

/-- Push through genuine crossed passages by zero links. -/
public theorem push {F : ℕ → Cross d} {l : ℕ → Filter (Port d)}
    (h : Rendered P b H 0 f)
    (hs : H.IsSeam)
    (pass : ∀ᶠ i in atTop, (F i).Passes H K P.p.mass (-1 / 2) P.p.1 1 (l i))
    (room : ∀ᶠ z in atTop ×ˢ 𝓝 0, 𝓝 (f z.1 z.2, 0, w) ≤ l z.1) :
    Rendered P b K w (fun i t => (F i (f i t, 0, w)).1) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨δ, hδ⟩ := select (pass.mono fun _ => entry)
  refine ⟨fun i => Push.next P b H (F i) (δ i) (S i), ?_⟩
  filter_upwards [h, tendsto_fst.eventually hδ, room] with _ ht e r
    using passage hs ht (e.filter_mono r)

end Rendered
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Metric Set Triple Symp
open scoped Topology ContDiff FastNormed Pair PortCache

variable {d : ℕ}

/-- Have an initial profile in the ball, with good lines. -/
@[expose] public def Spark (P : Plant d) (b : Bool) (H : Harbor) (r : ℝ) : Prop :=
  ∃ f S z e n, RenderAt P b H 0 f S 0 ∧
    f 0 = aim d z ∧ ‖z‖ < r ∧ ContDiffAt ℝ 1 f 0 ∧
    e ≠ 0 ∧ n ≠ 0 ∧ HasFDerivAt f (line d e n) 0

namespace Initial

variable {P : Plant d} {b : Bool} {H : Harbor} {k : ℕ}

/-! ## Full disk approximation -/

/-- Approximate the disk by passages from the plaque. -/
def Mix (P : Plant d) (b : Bool) (H : Harbor) (U : Rn d → Port d) (x : Rn d) : Prop :=
  ∃ u : ℕ → Rn d → Port d, CConv 1 atTop x u U ∧
  ∃ (X : ℕ → Rn d → Rn d) (δ : ℕ → Rn d → Pair),
    ∀ᶠ z in atTop ×ˢ 𝓝 x,
      ContDiffAt ℝ 1 (X z.1) z.2 ∧ ContinuousAt (δ z.1) z.2 ∧
      Arrives P b H (X z.1 z.2) (u z.1 z.2) (δ z.1 z.2)

variable {U : Rn d → Port d}

lemma plaque_cont (hr : RootOK P) {x} (hx : ‖x‖ < P.R) :
    ContinuousAt (plaque P b) x :=
  (hr.smooth b hx).continuousAt.snd.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id))

/-- A disk transported from the plaque is isotropic by the
symplectic law at the root, because the transport takes place
on the local branch. -/
lemma isotropic (hr : Roots P k) (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    {X : Rn d → Rn d} {δ : Rn d → Pair} {x}
    (hx : ContDiffAt ℝ 1 X x) (hδ : ContinuousAt δ x) (hu : ContinuousAt U x)
    (ha : ∀ᶠ y in 𝓝 x, Arrives P b H (X y) (U y) (δ y))
    (v w) :
    portForm d (fderiv ℝ U x v) (fderiv ℝ U x w) = 0 := by
  obtain ⟨hx', h⟩ := ha.self_of_nhds
  obtain ⟨A, hA, e, g⟩ := h.branch hd ep
  have ht := (plaque_cont (b := b) hr.base hx').comp hx.continuousAt
  have use : U =ᶠ[𝓝 x] fun y => A.limit P b (P.p, 0, X y) :=
    (hA.unique (tendsto_const_nhds.prodMk_nhds ht.tendsto)
      (e.symm ▸ hu.tendsto) (g.symm ▸ hδ.tendsto)
      (ha.mono fun _ h => h.2.hop)).1.symm
  have f := hr.branch ⟨hx', hA⟩
  have dg := f.jac.1.hasFDerivAt.comp (f := fun y => (0, X y)) x ((hasFDerivAt_const _ _).prodMk
    (hx.differentiableAt one_ne_zero).hasFDerivAt)
  rw [(dg.congr_of_eventuallyEq use).fderiv]
  have hp := f.preserves.self_of_nhds
  change Preserves _ _ (fderiv ℝ (fun z => A.limit P b (P.p, z)) (0, X x)) at hp
  simp only [ContinuousLinearMap.comp_apply]
  rw [hp]
  change _ * std d (0, _) (0, _) = _
  simp only [std_apply, zero_dotProduct, sub_self, mul_zero]

lemma Mix.iso {x} (h : Mix P b H U x) (hr : Roots P k)
    (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) (v w) :
    portForm d (fderiv ℝ U x v) (fderiv ℝ U x w) = 0 := by
  obtain ⟨u, hu, X, δ, ha⟩ := h
  have t := (hu.fderiv (k' := 0) (by simp)).tendsto_center
  have c : Continuous (fun L : Rn d →L[ℝ] Port d => portForm d (L v) (L w)) :=
    ((portForm d).continuous.comp (continuous_id.clm_apply continuous_const)).clm_apply
      (continuous_id.clm_apply continuous_const)
  have p := (c.tendsto _).comp t
  refine tendsto_nhds_unique p (tendsto_const_nhds.congr' ?_)
  filter_upwards [hu.eventually_contDiffAt.curry, ha.curry] with i u a
  exact (isotropic hr hd ep a.self_of_nhds.1 a.self_of_nhds.2.1
    u.self_of_nhds.continuousAt (a.mono fun _ h => h.2.2) v w).symm

/-! ## Normalizing the scalar -/

/-- Straighten a transverse scalar in converging disks. The
correction takes place along the given transverse vector; the other
vectors, specified by `J`, will thus be tangent at fixed binding. -/
lemma straighten {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {β : E → ℝ} {β' : ℕ → E → ℝ} {x v : E}
    (h : CConv 1 atTop x β' β) (hz : β x = 0)
    (hv : fderiv ℝ β x v = 1)
    (J : G →L[ℝ] E) (hj : ∀ t, fderiv ℝ β x (J t) = 0) :
    ∃ (q : ℝ × G → E) (s : ℕ → ℝ × G → E),
      q (0, 0) = x ∧
      (∀ t, Dx 0 t (fun u => q (0, u)) (J t)) ∧
      CConv 1 atTop (0, 0) s q ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 (0, 0), β' z.1 (s z.1 z.2) = z.2.1 := by
  let V : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let input (p : (ℝ × G) × ℝ) := x + J p.1.2 + V p.2
  have e : input ((0, 0), 0) = x := by simp [input]
  have cx : ContDiff ℝ 1 input :=
    (contDiff_const.add (J.contDiff.comp contDiff_fst.snd)).add (V.contDiff.comp contDiff_snd)
  let r (p : (ℝ × G) × ℝ) := β (input p) - p.1.1
  have cc : CConv 1 atTop ((0, 0), 0) (fun i p => β' i (input p) - p.1.1) r :=
    ((cConv_fixed (.of_forall fun _ => cx.contDiffAt)).post
      (by rw [e]; exact h)).sub cConv_id.fst.fst
  have hd := h.contDiffAt.differentiableAt one_ne_zero
  have col t : fderiv ℝ β x (V t) = t := by
    change fderiv ℝ β x (t • v) = t
    rw [map_smul, hv, smul_eq_mul, mul_one]
  have a := cc.implicit le_rfl
    (sub_eq_zero.mpr ((congrArg β e).trans hz)) (by
      refine ⟨.refl ℝ ℝ, ContinuousLinearMap.ext fun t => ?_⟩
      have d := ((Dx.clm 0 t V).const_add (x + J 0)).chainToF hd e
      exact (col t).symm.trans (d.sub_const 0).eq.symm)
  have conv := (cConv_id.prodMk a.conv).comp_left (.of_forall fun _ => cx.contDiffAt)
  let root (z : ℝ × G) := rootNear (fun s => r (z, s)) 0
  have eq : input ((0, 0), root (0, 0)) = x := by rw [show root (0, 0) = 0 from a.center, e]
  refine ⟨_, _, eq, ?_, conv, a.solves.mono fun _ => sub_eq_zero.mp⟩
  -- The scalar correction has zero derivative along the slice.
  intro t
  have dr : DifferentiableAt ℝ root (0, 0) :=
    a.conv.contDiffAt.differentiableAt one_ne_zero
  have d := ((Dx.clm 0 t J).const_add x).add
    ((((Dx.const 0 t (0 : ℝ)).prodMk (Dx.id 0 t)).chainToF dr).clm_comp V)
  have hz := (d.chainToF hd eq).eq_of_sameGerm (Dx.const 0 t 0)
    (((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds tendsto_id).eventually
      (a.limit.mono fun _ => sub_eq_zero.mp))
  rw [map_add, hj, col, zero_add] at hz
  exact d.congr (by rw [hz, map_zero, add_zero])

lemma Mix.spark_of_lines {x v : Rn d} {r : ℝ} {z e n : Pair}
    (h : Mix P b H U x)
    (hz : orient d b (U x).1 = aim d z)
    (hball : ‖z‖ < r) (hb : (U x).2.1 = 0)
    (hv : (fderiv ℝ U x v).2.1 = 1) (he : e ≠ 0) (hn : n ≠ 0)
    (J : Tang d →L[ℝ] Rn d)
    (hj : ∀ t, (fderiv ℝ U x (J t)).2.1 = 0)
    (hl : ∀ t, orient d b (fderiv ℝ U x (J t)).1 = line d e n t) :
    Spark P b H r := by
  obtain ⟨u, hu, X, δ, ha⟩ := h
  have dU := hu.contDiffAt.differentiableAt one_ne_zero
  have dx t := (Dx.fderiv dU t).snd.fst.eq
  obtain ⟨q, s, eq, dq, c, sol⟩ := straighten hu.snd.fst hb
    ((dx v).trans hv) J fun t => (dx _).trans (hj t)
  subst x
  let view (p : Disk d) := orient d b (U (q p)).1
  have tip := c.post hu
  have f := vertical ((tip.fst.clm (orient d b)).contDiffAt)
  let S : ℕ → Shot d := fun i => ⟨X i ∘ s i, u i ∘ s i, δ i ∘ s i⟩
  refine ⟨fun t => view (0, t), S, z, e, n,
    ⟨build (S := S) ?_, _, tip, .of_forall fun _ => rfl⟩, hz, hball, f, he, hn, ?_⟩
  · filter_upwards [c.eventually_contDiffAt, c.tendsto_nhds.eventually ha,
        tip.eventually_contDiffAt, sol] with _ cs a ct sol
    exact ⟨(ContDiffAt.chainTo cs) a.1, ct, (ContinuousAt.chainTo cs.continuousAt) a.2.1, a.2.2, sol⟩
  · refine (f.differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun t =>
      (((dq t).chainToF dU).fst.clm_comp (orient d b)).eq.trans (hl t)

/-! ## Tangent lines -/

lemma even_dir (s : D.Size d) (B : Rn d →L[ℝ] ℝ) :
    ∃ x ≠ 0, s.refl x = x ∧ B x = 0 := by
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (B.comp s.lift).toLinearMap) (by simp [Rn]))
  exact ⟨s.lift x, fun e => hx' (s.lift_injective (e.trans (map_zero _).symm)),
    s.refl_lift x, hx⟩

lemma odd_dir : ∃ y ≠ 0, D.Size.space.refl y = -y := by
  refine ⟨rnJoin 0 1, ?_, rnSplit.injective ?_⟩
  · intro e
    have := congrArg rnSplit e
    rw [rnSplit_join, map_zero] at this
    exact one_ne_zero (congrArg Prod.snd this)
  · rw [D.Size.refl, rnSplit_refl, map_neg, rnSplit_join]
    exact Prod.ext (neg_zero).symm rfl

open ContinuousLinearMap in
/-- Pick one vector of each parity in the binding kernel:
even by counting dimensions, odd by symmetry. -/
lemma both_lines (s : D.Size d) (B : Rn d →L[ℝ] ℝ) (L : Rn d →L[ℝ] Center d)
    (hk : ∀ x, x ≠ 0 → B x = 0 → L x ≠ 0)
    (hr : ∀ x, B (s.refl x) = B x ∧ L (s.refl x) = Center.equator d (L x)) :
    ∃ e n, ∃ (J : Tang d →L[ℝ] Rn d), e ≠ 0 ∧ n ≠ 0 ∧
      ∀ t, B (J t) = 0 ∧ L (J t) = line d e n t := by
  obtain ⟨x, hx, rx, bx⟩ := even_dir s B
  have ne := hk x hx bx
  cases s with
  | plane =>
    refine ⟨L x, L x, (ContinuousLinearMap.id ℝ ℝ).smulRight x, ne, ne, fun t => ⟨?_, ?_⟩⟩
    · change B (t • x) = 0
      rw [map_smul, bx, smul_zero]
    · exact map_smul L _ _
  | space =>
    obtain ⟨y, hy, ry⟩ := odd_dir
    obtain ⟨by', ey⟩ := hr y
    have ex := (hr x).2
    rw [ry, map_neg] at by' ey
    rw [rx] at ex
    have xe : L x = ((L x).1, 0) := Prod.ext rfl (neg_eq_self.mp (congrArg Prod.snd ex.symm))
    have yn : L y = (0, (L y).2) := Prod.ext (neg_eq_self.mp (congrArg Prod.fst ey)) rfl
    have z := neg_eq_self.mp by'
    refine ⟨(L x).1, (L y).2, (fst ℝ ℝ ℝ).smulRight x + (snd ℝ ℝ ℝ).smulRight y,
      fun h => ne (xe.trans (Prod.ext h rfl)),
      fun h => hk y hy z (yn.trans (Prod.ext rfl h)), fun t => ⟨?_, ?_⟩⟩
    · change B (t.1 • x + t.2 • y) = 0
      rw [map_add, map_smul, map_smul, bx, z, smul_zero, smul_zero, add_zero]
    · change L (t.1 • x + t.2 • y) = _
      rw [map_add, map_smul, map_smul, xe, yn]
      exact Prod.ext (by change _ + t.2 • 0 = _; rw [smul_zero, add_zero]; rfl)
        (by change t.1 • 0 + _ = _; rw [smul_zero, zero_add]; rfl)

lemma phase {x y : Port d} (hy : y.2.1 = 1)
    (h : portForm d y x = 0)
    (hx : x.2.1 = 0) (he : orient d b x.1 = 0) :
    x = 0 := by
  have hc : x.1 = 0 := by rw [← orient_orient b x.1, he, map_zero]
  rw [portForm, prodForm_apply, hc, map_zero, zero_add, canon_real_apply,
    hy, hx, zero_mul, sub_zero, one_mul] at h
  exact Prod.ext hc (Prod.ext hx h)

lemma dim (s : D.Size d) : d = 2 ∨ d = 3 := by
  cases s <;> simp

lemma orient_comm (s : D.Size d) (b) (z : Center d) :
    orient d b (Center.equator d z) = Center.equator d (orient d b z) := by
  cases b
  · rfl
  cases s
  · rfl
  · rfl

lemma fixed (s : D.Size d) {c : Center d} (h : c = Center.equator d c) :
    ∃ z, c = aim d z ∧ ‖z‖ ≤ ‖c‖ := by
  cases s
  · exact ⟨c, rfl, le_rfl⟩
  · exact ⟨c.1, Prod.ext rfl (neg_eq_self.mp (congrArg Prod.snd h.symm)), le_max_left ..⟩

/-- Get the profile from the disk, by isotropy and reflection. -/
lemma Mix.spark (s : D.Size d) (ep : EpochAPI) (hr : Roots P k)
    {x v : Rn d} {r : ℝ}
    (h : Mix P b H U x) (hx : s.refl x = x)
    (hs : ∀ᶠ y in 𝓝 x, U (s.refl y) = Port.equator d (U y))
    (hi : Function.Injective (fderiv ℝ U x))
    (hz : ‖(U x).1‖ < r) (hb : (U x).2.1 = 0)
    (hv : (fderiv ℝ U x v).2.1 = 1) : Spark P b H r := by
  have dU : DifferentiableAt ℝ U x :=
    let ⟨_, c, _⟩ := h
    c.contDiffAt.differentiableAt one_ne_zero
  -- The symmetry splits the slice tangent.
  let L : Rn d →L[ℝ] Center d :=
    (orient d b).comp ((.fst ℝ _ _ : Port d →L[ℝ] Center d).comp (fderiv ℝ U x))
  let B : Rn d →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ U x))
  obtain ⟨e, n, J, he, hn, hJ⟩ := both_lines s B L (by
    -- A vertical tangent must vanish, by isotropy.
    intro y hy hBy hLy
    have p := h.iso hr (dim s) (ep.atDim (dim s)) v y
    exact hy (hi ((phase hv p hBy hLy).trans (map_zero _).symm))) (by
    intro y
    have e := ((Dx.clm x y s.refl.toContinuousLinearMap).chainToF dU hx).eq_of_sameGerm
      ((Dx.fderiv dU y).clm_comp (Port.equator d)) hs
    refine ⟨congrArg (fun z => z.2.1) e, ?_⟩
    exact (congrArg (fun z => orient d b z.1) e).trans (orient_comm s b _))
  have eu := hs.self_of_nhds
  rw [hx] at eu
  obtain ⟨z, ez, nz⟩ := fixed s ((congrArg (fun z => orient d b z.1) eu).trans (orient_comm s b _))
  rw [norm_orient] at nz
  exact h.spark_of_lines ez (nz.trans_lt hz) hb hv he hn J (fun t => (hJ t).1) (fun t => (hJ t).2)

/-! ## Rendering through the token -/

/-- The token slice will come with passages for its iterates. -/
def Tunnel (P : Plant d) (S : D.Section d) : Prop :=
  ∀ n, ∃ δ : PC d × PC d → Pair,
    ∀ x y, S.Goes n x y →
      ContinuousAt δ (x, y) ∧
      0 ≤ (δ (x, y)).1 ∧
      Hop P.p.mass (-1 / 2) (P.cut.station (P.p, x)) (P.cut.station (P.p, y)) (δ (x, y))

variable {S : D.Section d}

lemma Tunnel.oriented (h : Tunnel P S) (b : Bool)
    (hm : P.p.mass.Pos) (hd : d = 2 ∨ d = 3) (n : ℕ) :
    ∃ δ : PC d × PC d → Pair,
      ∀ x y, S.Carries b n x y →
        ContinuousAt δ (x, y) ∧
        0 ≤ (side b).time (δ (x, y)).1 ∧
        Hop P.p.mass (-1 / 2) (P.cut.station (P.p, x)) (P.cut.station (P.p, y)) (δ (x, y)) := by
  cases b
  · exact h n
  obtain ⟨δ, hδ⟩ := h n
  refine ⟨fun z => -δ z.swap, fun x y hy => ?_⟩
  obtain ⟨c, p, e⟩ := hδ y x hy
  exact ⟨((ContinuousAt.chainTo (continuous_swap.continuousAt (x := (x, y)))) c).neg,
    neg_nonneg.mpr (neg_nonpos.mpr p), e.symm hm hd⟩

lemma strict {b} {α β : Pair}
    (hα : 0 ≤ (side b).time α.1) (hβ : 0 < (side b).time β.1) :
    0 < (side b).time (α + β).1 := by
  have hp := add_pos_of_nonneg_of_pos hα hβ
  cases b
  · exact hp
  · change 0 < -(α.1 + β.1)
    rw [neg_add]
    exact hp

/-- Composing the approximations with the branch gives
approximations to the full disk at the port; disk convergence
suffices, no convergence of the internal passages required. -/
lemma Tunnel.mix (h : Tunnel P S) (hr : RootOK P) (hd : d = 2 ∨ d = 3)
    {x g} (hg : S.Render b (plaque P b) (ball 0 P.R) x g)
    {A : Branch d} (hA : A.Valid P.cut b H (P.p, g x)) :
    Mix P b H (fun y => A.tip (P.p, g y)) x := by
  obtain ⟨G, hc, V, hV, hf⟩ := hg
  have c := (cConv_const (tendsto_const_nhds (x := P.p))).prodMk hc
  have le : (1 : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨X, hf⟩ := select hf
  obtain ⟨n, hf⟩ := select hf
  choose δ hδ using h.oriented b hr.params.2 hd
  refine ⟨_, c.comp_left ((hA.smooth.of_le le).eventually (by simp)), X,
    fun i y => δ (n i) (plaque P b (X i y), G i y) + A.fee (P.p, G i y), ?_⟩
  filter_upwards [c.tendsto.eventually hA.reaches,
      c.tendsto.eventually ((hA.cost.of_le le).eventually (by simp)),
      hc.eventually_contDiffAt, tendsto_fst.eventually hf, tendsto_snd hV]
    with z reach cost cg h hz
  obtain ⟨cx, hx, carries⟩ := h _ hz
  obtain ⟨cd, cp, hop⟩ := hδ _ _ _ carries
  have hx := mem_ball_zero_iff.mp hx
  have c₁ := (ContinuousAt.chainTo (((plaque_cont hr hx).comp cx.continuousAt).prodMk cg.continuousAt)) cd
  have c₂ := (ContinuousAt.chainTo ((continuousAt_const (y := P.p)).prodMk cg.continuousAt)) cost.continuousAt
  exact ⟨cx, c₁.add c₂, hx, hr.cut b hx, reach.dst,
    hop.trans reach.hop hr.params.2 hd, strict cp reach.strict⟩

lemma mirror_hop (ep : EpochAPI) {cut : EpochCut} {p : Param} {x : PC 3} {u δ}
    (h : Reaches cut b H (p, x) u δ) :
    Hop p.mass (-1 / 2) (cut.station (p, pcRefl x)) (shore b H p (Port.equator 3 u)) δ := by
  rw [ep.station_flip h.src, shore, H.shore_equator h.dst]
  exact h.hop.equator h.src.param.2 (.inr rfl)

/-- By local uniqueness, the branch respects equatorial symmetry
near a symmetric passage on the disk. -/
lemma mirror_disk (s : D.Size d) (ep : EpochAPI)
    {cut : EpochCut} {p : Param} {x : Rn d} {g : Rn d → PC d} {A : Branch d}
    (hx : s.refl x = x)
    (hg : D.DiskGerm s x g)
    (hA : A.Valid cut b H (p, g x))
    (hm : Port.equator d (A.tip (p, g x)) = A.tip (p, g x)) :
    ∀ᶠ y in 𝓝 x, A.tip (p, g (s.refl y)) = Port.equator d (A.tip (p, g y)) := by
  have ht := (continuousAt_const (y := p)).prodMk hg.contDiffAt.continuousAt
  refine (hA.unique (ht.tendsto.comp ?_) ?_ (hA.cost.continuousAt.tendsto.comp ht.tendsto) ?_).1
  · simpa only [hx] using s.refl.continuous.tendsto x
  · have hc := hA.smooth.continuousAt.tendsto.comp ht.tendsto
    rw [← hm]
    exact ((Port.equator d).continuous.tendsto _).comp hc
  · filter_upwards [ht.eventually hA.reaches, hg.refl] with y h e
    cases s
    · exact h.hop
    · dsimp only [Function.comp_apply]
      rw [show g _ = pcRefl (g y) from e]
      exact mirror_hop ep h

/-- A transverse curve, now in our chosen dimension. -/
def Sweep (cut : EpochCut) (p : Param) (b : Bool) (H : Harbor) (r : ℝ)
    (curve : ℝ → PC d) : Prop :=
  ∃ (u : ℝ → Port d) (δ : ℝ → Pair),
    ContinuousAt u 0 ∧ ContinuousAt δ 0 ∧
    ∀ᶠ t in 𝓝 0,
      Reaches cut b H (p, curve t) (u t) (δ t) ∧
      ‖(u t).1‖ < r ∧ (u t).2.1 = t ∧ Port.equator d (u t) = u t

/-- Pull it together: take the disk rendered at a sweep point,
extend it to a full mixed disk at the port and use transversality. -/
lemma Tunnel.spark (s : D.Size d) (ep : EpochAPI) (hr : Roots P k)
    (h : Tunnel P S) {γ : ℝ → Rn d} {g r}
    (hd : DifferentiableAt ℝ γ 0) (hx : s.refl (γ 0) = γ 0)
    (hg : D.DiskGerm s (γ 0) g)
    (ha : S.Render b (plaque P b) (ball 0 P.R) (γ 0) g)
    (hs : Sweep P.cut P.p b H r (g ∘ γ)) :
    Spark P b H r := by
  obtain ⟨u, δ, cu, cd, hs⟩ := hs
  obtain ⟨reach, ball, zero, eq⟩ := hs.self_of_nhds
  obtain ⟨A, hA, e, cost⟩ := reach.branch (dim s) (ep.atDim (dim s))
  -- Continue to the seam.
  let U (y : Rn d) := A.tip (P.p, g y)
  have dg := hg.contDiffAt.differentiableAt (by decide)
  have dU : DifferentiableAt ℝ U (γ 0) := (DifferentiableAt.chainTo dg) hA.jac.1
  have eU : U (γ 0) = u 0 := e
  rw [← eU] at ball zero eq
  have inj : Function.Injective (fderiv ℝ U (γ 0)) := by
    intro a b e
    have col t := ((Dx.fderiv dg t).chainToF hA.jac.1).eq
    exact hg.rank (hA.jac.2.injective ((col a).symm.trans (e.trans (col b))))
  have mix := h.mix hr.base (dim s) ha hA
  refine Mix.spark s ep hr mix hx (mirror_disk s ep hx hg hA eq) inj ball zero
    (v := fderiv ℝ γ 0 1) ?_
  -- Nonzero transverse derivative: read on the given sweep.
  have t := (continuousAt_const (y := P.p)).prodMk ((ContinuousAt.chainTo hd.continuousAt) dg.continuousAt)
  have use : (fun t => U (γ t)) =ᶠ[𝓝 0] u :=
    (hA.unique t.tendsto (e.symm ▸ cu.tendsto) (cost.symm ▸ cd.tendsto)
      (hs.mono fun _ h => h.1.hop)).1
  refine ((Dx.fderiv hd 1).chainToF dU).snd.fst.eq_of_sameGerm (Dx.id 0 1) ?_
  filter_upwards [use, hs] with _ e h
  rw [e]
  exact h.2.2.1

lemma Sweep.slice (ep : EpochAPI) {s : D.Size d} {cut p r} {f : ℝ → PC d}
    (h : Sweep cut p b H r (fun t => s.up (f t))) :
    Sweep cut p b H r f := by
  cases s with
  | space => exact h
  | plane =>
    obtain ⟨u, δ, cu, cd, hs⟩ := h
    let v (t) : Port 2 := ((u t).1.1, (u t).2)
    refine ⟨v, δ, cu.fst.fst.prodMk cu.snd, cd, hs.mono ?_⟩
    rintro t ⟨reach, ball, binding, eq⟩
    have z : (u t).1.2 = 0 := neg_eq_self.mp (congrArg (fun w => w.1.2) eq)
    refine ⟨?_, lt_of_le_of_lt (le_max_left ..) ball, binding, rfl⟩
    rw [show u t = Port.incl (v t) from Prod.ext (Prod.ext rfl z) rfl] at reach
    have hx : cut.At (p, f t) := (ep.valid_up cut _).mp reach.src
    refine ⟨hx, (H.safe_incl.mp reach.dst).2, (hop_planeIncl_iff hx.param.2).mp ?_, reach.strict⟩
    rw [← ep.station_up hx, shore, ← H.shore_incl reach.dst]
    exact reach.hop

lemma Sweep.congr {cut p r} {f g : ℝ → PC d} (h : Sweep cut p b H r f)
    (he : g =ᶠ[𝓝 0] f) : Sweep cut p b H r g := by
  obtain ⟨u, δ, cu, cd, hs⟩ := h
  refine ⟨u, δ, cu, cd, ?_⟩
  filter_upwards [hs, he] with _ h e
  rwa [e]

/-! ## From access and wetness -/

variable {T : Setup} {u : ℝ}

lemma sweep_wet {cut : EpochCut} {x : ℝ → PC 3}
    (hh : T.h = -1 / 2) (hm : T.m.total = 1)
    (hx : ∀ᶠ t in 𝓝 0, cut.At (T.param u, x t))
    (h : T.Crosses u b (fun t => cut.station (T.param u, x t))) :
    Sweep cut (T.param u) b T.main T.r x := by
  obtain ⟨z, δ, cz, cd, hs⟩ := h
  let a : Pair → Pair := bif b then (fun x => -x) else id
  have ca : Continuous a := by cases b; exact continuous_id; exact continuous_id'.neg
  refine ⟨z, a ∘ δ, cz, ca.continuousAt.comp cd, ?_⟩
  filter_upwards [hs, hx] with t h hx
  obtain ⟨safe, ball, zero, binding, pos, hop⟩ := h
  have mass : (T.param u).mass = T.m := Param.mass_ofMass _ hm
  rw [hh, ← mass] at safe hop
  refine ⟨?_, ball, binding, Prod.ext (Prod.ext rfl (neg_eq_self.mpr zero)) rfl⟩
  cases b
  · exact ⟨hx, safe, hop, pos⟩
  · exact ⟨hx, safe, Hop.symm hop hx.param.2 (.inr rfl),
      neg_pos.mpr (neg_neg_of_pos pos)⟩

public theorem spark (ep : EpochAPI) (hr : Roots P k)
    (hh : T.h = -1 / 2) (hm : T.m.total = 1) (hp : P.p = T.param u)
    {t : D.Token} (ht : t.Valid) (hw : t.Wet T u P.cut)
    {s : D.Size d}
    (ha : t.Access s b (plaque P b) (ball 0 P.R)) :
    Spark P b T.main T.r := by
  have em : P.p.mass = T.m := hp.symm ▸ Param.mass_ofMass _ hm
  have tunnel : Tunnel P (t.slice s) := by
    intro n
    obtain ⟨δ, hδ⟩ := hw.slice_goes ep ht (em ▸ hr.base.params.2) hm hh s n
    rw [← hp, ← em, hh] at hδ
    exact ⟨fun z => δ z.1, fun x y h =>
      let ⟨c, p, _, h⟩ := hδ x y h
      ⟨c.comp continuousAt_fst, p, h⟩⟩
  -- Get a disk at the crossing point on the test disk of the token.
  obtain ⟨e, he, render⟩ := ha
  obtain ⟨γ, cg, hγ, hv, hc⟩ := hw.access b e he
  obtain ⟨g, hg, -, hk, hrend⟩ := render _ hγ
  have diff := (DifferentiableAt.chainTo (cg.differentiableAt one_ne_zero)) s.lift.differentiableAt
  refine Tunnel.spark s ep hr tunnel diff (s.refl_lift _) hg hrend ?_
  apply Sweep.slice ep (s := s)
  rw [hp]
  exact (sweep_wet hh hm (hv.mono fun _ => hw.section_at _) hc).congr
    (cg.continuousAt.eventually hk)

end Initial
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

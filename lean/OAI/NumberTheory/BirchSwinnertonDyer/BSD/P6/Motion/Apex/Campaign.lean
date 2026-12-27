module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Stability
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Placements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.TaskDrift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.JumpBody
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.MotionTasks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek.Assembly

/-!
Applying stability for the placement motions.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision BanSlice _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2
open scoped ENNReal Topology

private lemma choose_level (B : Growth) :
    ∃ j, Levels j ∧ ∀ n : ℕ, B (ell n) ≤ (j n : ℝ) := by
  refine ⟨fun n => ⌈ell n + B (ell n)⌉₊, ⟨?_,?_⟩, fun n =>
    (le_add_of_nonneg_left (ell_nonneg n)).trans (Nat.le_ceil _)⟩
  · refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono ?_ <|
      tendsto_ell_atTop.comp tendsto_natCast_atTop_atTop)
    exact fun n => (le_add_of_nonneg_right (B.nonneg _)).trans (Nat.le_ceil _)
  · refine ⟨Growth.id + B + 1, fun n => ?_⟩
    simpa [abs_of_nonneg (ell_nonneg _), max_eq_right (ell_nonneg _)]
      using (Nat.ceil_lt_add_one (add_nonneg (ell_nonneg n) (B.nonneg (ell n)))).le

private lemma common (f g h i : Growth) : ∃ G : Growth,
    (∀ x, f x ≤ G x) ∧ (∀ x, g x ≤ G x) ∧ (∀ x, h x ≤ G x) ∧ (∀ x, i x ≤ G x) := by
  refine ⟨f+g+h+i, ?_,?_,?_,?_⟩
  all_goals
    intro x
    change _ ≤ f x + g x + h x + i x
    linarith [f.nonneg x,g.nonneg x,h.nonneg x,i.nonneg x]

private lemma shift_allowance {C : Type*} [Category* C] [Preadditive C] [CostCat C] {X Y : C}
    {f : X ⟶ Y} {u v w : ℝ} {F G : Growth} (h : ∀ x, F x ≤ G x) (hu : |u| ≤ v)
    (hf : Light F |u| w f) : Light G v w f :=
  fun s hs => (ocost_mono _ (add_le_add le_rfl
    ((F.mono (add_le_add hu le_rfl)).trans (h _)))).trans (hf s hs)

variable {R : Realization} {A : Finset ℝ} {C b : ℝ}

private lemma drive (hc : 0 ≤ C) (hb : b ∈ Set.Ioc 0 1) {t : ℝ}
    (E : ℕ × Cab t → Equation R.W.arch)
    (h : (Pixel.cast R A C t).Drift (fun x => (E x).f) (fun x => (E x).observe))
    {D : Set (Room A)} (hD : D ⊆ Floor.region A.card)
    (p : D → Cab t) (hp : ∀ x, (p x).val = place A x) :
    ∃ j G, Levels j ∧ ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      Transit (ballet R A hc hb) G n (j n) (fun x => E (n,p x)) δ := by
  obtain ⟨hf, a,d,ha,hd,eq, S,T,err,B,rank⟩ := h
  obtain ⟨F,hF⟩ := weight_iff.mp hf
  obtain ⟨L,hL⟩ := weight_iff.mp ha
  obtain ⟨M,hM⟩ := weight_iff.mp hd
  obtain ⟨N,hN⟩ := weight_iff.mp err
  obtain ⟨G,gF,gL,gM,gN⟩ := common F L M N
  obtain ⟨j,hj,hB⟩ := choose_level B
  refine ⟨j,G,hj,fun δ hδ => ?_⟩
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_ell_atTop.comp tendsto_natCast_atTop_atTop)).eventually (ge_mem_nhds hδ)]
    with n hn
  obtain ⟨hs,ht⟩ := rank n _ (hB n)
  refine ⟨?_, fun x => S n (j n) (p x), fun x => T n (j n) (p x),
    fun x => (hs _).trans (ENNReal.ofReal_le_ofReal hn),
    fun x => (ht _).trans (ENNReal.ofReal_le_ofReal hn), ?_⟩
  · have hle : |ell n| ≤ size n (j n) := by simp [size, abs_of_nonneg (ell_nonneg _)]
    exact fun x => shift_allowance gF hle (hF (n,p x))
  rintro _ _ _ ⟨z,_,he⟩ x y
  rw [← he]
  intro he'
  have hnear : z.Near (p x).val (p y).val := by
    rw [hp, hp]; exact near _ (hD x.property) (hD y.property) he'
  let e := (n, Pixel.Edge.mk z _ _ hnear)
  have hle : abs (|ell n| + z.J) ≤ size n z.J := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (ell_nonneg _)]
    exact le_rfl
  exact ⟨a e, d e, shift_allowance gL hle (hL e), shift_allowance gM hle (hM e),
    congrFun eq e, shift_allowance gN hle (hN e)⟩

open MeasureTheory

def law (A : Finset ℝ) : Filter Place :=
  (ae (volume.restrict (Floor.region A.card))).map (place A)

instance : CountableInterFilter (law A) := by unfold law; infer_instance

instance : (law A).NeBot :=
  NeBot.map (ae_neBot.mpr (mt Measure.restrict_eq_zero.mp
    (Floor.isOpen.measure_pos _ Floor.nonempty).ne')) _

/-- Actually parametrized by the open region. -/
def OnFloor (A : Finset ℝ) (p : Place) : Prop := p ∈ place A '' Floor.region A.card

theorem on_floor (A : Finset ℝ) : ∀ᶠ p in law A, OnFloor A p :=
  eventually_map.mpr ((ae_restrict_mem Floor.isOpen.measurableSet).mono fun x hx => ⟨x,hx,rfl⟩)

open P3.Mask

private lemma secured [R.World] {K : Place → R.W.arch.Space} {s : Set ℝ}
    (ha : 2 ≤ A.card) (off : Disjoint (P4.physical A) s)
    (h : ∀ {C b} (hc : 0 ≤ C) (hb : b ∈ Set.Ioc 0 1) {U} {m : P3.Mask.RealOp R U},
      Assembled (ballet R A hc hb) m → Stable m (essentialSup (law A) K)) :
    TrekStable s (essentialSup (law A) K) := by
  intro p hp U f hf
  have hedge : (P3.Mask.pad (realAxes A) : Set ℝ) = P4.physical A := by
    rw [P3.Mask.pad, Finset.erase_eq_of_notMem (zero_notMem_realAxes A), _root_.ite_eq_left (by
      simpa [realAxes] using ha)]
    rw [P4.physical_eq_image]
    simp [realAxes]
  obtain ⟨C,hC,a⟩ := p.assembly (realAxes A) (hedge.symm ▸ off.symm.mono_left hp)
  let b := min p.floor 1
  have hb : b ∈ Set.Ioc 0 1 := ⟨lt_min p.floor_pos zero_lt_one,min_le_right ..⟩
  suffices Has : Assembled (ballet R A hC.le hb) f from h _ _ Has
  refine ⟨Growth.const C * (1 + Growth.id),fun ε hε => ?_⟩
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds hε)] with J hJ V r
  obtain ⟨D,q,hq,I,inst,m,t,e,num,w⟩ := a hf J r
  refine ⟨D,q,hq.trans (ENNReal.ofReal_le_ofReal hJ),I,inst,m,?_,e,fun i => ?_⟩
  · simpa [abs_of_pos hC] using num
  obtain ⟨thin,lo,agree,cost⟩ := w i
  let z : Pixel R A C :=
    ⟨D,J,m i,t i,thin,agree, fun y hy =>
      (ocost_mono _ (mul_le_mul_of_nonneg_left (by linarith) hC.le)).trans (cost y hy)⟩
  refine ⟨D,𝟙 _,m i,_,Beat.play z ((min_le_left ..).trans lo) rfl,?_⟩
  simp

private def matrixEquation {ι : Type} [_root_.Finite ι] (f : Matrix ι ι (End R.W.arch)) (i : ι) :
    Equation R.W.arch where
  X := Ban.pi (fun _ : ι => R.W.arch)
  Y := Ban.pi (fun _ : ι => R.W.arch)
  f := Ban.matrixPi f
  observe := Ban.π _ i
  contract := by
    rw [Part.image_le_iff_le_preimage]
    intro U x hx
    exact (pi_ball _ _ x).mp hx i

open Log

/-- Stability under paths off the physical axes, for essential joins
tested on placements. Here `K z` is the closed subspace at placement
`z`. The pointwise approximation hypothesis says it is estimated
well by the finite jump bodies (`N` going to infinity before `k`).
The motion test requires the corresponding systems of equations
to be equivariant in each test edge kit. -/
theorem retains [R.World] (ha : 2 ≤ A.card)
    {s} (off : Disjoint (P4.physical A) s)
    {m : Place × ℕ → Log.Shape}
    {T : MF (fun _ => End (Formal.of R.W.arch)) m m}
    {u : MF (fun _ => End (Formal.of R.W.arch)) m 1}
    {p : Place → End R.W.arch}
    (c : ℂ) (r : ℕ → ℂ) {K : Place → R.W.arch.Space}
    (walks : ∀ t G, tasks R A t G → Walks G T u p)
    (approximates : ∀ z, Approx (K z) atTop fun k N =>
      jumpBody (p z) (T (z,testDepth N)) (u (z,testDepth N)) c (r k) k N) :
    TrekStable s (essentialSup (law A) K) := by
  refine secured ha off ?_
  intro C b hc hb U f hf
  suffices Valid (ballet R A hc hb) (K ∘ place A) from this.stability R.W.finite hf
  intro D hD hd
  obtain ⟨t,ht,bnd⟩ := occupant hD hd
  let slot (x : D) : Cab t := ⟨_,bnd x⟩
  let F k := testMatrix T u p t c (r k) k
  let E k q := matrixEquation (F k q) (.inl ())
  refine ⟨fun k n x => E k (n,slot x), fun x => approximates (slot x).val,
    Eventually.of_forall fun k => ?_⟩
  exact drive hc hb (E k)
    (task_drift R A t (F := F k) (fun G hG => walks _ G hG _ _ k) ht C)
    hD _ (fun _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex

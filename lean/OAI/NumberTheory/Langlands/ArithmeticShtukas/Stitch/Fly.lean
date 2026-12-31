module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.OpenGauge

/-!
# Coupons from the reservoir
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open CategoryTheory UpperHalfPlane Filter Topology
open ArithmeticGeometry.Langlands.Slot LatticeModifications Replay Sweep Detect

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C H : Bool → RatSlot}
  {p : License} {t : Climate G W} {l : G → ℝ}

variable [IsTopologicalGroup G] {P : Pitch p t l}
open Orbit


/-! ## Paying vertices on a cube -/

section
lemma pins_span {S : Screen W (Query C)} {r : Reading W (Query C)}
    (hr : r ∈ S.span) {X Y : Query C} {w : W}
    (h : ∀ τ, S.pin τ w X = S.pin τ w Y) : r w X = r w Y := by
  induction hr using Submodule.span_induction with
  | mem _ f => obtain ⟨_,rfl⟩ := f; exact h _
  | zero => rfl
  | add _ _ _ _ a b => exact congrArg₂ (· + ·) a b
  | smul c _ _ a => exact congrArg (c • ·) a

lemma atCorner_eq_sum {ι : Type} [Fintype ι] (b : ι → Bool)
    (ax : ι → Reading W (Query C)) (i w) :
    atCorner (fun j X => ax j w ⟨i,X⟩) b =
      fun X => (∑ j, Extract.sign (b j) • ax j) w ⟨i,X⟩ := by
  ext X
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  rfl

lemma δ_pos (n m : ℕ) : 0 < δcube n m := by
  have := Real.log_nonneg (show (1:ℝ) ≤ m+1 by simp)
  unfold δcube
  positivity

lemma Ticket.vertex_of_axes (y : Ticket P)
    {ι : Type} [Fintype ι] (ax : ι → Reading W (Query P.C)) (hm : ∀ j, ax j ∈ P.S.span)
    (hs : ∀ j, P.S.size (ax j y.w) ≤ δcube y.n (Fintype.card ι))
    (hv : ∀ b : ι → Bool, ∃ σ, ∀ v X,
      (∑ j, Extract.sign (b j) • ax j) v X = y.root v (P.S.perm σ X)) : y.Vertex := by
  intro i x f hf
  let e := P.last i x f hf
  have ec := P.color i x f hf
  refine ⟨ι,inferInstance,fun g j X => ax j (t.shift g y.w) ⟨i,X⟩,?_,?_,?_⟩
  · intro g j
    apply ec.good _ (hm j) _ _ (δ_pos ..)
    rw [P.preserve (hm j) _ g.property]
    exact hs j
  · intro g b
    let v := t.shift g y.w
    let r := ∑ j, Extract.sign (b j) • ax j
    rw [atCorner_eq_sum]
    change e.P.Good (fun X => r v ⟨i,X⟩) e.cost
    rw [← mul_one e.cost]
    have rm : r ∈ P.S.span := Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hm j))
    apply ec.good r rm v 1 zero_lt_one
    obtain ⟨σ,h⟩ := hv b
    exact ((P.S.size_eq_perm y.mem σ v (h v)).trans
      (P.preserve y.mem _ g.property _)).le.trans y.unit.le
  · intro b
    obtain ⟨σ,h⟩ := hv b
    obtain ⟨ζ,hζ⟩ := ec.colors σ
    refine ⟨ζ,fun g X => ?_⟩
    simp only [atCorner_eq_sum, h]
    exact pins_span y.mem (fun τ => (P.S.pin_mul τ σ _ _).symm.trans (hζ X _ _))

def stop : Bool → ℝ
  | false => -3/4
  | true => -1/4

abbrev Office.shift (t : Climate G W) (g : Office G) : W → W :=
  fun w => t.shift g w

lemma Pitch.of_cube {V : Set W} {n : ℕ} (i : Bool)
    (c : P.S.Cube (Office.shift t) (fun g => l g) V 1 n)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ (y : Ticket P) (b : Bool), y.w ∈ V ∧ y.n = n ∧ y.Vertex ∧
      y.φ ∈ Set.Icc (stop b + 1/4) (stop b + 3/4) ∧ y.Starts i ε := by
  obtain ⟨A,φ,⟨lo,hi⟩,narrow,mass,m⟩ := P.narrow_side c.mem c.w c.size_eq hp i
  let x := Stitch.stage P.α c.root i c.w A
  obtain ⟨b,hb⟩ : ∃ b, φ ∈ Set.Icc (stop b + 1/4) (stop b + 3/4) := by
    rcases le_total φ 0 with h|h
    · exact ⟨false,by constructor <;> simp [stop] <;> linarith⟩
    · exact ⟨true,by constructor <;> simp [stop] <;> linarith⟩
  obtain ⟨u,hu,hx⟩ : ∃ u : ℝ, |u| = 1 ∧ u * x = |x| := by
    rcases le_total x 0 with h|h
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
  have sz {r} (h : r ∈ P.S.span) (w) :
      P.S.size ((u • r) w) = P.S.size (r w) := by
    rw [LinearMap.smul_apply, (P.S.finite h w).size_smul, hu, one_mul]
  let y : Ticket P := {
    n := n
    root := u • c.root
    w := c.w
    φ := φ
    mem := P.S.span.smul_mem u c.mem
    unit := (sz c.mem c.w).trans c.size_eq
    modulus := fun g hg => (sz c.mem _).le.trans (c.modulus ⟨g,hg⟩)
  }
  refine ⟨y,b,c.weight,rfl,?_,hb,A,narrow,mass,?_⟩
  · refine y.vertex_of_axes (fun j => u • c.axis j)
      (fun j => P.S.span.smul_mem u (c.mem_axis j)) ?_ ?_
    · intro j
      rw [sz (c.mem_axis j)]
      have := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card c.J + 1 by simp)
      unfold δcube
      apply (le_div_iff₀' (by positivity)).mpr
      simpa only [one_mul] using c.tiny j
    · intro a
      obtain ⟨σ,h⟩ := c.permute a
      refine ⟨σ,fun v X => ?_⟩
      change _ = u * c.root v (P.S.perm σ X)
      rw [← h, Finset.mul_sum, LinearMap.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ u _
  · change _ - y.root (t.shift 1 _) _ ≤ _
    rw [t.one]
    change _ - u * x ≤ _
    rwa [hx]

end

/-! ## Coupons from the reservoir -/

section
open MeasureTheory

/-- Local cube launch permission (independent of the split criterion used to earn it). -/
def CubesNear {O : Type} (S : Screen W O) (w : W) : Prop :=
  ∃ U ∈ 𝓝 w, ∀ V ⊆ U, ∀ {G : Type} {T : G → W → W} {l : G → ℝ},
    S.Isometric T → Nonempty (Extract.Reservoir T l V) →
      ∀ m : ℕ, ∃ n ≥ m, Nonempty (S.Cube T l V 1 n)

lemma Pitch.fly [CompleteSpace W] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    (P : Pitch p t l) (L : Extract.Gauge μ l) (o : IsOpen (connectedComponent (1 : G)))
    (launch : CubesNear P.S P.w₀) : Nonempty (Flight P) := by
  obtain ⟨ν,hν,⟨L'⟩⟩ := gauge_comap (H := Office G) o L
  have room : (Office G : Set G) ∈ 𝓝 1 := o.mem_nhds mem_connectedComponent
  obtain ⟨_,large,get⟩ := launch
  obtain ⟨V,small,hc,hv,hz,R,b⟩ := Climate.bands P.booked
    large (inter_mem P.room room)

  have cubes : ∀ m, ∃ n ≥ m, Nonempty (P.S.Cube (Office.shift t) (fun g => l g) V 1 n) := by
    refine get V small (fun _ h g => P.preserve h _ g.property) ?_
    have k : Tendsto (Subtype.val : Office G → G) (𝓝 1) (𝓝 1) :=
      continuous_subtype_val.tendsto (1 : Office G)
    exact Extract.reservoir (fun g : Office G => t.shift g)
      (fun g h => t.stack g h) t.one (fun x => (t.continuous x).comp continuous_subtype_val)
      L' hv hc (z := P.w₀) (k.eventually (p := fun g => t.shift g P.w₀ ∈ V) hz)

  obtain ⟨ε,dec,hp,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let s (n : ℕ) := Bool.not^[n] true
  let i := s (dawn P.B)
  have often : ∃ᶠ m in atTop, ∃ b : Bool, ∃ y : Ticket P,
      y.w ∈ V ∧ m ≤ y.n ∧ y.Vertex ∧
      y.φ ∈ Set.Icc (stop b + 1/4) (stop b + 3/4) ∧ y.Starts i (ε m) := by
    refine (Eventually.of_forall fun m => ?_).frequently
    obtain ⟨n,hn,⟨c⟩⟩ := cubes m
    obtain ⟨y,i,Y,rfl,h⟩ := Pitch.of_cube i c (hp m)
    exact ⟨i,y,Y,hn,h⟩
  obtain ⟨j,freq⟩ := frequently_exists.mp often
  choose q hq y weight lower vertex phase starts using (frequently_atTop.mp freq)
  refine ⟨{
    y := y
    tends := tendsto_atTop_mono (fun m => (hq m).trans (lower m)) tendsto_id
    vertex := vertex
    base := stop j
    floor := by cases j <;> simp [stop, Floor]
    phase := phase
    side := s
    anchor := rfl
    step := fun k => by simp only [s, Function.iterate_succ_apply', Bool.not_not]
    start := ?_
    R := R
    one := fun k => (b k).1
    room := fun k => (b k).2.1
    valid := fun k g hg m => (b k).2.2.1 g hg _ (weight m)
    wind := fun k => Eventually.and room (b k).2.2.2
  }⟩
  intro δ hδ
  filter_upwards [lim.eventually (gt_mem_nhds hδ)] with m hm
  have d : ε (q m) ≤ δ := (dec.antitone (hq m)).trans hm.le
  obtain ⟨V,h,mass,g⟩ := starts m
  exact ⟨V,⟨fun _ e => h.1 (e.trans_le (sub_le_sub_left d _)),
    ((P.H i).P I).low_mono h.2 (by linarith)⟩, mass, g.trans d⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

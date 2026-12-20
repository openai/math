module

public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C09.Star.API
public import OAI.NumberTheory.BSD.C09.Vol.Basic
public import OAI.NumberTheory.BSD.C09.Vol.Model
public import OAI.NumberTheory.BSD.C09.Mask.Pressure
import OAI.NumberTheory.BSD.C09.Vol.ProfileMass
import OAI.NumberTheory.BSD.C09.Vol.Spokes
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Prob.Degree.Call

/-!
# Arithmetic sections, integration, and basic volume properties

Assembly via PlayerAPI in PlayerProof.
-/

noncomputable section

/-! ## Transfer inequalities on diagonals from binary diagrams -/

namespace OAI.NumberTheory.BSD.C09.Arena
open ShaFiniteness Stage Obj

variable [ArenaAPI] {A : AC} [A.Tensor] {G : PhaseGroup}
  {T : Kernel A G} {ι : Type} [Finite ι] (a : Arena T ι)

/-- Binary cylinder hom for two distinct vertices. -/
theorem diag_transfer {i j : ι} (h : i ≠ j) :
    ∃ f : CompleteLatticeHom (T.tape (a.w i) ⊗ᵦ T.tape (a.w j)).Cut a.X.Cut,
      (∀ U, f (U ⊗ₛ ⊤) = a.cyl i U) ∧
      (∀ V, f (⊤ ⊗ₛ V) = a.cyl j V) ∧
      (∀ p, f (T.diag (a.w i) T (a.w j) p) = a.diag i j p) := by
  obtain ⟨b,e,_,h⟩ := a.exists_split₂ h
  let g : CompleteLatticeHom
      ((T.tape (a.w i) ⊗ᵦ T.tape (a.w j)) ⊗ᵦ b.X).Cut a.X.Cut := e.fiber.cut
  exact ⟨g.comp ((rect _ b.X.fiber).leftCL), h⟩

theorem diag_transfer_inc {i j : ι} (h : i ≠ j) (p : Profile G)
    {U U' : (T.tape (a.w i)).Cut} {V V' : (T.tape (a.w j)).Cut}
    (hle : T.diag (a.w i) T (a.w j) p ⊓ (U ⊗ₛ V) ≤ U'.cross V') :
    a.diag i j p ⊓ (a.cyl i U ⊓ a.cyl j V) ≤ a.cyl i U' ⊔ a.cyl j V' := by
  obtain ⟨f,hi,hj,hdiag⟩ := a.diag_transfer h
  rw [Cut.tens_eq_inf, Cut.cross] at hle
  simpa only [map_inf, map_sup, hi, hj, hdiag] using OrderHomClass.monotone f hle

end OAI.NumberTheory.BSD.C09.Arena

/-! ## Arithmetic section properties -/

namespace OAI.NumberTheory.BSD.C09.Vol.SectionProof
open ShaFiniteness Stage Obj

section
variable [ArenaAPI] {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
  {T : Kernel A G} [T.Sound]
  {ι : Type} [Finite ι] (a : Arena T ι)

private theorem neutral : a.X.Neutral := by
  let b := Arena.std T a.w
  have hb : b.X.Neutral :=
    AC.Bundle.Neutral.tensor (B := fun i => T.tape (a.w i)) (fun i => T.neutral (a.w i))
  exact hb.iso (b.iso a rfl).e

private theorem clear_cyl (i : ι)
    {U} (h : (T.tape (a.w i)).Clear U) :
    a.X.Clear (a.cyl i U) := by
  obtain ⟨b,e,_,he⟩ := a.exists_split i
  rw [← he]
  exact (h.tens (neutral b).clear_top).map e.hom (neutral a)

omit [A.Ambient] [T.Sound] in
private theorem good_cyl (i : ι)
    {U} (h : (T.tape (a.w i)).Good U) :
    a.X.Good (a.cyl i U) := by
  obtain ⟨b,e,_,he⟩ := a.exists_split i
  rw [← he]
  exact (h.tens b.X.good_top).map e.hom

variable [DiagTheory]

omit [ArenaAPI] in
private theorem good_K (w : ℝ) {p : Profile G} (hp : T.cost.Regular p) :
    (T.tape w).Good (T.K w p) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact h.good_K w hp

private theorem good_slots {p : ι → Profile G}
    (hp : ∀ i, T.cost.Regular (p i)) :
    a.X.Good (a.slots p) :=
  InfClosed.iInf_mem (s := {U | a.X.Good U}) (fun _ h _ k => AC.Bundle.Good.inf h k)
    a.X.good_top (fun i => good_cyl a i (good_K _ (hp i)))

private theorem clear_diag {i j : ι} (hne : i ≠ j) (p : Profile G) :
    a.X.Clear (a.diag i j p) := by
  obtain ⟨b,e,_,_,_,he⟩ := a.exists_split₂ hne
  rw [← he]
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact ((h.clear_diag h _ _ p).tens (neutral b).clear_top).map e.hom (neutral a)

private theorem clear_sec (P : PGraph G ι) : a.X.Clear (a.sec P) := by
  have hc : InfClosed {U | a.X.Clear U} := fun _ h _ k => AC.Bundle.Clear.inf h k
  have ht := (neutral a).clear_top
  refine hc.iInf_mem ht fun i => hc.iInf_mem ht fun j => ?_
  by_cases h : i = j
  · subst j
    simpa [a.diag_zero] using ht
  · exact clear_diag a h _

open Filter Topology

omit [A.Ambient] [DiagTheory] in
private theorem tendsto_sec {P : ℕ → PGraph G ι} {Q : PGraph G ι}
    (hl : ∀ n i j, (P n i j).Lsc)
    (hm : ∀ i j, Monotone (fun n => P n i j))
    (ht : ∀ i j z, Tendsto (fun n => P n i j z) atTop (𝓝 (Q i j z))) :
    Tendsto (fun n => a.sec (P n)) atTop (𝓝 (a.sec Q)) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  have he (i j) : (⨅ n, a.diag i j (P n i j)) = a.diag i j (Q i j) := by
    by_cases hij : i = j
    · subst j; simp
    obtain ⟨f,_,_,hf⟩ := a.diag_transfer hij
    simp_rw [← hf]
    rw [← map_iInf]
    congr 1
    have ht' := h.tendsto_diag h.toBase (a.w i) (a.w j)
      (fun n => hl n i j) (hm i j) (ht i j)
    exact tendsto_nhds_unique (tendsto_atTop_iInf (fun _ _ hn => Kernel.diag_anti (hm i j hn))) ht'
  have haa : Antitone (fun n => a.sec (P n)) :=
    fun _ _ hn => a.sec_anti (fun i j => hm i j hn)
  have hs : (⨅ n, a.sec (P n)) = a.sec Q := by
    unfold Arena.sec
    rw [iInf_comm]
    exact iInf_congr (fun i => by rw [iInf_comm]; simp_rw [he])
  rw [← hs]
  exact tendsto_atTop_iInf haa

end

public theorem sectionAPI [ArenaAPI] [DiagTheory] : SectionAPI where
  cost_good := by
    intro A _ _ G T _
    obtain ⟨_,_,_,h⟩ := T.exists_good
    exact h.cost_good
  good_K _ := good_K
  price_K := by
    intro A _ _ G T _ w p hp
    obtain ⟨_,_,_,h⟩ := T.exists_good
    rw [h.price_K w hp, T.rho_eq_one, one_mul]
  neutral := neutral
  good_cyl := good_cyl
  clear_cyl := clear_cyl
  good_slot a i _ hp := good_cyl a i (good_K _ hp)
  clear_diag a := clear_diag a
  diag_inc := by
    intro A _ _ G T _ ι _ a i j hne p F H hr u v
    obtain ⟨_,_,_,h⟩ := T.exists_good
    exact a.diag_transfer_inc hne p (h.diag_inc h _ _ u v hr)
  clear_sec a := clear_sec a
  good_slots a := good_slots a
  good_opp a P _ hp := (clear_sec a P).good.inf (good_slots a hp)
  tendsto_sec a _ _ hl _ := tendsto_sec a hl

end OAI.NumberTheory.BSD.C09.Vol.SectionProof

/-! ## Delete or split a vertex -/


namespace OAI.NumberTheory.BSD.C09.Vol.Vertex
open Sum

variable {ι : Type}

abbrev Rest (i : ι) := {j // j ≠ i}

section

variable [DecidableEq ι]

/-- List one vertex last. -/
def last (i : ι) : (Rest i ⊕ Unit) ≃ ι :=
  (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i)

theorem comp_last {α : Type*} (i : ι) (w : ι → α) :
    w ∘ last i = Sum.elim (w ∘ Subtype.val) (fun _ => w i) :=
  funext (by rintro (_|_) <;> rfl)

end

variable {G : PhaseGroup}

/-- Graph on rest. -/
def leave (P : PGraph G ι) (i : ι) : PGraph G (Rest i) :=
  P.sub Subtype.val

/-- Outgoing profiles (hence slots on rest). -/
def emit (P : PGraph G ι) (i : ι) : Rest i → Profile G :=
  fun j => P i j

theorem aug_emit [DecidableEq ι] (P : PGraph G ι) (i : ι) :
    (leave P i).aug (fun j => star (emit P i j)) = P.sub (last i) := by
  simpa only [emit, Edges.rev] using! (P.sub (last i)).aug_self

section

variable [Fintype ι] (P : PGraph G ι)

theorem eff_aug (p : ι → Profile G) (w : ι → ℝ) (x : ℝ) :
    (P.aug (fun j => star (p j))).eff (Sum.elim w (fun _ => x)) =
      Sum.elim (fun j => P.eff w j - (p j).mass) (fun _ => x - ∑ j, (p j).comass) := by
  funext i
  cases i <;> simp [Edges.eff_apply, sub_add_eq_sub_sub]

variable [DecidableEq ι] (i : ι) (k : ι → ℝ) (w : Rest i → ℝ)

/-- Accounting on removing a vertex; left side is the effective
width expression in `VolumeAPI.call_opp_tr`. -/
theorem eff_leave (hw : w = P.width k ∘ Subtype.val) :
    Sum.elim (fun j => (leave P i).eff w j - (emit P i j).mass)
        (fun _ => P.width k i - ∑ j, (emit P i j).comass) =
      k ∘ last i := by
  rw [← eff_aug, aug_emit, hw, ← comp_last, Edges.eff_sub_equiv, P.eff_width]

theorem eff_leave_rest (hw : w = P.width k ∘ Subtype.val) :
    (fun j => (leave P i).eff w j - (emit P i j).mass) =
      k ∘ Subtype.val :=
  funext fun j => congrFun (eff_leave P i k w hw) (inl j)

end

section

variable [ArenaAPI] {A : AC} [A.Tensor] {T : Kernel A G} [Finite ι] [DecidableEq ι]

theorem exists_snoc (a : Arena T ι) (i : ι) (b : Arena T (Rest i))
    (hw : b.w = a.w ∘ Subtype.val) :
    ∃ e : (b.snoc (a.w i)).X ≅ᵦ a.X,
      (∀ U, e.fiber.cut (⊤ ⊗ₛ U) = a.cyl i U) ∧
      (∀ P, e.fiber.cut
        ((b.snoc (a.w i)).sec ((leave P i).aug (fun j => star (emit P i j)))) =
        a.sec P) ∧
      (∀ P p, e.fiber.cut
        ((b.snoc (a.w i)).opp ((leave P i).aug (fun j => star (emit P i j)))
          (Sum.elim (p ∘ Subtype.val) (fun _ => p i))) = a.opp P p) := by
  obtain ⟨g⟩ := (b.snoc (a.w i)).exists_iso (a.pull (last i))
    (by rw [Arena.pull_w, comp_last, ← hw]; rfl)
  refine ⟨g.e, fun U => g.map_cyl_cast (inr ()) rfl U, fun P => ?_, fun P p => ?_⟩
  · rw [g.map_sec, aug_emit, a.pull_sec]
  · rw [g.map_opp, aug_emit, ← comp_last, a.pull_opp]

end

end OAI.NumberTheory.BSD.C09.Vol.Vertex

/-! ## Ordinary volume laws from integration

For use constructing VolumeAPI. Split out the two hypotheses on slots
needed here: deletion and integration.
-/

namespace OAI.NumberTheory.BSD.C09.Vol
open HeckeWeil.AR Vertex

variable {A : AC} [A.Tensor] {G : PhaseGroup}

structure Integrated (T : Kernel A G) : Prop where
  length {ι : Type} [Fintype ι] (a : Arena T ι)
      {P : PGraph G ι} {p : ι → Profile G}
      (hP : P.Regular T.cost) (hp : ∀ i, T.cost.Regular (p i)) :
      len (a.opp P p) = T.volume P (fun i => P.eff a.w i - (p i).mass)
  call {ι : Type} [Fintype ι] (a : Arena T ι)
      (P : PGraph G ι) {p : ι → Profile G}
      (hp : ∀ i, T.cost.Regular (p i)) (x : ℝ) :
      a.X.D.callOn (a.opp P p) (-x) =
        T.volume (P.aug (fun i => star (p i)))
          (Sum.elim (fun i => P.eff a.w i - (p i).mass)
            (fun _ => x - ∑ i, (p i).comass))

namespace Integrated

variable {T : Kernel A G} (h : Integrated T)
  {ι : Type} [Fintype ι]

include h

section

variable [ArenaAPI] [DecidableEq ι] {P : PGraph G ι}

private theorem represent (hP : P.Regular T.cost) (k : ι → ℝ) (i : ι) :
    ∃ (B : A.Bundle) (X : B.Cut),
      len X = T.volume (leave P i) (k ∘ Subtype.val) ∧
      T.volume P k = B.D.callOn X (-(P.width k i)) ∧
      ∀ t, T.volume P (k + Pi.single i t) = B.D.callOn X (-(P.width k i + t)) := by
  let a := Arena.std T (P.width k ∘ (Subtype.val : Rest i → ι))
  have he : ∀ j, T.cost.Regular (emit P i j) := fun _ => hP _ _
  have hcall (v) (hw : a.w = P.width v ∘ Subtype.val) :
      T.volume P v = a.X.D.callOn (a.opp (leave P i) (emit P i)) (-(P.width v i)) := by
    rw [h.call a _ he, eff_leave _ _ _ _ hw, aug_emit, T.volume_reindex]
  refine ⟨_,_,?_,hcall k rfl, fun t => ?_⟩
  · rw [h.length a (P := leave P i) (hP.sub _) he, eff_leave_rest P i k a.w rfl]
  · have hw : a.w = P.width (k + Pi.single i t) ∘ Subtype.val :=
      funext fun j => by simp [a, Edges.width_apply, j.property]
    rw [hcall _ hw, Edges.width_apply, Edges.width_apply, Pi.add_apply, Pi.single_eq_same,
      add_right_comm]

theorem convex (hP : P.Regular T.cost) (k : ι → ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun t : ℝ => T.volume P (k + Pi.single i t)) := by
  obtain ⟨B,X,_,_,hc⟩ := h.represent hP k i
  rw [funext hc]
  exact (B.D.convexOn_callOn X).comp_affineMap
    (-(AffineMap.const ℝ ℝ (P.width k i) + AffineMap.id ℝ ℝ))

theorem secant (hP : P.Regular T.cost) (k : ι → ℝ) (i : ι)
    {t : ℝ} (ht : 0 ≤ t) :
    T.volume P (k + Pi.single i t) - T.volume P k ∈
      Set.Icc 0 (t * T.volume (P.sub (Subtype.val : {j // j ≠ i} → ι)) (k ∘ Subtype.val)) := by
  obtain ⟨B,X,hX,hc,hc'⟩ := h.represent hP k i
  rw [hc, hc']
  have hd : -(P.width k i + t) ≤ -P.width k i :=
    neg_le_neg (le_add_of_nonneg_right ht)
  constructor
  · exact sub_nonneg.mpr (B.D.antitone_callOn _ hd)
  · refine (le_abs_self _).trans ?_
    have hl := (B.D.lipschitzWith_callOn X).dist_le_mul (-(P.width k i + t)) (-P.width k i)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hd),
      show -(-(P.width k i + t) - -P.width k i) = t by abel, mul_comm] at hl
    exact hX ▸ hl

variable [T.Sound]

private theorem boxed_step (hP : P.Regular T.cost)
    (ih : ∀ i, Boxed (T.volume (leave P i))) :
    Boxed (T.volume P) := by
  refine boxed_of_secant _ (fun _ => len_nonneg _) ?_ ?_ ?_
  · intro hemp k
    rw [Subsingleton.elim P 0, T.volume_zero]
    simp
  · intro k i hi
    cases subsingleton_or_nontrivial ι with
    | inl hs =>
      rw [Subsingleton.elim P 0, T.volume_zero]
      exact widthBox_eq_zero hi
    | inr hn =>
      -- Integrate at a *different* vertex.
      obtain ⟨j,hj⟩ := exists_ne i
      obtain ⟨B,X,hX,hc,_⟩ := h.represent hP k j
      rw [(ih j).eq_zero (i := ⟨i,hj.symm⟩) hi] at hX
      rw [hc, len_eq_zero.mp hX, Degree.callOn_bot]
  · intro k i t ht
    have hs := h.secant hP k i ht
    exact ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_left ((ih i).le _) ht)⟩

end

variable [ArenaAPI] [T.Sound]

theorem boxed {P : PGraph G ι} (hP : P.Regular T.cost) :
    Boxed (T.volume P) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    apply h.boxed_step hP
    intro i
    refine ih (Fintype.card (Rest i)) ?_ (hP.sub _) rfl
    rw [← hn]
    exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

open Filter Topology

theorem limit [SectionAPI] [A.Ambient]
    {P : ℕ → PGraph G ι} {Q : PGraph G ι}
    (hP : ∀ n, (P n).Regular T.cost) (hQ : Q.Regular T.cost)
    (hm : ∀ i j, Monotone (fun n => P n i j))
    (ht : ∀ i j z, Tendsto (fun n => P n i j z) atTop (𝓝 (Q i j z)))
    {k : ℕ → ι → ℝ} {c : ι → ℝ} (hk : Tendsto k atTop (𝓝 c)) :
    Tendsto (fun n => T.volume (P n) (k n)) atTop (𝓝 (T.volume Q c)) := by
  have hprof (i j) : Tendsto (fun n => P n i j) atTop (𝓝 (Q i j)) :=
    Profile.tendsto_of_dominated (Q i j)
      (Eventually.of_forall fun n z =>
        ge_of_tendsto (ht i j z) ((eventually_ge_atTop n).mono fun _ hn => hm i j hn z))
      (ht i j)
  have hmss : Tendsto (fun n => (P n).mass) atTop (𝓝 Q.mass) :=
    tendsto_pi_nhds.mpr fun i =>
      tendsto_finsetSum _ (fun j _ => Profile.tendsto_mass (hprof j i))
  let a := Arena.std T (Q.width c)
  have hw : Q.eff a.w = c := Q.eff_width c
  have he : Tendsto (fun n => (P n).eff a.w) atTop (𝓝 c) :=
    hw ▸ tendsto_const_nhds.sub hmss
  have hs := a.tendsto_sec (fun n i j => (hP n i j).lsc) (fun i j => (hQ i j).lsc) hm ht
  have hl := (continuous_len.tendsto _).comp hs
  simp only [Function.comp_def, a.len_sec, hw] at hl
  simpa only [zero_add, sub_add_cancel] using
    (Boxed.tendsto_sub (fun n => h.boxed (hP n)) hk he).add hl

end Integrated
end OAI.NumberTheory.BSD.C09.Vol

namespace OAI.NumberTheory.BSD.C09.Vol.VolumeProof
open HeckeWeil.AR Vertex

variable [ArenaAPI] [SectionAPI] [SpokesAPI]

section

variable {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
  {T : Kernel A G} [T.Sound] {ι : Type} [Fintype ι]

section Integration

variable (a : Arena T ι)

private theorem call_inf
    {U : a.X.Cut} (hU : a.X.Clear U)
    (P : PGraph G ι) {p : ι → Profile G}
    (hp : ∀ i, T.cost.Regular (p i)) (x : ℝ) (z : Z G) :
    a.X.D.callOn (U ⊓ a.opp P (fun i => (p i).tr z)) (-(x * z.freq)) =
      z.freq * len ((U ⊗ₛ ⊤) ⊓ (a.snoc x).sec (P.aug (fun i => star (p i)))) := by
  rw [Arena.opp, ← inf_assoc, ← a.spokes_opp, ← a.spokes_sec_inf, mul_comm z.freq,
    ← div_eq_iff z.freq_pos.ne']
  exact a.spokes.pressure_clear x a.clear_spokes (hU.inf (a.clear_sec P)) hp z

private theorem call_tr
    (P : PGraph G ι) {p : ι → Profile G}
    (hp : ∀ i, T.cost.Regular (p i)) (x : ℝ) (z : Z G) :
    a.X.D.callOn (a.opp P (fun i => (p i).tr z)) (-(x * z.freq)) =
      z.freq * T.volume (P.aug (fun i => star (p i)))
        (Sum.elim (fun i => P.eff a.w i - (p i).mass) (fun _ => x - ∑ i, (p i).comass)) := by
  have eq := a.spokes.pressure_clear x a.clear_spokes (a.clear_sec P) hp z
  rw [a.spokes_opp_sec, a.spokes_sec, Arena.len_sec, Arena.snoc_w, eff_aug] at eq
  rw [mul_comm z.freq]
  exact (div_eq_iff z.freq_pos.ne').mp eq

end Integration

section Deletion

variable [DecidableEq ι]

omit [SectionAPI] [SpokesAPI] [A.Ambient] in
private theorem split
    (P : PGraph G ι) (p : ι → Profile G) (i : ι)
    (b : Arena T (Rest i)) (a : Arena T ι)
    (hw : b.w = a.w ∘ Subtype.val) :
    len (a.opp P p) =
      len (b.spokes.sec (a.w i) (emit P i) (b.opp (leave P i) (p ∘ Subtype.val))
        ⊓ (⊤ ⊗ₛ T.K (a.w i) (p i))) := by
  obtain ⟨_,_,_,he⟩ := exists_snoc a i b hw
  rw [← he, ShaFiniteness.Stage.Obj.Iso.len_cut, b.opp_as_spokes_sec]

/-- Remove one slot at i; only change the width there. -/
private theorem remove {P : PGraph G ι} (hP : P.Regular T.cost)
    (a : Arena T ι) {p : ι → Profile G} (hp : ∀ i, T.cost.Regular (p i))
    (i : ι) : let a' := Arena.std T (Function.update a.w i (a.w i - (p i).mass))
    len (a.opp P p) = len (a'.opp P (Function.update p i 0)) := by
  intro a'
  let b := Arena.std T (a.w ∘ (Subtype.val : Rest i → ι))
  have hb : b.w = a'.w ∘ Subtype.val :=
    funext fun j => by simp [a', b, j.property]
  have hw : a'.w i = a.w i - (p i).mass := Function.update_self ..
  have hp' : Function.update p i 0 ∘ (Subtype.val : Rest i → ι) = p ∘ Subtype.val :=
    funext fun j => by simp [j.property]
  rw [split P p i b a rfl, split P _ i b a' hb, hw, hp', Function.update_self,
    T.K_zero, ShaFiniteness.Stage.Obj.Cut.top_tens_top, inf_top_eq]
  exact b.spokes.deletion _ b.clear_spokes.good
    (b.good_opp _ (fun j => hp j.val)) (fun j => hP i j.val) (hp i)

end Deletion

private theorem length (a : Arena T ι)
    {P : PGraph G ι} {p : ι → Profile G} (hP : P.Regular T.cost)
    (hp : ∀ i, T.cost.Regular (p i)) :
    len (a.opp P p) = T.volume P (fun i => P.eff a.w i - (p i).mass) := by
  classical
  let S : Finset ι := Finset.univ
  have hs (i) (hi : i ∉ S) : p i = 0 := (hi (Finset.mem_univ _)).elim
  clear_value S
  induction S using Finset.induction_on generalizing a p with
  | empty =>
    have : p = 0 := funext fun i => hs i (Finset.notMem_empty i)
    subst p
    simp [a.opp_zero, a.len_sec]
  | @insert i S hi ih =>
    rw [remove hP a hp i, ih]
    · congr 1
      funext j
      by_cases h : j = i
      · subst j
        simp [Edges.eff_apply, sub_right_comm]
      · simp [Edges.eff_apply, h]
    · intro j
      by_cases h : j = i
      · subst j; rw [Function.update_self]; exact T.cost_good.regular_zero
      · rw [Function.update_of_ne h]; exact hp _
    · intro j hj
      by_cases h : j = i
      · subst j; rw [Function.update_self]
      · rw [Function.update_of_ne h]; exact hs _ (by simp [h, hj])

private theorem integrated (T : Kernel A G) [T.Sound] : Integrated T where
  length := length
  call a P _ hp x := by
    simpa using call_tr a P hp x 1

end

public theorem volumeAPI : VolumeAPI where
  len_opp := length
  call_opp_tr := call_tr
  call_inf_opp_tr := call_inf
  volume_boxed T := (integrated T).boxed
  volume_secant_le T _ _ _ _ _ hP k i _ ht :=
    ((integrated T).secant hP k i ht).2
  volume_convex T := (integrated T).convex
  volume_tendsto T := (integrated T).limit
  uniform_opp := by
    intro A _ _ G T _ ι _ x p q hp hq hqp ε hε
    obtain ⟨C,hC,h⟩ := Spokes.uniform x hp hq hqp hε
    refine ⟨C,hC,fun a P r hP hr => ?_⟩
    have hh := h a.spokes a.neutral a.clear_spokes (a.good_opp P hr)
    have g := T.cost_good
    have hreg := hP.aug g (fun i => g.regular_star (hq i))
    have hs (i) : T.cost.Regular (Sum.elim r (fun _ : Unit => 0) i) := by
      cases i
      · exact hr _
      · exact g.regular_zero
    rw [a.spokes_opp, a.spokes_sec_opp, length _ hreg hs, Arena.snoc_w, eff_aug] at hh
    simp only [Profile.tr_one] at hh
    convert hh using 1
    congr 3
    funext i
    cases i <;> simp

end OAI.NumberTheory.BSD.C09.Vol.VolumeProof

/-! ## Arena laws with silk slots

`Silks` already includes a deletion identity. We prove the integration
identity using clearness of silk slots so that integration with an extra
clear cut applies (`Arena.call_inf_opp_tr`).
-/

namespace OAI.NumberTheory.BSD.C09.Vol.SilkProof
open HeckeWeil.AR ShaFiniteness Stage Obj

section

variable {A : AC} [A.Tensor] {G : PhaseGroup}
  {T : Kernel A G} {ι : Type}

private theorem cl [SectionAPI] [A.Ambient] [T.Sound]
    [Finite ι] (a : Arena T ι) (s : Silks T) (c) :
    a.X.Clear (a.slots' s c) :=
  InfClosed.iInf_mem (s := {U | a.X.Clear U}) (fun _ h _ k => AC.Bundle.Clear.inf h k)
    a.neutral.clear_top (fun i => a.clear_cyl i (s.clear _ (c i)))

private theorem snoc [Finite ι] (a : Arena T ι)
    (s : Silks T) (c : ι → Profile G) (x) :
    (a.snoc x).slots' s (Sum.elim c 0) = a.slots' s c ⊗ₛ ⊤ := by
  rw [Arena.slots', iInf_sum, iInf_unique (ι := Unit)]
  change _ ⊓ (⊤ ⊗ₛ s.K' x 0) = _
  rw [s.K'_zero, Cut.top_tens_top, inf_top_eq]
  exact ((a.X.fiber.rect _).left_iInf (fun i => a.K' s i (c i))).symm

private theorem len_slots [ArenaAPI] [SectionAPI] [A.Ambient] [T.Sound]
    [Fintype ι] (a : Arena T ι)
    (s : Silks T) {P : PGraph G ι} {c : ι → Profile G}
    (hP : P.Regular T.cost) (hc : ∀ i, T.cost.Regular (c i)) :
    len (a.slots' s c ⊓ a.sec P) =
      T.volume P (fun i => P.eff a.w i - (c i).mass) := by
  rw [inf_comm]
  simpa only [Arena.opp_zero, Pi.zero_apply, Profile.mass_zero, sub_zero] using!
    s.delete a P 0 c hP (fun _ => T.cost_good.regular_zero) hc

end

public theorem silkAPI [ArenaAPI] [SectionAPI] [VolumeAPI] : SilkAPI where
  diag_eq_silk a s _ _ h _ hp := by
    obtain ⟨f,hi,hj,hd⟩ := a.diag_transfer h
    rw [← hd, s.diag _ _ _ hp]
    simp only [Cut.cross, map_iInf, map_sup, hi, hj, Arena.K']
  diag_inc_silk a s _ _ h _ _ _ hp hr _ _ :=
    a.diag_transfer_inc h _ (s.add hp hr ..)
  clear_slot' a s i p := a.clear_cyl i (s.clear _ p)
  clear_slots' := cl
  good_oppSilk a s P _ hp c := (a.good_opp P hp).inf (cl a s c).good
  len_oppSilk a s P p c hP hp hc := s.delete a P p c hP hp hc
  call_oppSilk_tr := by
    intro A _ _ G T _ ι _ a s P p c hP hp hc x z
    have g := T.cost_good
    have hc' : ∀ j, T.cost.Regular (Sum.elim c (0 : Unit → Profile G) j) := by
      rintro (i|_)
      · exact hc i
      · exact g.regular_zero
    rw [Arena.oppSilk, inf_comm, a.call_inf_opp_tr (cl a s c) P hp, ← snoc,
      len_slots _ s (hP.aug g (fun i => g.regular_star (hp i))) hc',
      Arena.snoc_w, Vertex.eff_aug]
    congr 2
    funext i
    cases i <;> simp

end OAI.NumberTheory.BSD.C09.Vol.SilkProof

/-! ## Basic volume laws in the model

Mostly from VolumeAPI. To see weighted scaling:
integrate at one vertex to view the volume as a call on the
opposite section. We can also do this with a translation label;
this compares with scaling the graph at the vertex by the label's
frequency, which produces exactly the translated outgoing profiles.
-/

namespace OAI.NumberTheory.BSD.C09.Model
open Vol.Vertex

variable [VolumeAPI] [ArenaAPI] {A : AC} [A.Tensor] [A.Ambient]
  {G : PhaseGroup} {T : Kernel A G} [T.Sound]
  {N : Numerics} (h : Model T N)
  {ι : Type} [Fintype ι]

include h

section

variable [DecidableEq ι]

private theorem vertex (P : WGraph ι) (k : ι → ℝ) (i : ι)
    (a : Arena T (Rest i)) (hw : a.w = P.width k ∘ Subtype.val)
    (z : Z G) :
    a.X.D.callOn (a.opp (leave (P.profile G) i)
      (fun j => (emit (P.profile G) i j).tr z))
        (-(P.width k i * z.freq)) = z.freq * N.vol P k := by
  rw [← P.width_profile h.standard] at hw ⊢
  rw [a.call_opp_tr _ (p := emit (P.profile G) i) (fun j => h.regular_graph P i j.val)]
  rw [eff_leave _ _ _ _ hw, aug_emit, T.volume_reindex, h.vol]

private theorem scale_single (P : WGraph ι) (k : ι → ℝ) (i : ι) (s : ℝ) :
    N.vol (P.weight (Pi.single i s))
        (fun j => Real.exp ((Pi.single i s : ι → ℝ) j) * k j) =
      Real.exp s * N.vol P k := by
  let Q := P.weight (Pi.single i s)
  let k' := fun j => Real.exp ((Pi.single i s : ι → ℝ) j) * k j
  have hw (j) : Q.width k' j = P.width k j * Real.exp ((Pi.single i s : ι → ℝ) j) := by
    rw [mul_comm, Edges.width_apply, Edges.width_apply, Edges.mass_weight, mul_add]
  have hleave : leave (Q.profile G) i = leave (P.profile G) i :=
    Edges.ext fun j k => by
      simp [leave, Q, j.property, k.property]
  have hemit : emit (Q.profile G) i =
      (fun j => (emit (P.profile G) i j).tr (Z.e s)) := by
    funext j
    simp [emit, Q, j.property]
  let a := Arena.std T (P.width k ∘ (Subtype.val : Rest i → ι))
  have hwa : a.w = Q.width k' ∘ Subtype.val := by
    funext j
    simp [a, hw, j.property]
  have hQ := h.vertex Q k' i a hwa 1
  rw [hw, hleave, hemit] at hQ
  have hP := h.vertex P k i a rfl (Z.e s)
  simp only [Pi.single_eq_same, Z.freq_one, mul_one, one_mul, Profile.tr_one] at hQ
  rw [Z.freq_e] at hP
  exact hQ.symm.trans hP

end

private theorem scale (P : WGraph ι) (k s : ι → ℝ) :
    N.vol (P.weight s) (fun i => Real.exp (s i) * k i) =
      (∏ i, Real.exp (s i)) * N.vol P k := by
  classical
  let v (S : Finset ι) : ι → ℝ := ∑ i ∈ S, Pi.single i (s i)
  have hstep (S : Finset ι) :
      N.vol (P.weight (v S)) (fun i => Real.exp (v S i) * k i) =
        (∏ i ∈ S, Real.exp (s i)) * N.vol P k := by
    induction S using Finset.induction_on with
    | empty => simp [v]
    | @insert i S hi ih =>
      have hv : v (insert i S) = Pi.single i (s i) + v S :=
        Finset.sum_insert hi
      rw [hv, add_comm, ← Edges.weight_weight, Finset.prod_insert hi, mul_assoc, ←ih,
        ← h.scale_single _ _ i]
      congr 1
      funext j
      rw [add_comm, Pi.add_apply, Real.exp_add, mul_assoc]
  simpa only [v, Finset.univ_sum_single] using hstep Finset.univ

/-- Basic volume laws of a realized model. -/
public theorem basic : N.Basic where
  vol_boxed P := by
    rw [funext (h.vol P)]
    exact T.volume_boxed (h.regular_graph _)
  vol_secant_le P k i _ ht := by
    rw [h.vol, h.vol, h.vol, Edges.profile_sub]
    exact T.volume_secant_le (h.regular_graph P) k i ht
  vol_convex P k i := by
    simp only [h.vol]
    exact T.volume_convex (h.regular_graph P) k i
  vol_zero k := by rw [h.vol, Edges.profile_zero, T.volume_zero]
  vol_reindex P k e := by
    rw [h.vol, h.vol, Edges.profile_sub, T.volume_reindex]
  vol_join P Q k k' := by
    rw [h.vol, h.vol, h.vol, Edges.profile_join, T.volume_join]
  vol_weight := h.scale
  vol_add_le P Q k := by
    rw [h.vol, h.vol]
    apply T.volume_anti
    · rw [Edges.profile_add]
      exact fun _ _ _ => le_add_of_nonneg_right (Profile.nonneg _ _)
    · rw [P.width_profile h.standard, (P+Q).width_profile h.standard]
      unfold Edges.width
      rw [Edges.mass_add, add_assoc, add_comm Q.mass]

end OAI.NumberTheory.BSD.C09.Model

/-! ## Deleting a single mask -/

namespace OAI.NumberTheory.BSD.C09.Tickets.Pressure
open HeckeWeil.AR Vol.Vertex

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
  {m : Tickets T} (hm : m.Pressure)
  {ι : Type}

include hm

/-- Apply the pressure identity with penalty at ⊥.
This is just unpenalized pressure with reduced width. -/
private theorem len_web [Finite ι]
    (a : Arena T ι) (Q : A.Bundle) (w : ℝ)
    {p : ι → Profile G} {M : (a.X ⊗ᵦ Q).Cut} (q : Portion)
    (hQ : Q.Neutral) (hp : ∀ i, T.cost.Regular (p i))
    (hM : (a.X ⊗ᵦ Q).Clear M) :
    len (a.web Q w p M ⊓ (⊤ ⊗ₛ m.mask w q)) =
      len (a.web Q (w - q.len) p M) := by
  have h := hm a Q w p M [(q, ⊥)] hQ hp hM
    (by simpa using show (a.X ⊗ᵦ Q).Clear ⊥ from ⟨hM.1, (a.X ⊗ᵦ Q).deg_bot⟩) (by simp [Tags.Apart])
  have h' := hm a Q (w - q.len) p M [] hQ hp hM (by simp) (by simp)
  simp only [Tags.inf_cons, Tags.inf_nil, inf_top_eq, ShaFiniteness.Stage.Obj.Cut.bot_cross,
    Tags.penalty_cons, Tags.penalty_nil] at h h'
  rw [h, h', Degree.pressureBetween_add, Degree.penalize_bot _ q.len.coe_nonneg,
    Degree.pressureBetween_shift _ (Degree.reg_bot _) bot_le, sub_eq_add_neg,
    add_comm _ w]

variable [ArenaAPI] [SectionAPI] [A.Ambient] [T.Sound]
  [Fintype ι] [DecidableEq ι]

/-- Single-mask deletion. -/
public theorem len_sec_mask
    (a : Arena T ι) {P : PGraph G ι} (hP : P.Regular T.cost)
    (i : ι) (q : Portion) :
    len (a.sec P ⊓ a.cyl i (m.mask (a.w i) q)) =
      T.volume P (P.eff a.w - Pi.single i (q.len : ℝ)) := by
  -- Put vertex i last; this makes the section a web.
  -- Include empty arena as the auxiliary neutral factor in the web.
  let b := Arena.std T (a.w ∘ (Subtype.val : Rest i → ι))
  let d := Arena.std T (0 : Empty → ℝ)
  let c := (b.pair d).pull (Equiv.sumEmpty _ _).symm
  obtain ⟨e, hcyl, hsec, -⟩ := exists_snoc a i c rfl
  rw [← hcyl, ← hsec, ← map_inf, ShaFiniteness.Stage.Obj.Iso.len_cut,
    ← c.spokes_sec]
  change len (b.web d.X (a.w i) (emit P i) (c.sec (leave P i)) ⊓ _) = _
  rw [len_web hm b d.X _ q d.neutral (p := emit P i) (fun _ => hP _ _) (c.clear_sec _)]
  change len (c.spokes.sec (a.w i - q.len) (emit P i) (c.sec (leave P i))) = _
  rw [c.spokes_sec, aug_emit]
  rw [← T.volume_reindex P _ (last i)]
  apply Arena.len_sec_of_width
  rw [Arena.snoc_w, Edges.width_sub_equiv, comp_last]
  congr 1
  · change a.w ∘ Subtype.val = _
    funext j
    simp [Edges.width_apply, Edges.eff_apply, j.property]
  · funext _
    simp [Edges.width_apply, Edges.eff_apply, sub_right_comm]

end OAI.NumberTheory.BSD.C09.Tickets.Pressure

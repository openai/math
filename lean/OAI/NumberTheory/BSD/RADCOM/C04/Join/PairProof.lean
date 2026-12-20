module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.PairSupply
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Signature
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Found
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Recognition
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Iterate
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.GoodCost

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open Find Raster FA Lift Jet Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped Topology

/-! ## Indexing -/

abbrev Ω (g : ℕ) := ℕ × SeekIdx g
abbrev inner (g : ℕ) := findUF (g+1)
abbrev outer := hyperfilter ℕ
abbrev both (g : ℕ) : Ultrafilter (Ω g) := fubiniUl outer (fun _ => inner g)

variable {g : ℕ}

abbrev k (i : Ω g) := i.1
abbrev n (i : Ω g) := i.2.2
abbrev dataIdx (i : Ω g) := (k i, n i)
abbrev Λ (i : Ω g) := lam (n i) i.2.1

def ε (i : SeekIdx g) : ℝ := 1 / (i.2+1 : ℝ)

lemma tendsto_k : Tendsto k (both g).toFilter atTop :=
  fubiniUl.tendsto_fst.mono_right Nat.hyperfilter_le_atTop

lemma tendsto_inner : Tendsto Prod.snd (both g).toFilter (inner g).toFilter := by
  intro _ h
  exact fubiniUl.eventually.mpr (.of_forall fun _ => h)

lemma tendsto_n : Tendsto n (both g).toFilter atTop := tendsto_snd_findUF.comp tendsto_inner

lemma dominates (f : ℕ → ℕ) : ∀ᶠ i in (both g).toFilter, f (k i) ≤ n i :=
  fubiniUl.eventually.mpr (.of_forall fun j => tendsto_snd_findUF.eventually (eventually_ge_atTop (f j)))

lemma tendsto_eps : Tendsto (fun i => ε i.2) (both g).toFilter (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_n

local instance free_inner : FreeUl (findUF g) := ⟨_, tendsto_snd_findUF⟩
local instance free_both : FreeUl (both g) := ⟨_, tendsto_k⟩

/-! ## Listed flags are paired -/

section Listed
variable {E : Curve} (p : ℕ → Input E g) {W : ℝ} {C : ∀ i : SeekIdx g, (p i.2).B.L}

abbrev bothTrial (C : ∀ i : SeekIdx g, (p i.2).B.L) :
    Trial (both g).toFilter dataIdx :=
  (seekTrial p C).iterate outer.toFilter

variable [StrikeAPI]

lemma generated_good (h : Found p W ε C)
    {x} (hx : Generated (fun n => (p n).S) W x) :
    (seekTrial p C).Good (fun n => canonical (x n)) := by
  induction hx with
  | sim a ha => exact h.sim a ha
  | digit q hq => exact h.digit q hq
  | const c =>
    simp_rw [canonical_anchor]
    exact h.sound.good_anchor c
  | dil _ hc ih =>
    simp_rw [canonical_dil]
    exact h.sound.good_dil ih hc
  | shift _ c ih =>
    simp_rw [canonical_shift]
    exact h.sound.good_shift ih c
  | sup _ _ ih jh =>
    simp_rw [canonical_sup]
    exact h.sound.good_sup ih jh
  | congr _ he ih =>
    exact ih.congr ((tendsto_snd_findUF.eventually he).mono fun _ h => congrArg canonical h)

lemma listed_paired (h : Found p W ε C)
    {L R : Type 1} [RankLat L] [RankLat R]
    {c : (bothTrial p C).LeftCone L} {d : (bothTrial p C).RightCone R}
    {pair : Pairing L R} (hp : (bothTrial p C).Paired c d pair)
    (y) (hy : Listed (fun n => (p n).S) W k n c y) :
    ∃ z, pair.Rel y z := by
  obtain ⟨x,hx,bdd,rfl⟩ := hy
  exact hp.rel (f := fun j => canonical (x j.1 j.2))
    (Trial.good_iterate bdd (.of_forall fun k => generated_good p h (hx k)))

end Listed

/-! ## From compatible inputs to paired diagrams -/

variable [RecognitionAPI.{1}] {E : Curve} (m : Triple)

/-- Find input where second system is an engine register. -/
structure Signal (s : Engine) (E : Curve) (g : ℕ) where
  A : Arith.{1} (Tape.weight s.field)
  S : Tuner E g A.X
  r : s.stage.F
  G : A.X → (s.stage.arch r).X

abbrev Signal.input {s : Engine} (f : Signal s E g) : Input E g :=
  ⟨s.field,f.A,s.stage.arch f.r,f.S,f.G⟩

variable [StrikeAPI] [AngleAPI.{1,0}] [FoundAPI] [Transfer]

lemma source_signal (t : Tariff E) (s : ℕ → Engine) (hs : Tendsto (fun j => (s j).field) atTop atTop)
    (f : ∀ j, Signal (s j) E m.g) (C : ℝ)
    (hok : ∀ j, (f j).input.Ok m.R m.W C (torStage m.g j))
    (hn : ∀ j, (f j).A.MapsHN (f j).input.B (f j).G)
    (diag : ∀ (L : Type 1) (_ : RankLat L)
      (c : RankCone (both m.g).toFilter (fun i => (f (n i)).A.L) L),
      Function.Surjective c.lim →
      ∃ D : Diagram E L, D.Valid m
        (c.relax fun i => (f (n i)).A.eht)
        (c.delta fun i => (f (n i)).A.delta)
        (Listed (fun j => (f j).S) m.W k n c) t) :
    (∀ᶠ i in (both m.g).toFilter, 1 ≤ Λ i) ∧
    Sourced m E t (both m.g) (fun i => s (n i)) Λ := by
  let p j := (f j).input
  obtain ⟨a,ha⟩ := FoundAPI.find p m.R m.W C (by exact_mod_cast m.Rpos)
    (by exact_mod_cast m.Wpos) (.of_forall hok) ε (by intro; unfold ε; positivity)
  have sound : (bothTrial p a).Sound := ha.sound.iterate _
  have height := (tendsto_inner (g := m.g)).eventually ha.height
  refine ⟨tendsto_inner.eventually ha.scale, ?_⟩
  refine ⟨fun i => (f (n i)).r, fun i => a i.2, fun i => ε i.2,
    sound.rank, tendsto_eps, height, ?_⟩
  obtain ⟨L,inst,c,hc⟩ := sound.exists_left
  obtain ⟨R,inst',d,hd⟩ := sound.exists_right
  obtain ⟨pair,hp⟩ := sound.exists_pairing c d
  obtain ⟨D,hD⟩ := diag L inst c hc
  refine ⟨L,R,inst,inst',_,_,D,_,d,pair,?_,hD,listed_paired p ha hp,hd,?_⟩
  · exact RankCone.goodCost_arith (A := fun i => (f (n i)).A) c hc
  exact Transfer.transfer (both m.g) dataIdx (fun j => (s j.2).field)
    (hs.comp tendsto_n)
    (fun j => (p j.2).A) (fun j => (p j.2).B) (fun j => (p j.2).G)
    (.of_forall fun _ => hn _) Λ (fun i => a i.2) sound _ tendsto_eps height
    c hc d hd pair hp

/-! ## Applying first diagram theorem -/

variable [LaunchAPI]

lemma source (C : ℝ) (t : ∀ E, Tariff E)
    (first : ∀ s : Scene, (∀ n, (s.T n).Price C) →
      ∃ P : s.Pages, Success s P (t s.E))
    (c : ℕ → Cart) (hc : ∀ j, (c j).Ready C E m.g m.R m.W j)
    (hbig : Tendsto (fun j => (c j).T.big) atTop atTop) :
    (∀ᶠ i in (both m.g).toFilter, 1 ≤ Λ i) ∧
    Sourced m E (t E) (both m.g) (fun i => (c (n i)).engine) Λ := by
  -- Inputs: create the scene and take its pages.
  have valid (j) := (hc j).valid
  choose copies _pos shape using fun j => (hc j).copies
  have stage : Tendsto (torStage m.g) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => Nat.le_mul_of_pos_left _ (by positivity)) tendsto_id
  let s : Scene := ⟨E,m,fun j => (c j).T,valid,copies,shape,torStage m.g,
    fun j => (hc j).field,stage,hbig⟩
  obtain ⟨P,init,diag⟩ := first s (fun j => (hc j).price)
  change ∀ j, (P j).Initial m.W m.R (torStage m.g j) at init
  have mass (j) : total ((c j).T.arith (P j).dim m.W).L = 1 := by
    convert (c j).T.total_L (P j).dim m.W using 1
    change 1 = (P j).rho * _
    rw [(init j).rho, max_eq_left (init j).width.le, inv_mul_cancel₀ (init j).width.ne']
  choose r G link hn using fun j => (hc j).joint _ (mass j)
  let f (j) : Signal (c j).engine E m.g :=
    ⟨(P j).A m.W, (P j).tuner m.W m.R, r j, G j⟩
  obtain ⟨C',-,prices⟩ := LaunchAPI.prices E C
  apply source_signal m (t E) (fun j => (c j).engine) hbig f C' _ hn
  · intro L inst cone surj
    exact diag (both m.g) k n tendsto_k dominates ⟨L,cone,surj⟩
  · intro j
    exact ⟨(init j).sub, prices (hc j).price (init j), LaunchAPI.charts (init j), link j⟩

public theorem pairSupply [Company] [FirstDiagramThm] : PairSupply where
  supply := by
    obtain ⟨C,D₀,hC,engines⟩ := Company.group
    obtain ⟨t,valid,first⟩ := FirstDiagramThm.success hC
    refine ⟨D₀,t,valid,?_⟩
    intro s hs m
    obtain ⟨e,ok,big,cart⟩ := engines s hs m.g m.R m.W m.Rpos m.Wpos
    have each (E) (hE : E ∈ s) :
        (∀ᶠ i in (both m.g).toFilter, 1 ≤ Λ i) ∧
        Sourced m E (t E) (both m.g) (fun i => e (n i)) Λ := by
      obtain ⟨c,rfl,hc⟩ := cart E hE
      exact source m C t first c hc big
    obtain ⟨E,hE⟩ := hs
    exact ⟨_,both m.g,free_both,fun i => e (n i),Λ,fun i => ok _,big.comp tendsto_n,
      (each E hE).1, fun E hE => (each E hE).2⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Join

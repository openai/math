module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto.Scene

/-!
# Forking in the libretto

Even though the observation scripts are assigned after fixing
the *whole* leaf, one can read the decisions leading to each scene
by observations already available before the decision (and each
scene only uses its own assigned footprint).

Formal proof in terms of forkability: tackling any subfamily at
once, if there is no common split then all leaf data are in sync.
We prove this in the actual decision order: by axes, then seats,
then time through each seat. Bin choice comes after the first axis,
cell after all axes.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto

open P2 SharedCat Geo Real MeasureTheory ProbabilityTheory Set

attribute [local instance_reducible] Stage.race

set_option maxHeartbeats 20000

section Sync

variable {L K : Type}

private def Sync {A : Type} (v : Finset L) (f : L → A) :=
  ∀ l ∈ v, ∀ r ∈ v, f l = f r

private lemma dep_shared (S : L → Set K) (p : (K → ℝ) → Prop) (v : Finset L)
    (h : ∀ l ∈ v, DependsOn p (S l)) :
    DependsOn p (shared S v) := by
  classical
  induction v using Finset.induction_on with
  | empty =>
    exact (dependsOn_univ _).mono (fun _ _ => by simp [shared])
  | @insert a v _ ih =>
    intro x y e
    let z := (S a).piecewise x y
    have hx : p x = p z := h a (by simp) (fun k hk => by simp [z,hk])
    refine hx.trans (ih (fun l hl => h l (by simp [hl])) ?_)
    intro k hk
    by_cases ha : k ∈ S a
    · simp only [z,piecewise_eq_of_mem _ _ _ ha]
      apply e
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h
      · exact ha
      · exact hk _ h
    · simp [z,ha]

private lemma together {S : L → Set K} {E : L → Set (K → ℝ)} {v : Finset L}
    (no : ¬Fork S E v) {A : Type} {f : L → A}
    (D : A → L → Set (K → ℝ))
    (meas : ∀ a l, MeasurableSet (D a l))
    (dep : ∀ a l, DependsOn (· ∈ D a l) (S l))
    (sync : ∀ a, Sync v (D a))
    (read : ∀ a, ∀ l ∈ v, ∀ x ∈ E l, x ∈ D a l ↔ f l = a) :
    Sync v f := by
  intro l hl r hr
  by_contra h
  refine no (Fork.of_label f ⟨l,hl,r,hr,h⟩ ?_)
  intro a
  refine ⟨D a l,meas a l,dep_shared S _ v ?_, ?_⟩
  · intro i hi
    rw [sync a l hl i hi]
    exact dep a i
  · intro i hi x hx
    rw [sync a l hl i hi]
    exact read a i hi x hx

private lemma together_constant {S : L → Set K} {E : L → Set (K → ℝ)} {v : Finset L}
    (no : ¬Fork S E v) {A : Type} {f : L → A} (c : A)
    (read : ∀ l ∈ v, ∀ x ∈ E l, f l = c) : Sync v f := by
  refine together no (fun a _ => {_x | c = a}) ?_ ?_ (fun _ _ _ _ _ => rfl) ?_
  · exact fun _ _ => MeasurableSet.const _
  · intro _ _ _ _ _
    rfl
  · intro a l hl x hx
    rw [read l hl x hx]
    rfl

end Sync

variable {ι : Type} [Fintype ι] {r : Round ι} {s : Stage r}
variable {X : Type} [CompleteLattice X] {u : Issue s.race X}
variable {n : ℕ}

private def state (i) (p : (u.g i).Seat) (t : Drum.Time n) (l : Leaf u n) :
    Option ((u.g i).Bid p) :=
  Fin.lastCases (endAt l i p) (l.2 i p) t

@[simp] private lemma state_last (i p) (l : Leaf u n) :
    state i p (Fin.last n) l = endAt l i p := by simp [state]

@[simp] private lemma state_step (i p) (j : Fin n) (l : Leaf u n) :
    state i p j.castSucc l = l.2 i p j := by simp [state]

private lemma decision (u : Issue s.race X) (i) (p : (u.g i).Seat) (t : Drum.Time n) :
    ∃ E : Option ((u.g i).Bid p) → Set (Drum.Room n), (∀ b, Drum.Heard t (E b)) ∧
      ∀ (l : Leaf u n) x, x ∈ (drum u n i p).event (endAt l i p) (l.2 i p) →
        ∀ b, (x ∈ E b ↔ state i p t l = b) := by
  let d := drum u n i p
  cases t using Fin.lastCases with
  | last =>
    refine ⟨_,d.heard_finish,fun l x hx b => ?_⟩
    rw [state_last]
    refine ⟨d.finish_unique hx.1, ?_⟩
    rintro rfl
    exact hx.1
  | cast j =>
    refine ⟨_,d.heard_bid _,fun l x hx b => ?_⟩
    rw [state_step,← hx.2 j]
    rfl

private def Axis (v : Finset (Leaf u n)) (i : WithBot ι) : Prop :=
  ∀ p t, Sync v (state i p t)

variable {v : Finset (Leaf u n)}

private lemma Axis.won {i} (h : Axis v i) : Sync v (fun l => (cue l).won i) := by
  intro l hl l' hl'
  apply terminal_ext
  intro p
  simpa only [state_last] using h p (Fin.last n) l hl l' hl'

private lemma Axis.tape {i} (h : Axis v i) : Sync v (fun l => l.2 i) := by
  intro l hl l' hl'
  funext p j
  simpa using h p j.castSucc l hl l' hl'

private lemma Axis.slip {i} (h : Axis v i) (j) :
    Sync v (fun l => ((cue l).page j).slip i) := by
  intro l hl l' hl'
  exact congrArg₂ Game.Slip.mk (h.won l hl l' hl')
    (congrArg (fun tape => fun p => tape p j) (h.tape l hl l' hl'))

variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {K : Type} [Fintype K] {e : u.Seed} {d : Deck X K n}

section SyncLibretto

variable (h : SetUp u n) (no : ¬Fork (footprint e d) (scene e d) v)
include h no

private lemma sync_bin (bot : Axis v ⊥) : Sync v (fun l => (cue l).bin) := by
  refine together no (fun b l => pilot e d l ⁻¹' choice u b) ?_ ?_ ?_ ?_
  · exact fun _ _ => (meas_choice ..).preimage (by fun_prop)
  · intro b l x y hxy
    have hp : pilot e d l x = pilot e d l y :=
      (cue l).pilot_dep e d h.hu hxy
    simp only [mem_preimage,hp]
  · intro b l hl l' hl'
    obtain ⟨_,_,hu⟩ := h.hu
    have hp : pilot e d l = pilot e d l' :=
      congrArg d.mix (funext fun j => hu.pilot _ _ _ (bot.slip j l hl l' hl'))
    simp only [hp]
  · intro b l hl x hx
    constructor
    · exact h.choice_unique (mem_choice hx)
    · rintro rfl
      exact mem_choice hx

private lemma sync_state {i p t}
    (hp : ∀ l ∈ v, Used l i p)
    (same : ∀ j ∈ Drum.span t, Sync v (fun l => (cue l).probe e d i p j)) :
    Sync v (state i p t) := by
  obtain ⟨E,heard,read⟩ := decision u i p t
  refine together no (fun b l => probes e d l i p ⁻¹' E b) ?_ ?_ ?_ ?_
  · exact fun _ _ => (heard _).meas.preimage (by fun_prop)
  · intro b l x y hxy
    simp only [mem_preimage,h.dep_probes e d l i p hxy]
  · intro b l hl l' hl'
    refine Set.ext (fun x => ?_)
    have pair (j) (hj : j ∈ Drum.span t) :
        probes e d l i p x j = probes e d l' i p x j :=
      congrArg (fun f : Form K => f x) (same j hj l hl l' hl')
    exact Iff.of_eq ((heard b).dep pair)
  · intro b l hl x hx
    exact read l _ (mem_used hx (hp l hl)) b

omit h [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma sync_unused {i p}
    (hp : ∀ l ∈ v, ¬Used l i p) (t) : Sync v (state i p t) := by
  refine together_constant no none ?_
  intro l hl x hx
  cases t using Fin.lastCases with
  | last =>
    rw [state_last]
    exact terminal_other _ (fun he => hp l hl (le_of_eq he))
  | cast j => rw [state_step,mem_unused hx (hp l hl)]

private lemma sync_axis (i) (prev : ∀ k < i, Axis v k) : Axis v i := by
  obtain ⟨_,_,hu⟩ := h.hu
  intro p
  induction p using WellFoundedLT.induction with
  | ind p seat =>
    by_cases hex : ∃ l ∈ v, Used l i p
    swap
    · exact sync_unused no (fun l hl k => hex ⟨l,hl,k⟩)
    have hp : ∀ l ∈ v, Used l i p := by
      obtain ⟨l',hl',k⟩ := hex
      intro l hl
      apply (used_iff ..).mpr
      intro q hq
      have eq := seat q hq (Fin.last n) l hl l' hl'
      rw [state_last,state_last] at eq
      exact eq.trans ((used_iff ..).mp k q hq)
    intro t
    induction t using WellFoundedLT.induction with
    | ind t earlier =>
      refine sync_state h no hp ?_
      intro j hj l hl l' hl'
      refine congrArg (d.tap j) ?_
      refine hu.probe e ((cue l).page j) ((cue l').page j) i p (hp l hl) (hp l' hl') ?_ ?_ ?_
      · intro ne
        exact sync_bin h no (prev _ (bot_lt_iff_ne_bot.mpr ne)) l hl l' hl'
      · intro k hk
        exact (prev k hk).slip j l hl l' hl'
      · intro q hq
        change l.2 i q j = l'.2 i q j
        rw [← state_step, ← state_step]
        rcases hq.lt_or_eq with lt|rfl
        · exact seat q lt _ l hl l' hl'
        · exact earlier _ (Drum.mem_span.mp hj) l hl l' hl'

private lemma sync_cell (axes : ∀ i, Axis v i) :
    Sync v (fun l => (cue l).cell) := by
  refine together no (fun c l => reads e d l ⁻¹' wins c) ?_ ?_ ?_ ?_
  · exact fun _ _ => (measurable_wins ..).preimage (by fun_prop)
  · intro c l x y hxy
    simp only [mem_preimage,h.dep_reads e d l hxy]
  · intro c l hl l' hl'
    have scripts : (cue l).script e = (cue l').script e :=
      funext fun j => congrArg (u.script e) (congrArg₂ Page.mk
        (sync_bin h no (axes _) l hl l' hl')
        (funext fun i => (axes i).slip j l hl l' hl'))
    have rr : (cue l).read e d = (cue l').read e d := by
      funext
      unfold Queue.read
      rw [scripts]
    simp only [reads,rr]
  · intro c l hl x hx
    constructor
    · exact wins_unique (mem_wins hx)
    · rintro rfl
      exact mem_wins hx

private lemma sync : Sync v id := by
  have axes : ∀ i, Axis v i := fun i => WellFoundedLT.induction i (sync_axis h no)
  intro l hl l' hl'
  exact Prod.ext (Prod.ext
    (sync_bin h no (axes _) l hl l' hl')
    (Prod.ext (sync_cell h no axes l hl l' hl')
      (funext fun i => (axes i).won l hl l' hl')))
    (funext fun i => (axes i).tape l hl l' hl')

end SyncLibretto

private lemma play (h : SetUp u n) : (playlist u n).Playable := by
  intro e K _ d
  refine ⟨scene e d, ?_, meas_scene e d, h.dep_scene e d, fun _ _ _ P _ => paid h P⟩
  intro v hv
  by_contra no
  have eq := sync (e := e) (d := d) h no
  exact hv.not_ge (Finset.card_le_one.mpr eq)

/-- Supply of rich, playable playlists. -/
public theorem produce (hr : r.Ok) (hs : r.slack ≤ 1/2)
    (s : Stage r) (u : Issue s.race X) (hu : u.Active) :
    ∃ k : ℕ, u.Full (2^k) := by
  obtain ⟨k,l,g⟩ := hr.dyadic s
  have h : SetUp u (2^k) := ⟨hr,hs,hu,l,g⟩
  exact ⟨k, _, _, playlist u _, play h, h.rich⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Duet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Red

/-!
# Intertwining, uniqueness, simultaneous approximation
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {L : Levels} {W : Windows p (len : C → ℝ) L}
  {M : Type} {k : Keys (Cp p) M W} {i : L.Index} {μ : M} {rev : Bool}
  {u : Pitch} {c : Console (Cp p) (End (W.V i)) u}

variable {L' : Levels} {W' : Windows p (len : C → ℝ) L'}
  {M' : Type} {k' : Keys (Cp p) M' W'} {i' : L'.Index}
  {a : Action (timbre p) len (W.V i)} {a' : Action (timbre p) len (W'.V i')}

def Heard (k : Keys (Cp p) M W) (i) (A : Actor p (W.V i)) (μ rev) :=
  ∃ (u : Pitch) (c : Console _ _ u), Sounds k i μ rev c ∧ A.Resonates c i.dur

lemma sound_link {A A' f}
    (h : ∀ b, ∃ μ ν r r',
       Heard k i A μ r ∧ Heard k' i' A' ν r' ∧
       b < k.width μ ∧ k.width μ = k'.width ν ∧
       ∀ t, wire f (k.op i μ r t) (k'.op i' ν r' t))
    (x) : Links f (A.eval x) (A'.eval x) := by
  have d : Actor.Duet A A' f (max i.dur i'.dur) := by
    intro b
    obtain ⟨μ,ν,r,r',⟨u,c,s,ha⟩,⟨u',c',s',ha'⟩,hw,eq,w⟩ := h b
    rw [s.width] at hw eq
    rw [s'.width] at eq
    cases Pitch.ext eq
    refine ⟨u,c,c',hw.le,ha.mono (le_max_left ..),
      ha'.mono (le_max_right ..), fun z I => ?_⟩
    rw [← s.taylor, ← s'.taylor, links_square]
    exact w _
  exact d.links (Project.killed ..) (Project.killed ..) x

theorem intertwines (h : SoundsAll k i) (h' : SoundsAll k' i')
    (ha : Reads k i a) (ha' : Reads k' i' a')
    {f} (hf : Matched k k' i i' f) (x) :
    wire f (a.sel x) (a'.sel x) := by
  rw [← actor_eval, ← actor_eval]
  refine links_square.mp (sound_link (k:=k) (k':=k') ?_ x)
  intro b
  obtain ⟨μ,ν,rev,rev',hw,eq,w⟩ := hf b
  obtain ⟨u,c,s⟩ := h μ rev
  obtain ⟨u',c',s'⟩ := h' ν rev'
  exact ⟨μ,ν,rev,rev',⟨_,_,s,ha.resonates s⟩,⟨_,_,s',ha'.resonates s'⟩,hw,eq,w⟩

lemma Reads.unique (h : SoundsAll k i) (w : Wide k.width Set.univ)
    (ha : Reads k i a) {b : Action (timbre p) len (W.V i)} (hb : Reads k i b) :
    a = b := by
  have m : Matched k k i i (𝟙 _) := by
    intro d
    obtain ⟨μ, -, hx⟩ := w d
    exact ⟨μ,μ,true,true,hx,rfl,by simp [wire]⟩
  have e (x) : a.sel x = b.sel x := by simpa [wire] using! intertwines h h ha hb m x
  have t : a.time = b.time := funext fun S => e (.inl S)
  have s : a.scalar = b.scalar := RingHom.ext fun x => e (.inr x)
  cases a; cases b; simpa [t,s] using And.intro t s

lemma Reads.approx_one (h : SoundsAll k i) (ha : Reads k i a)
    {E} (w : Wide k.width E) (x) {ε : ℝ} (he : 0 < ε) :
    ∃ z : generated k E, dist (z.val i) (a.sel x) < ε := by
  let f := Pi.evalRingHom (fun i => End (W.V i)) i
  let R := (generated k E).map f
  have s : Actor.Solo a.actor R.topologicalClosure i.dur := by
    intro b
    obtain ⟨μ,hm,hw⟩ := w b
    obtain ⟨u,c,s⟩ := h μ false
    refine ⟨u,c,s.width ▸ hw.le,ha.resonates s,(c.ring_le _).mpr fun y I => ?_⟩
    rw [← s.taylor]
    exact R.le_topologicalClosure
      ⟨_,Subring.subset_closure ⟨μ,hm,false,.taylor I y,rfl⟩,rfl⟩
  have q := s.recover (Project.killed ..) isClosed_closure x
  rw [actor_eval] at q
  change a.sel x ∈ closure (R : Set _) at q
  obtain ⟨_, ⟨z,hz,rfl⟩, ez⟩ := Metric.mem_closure_iff.mp q ε he
  exact ⟨⟨z,hz⟩, by rw [dist_comm]; exact ez⟩

lemma Levels.large (L : Levels) :
    ∃ j : ℕ → L.Index, ∀ i, ∀ᶠ n in atTop, i ≤ j n := by
  let s n := L.set ∩ Set.Iic (n+1)
  have b n : BddAbove (s n) := ⟨_, fun _ h => h.2⟩
  have m n : sSup (s n) ∈ s n :=
    Nat.sSup_mem ⟨1,L.low,Nat.succ_pos _⟩ (b n)
  refine ⟨fun n => ⟨_,(m n).1,n⟩,fun i => ?_⟩
  filter_upwards [eventually_ge_atTop i.m, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop i.D)] with n h g
  exact ⟨le_csSup (b n) ⟨i.mem,h.trans (Nat.le_succ n)⟩,g⟩

variable {S : Stack (Cp p) M W}

lemma reads_approx (h : ∀ i, SoundsAll k i) (hk : Elementary S k)
    (a : ∀ i, Action (timbre p) len (W.V i)) (ha : ∀ i, Reads k i (a i))
    (lower : ∀ {i j} (h : j ≤ i) (x), wire (W.lower h) ((a i).sel x) ((a j).sel x))
    (E) (w : Wide k.width E) (x) :
    ∃ z : ℕ → generated k E,
      ∀ i, Tendsto (fun n => rank len ((z n).val i - (a i).sel x)) atTop (𝓝 0) := by
  obtain ⟨j,g⟩ := L.large
  choose z hz using fun n => Reads.approx_one (h (j n)) (ha _) w x
    (show 0 < (1:ℝ) / (n+1) by positivity)
  refine ⟨z, fun i => squeeze_zero' (.of_forall fun _ => rk_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  filter_upwards [g i] with n hn
  have g : generated k E ≤ Actor.relations W.V (W.lower hn) := by
    rw [generated,Subring.closure_le]
    rintro _ ⟨μ,-,b,t,rfl⟩
    exact links_square.mpr (hk.lower hn μ b t)
  have l : Links (W.lower hn) _ _ := g (z n).property
  have l' : Links (W.lower hn) ((a (j n)).sel x) ((a i).sel x) :=
    links_square.mpr (lower hn x)
  have := W.epi hn
  change rk (End.coeHom ((z n).val i - (a i).sel x)) ≤ _
  rw [← rk_epi_comp (W.lower hn), ← links_square.mp (l.sub l')]
  exact (rk_comp_le_left _ _).trans (hz n).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

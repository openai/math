module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Trial.Comparison

/-!
# The finite schedule of auxiliary stations

Use two speeds: let the Pulse parameter (for shortening and interpolation stride)
tend to infinity, with the principal return net inside that limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Trial

variable (t : Trial n)

structure Plan where
  A : Weight n
  c : ℝ
  peak : t.Peak A A c
  x : ℕ
  y : ℕ
  dx : t.X.Degree x
  dy : t.Y.Degree y
  L : Filter (Stop n)
  ret : t.Returns L

structure Scene where
  p : Pulse
  s : Stop n
  B : t.Form

def stride (p : Pulse) := p.1 + 1

namespace Plan

variable {t} (w : t.Plan)

def D := w.x + w.y

def Bonus : Prop := w.D ≠ 0 ∧ ∃ b : t.Y.Spec, b.weight t.P ≠ -w.A

open Classical

/-- D long-stride stations, and optionally the shortened station. -/
def aux (p : Pulse) (s : Stop n) : List (Stop n) :=
  (List.range w.D).map (fun i => (stride p * (i+1)) • s) ++
    if w.Bonus then [s - ray slope p] else []

lemma few (p s) : t.Few w.A w.D (w.aux p s) := by
  rw [Few, aux]
  split
  · next h =>
      obtain ⟨ne, b, miss⟩ := h
      exact ⟨by simp, (ne · |>.elim), fun h => (miss (h b)).elim⟩
  · simp

lemma ready :
    ∀ᶠ p in t.rhythm, ∀ᶠ s in w.L, ∀ r ∈ s :: w.aux p s, t.Station r := by
  filter_upwards [t.ray_ready slope] with p hp
  have many := eventually_all.mpr
    (fun i : Fin w.D => w.ret.multiple (stride p * (i.val+1)))
  filter_upwards [w.ret.station, many, w.ret.shift (ray slope p) hp]
    with s main far shift r hr
  rw [List.mem_cons, aux, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | ⟨i, hi, rfl⟩ | hr
  · exact main
  · exact far ⟨i, List.mem_range.mp hi⟩
  · split at hr <;> simp at hr
    exact hr ▸ shift

/-- Nested limits (`rhythm` outside, principal inside), testing every form meeting all these
conditions. See `quantifier` for exactly what "eventually" means here. We don't need nontriviality
(feasible forms) in this forcing argument. -/
def lab : Filter t.Scene :=
  t.rhythm.bind fun p => w.L.bind fun s =>
    map (fun B => ⟨p, s, B⟩) (𝓟 {B | t.Meets B (s :: w.aux p s)})

lemma quantifier {ok : t.Scene → Prop} :
    (∀ᶠ i in w.lab, ok i) ↔
    ∀ᶠ p in t.rhythm, ∀ᶠ s in w.L, ∀ B, t.Meets B (s :: w.aux p s) → ok ⟨p, s, B⟩ := by
  simp [lab, eventually_bind, eventually_principal]

lemma tests : ∀ᶠ i in w.lab, t.Meets i.B (i.s :: w.aux i.p i.s) := by
  simp [quantifier]

lemma pulse : Tendsto Scene.p w.lab t.rhythm :=
  tendsto_def.2 fun _ hu => w.quantifier.mpr
    ((eventually_mem_set.mpr hu).mono fun _ hp => Eventually.of_forall fun _ _ _ => hp)

lemma principal : Tendsto Scene.s w.lab w.L :=
  tendsto_def.2 fun _ hu => w.quantifier.mpr
    (Eventually.of_forall fun _ => (eventually_mem_set.mpr hu).mono fun _ hs _ _ => hs)

lemma slow_power {r : Stop n → ℂ} {z : ℂ} (hz : z = 0 ∨ z = 1)
    (h : Tendsto r w.L (𝓝 z)) :
    Tendsto (fun i => r i.s ^ stride i.p) w.lab (𝓝 z) := by
  refine tendsto_def.2 fun u hu => w.quantifier.mpr (Eventually.of_forall fun p => ?_)
  have hp : Tendsto (fun s => r s ^ stride p) w.L (𝓝 z) := by
    rcases hz with rfl | rfl <;> simpa [stride] using h.pow (stride p)
  exact (hp.eventually (eventually_mem_set.mpr hu)).mono fun _ hs _ _ => hs

private lemma bounded (a b) (B : t.Scene → t.Form) (h : ∀ᶠ i in w.lab, t.Small (B i)) :
    Bounded w.lab (fun i => t.read (B i) a b) :=
  ⟨_, eventually_map.mpr (h.mono fun _ hi => hi (t.X.part a) (t.Y.part b))⟩

lemma readings (a : t.X.Spec) (b : t.Y.Spec) :
    Readings w.lab w.D (fun i => stride i.p) (fun i => t.rate a b i.s)
      (fun i j => t.read (t.adv i.B (j • i.s)) a b) where
  poly i := t.samples w.dx w.dy (t.X.part a) (t.Y.part b) i.B i.s
  ne i := t.rate_ne _ _ _
  long := tendsto_atTop_mono (fun _ => Nat.le_succ _) (t.beat.fst.comp w.pulse)
  bounded := w.bounded a b _ <| w.tests.mono fun i h => h.bounds _ (by simp)
  samples j hj := w.bounded a b _ <| w.tests.mono fun i h => by
    cases j with
    | zero => simpa using h.small
    | succ j =>
      exact h.bounds _ (List.mem_cons_of_mem _ <| List.mem_append.mpr (.inl <|
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

lemma shortened (h : w.Bonus) :
    ∀ᶠ i in w.lab, t.Small (t.adv i.B (i.s - ray slope i.p)) :=
  w.tests.mono fun _ m => m.bounds _ (by simp [aux, h])

end Plan
end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

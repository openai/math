module

public import OAI.NumberTheory.Langlands.BlochKato.Steps

public import OAI.NumberTheory.Langlands.BlochKato.Muffle

/-!
# Active test

Applying the turned comparison for step trays.
-/

@[expose] public noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology Assembly ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type}

namespace Driver

def swivelPin (g : U → Equiv.Perm V) : Driver U V :=
  ⟨(swivelFiber g).gate, fun _ => rfl⟩

end Driver

namespace Kit.Valid

variable [DeckAPI] (h : K.Valid)
include h

lemma motor_scale (p : Place U) {c : ℝ} (hc : 0 ≤ c) :
    (K.motor p 1).scale c = K.motor p c := by
  rw [Cart.motor, Cart.motor, ← h.cart.temp_smul _ (Tone.good_full _ _) hc]
  congr 1
  funext a b
  by_cases e : a = b <;> simp [Tone.full, e]

lemma turned_motor (s : Spur U V)
    (g : U → Equiv.Perm V) {c : ℝ} (hc : 0 ≤ c) :
    s.turned K (K.motor s.q 1) (.swivelPin g) c =
      K.temp s.place (swivel g c) := by
  rw [Spur.turned, h.motor_scale _ hc, h.cart.motor_right s.p s.q s.d, swivel_eq g hc]
  exact h.cart.run_temp s.place _ (Tone.good_zero.product (Tone.good_full _ _))

lemma face_motor (q : Place V) (f : Age G) :
    K.engine.face f V = B.form (B.rel f) * dist (K.motor q 1) 0 ^ 2 := by
  rw [Engine.face, B.score.I_self, B.form_rel, Cart.motor, h.cart.temp_norm,
    Tone.state_full, dist_anchor_zero_sq, one_pow, one_mul, mul_div_cancel_left₀ _ two_ne_zero]
  rfl

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
  [Fintype B.Bad] [F.Sound] [UnfoldAPI]

lemma active_step [Fintype ι] (T : K.Tandem)
    {f : ι → Age G} (b : Pitched B f)
    (stairs : ∀ j, (Set.range (f j).sig).Finite)
    {t : ι → Tone A} (ht : ∀ j, (t j).Good)
    (q) {w : K.remote.Refs U} {i} (hw : K.remote.OneSide i w)
    (g : ι → U → Equiv.Perm V) {c : ι → ℝ} (hc : 0 ≤ c) :
    let u j := swivel (g j) (c j)
    let r := K.remote.tens (A' := V) w 0
    K.engine.sing f (fun j => (t j).product (u j)) (K.remote.tens q r) -
      K.engine.sing f t q ∈ Set.Icc (K.engine.sing f u r)
      (K.engine.face (∑ j, c j • f j) V) := by
  intro u r
  have hu j : (u j).Good := swivel_good _ (hc j)
  let x : Place V := Classical.ofNonempty
  obtain ⟨y, d⟩ := Place.exists_disjoint U (.of_finite x.finite)
  let s : Spur U V := ⟨y, x, d⟩
  obtain ⟨p, a⟩ := Place.exists_disjoint A (.of_finite s.place.finite)

  rw [h.sing_join p s.place a b ht hu, h.sing_at p b ht,
    h.sing_at s.place b hu, h.face_motor s.q,
    show K.temp s.place ∘ u =
        fun j => s.turned K (K.motor s.q 1) (.swivelPin (g j)) (c j)
      from funext fun j => (h.turned_motor s (g j) (hc j)).symm]
  exact h.turned_both T p s a b stairs ht q hw (fun j => .swivelPin (g j)) hc

end Kit.Valid
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Passage from steps by lower approximation
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology Assembly ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type}
  {L : Type} {S : Stencil G L}
  {f : ι → Age G}

lemma Pitched.narrow (b : Pitched B f) {g : ι → Age G} (hg : 0 ≤ g) (hl : g ≤ f) :
    Pitched B g where
  nonneg := hg
  short j := (b.short j).imp fun _ => Exists.imp fun _ h =>
    ⟨h.1, h.2.of_le (hg j) (hl j)⟩
  sep j k a :=
    le_antisymm ((inf_le_inf (hl j) (hl k)).trans_eq (b.sep a))
      (le_inf (hg _) (hg _))

/-- Convergence by lower staircases. -/
structure Assembly.Stairs (B : Surface G) (f : ι → Age G)
    (g : ℕ → ι → Age G) : Prop where
  pitched : Pitched B f
  nonneg (n) : 0 ≤ g n
  le (n) : g n ≤ f
  converges (j) : B.score.Converges (fun n => g n j) (f j)
  steps (n j) : Steps (g n j)

lemma Pitched.stairs (b : Pitched B f) (c : ∀ j, S.Coarse (f j)) (m : B.score.Sound) :
    ∃ g, Stairs B f g ∧ ∀ n j, S.Coarse (g n j) := by
  choose g h w using fun j => (c j).shrink (b.nonneg j) m
  exact ⟨fun n j => g j n, ⟨b, fun n j => (h j n).2.2.1,
    fun n j => (h j n).2.2.2, w, fun n j => (h j n).2.1⟩, fun n j => (h j n).1⟩

variable {g : ℕ → ι → Age G}

namespace Assembly.Stairs

variable (s : Stairs B f g)
include s

lemma tread (n) : Pitched B (g n) :=
  s.pitched.narrow (s.nonneg n) (s.le n)

lemma cross_far (j : ι) (i) (p) :
    Tendsto (fun n => B.cross (B.rel (g n j)) (B.far i p)) atTop
      (𝓝 (B.cross (B.rel (f j)) (B.far i p))) := by
  have : B.cls (B.far i p) = 0 := by
    change B.score.vec (B.age _) = _
    rw [B.age_far, map_zero]
  simp_rw [B.cross_eq, B.deg_rel, this, inner_zero_right, sub_zero,
    Surface.moment_h, Surface.moment_v]
  exact ((s.converges j).tendsto_H.mul tendsto_const_nhds).add
    ((s.converges j).tendsto_V.mul tendsto_const_nhds)

lemma sum_converges (c : ι → ℝ) (t : Finset ι) :
    B.score.Converges (fun n => ∑ j ∈ t, c j • g n j) (∑ j ∈ t, c j • f j) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using B.score.converges_const 0
  | @insert j t a ih =>
    simpa [a] using ((s.converges j).smul_const (c j)).add ih

end Assembly.Stairs

lemma Engine.face_limit (E : Engine B) {g : ℕ → Age G} {f}
    (c : B.score.Converges g f) (A : Lab finiteKit) :
    Tendsto (fun n => E.face (g n) A) atTop (𝓝 (E.face f A)) :=
  ((c.tendsto_I c).div_const 2).mul tendsto_const_nhds

namespace Kit.Valid

variable [DeckAPI] [F.Sound] [Fintype B.Bad] [Fintype ι]
  (h : K.Valid)

include h

lemma sing_limit (s : Stairs B f g)
    {t : ι → Tone A} (ht : ∀ j, (t j).Good) (z) :
    Tendsto (fun n => K.engine.sing (g n) t z) atTop (𝓝 (K.engine.sing f t z)) := by
  let p : Place A := Classical.ofNonempty
  simp_rw [h.sing_at p s.pitched ht, h.sing_at p (s.tread _) ht]
  refine h.meter.scale_limit s.pitched.ready (h.rich_float p z)
    (.of_forall fun _ => h.rich_float p z) tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun n => ⟨fun j => B.rel_nonneg.mpr (s.nonneg n j),
      fun j => B.rel.monotone (s.le n j)⟩) ?_
  rintro (i|i) (j|j)
  · change Tendsto (fun n => B.cross (B.rel (g n i)) (B.rel (g n j))) atTop
      (𝓝 (B.cross (B.rel (f i)) (B.rel (f j))))
    simp_rw [B.cross_rel]
    exact (s.converges i).tendsto_I (s.converges j)
  · exact s.cross_far i j.1 j.2
  · simp_rw [B.cross_comm _ ((K.board _).d (.inl j))]
    exact s.cross_far j i.1 i.2
  · exact tendsto_const_nhds (x := B.cross (B.far i.1 i.2) (B.far j.1 j.2))

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] [UnfoldAPI]

lemma insertion_proof (T : K.Tandem) :
    K.engine.Insertion S where
  passive b _ ht q _ _ hw := h.insert_passive T b ht q hw
  active := by
    intro ι _ A U V f b e t ht q w i hw g c hc u r
    obtain ⟨f', s, _⟩ := b.stairs e h.cart.score
    have P n := h.active_step T (s.tread n) (s.steps n) ht q hw g hc
    have hu j : (u j).Good := swivel_good _ (hc j)
    have l := (h.sing_limit s (fun j => (ht j).product (hu j))
      (K.remote.tens q r)).sub (h.sing_limit s ht q)
    exact ⟨le_of_tendsto_of_tendsto' (h.sing_limit s hu r) l (fun n => (P n).1),
      le_of_tendsto_of_tendsto' l (K.engine.face_limit (s.sum_converges c _) V)
        (fun n => (P n).2)⟩

end Kit.Valid
end OAI.NumberTheory.Langlands.BlochKato

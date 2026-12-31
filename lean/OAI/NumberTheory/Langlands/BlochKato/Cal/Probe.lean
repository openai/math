module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Slight

/-!
# Probe fees

Between any two jazz states at tame-plus-pulse, including two scalar
probes (at any loudness rank). We pay sharp for:
* increasing rank, forward noise arrow of moderate active size
* either rank order, forward arrow of sufficiently tiny activity.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open ArithmeticGeometry.Langlands
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {g : Ground} {D : Hub} {r : ℝ}
variable {m n : Type} [Fintype m] [Fintype n]
variable {I : Type} {p : Run I}

/-- A bead of glazing. -/
def Bead (D : Hub) (k i j : ℕ) (w : D.W k) (z : ℂ) :=
  (sax D k).Arrow i j z (fun x => w * x)

variable {k i j : ℕ}

lemma Bead.neg {w : D.W k} {z : ℂ} (h : Bead D k i j w z) : Bead D k i j (-w) (-z) := by
  unfold Bead
  simp only [neg_mul]
  exact Noise.Palette.Arrow.neg h

lemma Tune.zero (T : Tune g D r) : Bead D k i j 0 0 := by
  have e : (fun x : D.W k => 0 * x) = (sax D k).lin 0 :=
    funext fun x => by rw [zero_mul, (T.exact' k).lin_zero]
  rw [Bead, e]
  exact .lin (by rw [norm_zero]; exact (Noise.bound_pos _).le)

/-- Per-width regularity requirement. -/
def Proper (D : Hub) (k : ℕ) (x : D.R) :=
  Noise.Coeff (staff D) k (hem k) x.val

lemma Proper.bead {x : D.R} (h : Proper D k x) (l : i < j) :
    Bead D k i j (D.red k x) (D.active x) := by
  have e : D.red k x = Word.red k ((staff D).τ x.val) := (Word.red_val (D.loc x)).symm
  rw [e]
  exact Noise.Palette.Arrow.mul l h

lemma Proper.one (D k) : Proper D k 1 where
  local_int := by simp
  integral := by
    simp only [OneMemClass.coe_one, mul_one]
    exact isIntegral_natCast ..
  arch η := by simpa using Noise.one_le_bound k

lemma bead_one (l : i < j) : Bead D k i j 1 1 := by
  simpa using (Proper.one D k).bead l

/-- Scalar alignment. Level is noise level, rank is loudness. -/
structure Horn where
  level : ℕ
  rank : ℤ

abbrev blast (g : Ground) (D : Hub) (h : Horn) (k : ℕ) :=
  jazz g D (fun _ : Unit => h.level) k (loud h.rank k 1)

omit [Fintype n] in
lemma bead_chord {l : m → ℕ} {d : n → ℕ}
    {A : I → Matrix n m ℂ} {B : ∀ i, Matrix n m (D.W (p.k i))}
    (h : ∀ᶠ i in p.f, ∀ s t, Bead D (p.k i) (l s) (d t) (B i t s) (A i t s)) :
    Chord D p l d A (fun i => (B i).mulVec) :=
  h.mono fun i a => ⟨fun t s x => B i t s * x, fun t s => a s t, fun _ _ => rfl⟩

namespace Tune
variable (T : Tune g D r)
include T

lemma feed [DecidableEq m] [DecidableEq n]
    (z : Fogs g p) {l : m → ℕ} {d : n → ℕ}
    {Q : I → Point m} {P : I → Point n} {a b : ℤ}
    (q : Tame (p.scale 0.813) Q) (u : Tame (p.scale 0.813) P)
    {A : I → Matrix n m ℂ} {f} (c : Chord D p l d A f) (h : softAmp p a b A) :
    (sharp p).Pays fun i =>
      (z i).feed (jazz g D l (p.k i) (loud a (p.k i) (Q i)))
        (jazz g D d (p.k i) (loud b (p.k i) (P i))) (f i) := by
  have x := ((q.louder a).prod (u.louder b)).weaken (by norm_num : (0.82:ℝ) ≤ 0.86)
  refine (T.chordNear (d := Sum.elim l d) x x c
    (h.budget.mono (p.scales (by norm_num))) (fun _ y => y) (slight q u h)).pay ?_
  refine .of_forall fun i => ?_
  rw [T.pair, Fog.feed, Fog.shakes]
  let e : Equiv.Perm (Ribbon _ _) := (Noise.lowerGate (f i)).toEquiv
  rw [← (z i).trip_sq _ e catRub catRub _ _ ?_]
  · exact (z i).le ..
  · intro x
    rfl

variable [DecidableEq m] (z : Fogs g p) {Q : I → Point m} (q : Tame (p.scale 0.813) Q)
    (l : m → ℕ) (h : Horn) (s : Unit ↪ m)
include q

lemma hears (a : 0 < h.rank) (b : l (s ()) < h.level) :
    (sharp p).Pays fun i =>
      (z i).feed (jazz g D l (p.k i) (Q i)) (blast g D h (p.k i)) (see s) := by
  let M (R : Type) [Zero R] [One R] : Matrix Unit m R :=
    Matrix.of fun _ j => if j = s () then 1 else 0
  have c : Chord D p l (fun _ => h.level) (fun _ => M ℂ)
      (fun i => (M _).mulVec) := by
    refine bead_chord (.of_forall fun i j _ => ?_)
    simp only [M,Matrix.of_apply]
    split
    · subst j; exact bead_one b
    · exact T.zero
  have g (i) : (M (D.W (p.k i))).mulVec = see s := by
    funext x u
    simp [Matrix.mulVec, dotProduct, M]
    rfl
  simpa only [loud_zero, g] using
    T.feed z q (.const 1) c (.inl ⟨a,.const _⟩)

lemma sounds (a : h.rank < 0) (b : h.level < l (s ())) :
    (sharp p).Pays fun i =>
      (z i).feed (blast g D h (p.k i)) (jazz g D l (p.k i) (Q i)) (ins s) := by
  let M (R : Type) [Zero R] [One R] : Matrix m Unit R :=
    Matrix.of fun j _ => if j = s () then 1 else 0
  have c : Chord D p (fun _ => h.level) l (fun _ => M ℂ)
      (fun i => (M _).mulVec) := by
    refine bead_chord (.of_forall fun i _ j => ?_)
    simp only [M,Matrix.of_apply]
    split
    · subst j; exact bead_one b
    · exact T.zero
  have g (i) : (M (D.W (p.k i))).mulVec = ins s := by
    funext x
    apply ribbon_ext s
    · rintro ⟨⟩
      simp [Matrix.mulVec, dotProduct, M, ins_at]
    · intro j hj
      have : j ≠ s () := fun e => hj () e.symm
      simp [Matrix.mulVec, dotProduct, M, this, ins_off _ _ _ hj]
  simpa only [loud_zero, g] using
    T.feed z (.const 1) q c (.inl ⟨a,.const _⟩)

omit q

lemma relay (h' : Horn) (l : h.level < h'.level) {x : I → D.R}
    (c : ∀ᶠ i in p.f, Proper D (p.k i) (x i))
    (a : (h.rank < h'.rank ∧ Budget (p.scale 0.813) (fun i => D.active (x i))) ∨
      p.N 0.82 (fun i => ‖D.active (x i)‖)) :
    (sharp p).Pays fun i =>
      (z i).feed (blast g D h (p.k i)) (blast g D h' (p.k i))
        (Matrix.of (fun (_ _ : Unit) => D.red (p.k i) (x i))).mulVec := by
  refine T.feed (A := fun i => Matrix.of fun _ _ => D.active (x i)) z
    (.const 1) (.const 1)
    (bead_chord (c.mono fun _ e _ _ => e.bead l)) ?_
  cases a with
  | inl e => exact .inl ⟨e.1,budget_matrix.mpr (fun _ _ => e.2)⟩
  | inr e =>
    right
    refine e.congr (.of_forall fun i => ?_)
    apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [Matrix.frobenius_norm_sq]
    simp

lemma blast_envelope :
    Envelope g (hot D) (blast g D h) :=
  T.envelope ..

lemma blast_light (k) :
    Light (g.D k) (dist (blast g D h k) 0) 0 (blast g D h k) :=
  T.light ..

lemma blast_caps (k) : Bracket (blast g D h k) (hot D k) 0 := T.caps ..

end Tune

end OAI.NumberTheory.Langlands.BlochKato.Cal

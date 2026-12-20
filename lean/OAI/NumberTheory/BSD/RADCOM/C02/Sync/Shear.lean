module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Fit
public import OAI.NumberTheory.HeckeWeil.G.Shear

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} [Copies F] {A B : F}

section
variable {W : Web F} [Lat W] [Blocks W] [Conic W]

omit [Copies F] [Blocks W] in
lemma pair_sorted (x y : W A) : pair (x ⊓ y) (x ⊔ y) = pair x y := by
  unfold pair
  rw [size_sq_sort, dist_inf_sup]

lemma pair_shear (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y) (h₃ : x ≤ v) (h₄ : y ≤ v) :
    pair (v ⊕ᵍ u) (shear x y) = (pair v (x ⊓ y) + pair u (x ⊔ y)) / 2 := by
  have h := Blocks.shear_elim x y u v h₁ h₂ h₃ h₄
  rw [pair_comm, ← pair_sorted, h.1, h.2, pair_pairStack, pair_comm _ v]


def probe (t : ℝ) (m n : W A) := shift m (2*t) ⊕ᵍ shift n (-(2*t))

omit [Conic W] in
lemma dist_probe (t : ℝ) (m n m' n' : W A) :
    dist (probe t m n) (probe t m' n') = dist (m ⊕ᵍ n) (m' ⊕ᵍ n') := by
  unfold probe
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_pairStack, dist_sq_pairStack, dist_shift, dist_shift]

def reading (t : ℝ) (m n : W A) (z : W (F.copy Slots.two ▣ A)) :=
  pair (probe t m n) z - pair (probe t 0 0) z

omit [Conic W] in
lemma reading_lip (t : ℝ) (m n m' n' : W A) (z z' : W (F.copy Slots.two ▣ A)) :
    |reading t m n z - reading t m' n' z'| ≤
    dist (m ⊕ᵍ n) ((0 : W A) ⊕ᵍ 0) * dist z z' + dist (m ⊕ᵍ n) (m' ⊕ᵍ n') * size z' := by
  refine (abs_sub_le _ (reading t m n z') _).trans (add_le_add ?_ ?_)
  · rw [← dist_probe t]
    have h := four_point (probe t m n) (probe t 0 0) z z'
    have h' := four_point (probe t m n) (probe t 0 0) z' z
    rw [dist_comm z' z] at h'
    unfold reading
    rw [abs_le]
    constructor <;> linarith
  · rw [reading, reading, sub_sub_sub_cancel_right, ← dist_probe t]
    exact abs_pair_sub_left ..

lemma reading_exact {t : ℝ} (ht : 0 ≤ t) {m n x y : W A}
    (hm : InCap (-t) t m) (hn : InCap (-t) t n)
    (hx : InCap (-t) t x) (hy : InCap (-t) t y) :
    reading t m n (shear x y) = (pair m (x ⊓ y) + pair n (x ⊔ y)) / 2 := by
  have e {a b : W A} (ha : InCap (-t) t a) (hb : InCap (-t) t b) :
      pair (probe t a b) (shear x y) =
      (pair (shift a (2*t)) (x ⊓ y) + pair (shift b (-(2*t))) (x ⊔ y))/2 := by
    have lo := WBT.shift_mono (-(2*t)) hb.2
    have hi := WBT.shift_mono (2*t) ha.1
    simp only [shift_anchor, show t + -(2*t) = -t by ring] at lo
    simp only [shift_anchor, show -t + 2*t = t by ring] at hi
    exact pair_shear _ _ _ _ (lo.trans hx.1) (lo.trans hy.1) (hx.2.trans hi) (hy.2.trans hi)
  have h0 : InCap (-t) t (0 : W A) := by
    rw [← anchor_zero]
    exact ⟨anchor_mono (by linarith), anchor_mono ht⟩
  rw [reading, e hm hn, e h0 h0]
  simp only [pair_shift_left, pair_zero_left]
  ring

lemma reading_limit {m n x y : W A} (hm : Tight m) (hn : Tight n)
    (hx : Tight x) (hy : Tight y) :
    Tendsto (fun t => reading t m n (shear x y)) atTop
      (𝓝 ((pair m (x ⊓ y) + pair n (x ⊔ y)) / 2)) := by
  let c (t : ℝ) (z : W A) := clip z (-t) t
  have st {p q : W A} (hp : Tight p) (hq : Tight q) :
      Tendsto (fun t => c t p ⊕ᵍ c t q) atTop (𝓝 (p ⊕ᵍ q)) := by
    apply tendsto_stack
    rintro (_|_)
    · exact hp.tendsto_clip
    · exact hq.tendsto_clip
  have h := ((hm.tendsto_clip.pair (hx.tendsto_clip.inf_nhds hy.tendsto_clip)).add
    (hn.tendsto_clip.pair (hx.tendsto_clip.sup_nhds hy.tendsto_clip))).div_const 2
  apply h.congr_dist
  have uz : Tendsto (fun t => shear (c t x) (c t y)) atTop (𝓝 (shear x y)) :=
    ((continuous_mix ..).tendsto _).comp (st hx hy)
  have b := ((st hm hn).dist (tendsto_const_nhds (x := (0 : W A) ⊕ᵍ 0))).mul
    (tendsto_iff_dist_tendsto_zero.mp uz)
  have b := b.add ((tendsto_iff_dist_tendsto_zero.mp (st hm hn)).mul_const (size (shear x y)))
  rw [mul_zero, zero_mul, zero_add] at b
  refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ b
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hc (z : W A) := inCap_clip z (show -t ≤ t by linarith)
  rw [Real.dist_eq, ← reading_exact ht (hc m) (hc n) (hc x) (hc y)]
  exact reading_lip ..

end

variable {J : Type} [Fintype J] [Nonempty J] {W : J → Web F}
variable [∀ j, Lat (W j)] [∀ j, Blocks (W j)] [∀ j, Conic (W j)]

def good (T : Pool (band W)) : Pool (band W) := fun _ => {x | Good T x}

/-- Synchronized meets and joins from synchronized shear. -/
lemma good_of_shear {T : Pool (band W)} (tt : Tests T) (g : T ≤ good T)
    {x y : band W A} (hx : Good T x) (hy : Good T y) (s : Good T (shear x y)) :
    Good T (x ⊓ y) ∧ Good T (x ⊔ y) := by
  have hit {a b} (ha : a ∈ T A) (hb : b ∈ T A) (t : ℝ) (j k : J) :
      pair (probe t (coord j a) (coord j b)) (shear (coord j x) (coord j y)) =
      pair (probe t (coord k a) (coord k b)) (shear (coord k x) (coord k y)) := by
    have hp : probe t a b ∈ T _ := by
      apply tt.layers
      rintro (_|_)
      · exact tt.shifts ha _
      · exact tt.shifts hb _
    simpa [probe, shear, -coord_stack] using s.agree hp j k
  have tight {a} (ha : a ∈ T A) := (show Good T a from g _ ha).tight
  have same {a b} (ha : a ∈ T A) (hb : b ∈ T A) (j k : J) :=
    tendsto_nhds_unique
      (reading_limit (tight ha j) (tight hb j) (hx.tight j) (hy.tight j))
      ((reading_limit (tight ha k) (tight hb k) (hx.tight k) (hy.tight k)).congr (fun t =>
        congrArg₂ (· - ·) (hit ha hb t k j)
          (by simpa using hit (tt.zero A) (tt.zero A) t k j)))
  refine ⟨⟨fun j => (hx.tight j).inf (hy.tight j), ?_⟩,
    ⟨fun j => (hx.tight j).sup (hy.tight j), ?_⟩⟩
  · intro m hm j k; simpa using same hm (tt.zero A) j k
  · intro m hm j k; simpa using same (tt.zero A) hm j k


/-! ## Alternating lattice hull -/

section

variable {Y : Web F} [Lat Y] [Blocks Y] [Conic Y]

structure Local (P : Pool Y) : Prop where
  acts : Acts P
  mixes : Mixes P
  layers : Stacks P
  scales : Scales P
  shifts : Shifts P
  pad {A : F} {x : Y A} : x ∈ P A → ∀ B, x ⊗ᵍ Y.o B ∈ P _

variable {P : Pool Y}

def down (P : Pool Y) : Pool Y := fun A => {x | ∃ a ∈ P A, ∃ b ∈ P A, x = a ⊓ b}

def up (P : Pool Y) : Pool Y := fun A => {x | ∃ a ∈ P A, ∃ b ∈ P A, x = a ⊔ b}

lemma Local.down (h : Local P) : Local (down P) where
  acts := by
    rintro A B g x ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, h.acts g ha, _, h.acts g hb, Lat.act_inf ..⟩
  mixes := by
    rintro A I g x ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, h.mixes I g ha, _, h.mixes I g hb, Blocks.mix_inf ..⟩
  layers := by
    intro A I x hx
    choose a ha b hb e using hx
    rw [funext e]
    exact ⟨_, h.layers I ha, _, h.layers I hb, Blocks.stack_inf ..⟩
  scales := by
    rintro A s x ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, h.scales s ha, _, h.scales s hb, dil_inf ..⟩
  shifts := by
    rintro A x ⟨a, ha, b, hb, rfl⟩ s
    exact ⟨_, h.shifts ha s, _, h.shifts hb s, shift_inf ..⟩
  pad := by
    rintro A x ⟨a, ha, b, hb, rfl⟩ B
    exact ⟨_, h.pad ha B, _, h.pad hb B, Lat.inf_ten ..⟩

lemma Local.up (h : Local P) : Local (up P) where
  acts := by
    rintro A B g x ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, h.acts g ha, _, h.acts g hb, Lat.act_sup ..⟩
  mixes := by
    rintro A I g x ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, h.mixes I g ha, _, h.mixes I g hb, mix_sup ..⟩
  layers := by
    intro A I x hx
    choose a ha b hb e using hx
    rw [funext e]
    exact ⟨_, h.layers I ha, _, h.layers I hb, Blocks.stack_sup ..⟩
  scales := by
    rintro A s x ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, h.scales s ha, _, h.scales s hb, dil_sup ..⟩
  shifts := by
    rintro A x ⟨a, ha, b, hb, rfl⟩ s
    exact ⟨_, h.shifts ha s, _, h.shifts hb s, shift_sup ..⟩
  pad := by
    rintro A x ⟨a, ha, b, hb, rfl⟩ B
    exact ⟨_, h.pad ha B, _, h.pad hb B, Lat.sup_ten ..⟩

omit [Copies F] [Blocks Y] [Conic Y] in
lemma le_up : P ≤ up P := fun _ _ hx => ⟨_, hx, _, hx, (sup_idem _).symm⟩

omit [Copies F] [Blocks Y] [Conic Y] in
lemma le_down : P ≤ down P := fun _ _ hx => ⟨_, hx, _, hx, (inf_idem _).symm⟩

lemma local_climb {Ps : ℕ → Pool Y} (m : Monotone Ps) (h : ∀ n, Local (Ps n)) :
    Local (climb Ps) where
  acts := acts_climb (fun n => (h n).acts)
  mixes := mixes_climb (fun n => (h n).mixes)
  layers := stacks_climb m (fun n _ I _ hx => ⟨n, (h n).layers I hx⟩)
  scales := scales_climb (fun n => (h n).scales)
  shifts := by
    rintro A x ⟨n, hx⟩ t
    exact ⟨n, (h n).shifts hx t⟩
  pad := by
    rintro A x ⟨n, hx⟩ B
    exact ⟨n, (h n).pad hx B⟩

/-- Synchronized closure before metric completion. -/
structure Dance (P : Pool Y) : Prop extends Local P where
  scalar : Scalars P
  meet {A : F} {x y : Y A} : x ∈ P A → y ∈ P A → x ⊓ y ∈ P A
  join {A : F} {x y : Y A} : x ∈ P A → y ∈ P A → x ⊔ y ∈ P A

end

variable {T P : Pool (band W)}

lemma good_widen (tt : Tests T) (g : T ≤ good T) (p : Local P) (b : P ≤ good T) :
    down P ≤ good T ∧ up P ≤ good T := by
  have h {A} {x y} (hx : x ∈ P A) (hy : y ∈ P A) :=
    good_of_shear tt g (b _ hx) (b _ hy)
      (b _ (p.mixes _ _ (p.layers _ (fun | true => hy | false => hx))))
  constructor <;> rintro A x ⟨_, hx, _, hy, rfl⟩
  · exact (h hx hy).1
  · exact (h hx hy).2

theorem dance {S : Pool (band W)} (t : Tests T)
    (ts : T ≤ S) (sf : S ≤ fine T) (sc : Scales S)
    (ten : ∀ {A B} {x y}, x ∈ S A → y ∈ S B → x ⊗ᵍ y ∈ S _) :
    ∃ Q, S ≤ Q ∧ Q ≤ good T ∧ Dance Q := by
  obtain ⟨P, sp, pf, p, c⟩ := grow_fine t ts sf sc ten
  have g : P ≤ good T := fun _ _ hx => Fine.toGood (pf _ hx)
  have tg := ts.trans (sp.trans g)
  let Ps : ℕ → Pool (band W) := Nat.rec P (fun _ q => up (down q))
  have mon : Monotone Ps := monotone_nat_of_le_succ (fun _ => le_down.trans le_up)
  have loc n : Local (Ps n) := by
    induction n with
    | zero => exact ⟨p.acts, p.mixes, p.layers, c, p.shifts, fun hx _ => p.ten hx (p.zero _)⟩
    | succ n ih => exact ih.down.up
  have gg n : Ps n ≤ good T := by
    induction n with
    | zero => exact g
    | succ n ih => exact (good_widen t tg (loc n).down (good_widen t tg (loc n) ih).1).2
  refine ⟨climb Ps, fun _ _ hx => ⟨0, sp _ hx⟩, ?_,
      local_climb mon loc, fun _ _ => ⟨0, p.scalar ..⟩, ?_, ?_⟩
  · rintro A x ⟨n, hx⟩
    exact gg n _ hx
  · rintro A x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m+1, le_up _ ⟨_, mon (le_max_left ..) _ hx, _, mon (le_max_right ..) _ hy, rfl⟩⟩
  · rintro A x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m+1, _, le_down _ (mon (le_max_left ..) _ hx),
        _, le_down _ (mon (le_max_right ..) _ hy), rfl⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync

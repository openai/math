module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Tracks


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology
namespace BSD.P2
open SharedCat

/-- For splitting finite chains. -/
def Score.Split {X : Type*} [CompleteLattice X] (f : Score X) : Prop :=
  ∀ a, IsComplemented (f.level a)

namespace Primary

/-- Uniformly bounded, on an ultrafilter set. The semantics of the [H]
lift for such tests is to modify the test off this set, giving an
everywhere uniformly bounded test. This does not affect the result
since lift and restriction are componentwise operations followed by
taking a limit. -/
def Uniform (u : Ultrafilter ℕ) {X : ℕ → Type*} [∀ n, CompleteLattice (X n)]
    (f : ∀ n, Score (X n)) : Prop :=
  ∃ a b, ∀ᶠ n in u, Score.const a ≤ f n ∧ f n ≤ Score.const b

universe i j
variable (u : Ultrafilter ℕ)
variable (X : ℕ → Type i)
    [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
    [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable (Y : Type j) [CompleteLattice Y] [MetricSpace Y]
    [LengthLattice Y] [CompleteSpace Y]

structure Transport where
  /- primary limit lattice -/
  Z : Type i
  [latticeZ : CompleteLattice Z]
  [metricZ : MetricSpace Z]
  [lengthZ : LengthLattice Z]
  [completeZ : CompleteSpace Z]
  /- metric ultralimit of cuts -/
  cut : (∀ n, X n) → Z
  cut_mono : ∀ {x y}, (∀ᶠ n in u, x n ≤ y n) → cut x ≤ cut y
  cut_inf : ∀ x y, cut (fun n => x n ⊓ y n) = cut x ⊓ cut y
  cut_sup : ∀ x y, cut (fun n => x n ⊔ y n) = cut x ⊔ cut y
  cut_bot : cut (fun _ => ⊥) = ⊥
  cut_top : cut (fun _ => ⊤) = ⊤
  tendsto : ∀ x, Tendsto (fun n => size (x n)) ↑u (𝓝 (size (cut x)))
  /- metric ultralimit of flags -/
  bar : (∀ n, Score (X n)) → Score Z
  level_bar : ∀ {f}, Uniform u f → ∀ a,
    (bar f).level a = ⨅ b < a, cut fun n => (f n).level b

  /- transported to secondary -/
  mass : size (⊤ : Y) = size (⊤ : Z)
  send : (∀ n, Score (X n)) → Score Y
  send_congr : ∀ {f g}, (∀ᶠ n in u, f n = g n) → send f = send g
  send_bounds : ∀ {a b f}, (∀ᶠ n in u, Score.const a ≤ f n ∧ f n ≤ Score.const b) →
    Score.const a ≤ send f ∧ send f ≤ Score.const b
  send_shift : ∀ {f}, Uniform u f → ∀ c,
    send (fun n => (f n).shift c) = (send f).shift c
  send_scale : ∀ {f}, Uniform u f → ∀ c,
    send (fun n => (f n).scale c) = (send f).scale c
  send_add_le : ∀ {f g}, Uniform u f → Uniform u g →
    send (fun n => f n + g n) ≤ send f + send g
  send_mono : ∀ {f g}, Uniform u f → Uniform u g →
    (∀ᶠ n in u, (g n).Split) → (∀ᶠ n in u, f n ≤ g n) → send f ≤ send g
  le_trace_send_inf : ∀ {f}, Uniform u f → ∀ b,
    (bar f ⊓ Score.const b).trace ≤ (send f ⊓ Score.const b).trace

namespace Transport

attribute [instance] latticeZ metricZ lengthZ completeZ

variable {u X Y}

structure Rec (tr : Transport u X Y) (f : ∀ n, Score (X n)) : Prop where
  uniform : Uniform u f
  law : (tr.send f).law = (tr.bar f).law
  mono : ∀ {g}, Uniform u g → (∀ᶠ n in u, g n ≤ f n) → tr.send g ≤ tr.send f

end Transport

section Uniform

open Score
variable {u}
variable {L : ℕ → Type*} [∀ n, CompleteLattice (L n)]
    {f g : ∀ n, Score (L n)}

lemma Uniform.congr (h : Uniform u f) (he : ∀ᶠ n in u, f n = g n) : Uniform u g := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a, b, ?_⟩
  filter_upwards [he, hab] with n hn
  exact hn ▸ id

lemma Uniform.const (c) : Uniform u (X := L) (fun _ => Score.const c) :=
  ⟨c, c, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

lemma Uniform.zero : Uniform u (X := L) (fun _ => 0) := .const 0

lemma Uniform.shift (h : Uniform u f) (c) : Uniform u (fun n => (f n).shift c) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a+c, b+c, ?_⟩
  filter_upwards [hab] with n
  rw [← shift_const, ← shift_const, shift_le_shift, shift_le_shift]
  exact id

lemma Uniform.scale (h : Uniform u f) (c) : Uniform u (fun n => (f n).scale c) := by
  rcases lt_or_ge 0 c with hpos|hn
  · obtain ⟨a, b, hab⟩ := h
    refine ⟨c*a,c*b, ?_⟩
    filter_upwards [hab] with n
    rw [← scale_const hpos.le, ← scale_const hpos.le,
      scale_le_scale _ _ hpos, scale_le_scale _ _ hpos]
    exact id
  · simp_rw [scale_of_nonpos _ hn]
    exact .zero

variable [∀ n, HasGap (L n)]

lemma Uniform.inf (hf : Uniform u f) (hg : Uniform u g) :
    Uniform u (fun n => f n ⊓ g n) := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  refine ⟨min a c, b, ?_⟩
  filter_upwards [hf,hg] with n hn h'n
  exact ⟨le_inf ((const_mono (min_le_left ..)).trans hn.1)
    ((const_mono (min_le_right ..)).trans h'n.1), inf_le_of_left_le hn.2⟩

lemma Uniform.add (hf : Uniform u f) (hg : Uniform u g) :
    Uniform u (fun n => f n + g n) := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  refine ⟨a+c, b+d, ?_⟩
  filter_upwards [hf,hg] with n hn h'n
  rw [← const_add_const, ← const_add_const]
  exact ⟨add_mono hn.1 h'n.1, add_mono hn.2 h'n.2⟩

lemma Uniform.restrict (hf : Uniform u f) (P : ∀ n, L n) :
    Uniform u (fun n => (f n).restrict (P n)) := by
  obtain ⟨a, b, hf⟩ := hf
  refine ⟨a, b, ?_⟩
  filter_upwards [hf] with n hn
  unfold Score.restrict
  exact ⟨by rw [← map_const _ (isMap_restrict (P n))]; exact map_mono _ _ hn.1,
    by rw [← map_const _ (isMap_restrict (P n))]; exact map_mono _ _ hn.2⟩

lemma Uniform.eval {ι : Type*} {x : ι → ∀ n, Score (L n)}
    (hx : ∀ i, Uniform u (x i)) (e : Term ι) :
    Uniform u (fun n => e.eval (fun i => x i n)) := by
  induction e with
  | atom i => exact hx i
  | const _ => exact Uniform.const _
  | shift _ _ h => exact h.shift _
  | scale _ _ h => exact h.scale _
  | inf _ _ h g => exact h.inf g
  | add _ _ h g => exact h.add g

end Uniform

namespace Transport
open Score

variable {u X Y} (tr : Transport u X Y) {f g : ∀ n, Score (X n)}

lemma cut_congr {x y : ∀ n, X n} (h : ∀ᶠ n in u, x n = y n) : tr.cut x = tr.cut y :=
  le_antisymm (tr.cut_mono <| h.mono fun _ => Eq.le) (tr.cut_mono <| h.mono fun _ => Eq.ge)

lemma cut_le_level_bar (hf : Uniform u f) (a) :
    tr.cut (fun n => (f n).level a) ≤ (tr.bar f).level a := by
  rw [tr.level_bar hf]
  exact le_iInf₂ fun b hba => tr.cut_mono (.of_forall fun n => (f n).antitone hba.le)

lemma level_bar_le_cut (hf : Uniform u f) {a b} (hba : b < a) :
    (tr.bar f).level a ≤ tr.cut (fun n => (f n).level b) := by
  rw [tr.level_bar hf]
  exact iInf₂_le b hba

lemma bar_mono (hf : Uniform u f) (hg : Uniform u g) (h : ∀ᶠ n in u, f n ≤ g n) :
    tr.bar f ≤ tr.bar g := fun a => by
  rw [tr.level_bar hf, tr.level_bar hg]
  exact iInf₂_mono fun b _ => tr.cut_mono (h.mono fun _ hn => hn b)

lemma bar_congr (hf : Uniform u f) (h : ∀ᶠ n in u, f n = g n) :
    tr.bar f = tr.bar g :=
  le_antisymm (tr.bar_mono hf (hf.congr h) <| h.mono fun _ => Eq.le)
    (tr.bar_mono (hf.congr h) hf <| h.mono fun _ => Eq.ge)

lemma Rec.congr {tr : Transport u X Y} (h : tr.Rec f) (he : ∀ᶠ n in u, f n = g n) :
    tr.Rec g where
  uniform := h.uniform.congr he
  law := by rw [← tr.send_congr he, ← tr.bar_congr h.uniform he]; exact h.law
  mono hx he' := by
    rw [← tr.send_congr he]
    apply h.mono hx
    filter_upwards [he, he'] with n hn hn'
    simpa only [hn] using hn'

lemma send_bounded (hf : Uniform u f) : (tr.send f).Bounded := by
  obtain ⟨a, b, hf⟩ := hf
  exact ⟨a, b, tr.send_bounds hf⟩

@[simp] lemma send_const (c) : tr.send (fun _ => const c) = const c :=
  have h := tr.send_bounds (a := c) (b := c) (f := fun _ => const c)
    (.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1

@[simp] lemma send_zero : tr.send (fun _ => 0) = 0 := tr.send_const 0

def cutHom : BoundedLatticeHom (∀ n, X n) tr.Z where
  toFun := tr.cut
  map_sup' := tr.cut_sup
  map_inf' := tr.cut_inf
  map_top' := tr.cut_top
  map_bot' := tr.cut_bot

lemma tracks (hf : Uniform u f) : Tracks tr.cutHom f (tr.bar f) :=
  .of_level (tr.level_bar hf)

@[simp] lemma bar_const (c) : tr.bar (fun _ => const c) = const c :=
  (tr.tracks (.const c)).unique (.const c)

@[simp] lemma bar_zero : tr.bar (fun _ => 0) = 0 := tr.bar_const 0

lemma bar_bounded (hf : Uniform u f) : (tr.bar f).Bounded := by
  obtain ⟨a,b,h⟩ := hf
  have hf : Uniform u f := ⟨a,b,h⟩
  exact ⟨a,b,
    (tr.bar_const a).ge.trans (tr.bar_mono (.const _) hf (h.mono fun _ => And.left)),
    (tr.bar_mono hf (.const _) (h.mono fun _ => And.right)).trans (tr.bar_const b).le⟩

lemma bar_shift (hf : Uniform u f) (c) :
    tr.bar (fun n => (f n).shift c) = (tr.bar f).shift c :=
  (tr.tracks (hf.shift c)).unique ((tr.tracks hf).shift c)

lemma bar_scale (hf : Uniform u f) (c) :
    tr.bar (fun n => (f n).scale c) = (tr.bar f).scale c :=
  (tr.tracks (hf.scale c)).unique ((tr.tracks hf).scale c)

lemma bar_inf (hf : Uniform u f) (hg : Uniform u g) :
    tr.bar (fun n => f n ⊓ g n) = tr.bar f ⊓ tr.bar g :=
  (tr.tracks (hf.inf hg)).unique ((tr.tracks hf).inf (tr.tracks hg))

lemma bar_add (hf : Uniform u f) (hg : Uniform u g) :
    tr.bar (fun n => f n + g n) = tr.bar f + tr.bar g :=
  (tr.tracks (hf.add hg)).unique ((tr.tracks hf).add (tr.tracks hg))

lemma bar_eval {ι : Type*} {x : ι → ∀ n, Score (X n)}
    (hx : ∀ i, Uniform u (x i)) (e : Term ι) :
    tr.bar (fun n => e.eval (fun i => x i n)) = e.eval (fun i => tr.bar (x i)) :=
  (tr.tracks (Uniform.eval hx e)).unique (Tracks.eval (fun i => tr.tracks (hx i)) e)

end Transport
end Primary
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

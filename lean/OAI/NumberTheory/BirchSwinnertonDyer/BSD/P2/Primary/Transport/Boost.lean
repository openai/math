module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof.Pack


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport
open SharedCat Score Filter Topology

variable {u : Ultrafilter ℕ} {X : ℕ → Type*} [∀ n, CompleteLattice (X n)]
  [∀ n, MetricSpace (X n)] [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
  {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable (tr : Transport u X Y) {f g : ∀ n, Score (X n)}

/-! ## Recovery operations -/

lemma Rec.const (c) : tr.Rec (fun _ => const c) := by
  exact Proof.rec_const tr c

lemma Rec.zero : tr.Rec (fun _ => 0) := .const tr 0

variable {tr}

lemma Rec.shift (hf : tr.Rec f) (c) : tr.Rec (fun n => (f n).shift c) := by
  exact Proof.rec_shift hf c

lemma Rec.scale (hf : tr.Rec f) (c) : tr.Rec (fun n => (f n).scale c) := by
  exact Proof.rec_scale hf c

lemma Rec.pair (hf : tr.Rec f) (hg : tr.Rec g) :
    (tr.send f).pair (tr.send g) = (tr.bar f).pair (tr.bar g) := by
  exact Proof.pair hf hg

lemma Rec.inf (hf : tr.Rec f) (hg : tr.Rec g) : tr.Rec (fun n => f n ⊓ g n) := by
  exact Proof.rec_inf hf hg

lemma Rec.add (hf : tr.Rec f) (hg : tr.Rec g)
    (hs : ∀ᶠ n in u, (f n + g n).Split) : tr.Rec (fun n => f n + g n) := by
  exact Proof.rec_add hf hg hs

lemma Rec.of_approx (hf : Uniform u f) (hs : ∀ᶠ n in u, (f n).Split)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g, tr.Rec g ∧ ∀ᶠ n in u,
      f n ≤ (g n).shift ε ∧ g n ≤ (f n).shift ε) : tr.Rec f := by
  exact Proof.of_approx hf hs ha

variable (tr)

lemma send_inf (hf : tr.Rec f) (hg : tr.Rec g) :
    tr.send (fun n => f n ⊓ g n) = tr.send f ⊓ tr.send g := by
  exact Proof.send_inf tr hf hg

lemma send_add (hf : tr.Rec f) (hg : tr.Rec g) :
    tr.send (fun n => f n + g n) = tr.send f + tr.send g := by
  exact Proof.send_add tr hf hg

lemma Rec.size_level {tr : Transport u X Y} (hf : tr.Rec f) (a) :
    size ((tr.send f).level a) = size ((tr.bar f).level a) := by
  exact Proof.size_level hf a

section

variable {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (x : ι → ∀ n, Score (X n))
    (hx : ∀ i ∈ s, tr.Rec (x i))

include hx

lemma Rec.inf' : tr.Rec (fun n => s.inf' hne (fun i => x i n)) := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.inf'_singleton]
    exact hx _ (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.inf'_cons hs]
    refine .inf (hx _ (Finset.mem_cons_self ..)) (ih fun j hj => hx _ ?_)
    exact Finset.mem_cons_of_mem hj

lemma send_inf' :
    tr.send (fun n => s.inf' hne (fun i => x i n)) = s.inf' hne (fun i => tr.send (x i)) := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    have h : ∀ j ∈ s, tr.Rec (x j) := fun _ hj => hx _ (Finset.mem_cons_of_mem hj)
    simp only [Finset.inf'_cons hs]
    rw [tr.send_inf (hx _ (Finset.mem_cons_self ..)) (.inf' _ _ _ _ h), ih h]

end

/-! ## Stable sizes -/

omit [CompleteSpace Y] in
lemma stable_of_tracks {φ : BoundedLatticeHom (∀ n, X n) Y}
    {F : Score Y} (h : Tracks φ f F)
    (hsize : ∀ x, Tendsto (fun n => size (x n)) ↑u (𝓝 (size (φ x))))
    (m : ℝ → ℝ) (hm : ∀ᶠ n in u, ∀ a, size ((f n).level a) = m a) (a) :
    φ (fun n => (f n).level a) = F.level a ∧ size (F.level a) = m a := by
  have hmφ (b) : size (φ (fun n => (f n).level b)) = m b :=
    tendsto_nhds_unique (hsize _) (tendsto_const_nhds.congr' (by
      filter_upwards [hm] with n hn
      exact (hn b).symm))
  have hmcts : Tendsto m (𝓝[<] a) (𝓝 (m a)) := by
    obtain ⟨n, hn⟩ := hm.exists
    rw [← funext hn]
    exact (continuous_size.tendsto _).comp ((f n).tendsto_level_left a)
  have e : φ (fun n => (f n).level a) = F.level a := by
    apply eq_of_le_of_size_le (h.le_level a)
    rw [hmφ]
    apply ge_of_tendsto hmcts
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [← hmφ]
    exact size_mono (h.level_le hb)
  rw [← e]
  exact ⟨rfl, hmφ a⟩

lemma level_bar_stable (hf : Uniform u f)
    (m : ℝ → ℝ) (hm : ∀ᶠ n in u, ∀ a, size ((f n).level a) = m a) (a) :
    tr.cut (fun n => (f n).level a) = (tr.bar f).level a ∧
      size ((tr.bar f).level a) = m a :=
  stable_of_tracks (tr.tracks hf) tr.tendsto m hm a

lemma size_level_stable (hf : tr.Rec f)
    (m : ℝ → ℝ) (hm : ∀ᶠ n in u, ∀ a, size ((f n).level a) = m a) (a) :
    size ((tr.send f).level a) = m a :=
  (hf.size_level a).trans (tr.level_bar_stable hf.uniform m hm a).2

/-! ## Boost -/

variable {ι : Type*} (R : ∀ n, Score (X n))
    (hR : tr.Rec R) (hR0 : ∀ᶠ n in u, R n ≤ 0)
    (hRs : ∀ᶠ n in u, (R n).Split)
    (hP : tr.cut (fun n => (R n).level 0) = (tr.bar R).level 0)
    (x : ι → ∀ n, Score (X n))
    (hx : ∀ i, tr.Rec (x i))
    (hsplit : ∀ e : Term ι, ∀ᶠ n in u,
      (e.eval (fun i => (x i n).restrict ((R n).level 0))).Split)

include hR hR0 hRs hP hx hsplit

/-- Recovery after imposing a prior defined by a ramp. -/
theorem boost (e₁ e₂ : Term ι) :
    let y i := (tr.send (x i)).restrict ((tr.send R).level 0)
    let z i := (tr.bar (x i)).restrict ((tr.bar R).level 0)
    (∀ a, size ((e₁.eval y).level a) = size ((e₁.eval z).level a)) ∧
      (e₁.eval y).pair (e₂.eval y) = (e₁.eval z).pair (e₂.eval z) := by
  exact Proof.boost tr R hR hR0 hRs hP x hx hsplit e₁ e₂

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Showing
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Calm

/-!
# Blending criterion for exposure and coalescence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R]

namespace Reel

open Combinatorics.Langlands

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]

open Filter _root_.Topology

variable {α : Type} {U : R}

def traceProj (z : Reel S K) (e : z.Color) (d : ℝ) (a : α → KeyIn S U) (x : LatExpr α) :=
  rk (rev (x.eval (z.project e d ∘ a)))

/-- Convex constraints obtained by representing projection as an average. -/
def Blend (z : Reel S K) (e : z.Color) (N : Set (ℝ → WinRead S)) :=
  ∀ {d}, 0 < d → ∀ {U}, 0 < S.mass U →
    ∀ {α : Type} (a : α → KeyIn S U) x y b c r,
      (∀ q ∈ N, b * traceView (q d) a x - c * traceView (q d) a y ≤ r) →
      b * z.traceProj e d a x - c * z.traceProj e d a y ≤ r

variable {z : Reel S K} {N : Set (ℝ → WinRead S)} {d : ℝ} {e : z.Color}

lemma Blend.transfer (h : z.Blend e N) (hd : 0 < d) (pos : 0 < S.mass U)
    (a : α → KeyIn S U) (x y : LatExpr α) (r : ℝ)
    (eq : ∀ q ∈ N, traceView (q d) a x = r * traceView (q d) a y) :
    z.traceProj e d a x = r * z.traceProj e d a y := by
  have u := h hd pos a x y 1 r 0 (fun q hq => by rw [eq q hq,one_mul]; simp)
  have l := h hd pos a y x r 1 0 (fun q hq => by rw [eq q hq,one_mul]; simp)
  linarith

lemma Blend.bound (h : z.Blend e N) (hd : 0 < d) (pos : 0 < S.mass U)
    (a : α → KeyIn S U) (x : LatExpr α) (b r : ℝ)
    (le : ∀ q ∈ N, |b - traceView (q d) a x| ≤ r) :
    |b - z.traceProj e d a x| ≤ r := by
  have u := h hd pos a x x 1 0 (b+r) (fun q hq => by linarith [(abs_le.mp (le q hq)).1])
  have l := h hd pos a x x 0 1 (r-b) (fun q hq => by linarith [(abs_le.mp (le q hq)).2])
  rw [abs_le]; constructor <;> linarith

variable {I C : Type} [Finite I] [Finite C]

section
variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]
lemma exposed (h : ∀ e, z.Blend e N) (v : z.Valid)
    (showing : ∀ q ∈ N, ∀ d, 0 < d → z.Showing (q d) d)
    (l : Line z.σ I C) :
    (z.raw l).Exposed l.w l.v := by
  intro i x y r eq
  rw [v.raw_score l i,v.raw_score l i]
  apply Blend.transfer (h (l.shade i)) (l.w.pos i) (v.room (l.erase i)) (z.cue i (l.erase i))
  intro q hq
  have s := showing q hq _ (l.w.pos i)
  obtain ⟨f⟩ := s.focus i l v
  have e := eq _ f
  rw [play_score _ _ _ s.good,play_score _ _ _ s.good] at e
  exact e
end

/-! ### Uniformly soft change of reading -/

section
variable {r : ℕ → z.Color} {p : ℝ → WinRead S} {M : ℕ → Set (ℝ → WinRead S)}

structure Quiet (z : Reel S K) (s : ℕ → ℝ) (f : ℕ → S.Emb S) : Prop where
  scale : Tendsto s atTop (𝓝 1)
  clear (n) {U : R} {x : S.pred U} (h : z.clear.mem x) : (f n) x = x
  film {c : Cartridge} (hc : 0 < c.width) (A) : Tendsto
    (fun n => rdist (z.film c A) ((f n) (z.film c A)) / S.mass (z.W c)) atTop (𝓝 0)

/-- Representatives of any sequence of neighboring readings,
quietly approaching one fixed reading. -/
structure Soft (z : Reel S K) (p : ℝ → WinRead S) (M : ℕ → Set (ℝ → WinRead S))
    (r : ℕ → z.Color) :
    Prop where
  lines : WinRead.Lines p
  nonempty n : (M n).Nonempty
  blend n : z.Blend (r n) (M n)
  quiet (q : ℕ → ℝ → WinRead S) (hq : ∀ n, q n ∈ M n) :
    ∃ s f, Quiet z s f ∧ ∀ n, WinRead.Warp (q n) p (fun x => (f n) x) (s n)

lemma choose_bound {β : Type*} (M : ℕ → Set β) (h : ∀ n, (M n).Nonempty)
    (P : ℕ → β → Prop)
    (k : ∀ q : ℕ → β, (∀ n, q n ∈ M n) → ∀ᶠ n in atTop, P n (q n)) :
    ∀ᶠ n in atTop, ∀ x ∈ M n, P n x := by
  have a (n) : ∃ y ∈ M n, P n y → ∀ x ∈ M n, P n x := by
    by_cases l : ∀ x ∈ M n, P n x
    · obtain ⟨_,hx⟩ := h n; exact ⟨_,hx,fun _ => l⟩
    · push Not at l
      obtain ⟨_,hx,e⟩ := l; exact ⟨_,hx,fun f => (e f).elim⟩
  choose q hq eq using a
  filter_upwards [k q hq] with n hn using eq n hn

lemma Soft.coalesce (h : Soft z p M r)
    {W : ℕ → R} (hd : 0 < d) (pos : ∀ n, 0 < S.mass (W n))
    (a : ∀ n, α → KeyIn S (W n))
    (ha : ∀ s f, Quiet z s f →
      ∀ i, Tendsto (fun n => noise d (s n) (f n) (a n i)) atTop (𝓝 0))
    (x : LatExpr α) :
    Tendsto (fun n => traceView (p d) (a n) x - z.traceProj (r n) d (a n) x)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have u : ∀ᶠ n in atTop, ∀ q ∈ M n,
      |traceView (p d) (a n) x - traceView (q d) (a n) x| ≤ ε/2 := by
    apply choose_bound M h.nonempty
    intro q hq
    obtain ⟨s,f,b,w⟩ := h.quiet q hq
    filter_upwards [Metric.tendsto_nhds.mp
      (tendsto_trace w b.scale h.lines hd pos a (ha s f b) x) _ (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero] at hn; exact hn.le
  filter_upwards [u] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (Blend.bound (h.blend n) hd (pos n) (a n) x _ _ hn).trans_lt (half_lt_self hε)

namespace Quiet

variable {s : ℕ → ℝ} {f : ℕ → S.Emb S} (h : Quiet z s f)
include h

lemma noise_film {c : Cartridge} (hc : 0 < c.width) (A) :
    Tendsto (fun n => noise d (s n) (f n) (.inl (z.film c A))) atTop (𝓝 0) := by
  have t := (h.film hc A).const_mul d
  rw [mul_zero] at t
  exact t

lemma noise_cue (g : z.Valid) (w : Shape I) (v : Magazine C)
    (u : ℕ → I → z.Color) (i) (k) :
    let l (n) : Line z.σ I C := ⟨w,v,u n⟩
    Tendsto (fun n => noise d (s n) (f n) (z.cue i ((l n).erase i) k)) atTop (𝓝 0) := by
  intro l
  have zero (n) (k) :
      0 = noise d (s n) (f n) (.inl (z.cut ((l n).erase i) k)) :=
    (noise_fixed _ (h.clear n (g.cut _ _))).symm
  cases k with
  | bot => exact tendsto_const_nhds.congr (fun n =>
      (noise_fixed _ (h.clear n z.clear.top)).symm)
  | top => exact tendsto_const_nhds.congr (fun n =>
      (noise_fixed _ (h.clear n z.clear.bot)).symm)
  | lit k =>
    cases k with
    | rail => exact tendsto_const_nhds.congr (fun n => zero n _)
    | axis j t =>
      by_cases b : j = i
      · subst j
        have u := ((h.scale.mul_const t).const_sub t).abs
        simpa [cue,signal_axis,noise] using u
      · exact tendsto_const_nhds.congr (fun n => by rw [cue,signal,dite_eq_right b]; exact zero n _)
    | packet j c A =>
      by_cases b : j = i
      · subst j
        refine (h.noise_film (d := d) (v.pos c) A).congr (fun n => ?_)
        rw [cue,signal_packet,base,noise_put _ _ _ (g.room _)]
        rfl
      · exact tendsto_const_nhds.congr (fun n => by rw [cue,signal,dite_eq_right b]; exact zero n _)

end Quiet

lemma soft_score (g : z.Valid)
    (w : Shape I) (v : Magazine C) (u : ℕ → I → z.Color) (i x)
    (h : Soft z p M (fun n => u n i)) :
    let l (n) : Line z.σ I C := ⟨w,v,u n⟩
    Tendsto (fun n => (z.play i ((l n).erase i) (p (w i))).score x -
      (z.raw (l n)).score x) atTop (𝓝 0) := by
  intro l
  have t := h.coalesce (w.pos i) (fun n => g.room ((l n).erase i))
    (fun n => z.cue i ((l n).erase i)) (fun _ _ q => q.noise_cue g w v u i) x.dual
  exact t.congr (fun n => by
    rw [play_score _ _ _ (h.lines.good _), g.raw_score _ i]
    rfl)

/-- Coalescence needed in the upper overlap estimate: the other input may be
an arbitrary (varying) clear chip cut. -/
lemma Soft.pair (h : Soft z p M r) (g : z.Valid)
    {s : ℝ} {c : Cartridge} (hc : 0 < c.width) (hs : 0 < s)
    (A : Light K) (y : ℕ → S.pred (z.W c))
    (hy : ∀ n, z.clear.mem (y n)) :
    Tendsto (fun n =>
        rk (rev ((p s).sp (z.film c A) ⊔ (p s).sp (y n))) -
          rk (rev (z.wind (r n) s (z.film c A) ⊔ S.ten.cyl _ (y n))))
      atTop (𝓝 0) := by
  let a n : Bool → KeyIn S (z.W c)
    | false => .inl (z.film c A)
    | true => .inl (y n)
  refine (h.coalesce hs (fun _ => g.mass hc)
    a ?_ (.sup (.leaf false) (.leaf true))).congr (fun n => ?_)
  swap
  · rw [← g.cylinder (r n) hs (hy n)]; rfl
  intro _ f q b
  cases b with
  | false => exact q.noise_film hc A
  | true => exact tendsto_const_nhds.congr (fun n => (noise_fixed _ (q.clear n (hy n))).symm)

end

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

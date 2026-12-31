module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.Badge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Broken.Break

/-!
# Read certificates at increasing precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Oscillator Literal Filter Assembly Capture

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {w : World D} {t b : ℝ} {Z : Raw p Ls} {a : Apt N}

lemma secured_raySite_iff {r : ℝ} {f : Price} :
    w.Secured a Z (vert t b + r • f) ↔
      w.Read (Kit.raySite a t (r • f.1)) Z (b + r * f.2) := by
  change w.Read (a.site (t • Complex.I + r • f.1)) Z (b + r * f.2) ↔ _
  simp [Kit.raySite,Apt.site,add_comm]

variable [RawLaw] [Nontrivial N]

lemma ray_of_nat (hz : D.rawData.Live w t Z) {g f : Price}
    (h : ∀ i : ℕ, w.Secured a Z (g + (i:ℝ) • f)) : w.Ray a Z f := by
  refine ⟨g,fun r hr => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt r
  have hs : r ∈ segment ℝ 0 (m : ℝ) :=
    by rw [segment_eq_uIcc]; exact Set.mem_uIcc_of_le hr hm.le
  obtain ⟨x,y,hx,hy,he,rfl⟩ := hs
  simp only [mul_zero,zero_add,smul_eq_mul,mul_smul]
  have h0 : w.Secured a Z g := by simpa using h 0
  have k := BaseLaw.convex_secured hz a h0 (h m) hx hy he
  rw [smul_add,← add_assoc, ← add_smul,he,one_smul] at k
  exact k

variable [Process] [Helpers]
variable {m : Ω → ℕ}

omit [RawLaw] [Nontrivial N] in
lemma full_of_stock (h : ∀ᶠ n in D.U, (w.k n).Full (D.c n).frame (0,t) (Z n) b) :
    w.Full (0,t) Z b := (Afford.of_stock (S := D.full (0,t) Z b) h).full

lemma pin_of_badge (hm : Tendsto m D.U atTop) {q : Slice}
    (h : ∀ᶠ n in D.U, (w.k n).Badge (D.c n).frame a t (m n) q (Z n)) :
    w.Pin a t (-1) q Z := by
  have hi (i : ℕ) : ∀ᶠ n in D.U, i ∈ Finset.range (m n) := by
    simpa using hm.eventually (eventually_gt_atTop i)
  have hk (k : ℕ) : ∀ᶠ n in D.U, k + |t| ≤ (m n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop _)
  have hv : w.Val t Z (-1) :=
    (full_of_stock (h.mono fun _ k => k.full)).val (h.mono fun _ k => k.live)
  refine ⟨hv,fun c hc => ?_,fun c hc => ?_,fun f hf => ?_⟩

  · have sight : w.Sight (Set.Ici t) Z := by
      intro k
      filter_upwards [h,hk k] with n g h' s hs hle
      simpa using g.sightR c hc (s-t) ⟨sub_nonneg.mpr hs,
        by linarith [(abs_le.mp hle).1,(abs_le.mp hle).2,le_abs_self t,neg_le_abs t]⟩
    refine ⟨sight.right (fun i => ?_),sight⟩
    refine Full.val (full_of_stock ?_) (sight.liveAt (by simp))
    filter_upwards [h,hi i] with n g h' using g.right c hc i h'
  · have sight : w.Sight (Set.Iic t) Z := by
      intro k
      filter_upwards [h,hk k] with n g h' s hs hle
      simpa using g.sightL c hc (t-s) ⟨sub_nonneg.mpr hs,
        by linarith [(abs_le.mp hle).1,(abs_le.mp hle).2,le_abs_self t,neg_le_abs t]⟩
    refine ⟨sight.left (fun i => ?_),sight⟩
    refine Full.val (full_of_stock ?_) (sight.liveAt (by simp))
    filter_upwards [h,hi i] with n g h' using g.left c hc i h'
  · refine ray_of_nat hv.1 (g := vert t (-1)) fun i => secured_raySite_iff.mpr ?_
    refine Firm.read (Firm.of_fine (Val.live hv).isOpen (Frequently.of_forall fun j => ?_))
    refine Afford.of_stock ?_
    filter_upwards [h,hi i,hi j] with n g h1 h2
    exact Set.singleton_subset_iff.mpr (g.ray f hf i h1 j h2)

lemma broken_of_badges [Assembly.Theorem] (hz : w.Live t Z)
    (hm : Tendsto m D.U atTop) {C} {F : Plan C} {Y : F.I → Raw p Ls}
    (h : ∀ᶠ n in D.U, (w.k n).Badges (D.c n).frame a t (m n) F (Z n) (fun i => Y i n)) :
    w.Broken a t (-1) F Z Y := by
  have hp (i) := pin_of_badge (Z := Y i) hm (h.mono fun _ k => k.badge i)
  refine ⟨hp,fun b => ?_⟩
  have k := (hz.means.sub (Means.sum Finset.univ fun i _ => (Val.mean (hp i).val).1)).live
  obtain ⟨j,hj⟩ := exists_nat_gt b
  refine ⟨k,(Full.read (full_of_stock ?_)).mono hj.le⟩
  filter_upwards [h,hm.eventually (eventually_gt_atTop j)] with n g h'
  simpa using g.rest j (Finset.mem_range.mpr h')


end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

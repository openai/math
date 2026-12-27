module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Scene.OK.Duet


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory Category Log BSD.Bound P2 P3 Filter Sample
open scoped NNRat

variable {R : Realization} [R.World] {p : Nat.Primes}

namespace Twig

variable {T : Twig R p} {n : ℕ}

abbrev Lit (T : Twig R p) {n} (f : End (T.grove n)) {k l i j}
    (z : T.win k l ⟶ T.win i j) : Prop :=
  Acts (k := k) (l := l) (i := i) (j := j) f ((R.eye p n).map z)

lemma crop_lit {k l i j k' l' i' j'}
    (hk : k = k') (hl : l ≤ l') (hi : i' ≤ i) (hj : j = j')
    {f : End (T.grove n)} {z : T.win k' l' ⟶ T.win i' j'} (big : T.Lit f z)
    {c} (loss : Loss f c) (u : c ≤ k - i) (v : c ≤ l - j) :
    T.Lit f (T.crop k l k' l' ≫ z ≫ T.crop i' j' i j) := by
  have a := loss.acts u v
  have e := big.unique ((a.pre hk.le hl).post hi hj.ge)
  have d : (R.eye p n).map (T.crop k l k' l') ≫ (T.grove n).tr hk.le hl = 𝟙 _ :=
    (T.branch n).crop_comp_id (Set.Ico_subset_Ico hk.ge hl)
  have d' : (T.grove n).tr hi hj.ge ≫ (R.eye p n).map (T.crop i' j' i j) = 𝟙 _ :=
    (T.branch n).crop_comp_id (Set.Ico_subset_Ico hi hj.le)
  rw [Lit,Functor.map_comp,Functor.map_comp,e,assoc,d',comp_id,← assoc,d,id_comp]
  exact a

end Twig


namespace Loom

variable (w : Loom R p) (s : ℝ) {n : ℕ} (hn :  1 ≤ (n : ℕ)) (r : ℚ≥0)

abbrev watts : Scene R p :=
  ⟨w.twig.w (show 0 ≤ w.d + (blaze p r - scorch p r)
    from add_nonneg w.h (sub_nonneg.mpr (le_blaze p r))), n, hn, r, s⟩

def Raised (w : Loom R p) (n : ℕ) (s t : ℝ) (K : Skin p) (r : ℚ≥0) (f : PlaceForm p)
    (z : w.win s ⟶ w.win t) : Prop :=
  ∀ᶠ q in fine p, w.twig.Lit (w.twig.flint n K q r f)
    (k := s) (l := s+w.d) (i := t) (j := t+w.d) z


lemma raised_hit {z f} (h : (w.watts s hn r).Hit ⊤ f z) :
    w.Raised n s (s - scorch p r) ⊤ r f
      (w.twig.crop _ _ _ _ ≫ z ≫ w.twig.crop _ _ _ _) := by
  let a := w.watts s hn r
  filter_upwards [h] with q hq
  refine Twig.crop_lit (k' := a.mark 0) (l' := a.high 0)
    (i' := a.mark a.heel) (j' := a.high a.heel)
    a.first.symm ?_ ?_ ?_ hq (w.twig.loss_flint ..) (by linarith) (by linarith)
  · rw [Scene.high,a.first]
    exact add_le_add_right (le_add_of_nonneg_right (sub_nonneg.mpr (le_blaze p r))) s
  · rw [Scene.heel,a.last]
    exact sub_le_sub_left (le_blaze p r) s
  · rw [Scene.high,Scene.heel,a.last]
    change _ = s - blaze p r + (w.d + (blaze p r - scorch p r))
    ring

lemma mask_hit {f u} {z : w.win s ⟶ w.win u} (h : w.Raised n s u ⊤ r f z)
    {K} {x : w.win s ⟶ w.win s} (g : (R.eye p n).map x = w.ticket n s K)
    {t} (le : t ≤ u) :
    w.Raised n s t K r f (x ≫ z ≫ w.pipe u t) := by
  filter_upwards [h] with q hq
  rw [Twig.Lit,← inf_top_eq K,Twig.flint_mask,
    Functor.map_comp,Functor.map_comp,g,ticket]
  exact (hq.post le (by gcongr)).mul (w.twig.acts_sap n w.h s _)


end Loom

variable {I : Type} {u : I → ℝ} {S : I → Set ℝ} {W : I → Loom R p} {n : I → ℕ}

lemma Twig.crop_tight {b : Budget I} {T : I → Twig R p} (h : ∀ i, (T i).x ∈ S i)
    {k l s t : I → ℝ}
    (a : P3.WidthOK b (fun i => (Twig.pane p (k i) (l i)).τ))
    (c : P3.WidthOK b (fun i => (Twig.pane p (s i) (t i)).τ)) :
    Tight R b S (fun i => (T i).crop (k i) (l i) (s i) (t i)) :=
  ⟨(R.tidy_sWire b _).crop a c,
    fun i j k => R.live_of_mem (h i)
      (Proj.Hom.raw_over (Pane.crop _ _ _ _ _ _) j k)⟩


namespace Stage

variable (h : Stage u S W n)
variable {r : I → ℚ≥0} {s : I → ℝ}
variable (hr : Moderate u (fun i => r i)) (hs : Moderate u s)
include h hr hs

omit [R.World] in
lemma watts : Scene.OK u S (fun i => (W i).watts (s i) (h.pos i) (r i)) := by
  have c : ScaledModerate u 0 (fun i => scorch p (r i)) :=
    (hr.scaled _).mul (.const ..)
  have d : ScaledModerate u 0 (fun i => blaze p (r i)) :=
    (ScaledModerate.const ..).mul c
  exact ⟨⟨⟨ScaledModerate.add h.ok (d.sub c),h.mem⟩,h.spare,h.pos,h.poly⟩,
    hs,d⟩


/--
Integral lift at p. The interval input `ticket` is a liftability
proposition; use e.g. `clear h` on caps and combine by intersection
and complement. The lift is for sampling with Galois coordinate
sufficiently close uniformly, with a single lift working
for all such fine samples.
-/
theorem laurent (clear : Clear R p) (f : I → PlaceForm p)
    {K : I → Skin p} (ticket : TicketShown u S W n K)
    {t : I → ℝ} (le : ∀ i, scorch p (r i) ≤ s i - t i) :
    ∃ z, Tight R (.basic u) S z ∧
      ∀ i, (W i).Raised (n i) (s i) (t i) (K i) (r i) (f i) (z i) := by
  let T i := (W i).twig
  let a i := (W i).watts (s i) (h.pos i) (r i)
  have w : Scene.OK u S a := h.watts hr hs
  obtain ⟨_,d,hit⟩ := w.duet clear f
  obtain ⟨_,e,mask⟩ := ticket s hs
  have A := Twig.crop_tight (T := T) h.mem (h.ok.width s)
    (w.stage.ok.width (fun i => (a i).mark 0))
  have B := Twig.crop_tight (T := T) h.mem
    (w.stage.ok.width (fun i => (a i).mark (a i).heel))
    (h.ok.width (fun i => s i - scorch p (r i)))
  refine ⟨_,e.comp ((A.comp (d.comp B)).comp (h.toNice.pipe _ t)),fun i => ?_⟩
  exact (W i).mask_hit _ _ ((W i).raised_hit _ _ _ (hit i)) (mask i)
    (by linarith [le i])

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

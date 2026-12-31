module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Pins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Jets

/-!
# Recording a kit

Using the two analytic realizations of the soundstage kernel:
in the pole we get local charts for a stack of readings;
in the sample variable we get a joint performance for the center
and all chosen exterior corrections. Use thinness (window rank)
to select finite terminals, uniformly before even knowing the
number of corrections.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Shelf

open CategoryTheory.Langlands

open BLine BF BL Set Theater Rack
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {p : ℕ} [Fact p.Prime]
  {d : Shelf p (BF C)} {S : StudyOf p} {U V : Region p}
  {g : Gens (FB.system C) (Ground p)}

namespace Ready

open Filter Topology

omit [LMS.CompletionTheory] in
private lemma samples {K : Type} [TopologicalSpace K] {H W : Set K}
    (hc : IsCompact H) (ne : H.Nonempty) (cov : H ⊆ closure W)
    {α : Type} (color : K → α) (lc : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, color w = color z)
    {N : K → Set K} (hn : ∀ z ∈ H, N z ∈ 𝓝 z) :
    ∃ n > 0, ∃ w : Fin n → K, (∀ i, w i ∈ W) ∧
      ∀ z ∈ H, ∃ i, color z = color (w i) ∧ ∃ y ∈ H, z ∈ N y ∧ w i ∈ N y := by
  let M z := N z ∩ {w | color w = color z}
  have m z (hz : z ∈ H) : M z ∈ 𝓝 z := inter_mem (hn z hz) (lc z hz)
  obtain ⟨s, sub, cover⟩ := hc.elim_nhds_subcover M m
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin _).symm
  have eh i := sub _ (e i).2
  have h z (hz : z ∈ H) : ∃ i, z ∈ M (e i) := by
    obtain ⟨y, hy, zy⟩ := mem_iUnion₂.mp (cover hz)
    exact ⟨e.symm ⟨y, hy⟩, by rw [e.apply_symm_apply]; exact zy⟩
  choose w hw using fun i => mem_closure_iff_nhds.mp (cov (eh i)) _ (m _ (eh i))
  obtain ⟨i, _⟩ := h _ ne.choose_spec
  refine ⟨n, i.pos, w, fun i => (hw i).2, fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := h z hz
  exact ⟨j, (show color z = color (e j) from hj.2).trans (Eq.symm (hw j).1.2),
    _, eh j, hj.1, (hw j).1.1⟩

variable [LengthComplete C] [Subsingleton (Eval C)] (r : d.Ready) {a : PosReal} {n : ℕ}
  {D : Soundstage p} {A : S.Star} {c : Box (Ground p)} {x : Ground p} {H : Set (Ground p)}
  {α : Type} {color : Ground p → α} {ε : ℝ}

private lemma tapes (tv : (d.theater S U g).Valid) (sub : A.dom.set ⊆ U)
    (stage : D.Good A c x H color) (cost : a * D.cost ≤ ε) (hn : 0 < n)
    (w : Fin n → Ground p) (hw : ∀ i, w i ∈ D.terminals) :
    ∃ f : Ground p → Wire (r.jet a) (r.stack a hn),
      (∀ z ∈ D.spots, Bound (f z) ε) ∧
      (∀ z ∈ D.spots, z ∈ D.Poles x →
        ∀ i, f z ≫ₐ r.pin a hn i = r.note a D z (w i)) ∧
      ∀ y ∈ interior A.dom.set, ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ interior A.dom.set ∧
        ∃ j, (d.theater S W g).Plays j ∧ (∀ z, Bound (j z) ε) ∧
          ∀ z ∈ D.spots, pt z ∈ W → ∀ i, color z ≠ color (w i) →
            f z ≫ₐ r.pin a hn i = j z ≫ₐ r.pin a hn i := by
  classical
  let Right (z) (u : Wire (r.jet a) (r.stack a hn)) :=
    ∀ i, z ∈ D.Poles x ∨ color z ≠ color (w i) →
      u ≫ₐ r.pin a hn i = r.note a D z (w i)
  have chart y (hy : y ∈ interior A.dom.set) :
      ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ interior A.dom.set ∧
        ∃ j, (d.theater S W g).Plays j ∧ (∀ z, Bound (j z) ε) ∧
          ∀ z ∈ D.spots, pt z ∈ W → Right z (j z) := by
    obtain ⟨_, F, o, yv, v, k, t⟩ := stage.audition w hw y hy
    have pr := r.projects k.good a (r.jet_active a) (r.stack_active a hn)
    exact ⟨_, o, yv, v, _, pr.plays
      (tv.onStage o (v.trans (interior_subset.trans sub))),
      fun z => (pr.bound z).mono ((mul_le_mul_of_nonneg_left k.cost a.prop.le).trans cost),
      fun z hz zv i h => r.pin_film a hn i k hz zv (t z hz zv i h)⟩
  have h z : ∃ u, z ∈ D.spots → Bound u ε ∧ Right z u := by
    by_cases hz : z ∈ D.spots
    · obtain ⟨_, _, yv, _, _, _, k, t⟩ := chart _ (stage.spots_subset hz)
      exact ⟨_, fun _ => ⟨k z, t z hz yv⟩⟩
    · exact ⟨0, fun e => (hz e).elim⟩
  choose f k using h
  refine ⟨f, fun _ hz => (k _ hz).1, fun _ hz p i => (k _ hz).2 i (.inl p), fun y hy => ?_⟩
  obtain ⟨_, o, yv, v, _, play, b, t⟩ := chart y hy
  exact ⟨_, o, yv, v, _, play, b, fun z hz zv i h =>
    ((k z hz).2 i (.inr h)).trans (t z hz zv i (.inr h)).symm⟩

private lemma wiggle_project (F : Fountain p (copies n) .short) (hn : 0 < n)
    (c : F.Clean) {m δ η : ℝ} (δ0 : 0 < δ)
    (thin : F.Thin δ (-m / a - m / a) η)
    {x y} (hx : x ∈ F.valid) (hy : y ∈ F.valid) (close : F.sep x y ≤ δ) :
    wiggle (A := r.stack a hn) (B := r.jet a) m (d.project a F x) (d.project a F y) ≤
      F.rate a (m / a) (-m / a) * η := by
  rw [wiggle, ← point_top, ← point_top, bring_point, Row.gap_point,
    jet_dim, inv_one, one_mul, gap_eq_bGap]
  simpa only [drag, level, mul_div_cancel₀ _ a.prop.ne'] using!
    r.project_drag a c δ0 thin hx hy close

lemma record (tv : (d.theater S U g).Valid) (sub : A.dom.set ⊆ U)
    (cv : c.set ⊆ A.dom.set) (xc : pt x ∈ interior c.set)
    (stage : D.Good A c x H color)
    (hc : IsCompact H) (ne : H.Nonempty) (inside : pt '' H ⊆ interior c.set)
    (lc : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, color w = color z)
    (cost : a * D.cost ≤ ε) (e : 0 < ε) (e1 : ε ≤ 1) (m : ℝ) :
    ∃ n, ∃ hn : 0 < n, ∃ w f,
      (d.theater S U g).Jets A.dom (interior c.set) x D.spots D.exterior H color
        w (r.pin a hn) f m ε := by
  let rate := max (a * (m / a + D.cost - -m / a)) 0
  have rp : 0 < rate + 1 := by unfold rate; positivity
  let η := ε / (rate + 1)
  have ηp : 0 < η := div_pos e rp
  obtain ⟨δ, N, δp, mem, h⟩ := stage.perform (-m / a - m / a) η ηp
  obtain ⟨n, hn, w, hw, sample⟩ := samples hc ne stage.cover color lc mem
  obtain ⟨f, bound, pin, charts⟩ := r.tapes tv sub stage cost hn w hw
  have tw i := stage.terminals_subset (hw i)
  refine ⟨n, hn, w, f, fun i => (tw i).1, r.pin_bound a hn, bound, charts, fun l => ?_⟩
  let poles : Fin (l.length + 1) → Ground p := Fin.cons x (fun i => (l.get i).val)
  have px : poles 0 = x := rfl
  have ps (i : Fin l.length) : poles i.succ = (l.get i).val := Fin.cons_succ ..
  have pol i : poles i ∈ D.Poles x := by
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => rw [ps]; exact Or.inr (l.get i).property
  have spot i : poles i ∈ D.spots := by
    rcases pol i with eq|h
    · rw [eq]; exact stage.center
    · exact stage.exterior_subset h
  obtain ⟨F, ⟨k, noteEq⟩, thin, near⟩ := h _ poles pol
  have pos := Nat.succ_pos l.length
  have pr := r.projects k.good a (r.stack_active a pos) (r.jet_active a)
  let v : Ground p → Wire (r.stack a pos) (r.jet a) :=
    fun z => d.project a F (F.obs z)
  have focus i : r.plug a pos i ≫ₐ v x = r.note a D (poles i) x :=
    r.plug_film a pos i k stage.center xc (noteEq x stage.center xc i)
  have screen i t : r.plug a pos i ≫ₐ v (w t) = f (poles i) ≫ₐ r.pin a hn t := by
    rw [pin _ (spot i) (pol i)]
    exact r.plug_film a pos i k (tw t).1 (tw t).2 (noteEq _ (tw t).1 (tw t).2 i)
  have fee := (mul_le_mul_of_nonneg_left k.cost a.prop.le).trans cost
  refine ⟨_, v, pr.plays (tv.onStage isOpen_interior (interior_subset.trans (cv.trans sub))),
    fun z => (pr.bound z).mono (fee.trans e1), ⟨_, r.plug_bound a pos 0, ?_, screen 0⟩,
    ?_, ?_⟩
  · rw [focus, px]
    exact r.note_id a stage.center_id
  · intro z hz
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
    refine ⟨_, r.plug_bound a pos i.succ, ?_, fun t => by rw [screen, ps]⟩
    rw [focus, ps]
    exact r.note_zero a (stage.center_zero _ (l.get i).property)
  · intro z hz
    obtain ⟨t, matchColor, y, hy, zin, tin⟩ := sample z hz
    have close := (k.good.triangle (F.obs z) (F.obs y) (F.obs (w t))).trans
      (max_le (near y hy z zin) ((k.good.symm ..).trans_le (near y hy _ tin)))
    refine ⟨t, matchColor, (r.wiggle_project F pos k.good.toClean δp thin
      (k.good.valid (inside ⟨z, hz, rfl⟩)) (k.good.valid (tw t).2) close).trans ?_⟩
    have b : F.rate a (m / a) (-m / a) ≤ rate :=
      max_le_max (mul_le_mul_of_nonneg_left
        (sub_le_sub (add_le_add le_rfl k.cost) le_rfl) a.prop.le) le_rfl
    exact (mul_le_mul_of_nonneg_right (b.trans (le_add_of_nonneg_right zero_le_one)) ηp.le).trans_eq
      (mul_div_cancel₀ _ rp.ne')

end Ready
end Shelf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

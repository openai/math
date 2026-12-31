module

public import OAI.Geometry.PlaneColoring.Angular.SweepHypotheses
public import OAI.Geometry.PlaneColoring.PipesToken
import OAI.Geometry.PlaneColoring.Book.View.PaletteReadings

/-!
# Regularity of signed keys and quiet padding

Near a fixed angle, contacts (from a given crown) agree in sign per
color, so matching letters suffice to match their near readings.
-/

public section

namespace OAI.Geometry.PlaneColoring.Angular
open Filter _root_.Topology Pipes Book

variable {H : Cover} [H.Good] [H.HasParity] {x y : ℂ}

private theorem nearSet_stable (h : dist x y = 1) :
    ∀ᶠ z in 𝓝 y, dist x z = 1 → H.nearSet x z = H.nearSet x y ∩ H.M z := by
  have hc : ∀ c, ∀ᶠ z in 𝓝 y, dist x z = 1 →
      (c ∈ H.nearSet x z ↔ c ∈ H.nearSet x y ∧ c ∈ H.M z) := by
    intro c
    simp only [Cover.nearSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : H.Crown x
    · simp only [hx, true_and]
      by_cases hy : H.Contact x y c
      · rcases hx.signed hy with hn | hf
        · refine hn.persist.mono fun z hz hd => ⟨fun g => ⟨hn, g.1.2.2⟩, fun g => ?_⟩
          exact hz ⟨hd, hy.2.1, g.2⟩
        · refine hf.persist.mono fun z hz _ => iff_of_false (fun g => g.not_far (hz g.1)) ?_
          exact fun g => g.1.not_far hf
      · refine (H.eventually_M_subset y).mono fun z hz _ => iff_of_false ?_ (fun g => hy g.1.1)
        exact fun g => hy ⟨h, g.1.2.1, hz g.1.2.2⟩
    · simp [hx]
  refine (eventually_all.mpr hc).mono fun z hz hd => Finset.ext fun c => ?_
  rw [Finset.mem_inter]; exact hz c hd

private theorem nearSet_sub (hx : H.Crown x) : H.nearSet y x ⊆ H.nearSet x y := by
  intro c hc
  simp only [Cover.nearSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨hx, (hx.signed hc.2.1.symm).resolve_right hc.2.not_far_symm⟩

private theorem pipe_near (hx : H.Crown x) (s : Score H) (a : Ang) (b : Bool) :
    (s.pipe x a).near ∩ s.letter x a b = H.nearSet x (x+dir a) ∩ s.letter x a b := by
  simp only [Score.pipe]
  split
  · rw [Finset.union_eq_left.mpr (nearSet_sub hx)]
  · have h : s.letter x a b ⊆ s.letter x a false ∪ s.letter x a true := by
      cases b <;> simp
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr h]

variable [Sound] {s : Score H} [Census s]

private theorem signed_near (v : View s) (a : Ang) (b : Bool) :
    v.pal (signed (v.pipe a) b).near =
      H.nearSet v.x (v.x+dir a) ∩ s.letter v.x a (v.f.frame.side b) := by
  simp only [signed, View.pipe_ty]
  split
  · next h =>
    rw [v.pal_and, v.pal_letter, v.pal_near, pipe_near (v.crown.mp h)]
  · next h =>
    have hn : ¬ H.Crown v.x := mt v.crown.mpr h
    rw [v.pal_zero]
    simp [Cover.nearSet, hn]

private theorem local_signed (v : View s) (t : ℝ) :
    ∃ g : Palette → Signed, ∀ᶠ u : ℝ in 𝓝 t, ∀ b,
      signed (v.pipe u) b = g (s.letter v.x u (v.f.frame.side b)) := by
  refine ⟨fun p => ⟨v.mask p, v.mask (H.nearSet v.x (v.x+ray t) ∩ p)⟩, ?_⟩
  filter_upwards [(continuous_const.add continuous_ray).continuousAt.eventually
      (nearSet_stable (H := H) (dist_add_ray v.x t))] with u hu
  intro b
  refine (show ∀ k : Signed, ∀ x y, k.letter = x → k.near = y → k = ⟨x,y⟩ from by
    rintro _ _ _ rfl rfl; rfl) _ _ _ ?_ ?_
  · exact v.pal_injective ((v.pal_letter u b).trans (v.pal_mask _).symm)
  · apply v.pal_injective
    simp only [Pi.add_apply] at hu
    rw [signed_near, v.pal_mask, dir_coe, hu (dist_add_ray ..), Finset.inter_assoc]
    rw [← dir_coe u, Finset.inter_eq_right.mpr (s.letter_subset _ _ _)]

theorem regular_signed : RegularSigned s := by
  intro rev v j
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.f.frame.sgn (j.toNat : Ang) = k := by
    unfold Frame.sgn
    split
    · exact ⟨-(j.toNat : ℤ), by simp⟩
    · exact ⟨j.toNat, by simp⟩
  simp only [shift, hk]
  intro t
  obtain ⟨g, hg⟩ := local_signed v (t + k)
  have h : ∀ᶠ a : ℝ in 𝓝 t, ∀ b,
      signed (v.pipe ((a : Ang) + k)) (b ^^ (v.f.rev ^^ rev)) =
        g (s.letter v.x ((a : Ang) + k) (b ^^ rev)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hg] with a ha
    simp only [Pi.add_apply, id_eq, AddCircle.coe_add, coe_intCast] at ha
    intro b
    rw [ha, Frame.side, GI.rev_frame, show (b ^^ (v.f.rev ^^ rev) ^^ v.f.rev) = (b ^^ rev) by
      cases b <;> cases v.f.rev <;> cases rev <;> rfl]
  filter_upwards [eventually_ge_atTop ({v.x} : Finset ℂ)] with S hS
  filter_upwards [continuous_fst.continuousAt.eventually h,
    continuous_snd.continuousAt.eventually h] with z h1 h2
  intro _ _ hm
  rw [h1, h2, Bool.xor_self, show ((!rev) ^^ rev) = true from by cases rev <;> rfl,
      hm v.x (hS (Finset.mem_singleton_self _)) k]

omit [Sound] in
theorem reading_off (v : View s) {u : ℝ} {p} (h : H.Reading v.x u p) :
    ¬(v.pipe u).on := by
  intro ha
  have hn := Census.next_node ((v.pipe_on _).mp ha)
  rw [Cover.Node, dir_coe, h.eq] at hn
  have hc : H.Blocker v.x p := h.blocker (by omega)
  rw [hc.card] at hn
  exact (by decide : ¬3 ≤ (2:ℕ)) hn

private theorem pad_local (v : View s) (t : ℝ) (side : Bool) :
    ∀ᶠ u : ℝ in 𝓝 t, H.Reading v.x u (s.letter v.x t side) →
      pad (v.pipe u) (tone (v.pipe t) (side ^^ v.f.rev)) := by
  obtain ⟨g, hg⟩ := local_signed v t
  refine hg.mono fun u hu h => ?_
  have e (b) : signed (v.pipe u) b = signed (v.pipe t) (side ^^ v.f.rev) := by
    rw [hu, hg.self_of_nhds, s.letter_reading _ h, Frame.side, GI.rev_frame,
        show (side ^^ v.f.rev ^^ v.f.rev) = side from by cases side <;> cases v.f.rev <;> rfl]
  have lr : (v.pipe u).l = (v.pipe u).r :=
    congrArg Signed.letter ((e false).trans (e true).symm)
  have off := reading_off v h
  have hush := hush_tone _ (v.pipe_valid _) off lr
  simpa [pad, tone, e, off, lr] using hush.symm

private theorem padding_family {ι : Type} [Finite ι]
    (v : ι → View s) (k : ι → ℤ) (t : ℝ) (b : Bool) :
    ∃ᶠ e in 𝓝[>] (0 : ℝ), ∀ i,
      pad ((v i).pipe (nudge t b e + k i))
        (tone ((v i).pipe ((t : Ang) + k i)) (b ^^ (v i).f.rev)) := by
  classical
  cases nonempty_fintype ι
  let S := Finset.univ.image fun i => ((v i).x, k i)
  have hp (i : ι) :
      ∀ᶠ e : ℝ in 𝓝[>] 0, H.Reading (v i).x (t+k i+(if b then e else -e))
        (s.letter (v i).x ((t : Ang)+k i) b) →
          pad ((v i).pipe (nudge t b e + k i))
            (tone ((v i).pipe ((t : Ang) + k i)) (b ^^ (v i).f.rev)) := by
    have hc : Continuous (fun e : ℝ => t+k i+(if b then e else -e)) := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have ht := hc.continuousAt.tendsto (x := 0)
    simp at ht
    filter_upwards [(ht.mono_left nhdsWithin_le_nhds).eventually (pad_local (v i) (t+k i) b)]
      with e he
    rw [nudge, add_right_comm (t : Ang)]
    simpa only [AddCircle.coe_add, coe_intCast] using he
  refine ((s.sync t b S).and_eventually (eventually_all.mpr hp)).mono fun _ h i => ?_
  exact h.2 i (h.1 _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem geometry_padding : Padding s := by
  intro ι _ v a b
  have : Finite SlotId := Finite.of_surjective BitVec.ofFin (fun x => ⟨x.toFin, rfl⟩)
  induction a using QuotientAddGroup.induction_on with | _ t =>
  have h (i : ι) (j : SlotId) :
      ∃ k : ℤ, (v i).f.frame.sgn (j.toNat : Ang) = k := by
    unfold Frame.sgn
    split
    · exact ⟨-(j.toNat : ℤ), by simp⟩
    · exact ⟨j.toNat, by simp⟩
  choose k hk using h
  simp only [shift, hk]
  exact (padding_family (fun ij : ι × SlotId => v ij.1) (Function.uncurry k) t b).mono
    fun _ h i j => h (i,j)

end OAI.Geometry.PlaneColoring.Angular

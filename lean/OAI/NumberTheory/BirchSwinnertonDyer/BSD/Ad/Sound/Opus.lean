module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Drift

/-!
# Energy laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS CAT Note Set
open scoped Real

variable {e : Env} {A : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}
variable {x y : ι → Cloud e A}

variable {P Q B : Slot} [Live P] [Live Q] [Live B]

lemma batch_mix (t : ℝ) (x y : Cloud e A) :
    batch P (mix t x y) = mix t (batch P x) (batch P y) :=
  ten_mix ..



lemma Send.interpolate {X X' : Cell e A P} {Y Y' : Cell e A Q}
    {f} (h : Send X f Y) (h' : Send X' f Y') (t : ℝ) :
    Send (CAT.mix t X X') f (CAT.mix t Y Y') :=
  h.carry.interpolate h'.carry _

variable [Span e P] [Span e Q]

lemma cash_mix (X Y : Cell e A P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    cash (mix t X Y) = (1-t)*cash X + t*cash Y := by
  unfold cash
  rw [vol_mix ht]
  ring

lemma bill_convex (X X' : Cell e A P) (Y Y' : Cell e A Q)
    {f} (hf : e.Admits f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    bill (mix t X X') f (mix t Y Y') ≤ (1-t)*bill X f Y + t*bill X' f Y' := by
  have h : (mix t X X').extend f (mix t Y Y') ≤ mix t (X.extend f Y) (X'.extend f Y') :=
    (extend_le hf).mpr
      ⟨(((extend_le hf).mp le_rfl).1).interpolate (((extend_le hf).mp le_rfl).1) _,
        mix_mono _ (le_extend hf ..) (le_extend hf ..)⟩
  have k := cash_mono h
  rw [cash_mix _ _ ht] at k
  rw [bill_extend, bill_extend, bill_extend, cash_mix _ _ ht]
  linear_combination k


variable [Fintype ι] [Nonempty ι]

lemma pack_mix (t : ℝ) (x y : ι → Cloud e A) :
    pack P (fun i => mix t (x i) (y i)) = mix t (pack P x) (pack P y) := by
  symm
  refine Packed.eq ⟨fun i => ?_, fun i => ?_⟩
  · rw [batch_mix]
    exact (packed.has i).interpolate (packed.has i) _
  · rw [batch_mix]
    exact (packed.gives i).interpolate (packed.gives i) _

lemma audit_convex {f : Test ι P Q} (hf : e.Tame f) (x y x' y' : ι → Cloud e A)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    audit f (fun i => mix t (x i) (x' i)) (fun i => mix t (y i) (y' i)) ≤
      (1-t)*audit f x y + t*audit f x' y' := by
  rw [audit,pack_mix,pack_mix]
  exact bill_convex _ _ _ _ (admits hf) ht


lemma pack_positive {K : Set X} {u : (ℕ → K) → ι → Cloud e A}
    (hu : ∀ i, Positive (plot K) (fun z => u z i))
    {o : Cloud e A} (hl : ∀ z i, o ≤ u z i) :
    Positive (plot K) (fun z => pack P (u z)) := by
  let b i z := (batch P (u z i)).extend (air (plant i)) (batch _ o)
  have eq : joint b = fun z => pack P (u z) := by
    funext z
    rw [joint,Finset.sup'_apply]
    exact (packed_of_lower (hl z)).eq
  rw [← eq]
  refine joint_induction (r:=Positive (plot K)) (fun _ _ => Positive.sup) (fun i => ?_)
  exact ((Positive.const _).ten (hu i)).extend (.const _) (.const _)
    (fun _ => admits (cost_plant i).tame)

lemma audit_disk {f : Test ι P Q} (hf : e.Tame f)
    {u : ℂ → ι → Cloud e A} (hu : ∀ i, Silk W.disk (fun z => u z i))
    {o : Cloud e A} (hl : ∀ z ∈ W.disk, ∀ i, o ≤ u z i)
    {h : ℂ → ℝ} (hh : Glint W.disk h)
    (hb : ∀ z ∈ W.edge, audit f (u z) (u z) ≤ h z) :
    audit f (u 0) (u 0) ≤ h 0 := by
  let w := width e (tag ι * Q)
  let b z := (pack P (u z)).extend (air f) (pack Q (u z))
  let c z := ∑ i, width e Q * vol (u z i)

  have eq z : audit f (u z) (u z) ≤ h z ↔ vol (b z) ≤ w⁻¹ * (h z + c z) := by
    rw [audit,bill_extend,cash_pack, sub_le_iff_le_add, ← div_eq_inv_mul,
        le_div_iff₀' (show 0 < w from width_pos ..)]
    rfl
  have low z := hl _ (venue_disk.st_mem e z)
  have pos : Positive (plot W.disk) (fun z => b (st e z)) :=
    (pack_positive (fun i => (hu i).pos) low).extend
      (pack_positive (fun i => (hu i).pos) low) (.const _) (fun _ => admits hf)
  have gc : Glint W.disk c := Glint.sum _ (fun i _ => (hu i).glint.mul _)
  have gh := (hh.add gc).mul w⁻¹
  have hz := venue_disk.maximum pos gh.cont gh.harm
    (fun y hy => (eq _).mp (hb _ (venue_st_edge e y hy)))
    (fun _ => ⟨0, by simp [W.disk]⟩)
  rw [eq]
  simpa using hz


variable [CompactSpace X] [ConnectedSpace X] [GoodMetric X]
variable (score : Score)

include score

lemma energy_jensen {Y : Type} [MetricSpace Y] [Surface Y]
    [CompactSpace Y] [ConnectedSpace Y]
    {κ : Type} [Finite κ] [Nonempty κ] {G : Config Y κ}
    {xs : ι → κ → Cloud e A} {u : ι → Y → Cloud e A}
    (hu : ∀ i, Track G (xs i) (u i)) :
    SubOn (fun z => energy H (fun i => u i z)) G.free := by
  let := Fintype.ofFinite κ
  let o := base (fun i => base (xs i))
  have lo (z) (i) : o ≤ u i z :=
    (Track.const G o).mono (hu i)
      (fun j => (base_le (fun i => base (xs i)) i).trans (base_le _ j)) z
  rw [← G.interior_outside]
  refine subOn_disk isOpen_interior
    (((continuous_energy score H).comp (continuous_pi (fun i => (hu i).cont))).continuousOn)
      (fun d hd hin h hh hb => ?_)
  refine energy_le score (fun g hp L M =>
    audit_disk (u:=fun z i => u i (d z)) (mild_portable hp).ok
      (fun i => (hu i).silk.disk hd hin) (fun z _ => lo _) (.real hh)
      (fun z hz => ?_))
  exact (energy_upper score H _ g hp L M).trans (hb z hz)

lemma energy_convex (x y : ι → Cloud e A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    energy H (fun i => mix t (x i) (y i)) ≤
      (1-t) * energy H x + t * energy H y := by

  refine energy_le score (fun g hp L M => (audit_convex (mild_portable hp).ok
    x x y y ht).trans ?_)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (energy_upper score H x g hp L M) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (energy_upper score H y g hp L M) ht.1)

lemma energy_match (x : ι → Cloud e A) (y : ι → Cloud e B)
    (h : ∀ (g : Note.Graph ι), Mild g → ∀ (L M : Run e),
      spend g L M x = spend g L M y) :
    energy H x = energy H y :=
  le_antisymm
    (energy_le score (fun g hp L M => (h g (mild_portable hp) L M).trans_le
      (energy_upper score H y g hp ..)))
    (energy_le score (fun g hp L M => (h g (mild_portable hp) L M).symm.trans_le
      (energy_upper score H x g hp ..)))

lemma energy_ten (x : ι → Cloud e A) (z : Cloud e B) :
    energy H (fun i => (x i).ten z) = energy H x :=
  energy_match score _ _ (fun _ hg _ _ => audit_ten hg.ok z)

lemma energy_act (x : ι → Cloud e A) {p : BasisChange B A} (hp : e.Ready p) :
    energy H (act p ∘ x) = energy H x :=
  energy_match score _ _ (fun _ hg _ _ => audit_act hg.ok hp)


lemma energy_insert {κ : Type} [Finite κ] [Nonempty κ]
    (i : κ ↪ ι) (x : ι → Cloud e A) :
    energy (H.reindex i) (x ∘ i) ≤ energy H x := by
  let := Fintype.ofFinite κ
  refine energy_le score (fun g hp L M => ?_)
  obtain ⟨G,hG,he⟩ := hp.extend H i
  exact ((mild_portable hG).restrict i (fun a n b m => (he a n b m).symm)
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl)).trans
      (energy_upper score H x G hG L M)



/-- The analytic recipe. -/
def opus : KernelRecipe where
  j H x := 2*π * energy H x
  Flows := Track

variable (H)

lemma regular : ∃ C δ, opus.Regular H C δ := by
  obtain ⟨δ,hδ⟩ := exists_depth H
  obtain ⟨L,hL⟩ := stretch (score.slides H)
  obtain ⟨V,hV⟩ := vertical (score.slides H) hδ
  let k : ℝ := 2*π * Fintype.card ι
  obtain ⟨C,h⟩ := exists_gt
    (max (max (2*L) (2*π * rate ι δ V)) (max (k * (2*V)) k))
  simp only [max_lt_iff] at h
  obtain ⟨⟨cl,ce⟩,cv,ck⟩ := h
  have cp : 0 < C := (mul_pos (by norm_num) hL.pos).trans cl
  have pp := Real.two_pi_pos
  obtain ⟨i⟩ := ‹Nonempty ι›

  refine ⟨C,δ,cp,hδ.pos,hδ.room,?_,?_,?_⟩
  · intro e A _ x u hu o D hx s t
    have dp := dist_nonneg.trans (hx i)
    linear_combination hL.lip hu (diameter hx) s t + (D * dist s t) * cl.le
  · intro e A _ x y o D d hx hy h
    have dp := dist_nonneg.trans (hx i)
    have dh := dist_nonneg.trans (h i)
    change |2*π * energy H y - 2*π * energy H x| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos pp]
    linear_combination (2*π) * energy_lip score hV hx hy h + (D*d)*ce.le

  · rintro e A _ x y o D d u hu hx hy h t ⟨ht,htδ⟩
    rw [Track.frozen_eq hu score]
    change 2*π * energy H y - 2*π * energy H x ≤ _
    have dp := dist_nonneg.trans (hx i)
    have dh := dist_nonneg.trans (h i)
    have b := energy_diff score hV (diameter hx) (diameter hy) h ht htδ.le
    unfold k at cv ck
    linear_combination (2*π) * b + (d*D*t) * cv.le + (d^2/t) * ck.le


lemma works : opus.Works H where
  regular := regular H score
  nonneg x := mul_nonneg Real.two_pi_pos.le (energy_nonneg score H x)
  j_const o := by simp [opus, energy_const score]
  convex x y t ht := by
    simp only [opus]
    linear_combination (2*π) * energy_convex (H:=H) score x y ht
  j_ten x y := congrArg (2*π * ·) (energy_ten score x y)
  j_act h x := congrArg (2*π * ·) (energy_act score x h)
  insertion i x := mul_le_mul_of_nonneg_left (energy_insert score i x) Real.two_pi_pos.le
  const := Track.const H
  disk hu := Track.disk hu
  bound hu hv := Track.bound hu hv
  centered hu := Track.centered hu
  act hu := Track.act hu
  ten hu hv := Track.ten hu hv
  comparison G := by
    intro e A _ x u y v hu hv p q z hp hi hq hj
    rw [← H.interior_outside] at hi
    rw [← G.interior_outside] at hj
    exact (Track.silk hu).comp_dist (Track.silk hv) hp hq hi hj
  jensen _ _ _ _ _ _ hu := (energy_jensen score hu).mul Real.two_pi_pos.le
  maximum g p h hu hv hp hm := by
    rw [← H.interior_outside] at hm
    exact Silk.gate g p h (Track.silk hu) (Track.silk hv) hp hm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound

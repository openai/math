module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Screen.ScreenTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Approx

/-! Representing Reed tests by stamps. Restriction from all markers to a tuple. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Primed

open BSD Common.Hodge SharedCat P2 P3 Marker Jump Jets
open _root_.CategoryTheory CategoryTheory Limits
open scoped Classical

variable {p : Nat.Primes} {α ι : Type}

abbrev ArTest (p : Nat.Primes) := Test (Cp p) Marker

/-- Representation over the full marker type (also a stamp index type).
Though the notation `cost` then uses a finsum, we will only use the
resulting total charge, not a challenge on the whole tuple. -/
structure Encodes (s : Stamp p Marker) (T : ArTest p) : Prop where
  cost : s.cost ori = lapse p T.cost
  ball (μ) : discBall false (s.g.disc μ) = T.balls μ

private lemma disc_exists (B : Ball (Cp p)) :
    ∃ d : Disc p, discBall false d = B := by
  obtain ⟨⟨_|_, c, hc⟩, r, hr⟩ := B
  · exact ⟨Project.lowerDisc c hc r hr, rfl⟩
  · rcases lt_or_ge (valp p c) (↑r) with h|h
    · obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
      have h0 : 0 ≤ e := WithTop.coe_le_coe.mp (he.symm ▸ (valp_nonneg p).mpr hc)
      exact ⟨⟨true, c, r, e, hc, hr, by simp, fun _ =>
        ⟨h0, Or.inl ⟨he.symm, WithTop.coe_lt_coe.mp (he.trans_lt h)⟩⟩⟩, rfl⟩
    · exact ⟨⟨true, c, r, r, hc, hr, by simp, fun _ =>
        ⟨hr, Or.inr ⟨h, rfl⟩⟩⟩, rfl⟩

private lemma approx (d : Disc p) :
    ∃ c : Qbar, ∀ w : PhasePlace p, d.Near (w.read c) := by
  obtain ⟨c, hc⟩ := exists_approx_read (p := p) (continuous_const (y := d.c))
    (Real.exp_pos (-(lapse p (d.r + 1))))
  refine ⟨c, fun w => (WithTop.coe_lt_coe.mpr (lt_add_one d.r)).trans_le ?_⟩
  rw [val_lapse, ← dist_eq_norm, dist_comm]
  exact (hc w).le

lemma exists_stamp (T : ArTest p) :
    ∃ s : Stamp p Marker, Encodes s T ∧
      ∀ μ (w : PhasePlace p), (s.g.disc μ).Near (w.read (s.c μ)) := by
  choose d hd using fun μ => disc_exists (T.balls μ)
  choose c hc using fun μ => approx (d μ)
  let g : Jump.Gauss p Marker :=
    ⟨d, T.cost - ∑ᶠ μ, (ori μ).aperture * (d μ).e⟩
  have h : Set.Finite {μ | 0 < radius g μ} := T.finite.subset (by
    intro μ hm e
    have hz : (g.disc μ).r = 0 := congrArg Ball.depth ((hd μ).trans e)
    simp [radius, hz] at hm)
  refine ⟨⟨g, h.toFinset.toList, c, ⟨Finset.nodup_toList _, by simp⟩⟩,
    ⟨by simp [Stamp.cost, g], hd⟩, hc⟩

def stamp (T : ArTest p) := (exists_stamp T).choose

lemma encodes_stamp (T : ArTest p) : Encodes (stamp T) T :=
  (exists_stamp T).choose_spec.1

variable {s : Stamp p Marker} {T : ArTest p}

lemma Encodes.mem (h : Encodes s T) (μ) :
    μ ∈ s.l ↔ 0 < (T.balls μ).depth := by
  rw [s.queue.mem, radius, lapse, ← h.ball, mul_pos_iff_of_pos_right (log_pos p)]
  rfl

private lemma queue (h : Encodes s T)
    {a : ι → Marker} (ha : Function.Injective a) (ht : T.On a) :
    ∃ l, l.map a = s.l ∧ Queue (radius s.g ∘ a) l := by
  have hu : ∀ μ ∈ s.l, μ ∈ Set.range a := by
    intro μ hm
    apply ht
    intro e
    rw [h.mem, e] at hm
    exact lt_irrefl 0 hm
  obtain ⟨l, hl⟩ : ∃ l : List ι, l.map a = s.l :=
    @CanLift.prf _ _ _ _ (@List.canLift _ _ a _ ⟨fun _ h => h⟩) _ hu
  refine ⟨l, hl, ⟨List.Nodup.of_map a (hl.symm ▸ s.queue.nodup), fun i => ?_⟩⟩
  simp [← s.queue.mem, ← hl, ha.eq_iff]

variable {R : Realization} [R.World] (S : Screen R p)

omit [R.World] in
lemma near_stamp (T : ArTest p) : S.Near (stamp T) :=
  fun μ w _ => (exists_stamp T).choose_spec.2 μ w

private lemma restrict_stamp (h : Encodes s T) [Fintype ι]
    {a : ι → Marker} (ha : Function.Injective a) (ht : T.On a) (hn : S.Near s) :
    ∃ s' : Stamp p ι, Project.score id (ori ∘ a) s'.g = T ∧ S.Near s' ∧
      S.cut (ori ∘ a) s' = S.cut ori s := by
  obtain ⟨l,hl,hq⟩ := queue h ha ht
  let g : Jump.Gauss p ι := ⟨s.g.disc ∘ a, T.cost -
    ∑ i, (a i).ori.aperture * (s.g.disc (a i)).e⟩
  let t : Stamp p ι := ⟨g, l, s.c ∘ a, hq⟩
  have cost : t.g.price (ori ∘ a) = T.cost := by
    simp [t, g, Jump.Gauss.price]
  refine ⟨t, Project.score_eq (a := ori ∘ a) (κ := id) ha cost ht (fun i => h.ball (a i)),
    fun i => hn (a i), ?_⟩
  unfold Screen.cut
  rw [← hl, blend_map, h.cost, Stamp.cost_price, cost]
  rfl

def pitch (μ : Marker) := μ.ori.aperture

def tuning (R : Realization) [R.World] : Tuning :=
  ⟨scales R.factorial, scales_top _, scales_dvd _⟩

lemma size_stamp [Finite α] (s : α → Stamp p Marker) (T : α → ArTest p)
    (F : Finset (ArTest p)) (e : (F : Set _) = Set.range T)
    (h : ∀ i, Encodes (s i) (T i)) (hn : ∀ i, S.Near (s i)) (d : ℝ) :
    size (S.image d (⨅ i, S.cut ori (s i))) =
      (bill (tuning R) pitch (insert (.tail d) F) - bill (tuning R) pitch F) * S.wt := by
  obtain ⟨ι, _, a, ha, hc⟩ := cover_exists F
  have ht i : (T i).On a := hc _ (by simp [← Finset.mem_coe, e])
  choose t ht hn he using fun i => restrict_stamp S (h i) ha (ht i) (hn i)
  have ha' : Function.Injective (Project.marks id (ori ∘ a)) := ha
  simp_rw [← he]
  rw [S.size_cut (show Independent (ori ∘ a) from ha) d t hn,
    ← Project.limitMass_eq (tuning R) ha' (w := pitch) (fun _ => rfl)
      d (fun i => (t i).g) F (e.trans (congrArg Set.range (funext ht).symm))]
  rfl

lemma same_stamp {s t : Stamp p Marker}
    (hs : Encodes s T) (ht : Encodes t T) (hs' : S.Near s) (ht' : S.Near t) :
    S.cut ori s = S.cut ori t := by
  let both : Bool → Stamp p Marker | true => s | false => t
  have h : ∀ i, Encodes (both i) T
    | true => hs
    | false => ht
  have hn : ∀ i, S.Near (both i)
    | true => hs'
    | false => ht'
  have eq i : (⨅ i, S.cut ori (both i)) = S.cut ori (both i) := by
    refine S.run.eq_of_size (iInf_le _ i) fun d => ?_
    obtain ⟨d,rfl⟩ := Screen.lapse_onto p d
    refine (size_stamp S both (fun _ => T) {T} (by simp) h hn d).trans ?_
    have := size_stamp S (fun _ : Unit => both i) (fun _ => T) {T} (by simp)
      (fun _ => h i) (fun _ => hn i) d
    rw [iInf_const] at this
    exact this.symm
  exact (eq true).symm.trans (eq false)

def film (d) (T : ArTest p) := S.image d (S.cut ori (stamp T))

lemma film_tail (d t) : film S d (.tail t) = S.tail d t := by
  have h := encodes_stamp (p := p) (.tail t)
  have nil : (stamp (p := p) (.tail t)).l = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun μ hm => lt_irrefl 0 ((h.mem μ).mp hm)
  rw [film, Screen.cut, nil, blend_nil, h.cost]
  rfl

lemma through (d) (T : ArTest p) : S.tail d T.cost ≤ film S d T :=
  S.run.image_mono _ (S.tail_cut_le (encodes_stamp T).cost.le)

lemma size_film (d : ℝ) (F : Finset (ArTest p)) (h : ∀ T ∈ F, T.cost ≤ d⁺) :
    size (F.inf (film S d)) = (d⁺ - bill (tuning R) pitch F) * S.wt := by
  rcases le_total d 0 with hd|hd
  · rw [posPart_eq_zero.mpr hd] at h ⊢
    have hz : size (F.inf (film S d)) = 0 :=
      le_antisymm ((size_mono le_top).trans (by rw [size_top, S.len_V, posPart_eq_zero.mpr hd, zero_mul]))
        (size_nonneg _)
    rw [hz, ← bill_insert_free _ _ _ (T := .tail 0) le_rfl, bill_insert_tail _ _ h]
    simp
  rw [posPart_eq_self.mpr hd] at h
  rw [show F.inf (film S d) = ⨅ i : F, film S d i from by rw [iInf_subtype]; exact Finset.inf_eq_iInf ..]
  have e : (⨅ i : F, film S d i) =
      S.image d (⨅ i : F, S.cut ori (stamp i)) :=
    Eq.trans (iInf_congr fun i => show film S d i = S.image d (S.cut ori (stamp i)) from rfl)
      (S.run.image_iInf_of_le (fun i : F => S.cut ori (stamp i)) (fun i => S.tail_cut_le
        ((encodes_stamp i).cost.trans_le (lapse_mono p (h _ i.property))))).symm
  simp only [e, size_stamp S (fun i : F => stamp i) (fun i : F => i.val) F Subtype.range_val.symm
    (fun _ => encodes_stamp _) (fun _ => near_stamp S _) d, bill_insert_tail _ _ h]
  rfl

lemma jet_le_film (d : ℝ) (u : Ori) {a} {c : Cp p} (hc : ‖c‖ ≤ 1)
    (ha : ∀ w ∈ S.U, w.read a = c)
    (t : ℝ) {r : ℝ} (hr : 0 < r) :
    S.jet d u a t ≤ film S d (oneTest u.marker ⟨⟨u.rev,c,hc⟩,r,hr.le⟩ (r*t)) := by
  let B : Ball (Cp p) := ⟨⟨u.rev,c,hc⟩,r,hr.le⟩
  let T := oneTest u.marker B (r*t)
  let s := stamp T
  have h : Encodes s T := encodes_stamp T
  have hb : discBall false (s.g.disc u.marker) = B :=
    (h.ball u.marker).trans (_root_.ite_eq_left rfl)
  let b : Stamp p Marker :=
    { s with
      c := Function.update s.c u.marker a
      l := [u.marker]
      queue := ⟨by simp, fun μ => by
        rw [← s.queue.mem, h.mem]
        by_cases e : μ = u.marker <;> simp [e, T, B, oneTest, hr, Ball.unit]⟩ }
  have hbT : Encodes b T := ⟨h.cost, h.ball⟩
  have hn : S.Near b := by
    intro μ w hw
    by_cases e : μ = u.marker
    · have : (s.g.disc u.marker).c = c := congrArg (fun x => x.center.z) hb
      simp [b, e, Disc.Near, ha w hw, this]
    · simpa [b, e] using near_stamp S T μ w hw
  have hl : b.l = [u.marker] := rfl
  have hb' : b.c u.marker = a := by simp [b]
  have rad : radius b.g u.marker = lapse p r :=
    congrArg (fun x : Ball (Cp p) => lapse p x.depth) hb
  have hu : b.ori ori u.marker = u := by
    refine Ori.ext rfl ?_
    have := congrArg (fun x => x.center.rev) hb
    simpa [Stamp.ori, facing, Jump.Gauss.rev, ori, b, discBall, B] using this
  suffices S.van u a t ≤ S.cut ori s from S.run.image_mono _ this
  rw [same_stamp S h hbT (near_stamp S T) hn, Screen.cut, hbT.cost, hl,
    blend, hu, hb', rad, blend_nil]
  refine le_iInf fun v => ?_
  rcases le_total v t with h|h
  · exact le_sup_of_le_left (S.T.laurent_anti _ _ _ h)
  · apply le_sup_of_le_right
    rw [Run.tail_eq_top]; exact le_top
    apply sub_nonpos.mpr
    exact (lapse_mono p (mul_le_mul_of_nonneg_left h hr.le)).trans_eq (by unfold lapse; ring)

end Primed
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer

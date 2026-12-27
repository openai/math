module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Courier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note.RRScore

/-!
# Transport costs and assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note Set
open scoped Real

variable {e : Env} {A : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {S : Type} [Fintype S] [Nonempty S]
variable {H : Config X (S ⊕ S)} {D : X → ℕ} {δ : ℕ → S ⊕ S → ℂ}
variable {g : Note.Graph (S ⊕ S)}
variable {L M N : Run e}



/-- Track the postal adapter by a fixed-center grid, so its audit on
bounded data is charged to that grid. -/
lemma adapter_bound (hg : Mild g)
    {w : Wire S L M} {B err : ℕ → ℝ} {r : ℝ}
    (hB : e.Pays B 0) (he : e.Pays err (-(2*r)))
    (hw : ∀ᶠ n in e.u, Tracks g (N n) (w n) (B n) (err n))
    {z : S ⊕ S → Cloud e A}
    (hz : ∀ i, Around 0 r (z i)) :
    e.Tame (adapter w) ∧
    audit (adapter w) (z ∘ Sum.inl) (z ∘ Sum.inr) ≤ spend g N N z := by
  unfold Tracks at hw
  obtain ⟨b,h⟩ := eventually_select hw
  obtain ⟨a,h⟩ := eventually_select h
  let src (j : S) : Op N.slot L.slot := fun n => Matrix.of fun l m => a n j m l
  let tgt (i : S) : Op M.slot N.slot := fun n => Matrix.of (b n i)
  let p := probe Sum.inl Sum.inr src tgt (grid g N N)
  have hs j : e.Cost (src j) 0 :=
    cost_entries hB (h.mono fun _ hn l m => hn.2.1 j m l)
  have ht i : e.Cost (tgt i) 0 :=
    cost_entries hB (h.mono fun _ hn => hn.1 i)
  have hp : e.Tame p :=
    tame_probe _ _ (fun j => (hs j).tame) (fun i => (ht i).tame) hg.ok
  have err : e.Cost (adapter w - p) (-(2*r)) := by
    refine cost_entries he (h.mono ?_)
    rintro n hn ⟨i,k⟩ ⟨j,m⟩
    unfold p
    rw [Mat.sub_apply,Matrix.sub_apply,grid_probe]
    exact hn.2.2 i k j m
  refine ⟨by simpa using err.tame.add hp, ?_⟩
  rw [audit_edit (x:=z ∘ Sum.inl) (y:=z ∘ Sum.inr) hp err (fun i => (hz (.inl i)).2) (fun i => (hz (.inr i)).1)
    (by rw [shift_shift]; exact shift_mono (by linarith) le_rfl)]
  exact audit_probe _ _ hs ht hg.ok


lemma find_adapter (hg : Mild g) (hs : Service H g D)
    (hδ : Tendsto δ (e.u : Filter ℕ) (𝓝 0))
    (L M : Run e)
    {z : S ⊕ S → Cloud e A} {r : ℝ} (hz : ∀ i, Around 0 r (z i)) :
    ∃ w : Wire S L M, ∃ C : ℝ, ∃ N : Run e,
      (∀ᶠ n in e.u, Postal H D (δ n) (w n) C) ∧
      e.Tame (adapter w) ∧
      audit (adapter w) (z ∘ Sum.inl) (z ∘ Sum.inr) ≤ spend g N N z := by
  obtain ⟨α,ha,C,q,hq,hs⟩ := hs
  obtain ⟨W,hW⟩ := exists_gt (max (max 0 (C*(L.w+M.w))) (2*r/α))
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀' ha] at hW
  let N := atWidth e hW.1.1
  have en : N.w = W := atWidth_w ..
  have room : ∀ᶠ n in e.u, C * ((L n : ℝ)+M n) < N n := by
    have h := ((L.limit.add M.limit).const_mul C).eventually_lt N.limit (by rw [en]; exact hW.1.2)
    filter_upwards [h] with n hn
    rw [← mul_add,mul_left_comm] at hn
    exact (mul_lt_mul_iff_right₀ (e.pos n)).mp hn
  obtain ⟨w,hw⟩ := eventually_select (((hδ.eventually hs).and room).mono
    (fun _ hn => hn.1 _ _ _ hn.2))
  refine ⟨w,C,N,hw.mono (fun _ hn => hn.1),
    adapter_bound hg ?_ ?_ (hw.mono (fun _ hn => hn.2)) hz⟩
  · have h : e.Pays (fun n => Real.exp (q (δ n) * N n)) 0 := by
      apply pays_exp
      simpa [Function.comp_def,mul_left_comm (q _)] using (hq.comp hδ).mul N.limit
    simpa using (Place.Pays.const C).mul h (fun _ => (Real.exp_pos _).le)
  · apply ((Place.Pays.const C).mul (N.pays_growth (-α)) (fun _ => (Real.exp_pos _).le)).mono
    rw [zero_add,en,neg_mul]
    exact neg_le_neg hW.2.le


/-- Global boundary data in frames. -/
def manifest (f : S ⊕ S → Reindex A A) (x y : Cloud e A) (i : S ⊕ S) :=
  perm (f i) (Sum.elim (fun _ => x) (fun _ => y) i)

lemma around_perm {x : Cloud e A} {r : ℝ} (hx : Around 0 r x) (f : Reindex A A) :
    Around 0 r (perm f x) := by
  have h₁ := (act_le (.perm f)).mpr hx.1
  have h₂ := (act_le (.perm f)).mpr hx.2
  have h : act (.perm f) (0 : Cloud e A) = 0 := perm_zero _
  rw [act_shift (.perm f), h] at h₁ h₂
  exact ⟨h₁,h₂⟩

section
variable [CompactSpace X] [ConnectedSpace X] [GoodMetric X]
    {T : Op (M.slot*A) (L.slot*A)} {f : S ⊕ S → Reindex A A}
    (score : Score)
    (hd : (Function.support D).Finite)
    (hδ : Tendsto δ (e.u : Filter ℕ) (𝓝 0))
    (hr : ∀ᶠ n in e.u, Remits (L:=L n) (M:=M n) H D (δ n) (fun i => f i n) (T n))
    (hT : e.Admits T)

include score hd hδ hr hT

lemma post_bounded {x y : Cloud e A} {r : ℝ} (hx : Around 0 r x) (hy : Around 0 r y) :
    Nat.card S * bill (batch L.slot x) T (batch M.slot y) ≤ energy H (manifest f x y) := by
  have hz : ∀ i, Around 0 r (manifest f x y i) := by
    rintro (i|i)
    · exact around_perm hx _
    · exact around_perm hy _
  obtain ⟨g,hg,hs⟩ := score.post H D hd
  obtain ⟨_,_,_,hp,hw,ha⟩ := find_adapter (mild_portable hg) hs hδ L M hz
  exact (courier hT hr hw hp x y).trans (ha.trans (energy_upper score H _ g hg ..))

lemma post_cost (x y : Cloud e A) :
    Nat.card S * bill (batch L.slot x) T (batch M.slot y) ≤ energy H (manifest f x y) := by
  let a r := crop 0 r x
  let b r := crop 0 r y
  have ha : Tendsto a atTop (𝓝 x) := (near _ _).tendsto_crop
  have hb : Tendsto b atTop (𝓝 y) := (near _ _).tendsto_crop
  have hz : Tendsto (fun r => manifest f (a r) (b r)) atTop (𝓝 (manifest f x y)) := by
    apply tendsto_pi_nhds.mpr
    rintro (i|i)
    · exact ((isometry_perm (f _)).continuous.tendsto _).comp ha
    · exact ((isometry_perm (f _)).continuous.tendsto _).comp hb
  refine le_of_tendsto_of_tendsto
    ((tendsto_bill hT ((isometry_batch.continuous.tendsto _).comp ha)
      ((isometry_batch.continuous.tendsto _).comp hb)).const_mul _)
    (((continuous_energy score H).tendsto _).comp hz) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r h
  exact post_bounded score hd hδ hr hT (crop_bounds _ _ h) (crop_bounds _ _ h)

end


/-- Raw kernel exists. -/
theorem opus_kernel (score : Score) : Nonempty Kernel := by
  refine ⟨opus,?_,?_,twins score,?_⟩
  · intro X _ _ _ _ _ ι _ _ H
    let := Fintype.ofFinite ι
    exact works H score
  · intro e
    refine ⟨studio e,inferInstance,?_⟩
    intro X _ _ _ _ _ ι _ _ H A _ x
    let := Fintype.ofFinite ι
    exact track_exists score H x
  · intro X _ _ _ _ _ S _ _ H e A _ L M _ _ l m T f d δ x y hd hδ hr hT hl hL hm hM
    let := Fintype.ofFinite S
    let L' : Run e := .bySize L ((live_mode L).mp inferInstance) hl hL
    let M' : Run e := .bySize M ((live_mode M).mp inferInstance) hm hM
    have had : e.Admits T :=
      Env.admits (cell_peers (P:=L'.slot) (Q:=M'.slot)) hT
    have h := post_cost (L:=L') (M:=M') score hd hδ hr had x y
    rw [bill, show width e M'.slot = m from Run.bySize_w ..] at h
    simp only [mul_assoc (2*π),mul_assoc (Nat.card S : ℝ)]
    exact mul_le_mul_of_nonneg_left h Real.two_pi_pos.le

theorem opus_complete : Nonempty Kernel := opus_kernel Note.score

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Geo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau

/-!
# Drawing finite and hyper page fees

Singleton port prefixes, replacement intermediate model
(compare LAU and AV).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Filter

variable (d : Desk K) (I : Batch) {x : ℕ} {u v : HP I K} {k m : ℕ → ℕ}

lemma charge_eq_const (p : ℕ →₀ Pole K) : REC.charge I p = HD.const I (rect p) :=
  Prod.ext rfl (map_zero (Finsupp.mapRange.addMonoidHom (HS.const I))).symm

lemma draw_base : Draw (d.base I) (fun _ _ => rect d.v) := by
  rw [base, charge_eq_const]
  exact HD.draw_const _

lemma draw_head (x : ℕ) : Draw (d.head I x) (fun _ _ => mark x (d.header x)) :=
  (HP.draw_const _).mark x

lemma draw_start (x : ℕ) : Draw (d.start I x) (fun _ _ => rect (d.zero x)) := by
  rw [start_eq_charge, charge_eq_const]
  exact HD.draw_const _

section
variable {I} {f g : RowSeq I (Pole K)}

lemma draw_spool (hu : Draw u f) :
    Draw (d.spool u) (fun n i => d.outlay (f n i)) :=
  hu.width.tag _

lemma draw_spend (x : ℕ) (hu : Draw u f) :
    Draw (d.spend x u) (fun n i => mark x (d.outlay (f n i))) :=
  (d.draw_spool hu).mark x

lemma draw_leaf (x : ℕ) (hu : Draw u f) :
    Draw (d.leaf x u) (fun n i => rect (d.zero x - Finsupp.single x (f n i))) := by
  simp only [map_sub, rect_single]
  exact (d.draw_start I x).sub (hu.mark x)

lemma draw_Pad (x : ℕ) (hu : Draw u f) :
    Draw (d.Pad x u) (fun n i => rect (d.pad x (f n i))) := by
  simp only [pad, map_add, rect_single]
  exact (d.draw_start I x).add (d.draw_spend x hu)

lemma draw_Chamber (x : ℕ) (hu : Draw u f) (hv : Draw v g) :
    Draw (d.Chamber x u v) (fun n i => rect (d.chamber x (f n i) (g n i))) := by
  simp only [chamber, map_sub, rect_single]
  exact (d.draw_Pad x hv).sub (hu.mark x)

end

lemma leaf_const (x : ℕ) (p : Pole K) :
    d.leaf x (HP.const I p) = REC.charge I (d.zero x - Finsupp.single x p) := by
  rw [leaf, start_eq_charge, map_sub, REC.charge_single]

lemma Pad_const (x : ℕ) (p : Pole K) :
    d.Pad x (HP.const I p) = REC.charge I (d.pad x p) := by
  rw [charge_eq_const]
  exact ((d.draw_Pad x (HP.draw_const _)).eq (HD.draw_const _)).mpr
    (.of_forall fun _ _ => rfl)

lemma draw_stripe (hk : swift k) : Draw (d.stripe I k) (fun n _ => d.run (k n)) := by
  have h : QP' (fun n => days (k n)) := QP.pow (POL.qp hk.poly) 10
  exact (hrate_draw I h).stamp d.S

lemma draw_Page (x : ℕ) (hk : swift k) :
    Draw (d.Page I x k) (fun n _ => rect (d.page x (k n))) :=
  d.draw_Pad x (d.draw_stripe I hk)

lemma draw_bill (x : ℕ) (hk : swift k) :
    Draw (d.bill I x k) (fun n _ => rect (d.zero x - Finsupp.single x (d.run (k n)))) :=
  d.draw_leaf x (d.draw_stripe I hk)

lemma neat_stripe (hk : swift k) : d.Neat (d.stripe I k) :=
  ⟨(draw_zero.le (d.draw_stripe I hk)).mpr (.of_forall fun _ _ => (d.nice_run _).1),
    _, le_rfl⟩

lemma stripe_le (hk : swift k) (hm : swift m) (h : k ≤ᶠ[uf.f] m) :
    d.stripe I k ≤ d.stripe I m :=
  ((d.draw_stripe I hk).le (d.draw_stripe I hm)).mpr (h.mono fun _ h _ => d.run_mono h)

lemma Valid.flush_le_stripe {d : Desk K} (g : d.Valid) {t : ℝ} (x : ℕ) (hk : swift k)
    (h : ∀ᶠ n in uf.f, t ≤ days (k n)) :
    HP.const I (d.flush x t) ≤ d.stripe I k :=
  ((HP.draw_const _).le (d.draw_stripe I hk)).mpr (h.mono fun _ h _ => g.flush_le x h)

lemma Valid.tub_le_stripe {d : Desk K} (g : d.Valid) {t : ℝ} (x : ℕ) (hk : swift k)
    (h : ∀ᶠ n in uf.f, t ≤ days (k n)) :
    HP.const I (d.tub x t) ≤ d.stripe I k :=
  ((HP.draw_const _).le (d.draw_stripe I hk)).mpr (h.mono fun _ h _ => g.tub_le x h)

lemma Nice.le_stripe {d : Desk K} {p} (hp : d.Nice p) (hk : swift k)
    (h : Tendsto k uf.f atTop) : HP.const I p ≤ d.stripe I k :=
  ((HP.draw_const _).le (d.draw_stripe I hk)).mpr ((h.eventually hp.le_run).mono fun _ h _ => h)

private lemma leaf_uniform (x : ℕ) (S : Finset (Place ℚ)) (t : ℝ) :
    d.leaf x (HP.const I (banner S t - d.header x)) =
      d.base I - mark x (HP.stamp S (HB.const I t)) := by
  rw [leaf, start, head, map_sub, map_sub, HP.stamp_const]
  unfold banner
  rw [sub_sub_sub_cancel_right]

lemma leaf_flush (x : ℕ) (t : ℝ) :
    d.leaf x (HP.const I (d.flush x t)) =
      d.base I - mark x (HP.stamp (window d.S) (HB.const I t)) :=
  leaf_uniform ..

lemma leaf_tub (x : ℕ) (t : ℝ) :
    d.leaf x (HP.const I (d.tub x t)) =
      d.base I - mark x (HP.stamp d.S (HB.const I t)) :=
  leaf_uniform ..

namespace Valid

variable {d} (h : d.Valid) {A : Aura K} (e : A.b = d.b)
include h e

lemma tableau_base : A.Tableau (d.base I) (fun _ _ => rect d.v) :=
  ⟨rfl, by rw [Aura.hbar, e]; exact h.base_high I A.P, d.draw_base I⟩

lemma tableau_start (x : ℕ) : A.Tableau (d.start I x) (fun _ _ => rect (d.zero x)) :=
  ⟨start_rect .., by rw [Aura.hbar, e]; exact h.start_high I A.P x, d.draw_start I x⟩

section
variable {I} {f g : RowSeq I (Pole K)}

lemma tableau_Pad (x : ℕ) (hu : 0 ≤ u) (hf : Draw u f) :
    A.Tableau (d.Pad x u) (fun n i => rect (d.pad x (f n i))) :=
  ⟨Pad_rect .., by rw [Aura.hbar, e]; exact h.Pad_high A.P x hu, d.draw_Pad x hf⟩

lemma tableau_Chamber (x : ℕ) (hu : u ≤ v) (hf : Draw u f) (hg : Draw v g) :
    A.Tableau (d.Chamber x u v) (fun n i => rect (d.chamber x (f n i) (g n i))) :=
  ⟨Chamber_rect .., by rw [Aura.hbar, e]; exact h.Chamber_high A.P x hu,
    d.draw_Chamber x hf hg⟩

end

lemma tableau_Page (x : ℕ) (hk : swift k) :
    A.Tableau (d.Page I x k) (fun n _ => rect (d.page x (k n))) :=
  h.tableau_Pad e x (d.neat_stripe I hk).1 (d.draw_stripe I hk)

end Valid

variable {I} {f g : ℕ → Pole K}

/-- A stamp, uniform across each batch, represented by one neat hyperpole. -/
structure Cutout (u : HP I K) (f : ℕ → Pole K) : Prop where
  neat : d.Neat u
  draw : Draw u (fun n _ => f n)

variable (I) in
lemma cutout_stripe (hk : swift k) : d.Cutout (d.stripe I k) (fun n => d.run (k n)) :=
  ⟨d.neat_stripe I hk, d.draw_stripe I hk⟩

variable {d}

variable (I) in
lemma Nice.cutout {p : Pole K} (hp : d.Nice p) :
    d.Cutout (HP.const I p) (fun _ => p) :=
  ⟨hp.neat I, HP.draw_const _⟩

lemma Cutout.le (hu : d.Cutout u f) (hv : d.Cutout v g) :
    u ≤ v ↔ f ≤ᶠ[uf.f] g := by
  rw [hu.draw.le hv.draw]
  exact ⟨fun h => h.mono fun n k => k (I.first n), fun h => h.mono fun _ k _ => k⟩

lemma Cutout.nice (hu : d.Cutout u f) : ∀ᶠ n in uf.f, d.Nice (f n) := by
  obtain ⟨h,s,k⟩ := hu.neat
  filter_upwards [(draw_zero.le hu.draw).mp h,
    (hu.draw.le ((Studio.draw s).stamp d.S)).mp k] with n h k
  exact ⟨h (I.first n), _, k (I.first n)⟩

lemma Shared.cutout {e : Desk K} (s : d.Shared x e) (h : d.Cutout u f) : e.Cutout u f :=
  ⟨s.neat h.neat, h.draw⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

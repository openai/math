module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Arithmetic category limit: attainment and lifting of bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology

/-! ## Tail tests around a recovering cut

If the left piece has large negative tail put, can improve by shrinking.
If the right piece has large positive tail call, can improve by enlarging.
-/

section

variable {B : Arith} {X : B.C}

private def Value (S T : Subobject X) (a : ℝ) : ℝ :=
  subdeg T - subdeg S - a * dist (liftCut S) (liftCut T)

private lemma test_left (S : Subobject X) (a : ℝ) :
    ∃ T, H1 (S : B.C) a = Value S T a := by
  obtain ⟨W, hW⟩ := exists_subchi_eq (S : B.C) a
  refine ⟨W.push S.arrow, ?_⟩
  rw [H1, ← hW, ← subchi_push_of_mono S.arrow]
  have h : W.push S.arrow ≤ S :=
    (Subobject.push_mono _ le_top).trans_eq (Subobject.push_arrow_top _)
  rw [Value, dist_eq_size_sub (liftCut_mono h), size_liftCut, size_liftCut]
  unfold subchi chi subdeg
  ring

private lemma test_right (S : Subobject X) (a : ℝ) :
    ∃ T, H0 S.quot (-a) = Value S T a := by
  obtain ⟨W, hW⟩ := exists_subchi_eq S.quot (-a)
  refine ⟨W.pull S.proj, ?_⟩
  rw [← hW, eq_sub_of_add_eq' (subchi_pull_proj S W (-a)).symm]
  have h : S ≤ W.pull S.proj :=
    (Subobject.pull_proj_bot S).symm.trans_le (Subobject.pull_mono _ bot_le)
  rw [Value, dist_comm, dist_eq_size_sub (liftCut_mono h), size_liftCut, size_liftCut]
  unfold subchi chi subdeg
  ring

end

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}
  [CountablyIncomplete u] [∀ i, FrameCompat (A i)] (r : Receipt A u)
  (X : Fam A u) (S : ∀ i, Subobject (X.rep i))

/-- Recovery test on a family of integral subobjects. It implies rationality
of their limiting cut (by `le_cut`). -/
def Attains : Prop :=
  Tendsto (fun i => subdeg (S i)) u
    (𝓝 (cutDeg (r.cut X (fun i => liftCut (S i)))))

variable {r X S}

private lemma Attains.bound (h : r.Attains X S) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ∀ᶠ i in u, ∀ T, Value (S i) T a < ε := by
  by_contra hn
  let p (n : ℕ) (i : I) T := ε ≤ Value (S i) T n
  have hp (n : ℕ) : ∀ᶠ i in u, ∃ T, ∀ m ≤ n, p m i T := by
    have hb : ∀ᶠ i in u, ¬∀ T, Value (S i) T n < ε :=
      Ultrafilter.eventually_not.mpr fun k => hn ⟨_, k⟩
    filter_upwards [hb] with i hi
    push Not at hi
    obtain ⟨T, hT⟩ := hi
    exact ⟨T, fun m hm => hT.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) dist_nonneg) _)⟩
  obtain ⟨T, hT⟩ := CountablyIncomplete.realize u p hp
  let P := r.cut X (fun i => liftCut (S i))
  let Q := r.cut X (fun i => liftCut (T i))
  unfold Attains at h
  have hb (n : ℕ) : cutDeg P + n * dist P Q + ε ≤ cutDeg Q := by
    refine (r.le_cut X _ ((h.add ((r.tendsto_dist X _ _).const_mul _)).add_const _) ?_).2
    filter_upwards [hT n] with i hi
    refine ⟨rational_liftCut _, le_trans ?_ (subdeg_le_cutDeg _)⟩
    unfold p Value at hi
    linarith only [hi]
  have e : P = Q := by
    by_contra! ne
    obtain ⟨n, hn⟩ := exists_nat_gt ((cutDeg Q - cutDeg P) / dist P Q)
    linarith only [hb n, hε, (div_lt_iff₀ (dist_pos.mpr ne)).mp hn]
  rw [e, dist_self] at hb
  linarith only [hb 0, hε]

lemma Attains.left (h : r.Attains X S) :
    Tail u (fun i => H1 (S i : (A i).C)) := by
  intro ε hε
  obtain ⟨a, ha⟩ := h.bound hε
  refine ⟨a, ha.mono fun i hi => ?_⟩
  obtain ⟨T, e⟩ := test_left (S i) a
  exact e.trans_lt (hi T)

lemma Attains.right (h : r.Attains X S) :
    Tail u (fun i => H0 (S i).quot) := by
  intro ε hε
  obtain ⟨a, ha⟩ := h.bound hε
  refine ⟨-a, ha.mono fun i hi => ?_⟩
  obtain ⟨T, e⟩ := test_right (S i) a
  exact e.trans_lt (hi T)

/-! ## Representing the two pieces and their exact sequence -/

/-- A limiting SES realized by arrows between families, with given image. -/
def Presented (r : Receipt A u) (X : Fam A u) (s : Subobject (r.F.obj X)) : Prop :=
  ∃ (Y Z : Fam A u) (f : Y ⟶ X) (g : X ⟶ Z),
    IsSES (r.F.map f) (r.F.map g) ∧ imageSubobject (r.F.map f) = s

private lemma parts (r : Receipt A u) (hs : ∀ i, Saturated (S i))
    (hf : Tail u (fun i => H1 (S i : (A i).C)))
    (hg : Tail u (fun i => H0 (S i).quot)) :
    r.Attains X S ∧
    r.Realizes X S (sat (r.cut X fun i => liftCut (S i))) ∧
    r.Presented X (sat (r.cut X fun i => liftCut (S i))) := by
  obtain ⟨m, h⟩ := X.bound
  let Y : Fam A u := {
    rep := fun i => S i
    bundle := fun _ => inferInstance
    bound := ⟨m, h.mono fun i hi => (mass_le_of_mono (S i).arrow).trans hi⟩
    h0 := X.h0.of_le fun _ => .of_forall fun _ => H0_sub_le ..
    h1 := hf }
  let Z : Fam A u := {
    rep := fun i => (S i).quot
    bundle := fun i => (hs i).bundle
    bound := ⟨m, h.mono fun i hi => (mass_le_of_epi (S i).proj).trans hi⟩
    h0 := hg
    h1 := X.h1.of_le fun _ => .of_forall fun _ => H1_quot_le .. }
  let f : Y ⟶ X := ⟨fun i => (S i).arrow⟩
  let g : X ⟶ Z := ⟨fun i => (S i).proj⟩
  have e (i) : IsSES (f.rep i) (g.rep i) := IsSES.cokernel (S i).arrow
  have t := r.isSES_map f g (.of_forall e)
  have hf' (i) : imageSubobject (f.rep i) = S i :=
    (imageSubobject_mono (S i).arrow).trans (Subobject.mk_arrow _)
  have hr : r.Realizes X S (imageSubobject (r.F.map f)) :=
    ⟨Y, f, .of_forall fun i => ⟨(e i).mono, hf' i⟩, rfl⟩
  have hs' : Saturated (imageSubobject (r.F.map f)) := by
    rw [imker.mp t.toExactPair]
    exact saturated_kernel _
  have k : liftCut (imageSubobject (r.F.map f)) = r.cut X fun i => liftCut (S i) := by
    rw [liftCut_image, ← Subobject.push_top, ← cut_top r Y, ← pushCut, ← cut_pushCut]
    apply cut_congr
    exact .of_forall fun i => by rw [← hf' i, liftCut_image, pushCut, Subobject.push_top]
  unfold Attains
  rw [← k, hs'.cutDeg_liftCut, hs'.sat_liftCut]
  exact ⟨hr.tendsto_deg, hr, Y, Z, f, g, t, rfl⟩

/-- Attainment iff UI of prefix and quotient (the other tail bounds
are automatic). -/
lemma attains_iff (hs : ∀ i, Saturated (S i)) :
    r.Attains X S ↔ Tail u (fun i => H1 (S i : (A i).C)) ∧ Tail u (fun i => H0 (S i).quot) :=
  ⟨fun h => ⟨h.left, h.right⟩, fun h => (r.parts hs h.1 h.2).1⟩

lemma sat_represented (P : ∀ i, Cut (X.rep i)) (hp : ∀ᶠ i in u, Rational (P i))
    (ht : Tendsto (fun i => cutDeg (P i)) u (𝓝 (cutDeg (r.cut X P)))) :
    r.Realizes X (fun i => sat (P i)) (sat (r.cut X P)) ∧
    r.Presented X (sat (r.cut X P)) := by
  have e := r.cut_congr X (hp.mono fun i hi => hi.liftCut_sat)
  rw [← e] at ht ⊢
  have h : r.Attains X (fun i => sat (P i)) := ht
  exact (r.parts (fun _ => saturated_sat _) h.left h.right).2

lemma presented {s : Subobject (r.F.obj X)} (hs : Saturated s) :
    r.Presented X s := by
  obtain ⟨P, e, hp, ht⟩ := r.recover X _ (rational_liftCut s)
  rw [← e] at ht
  rw [← hs.sat_liftCut, ← e]
  exact (sat_represented P hp ht).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt

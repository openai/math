module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Turns

/-! Tameness by clearing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

variable [B.Central] {c a b : ℝ}

section
variable {X Y Z : (U.brew (fun _ => B)).N}

private lemma raw_tame {f : (E).W.Mat X Y} (h : Raw f) :
    Tame G.pod c (fun _ => f) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨0, le_rfl, fun i _ => t i, fun _ => G.pod.poly_const _,
    fun _ _ => by rw [(E).W.scalar_zero, Mor.seq_aid]⟩

private lemma lift_tame {f : Wave D I → (E).W.Mat X Y} (h : Seed.Lifts G f) :
    Tame G.pod c f := by
  obtain ⟨t,hp,eq⟩ := h.1
  exact ⟨0, le_rfl, t, hp, fun _ _ => by rw [(E).W.scalar_zero, Mor.seq_aid, eq]⟩

lemma seq_tame {f : Wave D I → (E).W.Mat X Y} {g : Wave D I → (E).W.Mat Y Z}
    (hf : Tame G.pod c f) (hg : Tame G.pod c g) :
    Tame G.pod c (fun w => f w ≫ₐ g w) := by
  obtain ⟨s,hs,l,hl,e⟩ := hf
  obtain ⟨t,ht,r,hr,e'⟩ := hg
  refine ⟨s+t, add_nonneg hs ht, fun i z => l i z ≫ₐ r i z,
    fun i => (hl i).seq (hr i), ?_⟩
  intro x hx
  rw [U.bmat_seq, e x hx, e' x hx, (E).W.scalar_add hs ht]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc ((E).W.scalar ..), (E).W.scalar_seq, Mor.seq_assoc]

private lemma clear_tame {f g : Wave D I → (E).W.Mat X Y} {r : ℝ}
    (hr : 0 ≤ r) (hf : Tame G.pod c f)
    (e : ∀ w, High w c → (E).W.scalar r X ≫ₐ g w = f w) :
    Tame G.pod c g := by
  obtain ⟨t,ht,l,hl,eq⟩ := hf
  refine ⟨r+t, add_nonneg hr ht, l, hl, ?_⟩
  intro x hx
  rw [eq x hx, ← e _ (high hx), (E).W.scalar_seq, Mor.seq_assoc, (E).W.scalar_add hr ht]

end
namespace Kit
variable (k : Kit S)

private lemma rise_tame {f g : Wave D I → (E).W.Mat (S.T a) (S.T b)}
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) {s : ℝ} (hs : s ≤ 0)
    (hf : Tame G.pod c f)
    (r : ∀ w, High w c → Raised (k.A c a) (k.A c b) s (f w) (g w)) :
    Tame G.pod c g := by
  have h := seq_tame (raw_tame (k.raw hc ha).2) (seq_tame hf (raw_tame (k.raw hc hb).1))
  have e := hs.trans (k.A c a).nonneg
  exact clear_tame (sub_nonneg.mpr e) h (fun w hw => (r w hw).paid e)

lemma cut_tame (hc : 0 < c) (hb : 0 < b) (ha : b ≤ a) :
    Tame G.pod c (fun w => k.cut c w a b) :=
  k.rise_tame hc (hb.trans_le ha) hb le_rfl (lift_tame (k.h.lifts_cut hb ha))
    (fun _ hw => k.rCut hw hb ha)

lemma cut_origin_tame (hc : 0 < c) (hb : 0 < b) (ha : b ≤ a) :
    Tame G.pod c (fun _ => k.cut c .origin a b) :=
  k.rise_tame hc (hb.trans_le ha) hb le_rfl (raw_tame (k.h.lifts_cut hb ha).2)
    (fun _ _ => k.rCut (.origin hc) hb ha)

lemma incl_tame (hc : 0 < c) (hb : 0 < b) (ha : b ≤ a) :
    Tame G.pod c (fun _ => k.incl c b a) :=
  k.rise_tame hc hb (hb.trans_le ha) le_rfl (raw_tame (k.h.lifts_incl hb ha))
    (fun _ _ => k.rIncl hc hb ha)

lemma proj_tame (hc : 0 < c) (ha : 0 < a) (n : ℕ) (g) (hg : g ∈ D.patch n) :
    Tame G.pod c (fun w => k.proj c w a n g) :=
  seq_tame (raw_tame (k.raw hc ha).2) (lift_tame (k.h.lifts_proj ha n g hg))

lemma ins_tame (hc : 0 < c) (hb : 0 < b) (ha : b < a) :
    Tame G.pod c (fun w => k.ins c w b a) :=
  k.rise_tame hc hb (hb.trans ha)
    (neg_nonpos.mpr (mul_nonneg hc.le (sub_nonneg.mpr ha.le))) (lift_tame (k.h.lifts_ins hb ha))
    (fun _ hw => k.rIns hw hb ha)

lemma rad_tame (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    Tame G.pod c (fun w => k.rad c w s a) :=
  k.rise_tame hc ha ha (neg_nonpos.mpr (mul_nonneg hc.le hs)) (lift_tame (k.h.lifts_rad hs ha))
    (fun _ hw => k.rRad hw hs ha)

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

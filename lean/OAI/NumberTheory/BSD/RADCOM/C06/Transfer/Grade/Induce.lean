module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Row
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Defs
public import OAI.NumberTheory.BSD.RADCOM.RatReal
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Density

/-!
# Inducing fans across short exact rows

A shared routine for generic slots and reductions. In both cases
there is an a priori lower bound on length of single-packet kernels
on the left (generic: projectors plus walls; reductions:
specialization). This implies fan stability of the subobject, hence
fans on both sides via graded cuts. In reductions we can then
identify graded cuts with proposed ones via length.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
open Sheet Ob Arr Cut

namespace Row

open Set
variable {C : Sheet} {Λ : Type*} (r : Row C)
  {a : ℝ} {L M R : Λ → ℝ → C.Cut}

structure Induced (a : ℝ) (X Y Z : Λ → ℝ → C.Cut) : Prop where
  stable : FanStable ⊥ r.M.full a Y r.i.im
  gr (g b) : r.Gr (X g b) (Y g b) (Z g b)
  left : IsFan ⊥ r.L.full a X
  right : IsFan ⊥ r.R.full a Z

theorem induce_of_stable (fan : IsFan ⊥ r.M.full a M)
    (hs : FanStable ⊥ r.M.full a M r.i.im)
    (gr : ∀ g b, r.Gr (L g b) (M g b) (R g b)) :
    r.Induced a L M R where
  stable := hs
  gr := gr
  left := fan.comap_mono r.ion r.seq.mono hs fun g b => (gr g b).left
  right := fan.map_epi r.pon r.seq.epi (r.seq.eq ▸ hs) fun g b => (gr g b).right

theorem stable (fan : IsFan ⊥ r.M.full a M)
    (q : C.Charge) (qm : IsStrictOn ⊥ r.M.full q)
    (bd : ∀ g t, t ∈ Ioo 0 a → RatReal t →
      q r.L.full * (1 - t/a) ≤ q (r.i.comap (M g t))) :
    FanStable ⊥ r.M.full a M r.i.im := by
  apply fan.stable_of_inf_rat qm ⟨bot_le, by wt⟩
  intro g t ht rt
  have e : q r.i.im = q r.L.full := by
    rw [← r.isrc]
    exact q.arr_mono r.seq.mono
  rw [q.zero, sub_zero, sub_zero, e, ← q.comap_mono_arr r.seq.mono]
  exact bd g t ht rt

theorem induce (fan : IsFan ⊥ r.M.full a M)
    (gr : ∀ g b, r.Gr (L g b) (M g b) (R g b))
    (q : C.Charge) (qm : IsStrictOn ⊥ r.M.full q)
    (bd : ∀ g t, t ∈ Ioo 0 a → RatReal t →
      q r.L.full * (1 - t/a) ≤ q (L g t)) :
    r.Induced a L M R :=
  r.induce_of_stable fan
    (r.stable fan q qm fun g t ht rt => (gr g t).left.symm ▸ bd g t ht rt) gr

variable [Infinite Λ]

theorem packet_charge {X : C.Ob} (fan : IsFan ⊥ X.full a M)
    (q : C.Charge) (qx : IsStrictOn ⊥ X.full q) (g : Λ) (b : ℝ) :
    q (M g b) = q X.full * (1 - min (max b 0) a / a) := by
  have h := fan.rank_clip qx.toIsValOn g b
  rw [q.zero, sub_zero] at h
  rw [mul_sub, mul_one]
  rw [← h, sub_sub_cancel]

theorem induce_of_lengths (fan : IsFan ⊥ r.M.full a M)
    (left : ∀ g b, L g b ≤ r.i.comap (M g b))
    (right : ∀ g b, r.p.map (M g b) ≤ R g b)
    (le : ∀ g b, R g b ≤ r.R.full)
    (q : C.Charge) (qm : IsStrictOn ⊥ r.M.full q)
    (ql : IsStrictOn ⊥ r.L.full q) (qr : IsStrictOn ⊥ r.R.full q)
    (lenL : ∀ g b, q (L g b) = q r.L.full * (1 - min (max b 0) a / a))
    (lenR : ∀ g b, q (R g b) = q r.R.full * (1 - min (max b 0) a / a)) :
    r.Induced a L M R := by
  have lmem g b : (L g b) ∈ Icc ⊥ r.L.full :=
    ⟨bot_le, (left g b).trans (by wt)⟩
  have lmem' g b : r.i.comap (M g b) ∈ Icc ⊥ r.L.full := ⟨bot_le, by wt⟩
  have hs : FanStable ⊥ r.M.full a M r.i.im := by
    apply r.stable fan q qm
    intro g t ht _
    refine le_trans ?_ (ql.mono (lmem g t) (lmem' g t) (left g t))
    rw [lenL, max_eq_left ht.1.le, min_eq_left ht.2.le]
  have gl : IsFan ⊥ r.L.full a (fun g b => r.i.comap (M g b)) :=
    fan.comap_mono r.ion r.seq.mono hs fun _ _ => rfl
  have gr : IsFan ⊥ r.R.full a (fun g b => r.p.map (M g b)) :=
    fan.map_epi r.pon r.seq.epi (r.seq.eq ▸ hs) fun _ _ => rfl
  apply r.induce_of_stable fan hs
  intro g b
  refine ⟨fan.le_hi g b, ?_, ?_⟩
  · exact (ql.eq_of_le (lmem g b) (lmem' g b) (left g b)
      (((packet_charge gl q ql g b).trans (lenL g b).symm).le)).symm
  · exact qr.eq_of_le (gr.mem g b) ⟨bot_le, le g b⟩ (right g b)
      (((lenR g b).trans (packet_charge gr q qr g b).symm).le)

variable {r} {s : Row C} {x y z : C.Arr}

theorem Induced.inf (k : r.Induced a L M R) (v : s.Vert r x y z)
    {g : Λ} {t : ℝ} (h0 : 0 ≤ t) (ha : t ≤ a)
    (h : M g (a - t) ⊓ y.im = ⊥)
    (q : C.Charge) (ql : IsStrictOn ⊥ r.L.full q)
    (len : q x.im = q r.L.full * (1 - t / a)) :
    L g (a - t) ⊓ x.im = ⊥ ∧ R g (a - t) ⊓ z.im = ⊥ := by
  apply v.inf (k.gr g _) h q (ql.strict.mono (fun _ h => ⟨bot_le,h⟩))
  rw [len, packet_charge k.left q ql,
    max_eq_left (sub_nonneg.mpr ha), min_eq_left (sub_le_self _ h0),
    sub_div, div_self k.left.pos.ne',
    sub_sub_cancel, ← mul_add, add_sub_cancel, mul_one]

omit [Infinite Λ] in
/-- Lower bound on the projector image from wall disjointness with its kernel. -/
theorem length_le_proj {X : C.Ob} {p : C.Arr} {U V : C.Cut}
    (hp : p.ProjOn X U)
    (hv : V ≤ X.full) (h : p.ker ⊓ V = ⊥)
    (q : C.Charge) (qx : IsStrictOn ⊥ X.full q) :
    q V ≤ q U := by
  rw [← hp.im, ← q.map p (hp.src.symm ▸ hv), inf_comm, h, q.zero, add_zero]
  exact qx.mono ⟨bot_le, by wt⟩ ⟨bot_le, by wt⟩ (map_le_im ..)

omit [Infinite Λ] in
theorem induce_fam {ι : Type*} {I : Set ι} {a : ι → ℝ}
    {L M R : ι → Λ → ℝ → C.Cut}
    (fan : IsFanFam ⊥ r.M.full I a M)
    (h : ∀ i ∈ I, r.Induced (a i) (L i) (M i) (R i)) :
    IsFanFam ⊥ r.L.full I a L ∧ IsFanFam ⊥ r.R.full I a R := by
  have hs : FamStable ⊥ r.M.full I a M r.i.im :=
    ⟨⟨bot_le, by wt⟩, fun hi => (h _ hi).stable⟩
  exact ⟨fan.comap_mono r.ion r.seq.mono hs
      (fun i hi g b => ((h i hi).gr g b).left),
    fan.map_epi r.pon r.seq.epi (r.seq.eq ▸ hs)
      (fun i hi g b => ((h i hi).gr g b).right)⟩

theorem Induced.gr_sup (k : r.Induced a L M R) (fan : IsFan ⊥ r.M.full a M)
    {X Y Z : C.Cut} (h : r.Gr X Y Z) (stable : FanStable ⊥ r.M.full a M Y)
    (g : Λ) (b : ℝ) :
    r.Gr (X ⊔ L g b) (Y ⊔ M g b) (Z ⊔ R g b) where
  le := sup_le h.le (fan.le_hi ..)
  left := by
    have f : FanMap _ _ r.i a L M :=
      ⟨r.ion, k.left, fan, fun g b => (k.gr g b).map_i⟩
    rw [f.comap_sup stable, h.left]
  right := by rw [map_sup, h.right, (k.gr g b).right]

end Row
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading

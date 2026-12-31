module

public import OAI.NumberTheory.Langlands.AG.Tangent.Dynamics

/-!
# Orbits under measured changes of extension
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}


variable {M : Span G} {N : Span H}

namespace Vec

/-- Change an extension along any measured line. -/
def Flip (M : Span G) (V W : Vec G) : Prop :=
  ∃ (L : ELine G) (A : Vec G) (b c : Bool), wt L ∈ M ∧
    Seq b (ofLine L) A V ∧ Seq c (ofLine L) A W

abbrev Path (M : Span G) := Relation.ReflTransGen (Flip M)

namespace Path

variable {V W : Vec G}

lemma symm (h : Path M V W) : Path M W V := by
  induction h with
  | refl => exact .refl
  | tail _ hf ih =>
    obtain ⟨_,_,_,_,h,p,q⟩ := hf
    exact ih.head ⟨_,_,_,_,h,q,p⟩

lemma dual (h : Path M V W) : Path M V.dual W.dual := by
  induction h with
  | refl => exact .refl
  | tail _ hf ih =>
    obtain ⟨L,_,_,_,h,p,q⟩ := hf
    exact ih.tail ⟨L.dual,_,_,_,by simpa using M.neg_mem h,p.dual,q.dual⟩

lemma pull (h : Path M V W) (i : Test M N) : Path N (V.pull i.g) (W.pull i.g) := by
  induction h with
  | refl => exact .refl
  | tail _ hf ih =>
    obtain ⟨_,_,_,_,h,p,q⟩ := hf
    exact ih.tail ⟨_,_,_,_,i.measured h,p.pull i.g,q.pull i.g⟩

variable (d : Dynamics k)

lemma of_line {L A : Vec G} {b c} (hr : L.rank = 1) (hm : d.det L ∈ M)
    (p : Seq b L A V) (q : Seq c L A W) : Path M V W := by
  obtain ⟨L,rfl⟩ := exists_line _ hr
  rw [d.det_line] at hm
  exact .single ⟨_,_,_,_,hm,p,q⟩

lemma det (h : Path M V W) : d.det V = d.det W := by
  induction h with
  | refl => rfl
  | tail _ hf ih =>
    obtain ⟨_,_,_,_,_,p,q⟩ := hf
    rw [ih, ← d.det_seq p, d.det_seq q]

lemma fr (h : Path M V W) : Path M (d.fr V) (d.fr W) := by
  induction h with
  | refl => exact .refl
  | tail _ hf ih =>
    obtain ⟨L,_,_,_,h,p,q⟩ := hf
    rw [← d.det_line] at h
    exact ih.trans (of_line d (by simp [d.rank_fr]) (d.mem_fr h) (d.fr_seq p) (d.fr_seq q))

lemma route (h : Path M V W) (hv : d.det V ∈ M) (hw : d.det W ∈ M) :
    (d.state M).Route ⟨V,hv⟩ ⟨W,hw⟩ := by
  induction h with
  | refl => exact .refl
  | tail h hf ih =>
    obtain ⟨_,_,b,c,hl,p,q⟩ := hf
    rw [← d.det_line] at hl
    exact (ih (by rwa [← det d h])).tail ⟨b,c,⟨_,hl⟩,⟨_,d.mem_right q hl hw⟩,rfl,p,q⟩

end Path
end Vec

namespace Dynamics

variable (d : Dynamics k)

@[simp] lemma det_fr_iter (n : ℕ) (V : Vec G) : d.det (d.fr^[n] V) = d.q ^ n • d.det V := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', d.det_fr, ih, pow_succ', mul_smul]

lemma fr_iter_dual (n : ℕ) (V : Vec G) : d.fr^[n] V.dual = (d.fr^[n] V).dual := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, d.fr_dual, Function.iterate_succ_apply']

lemma fr_iter_pull {f : Y ⟶ X} (g : GD.Map H G f) (n : ℕ) (V : Vec G) :
    d.fr^[n] (V.pull g) = (d.fr^[n] V).pull g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, d.fr_pull, Function.iterate_succ_apply']

def iterate {n : ℕ} (hn : 0 < n) : Dynamics k where
  det := d.det
  det_line := d.det_line
  det_seq := d.det_seq
  det_pull := d.det_pull
  q := d.q ^ n
  lt_q := one_lt_pow₀ d.lt_q hn.ne'
  fr := d.fr^[n]
  rank_fr V := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', d.rank_fr, ih]
  det_fr := d.det_fr_iter n
  fr_dual := d.fr_iter_dual n
  fr_pull g V := d.fr_iter_pull g n V
  fr_seq h := by
    clear hn
    induction n with
    | zero => exact h
    | succ n ih => simp only [Function.iterate_succ_apply']; exact d.fr_seq ih

def Cyclic (M : Span G) (V : Vec G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Vec.Path M V (d.fr^[n] V)

namespace Cyclic

variable {d : Dynamics k} {V : Vec G}

lemma dual (h : d.Cyclic M V) : d.Cyclic M V.dual := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn,by rw [d.fr_iter_dual]; exact h.dual⟩

lemma pull (h : d.Cyclic M V) (i : Test M N) : d.Cyclic N (V.pull i.g) := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn,by rw [d.fr_iter_pull]; exact h.pull i⟩

lemma path (h : d.Cyclic M V) {W} (p : Vec.Path M V W) : d.Cyclic M W := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn,p.symm.trans (h.trans (p.fr (d.iterate hn)))⟩

lemma det (h : d.Cyclic M V) : d.det V = 0 := by
  obtain ⟨n,hn,h⟩ := h
  have e := h.det d
  rw [d.det_fr_iter, ← Nat.cast_smul_eq_nsmul ℝ] at e
  have ht : 1 < ((d.q ^ n : ℕ) : ℝ) := by exact_mod_cast one_lt_pow₀ d.lt_q hn.ne'
  exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← e, sub_self])).resolve_left
    (sub_ne_zero.mpr ht.ne')

end Cyclic
end Dynamics

/-- Partial exposure of roots, admitting repeated removal of measured
sub- or quotient-lines. -/
inductive Expose (M : Span G) : Vec G → Multiset (Charge M) → Prop where
  | nil (V) : Expose M V 0
  | cons {b V T F} (L : ELine G) (hL : wt L ∈ M) :
      Vec.Seq b (.ofLine L) T V → Expose M T F →
      Expose M V (line L hL ::ₘ F)

variable {V T : Vec G} {F : Multiset (Charge M)}

lemma Expose.peel (h : Expose M V F) (d : Dynamics k) (hv : d.det V ∈ M) :
    (d.state M).Peel ⟨V,hv⟩ F := by
  induction h with
  | nil => exact .nil _
  | @cons b V T F L hL h _ ih =>
    have hl : d.det (.ofLine L) ∈ M := by rwa [d.det_line]
    rw [← d.charge_line L hL hl]
    exact State.Peel.cons (X := d.state M) (b := b) (V := ⟨V,hv⟩) (L := ⟨_,hl⟩)
      (Q := ⟨_,d.mem_right h hl hv⟩) rfl h (ih _)

namespace Dynamics.Cyclic

variable {d : Dynamics k}

theorem relation (h : d.Cyclic M V) (he : Expose M V F)
    (n : ℕ) (hn : V.rank < n + F.card) : ch n F = 0 := by
  have hv : d.det V ∈ M := by rw [h.det]; exact M.zero_mem
  obtain ⟨j,hj,h⟩ := h
  let e := d.iterate hj
  exact e.relations M n (h.route e hv (e.mem_fr hv)) (he.peel e hv) hn

lemma pow (h : d.Cyclic M V) (L : ELine G) (hL : wt L ∈ M)
    {b} (hs : Vec.Seq b (.ofLine L) T V) :
    line L hL ^ V.rank = 0 := by
  have he : Expose M V {line L hL} := .cons L hL hs (.nil _)
  rw [← ch_singleton]
  exact h.relation he _ (by simp)

lemma pair (h : d.Cyclic M V) (L K : ELine G) (hL : wt L ∈ M) (hK : wt K ∈ M)
    {b c U} (hs : Vec.Seq b (.ofLine L) T V) (ht : Vec.Seq c (.ofLine K) U T) :
    ch (V.rank - 1) (line L hL ::ₘ {line K hK}) = 0 :=
  h.relation (.cons L hL hs (.cons K hK ht (.nil _))) _ (by simp; omega)

end Dynamics.Cyclic

end OAI.NumberTheory.Langlands.AG.Tangent

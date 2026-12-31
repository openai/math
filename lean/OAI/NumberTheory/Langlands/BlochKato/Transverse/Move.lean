module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Tame
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Splice
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Cap

/-!
# Moves

A change between comparable tame models. It admits a cap, and may
be split into smaller moves each capped by a single slot.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Section Fam Model

section General

variable {D : DivSys} {F : Fam D}

/-- A change bounded by scalar enlargement. -/
structure Step (d : D) (M N : F.Model) : Prop where
  nonneg : 0 ≤ d
  le : M ≤ N
  bound : N ≤ twist d M

namespace Step

variable {M N : F.Model} {d e : D}

lemma mono (h : Step d M N) (he : d ≤ e) : Step e M N :=
  ⟨h.nonneg.trans he, h.le, h.bound.trans (twist_mono he _)⟩

lemma scalar (hd : 0 ≤ d) (M : F.Model) : Step d M (twist d M) :=
  ⟨hd,twist_ge hd M,le_rfl⟩

lemma near (h : Step d M N) : Near d M N :=
  ⟨.of_le h.le,1,zero_le_one,by rw [one_smul]; exact h.bound⟩

lemma first {P} (h : Step d M N) (hp : M ≤ P) (hq : P ≤ N) : Step d M P :=
  ⟨h.nonneg,hp,hq.trans h.bound⟩

lemma last {P} (h : Step d M N) (hp : M ≤ P) (hq : P ≤ N) : Step d P N :=
  ⟨h.nonneg,hq,h.bound.trans ((twist d).monotone hp)⟩

lemma rest (h : Step d M N) : Step d N (twist d M) :=
  (scalar h.nonneg M).last h.le h.bound

lemma split (h : Step (d+e) M N) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Step d M (N ⊓ twist d M) ∧ Step e (N ⊓ twist d M) N := by
  refine ⟨⟨hd,le_inf h.le (twist_ge hd M),inf_le_right⟩,he,inf_le_left,?_⟩
  rw [OrderIso.map_inf, ← twist_add, add_comm]
  exact le_inf (twist_ge he N) h.bound

lemma inf (h : Step d M N) (h' : Step e M N) : Step (d ⊓ e) M N := by
  refine ⟨le_inf h.nonneg h'.nonneg,h.le,?_⟩
  rw [twist_inf]; exact le_inf h.bound h'.bound

end Step
end General

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {M N P : F.Model} {d e : B.D}

structure Move (M N : F.Model) : Prop where
  left : M.Tame
  right : N.Tame
  le : M ≤ N

structure Hop (d : B.D) (M N : F.Model) : Prop extends Move M N, Step d M N where
  compact : (B.age d).Compact

lemma Move.trans (h : Move M P) (k : Move P N) : Move M N :=
  ⟨h.left,k.right,h.le.trans k.le⟩

lemma Move.hop (h : Move M N) : ∃ d, Hop d M N := by
  obtain ⟨d,hd,hc,-,b⟩ := h.left.box.bound h.right.box
  exact ⟨d,⟨h,hd,b,hc⟩⟩

namespace Hop

lemma cap (h : Hop d M N) : Cap d := ⟨h.nonneg,h.compact⟩

lemma make (s : Step d M N) (c : Cap d) (hm : M.Tame) (hn : N.Tame) :
    Hop d M N := ⟨⟨hm,hn,s.le⟩,s.nonneg,s.bound,c.compact⟩

variable (a : F.AdmFacts)
include a

lemma scalar (hd : Cap d) (hm : M.Tame) : Hop d M (twist d M) :=
  make (.scalar hd.nonneg M) hd hm (hm.twist a hd.compact)

lemma rest (h : Hop d M N) : Hop d N (twist d M) :=
  make h.toStep.rest h.cap h.right (h.left.twist a h.compact)

lemma split (h : Hop (d+e) M N) (hd : Cap d) (he : Cap e) :
    ∃ P, Hop d M P ∧ Hop e P N := by
  obtain ⟨hx,hy⟩ := h.toStep.split hd.nonneg he.nonneg
  have k := h.right.inf a (h.left.twist a hd.compact)
  exact ⟨_,make hx hd h.left k, make hy he k h.right⟩

end Hop

variable {f : Age G}

lemma rel_pos (h : Step (B.rel f) M N) : 0 ≤ f := by simpa using B.age.nonneg h.nonneg

lemma lane_pos {i p t} (h : Step (B.lane i p t) M N) : 0 ≤ t := by
  simpa using (B.strip i p).nonneg h.nonneg

/-- Replace an arbitrary relative bound by a compact one. -/
lemma Move.rel (h : Move M N) (hf : 0 ≤ f) (k : Near (B.rel f) M N) :
    ∃ g, Hop (B.rel g) M N := by
  obtain ⟨d,hd⟩ := h.hop
  obtain ⟨t,ht,b⟩ := k.2
  rw [← map_smul] at b
  have s := hd.toStep.inf ⟨B.rel.nonneg (smul_nonneg ht hf),h.le,b⟩
  have k := Hop.make s (hd.cap.of_le s.nonneg inf_le_left) h.left h.right
  rw [B.rel_inf hd.nonneg (smul_nonneg ht hf)] at k
  exact ⟨_,k⟩

lemma Move.pieces (h : Move M N) (a : F.AdmFacts) (Q : F.Model → F.Model → Prop)
    {δ : ℝ} (hδ : 0 < δ)
    (ax : ∀ i p t X Y, Hop (B.lane i p t) X Y → Q X Y)
    (rel : ∀ c f X Y, Hop (B.rel f) X Y → f.InPitch (Set.Ioc c (c+δ)) → Q X Y)
    (add : ∀ X Y Z, Move X Y → Move Y Z → Q X Y → Q Y Z → Q X Z) : Q M N := by
  obtain ⟨d,hd⟩ := h.hop
  refine hd.cap.pieces (fun d => ∀ X Y, Hop d X Y → Q X Y) hδ
    (fun i p t _ => ax i p t) (fun c f _ hf X Y e => rel c f X Y e hf) ?_ M N hd
  intro d e hd he u v X Y k
  obtain ⟨_,k₁,k₂⟩ := k.split a hd he
  exact add _ _ _ k₁.toMove k₂.toMove (u _ _ k₁) (v _ _ k₂)

variable [F.Sound] [AxisAPI] [RRAPI] [OrdinaryAPI] {x : F.Generic}

lemma Move.spec (h : Move M N) (hx : F.Regular x) :
    Move M (M.spec N x) ∧ Move (M.spec N x) N := by
  have k : (M.spec N x).Tame :=
    ⟨h.left.adm.spec h.right.adm h.le hx,
     h.left.box.between h.right.box (le_spec ..) (spec_le h.le)⟩
  exact ⟨⟨h.left,k,le_spec ..⟩,k,h.right,spec_le h.le⟩

lemma Hop.spec (h : Hop d M N) (hx : F.Regular x) : Hop d M (M.spec N x) :=
  ⟨(h.toMove.spec hx).1, h.nonneg, (spec_le h.le).trans h.bound, h.compact⟩

end OAI.NumberTheory.Langlands.BlochKato.Transverse

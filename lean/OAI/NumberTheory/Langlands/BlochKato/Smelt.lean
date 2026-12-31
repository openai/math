module

public import OAI.NumberTheory.Langlands.BlochKato.Cast
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
import OAI.NumberTheory.Langlands.NeutralRegular
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalPaint
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintGain

/-! # Admissibility of cast models -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

/-- Folding principle. -/
lemma paste_accum {D : DivSys} {M : Type} [Lattice M] [Twists M D]
    {ι : Type*} {s : Finset ι} {g : ι → D} {o : M} {X : ι → M}
    (h : Split s g) (n : ∀ i ∈ s, Near (g i) o (X i))
    {L : Type*} [AddCommMonoid L] (f : ι → L)
    (P : M → L → Prop) (z : P o 0) (a : ∀ i ∈ s, P (X i) (f i))
    (k : ∀ ⦃d e : D⦄ ⦃x y w : M⦄ ⦃u v : L⦄, Separate d e →
        Near d o x → Near e o y → Glue d e x y w →
        P x u → P y v → P w (u+v)) :
    P (paste o s g X) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z
  | @insert i s hi ih =>
    rw [paste_insert hi h n, Finset.sum_insert hi]
    have t j (hj : j ∈ s) := n j (Finset.mem_insert_of_mem hj)
    have p := (paste_spec h.tail t).near
    have q := n i (Finset.mem_insert_self ..)
    exact k (h.head hi) q p (q.glue_spec p (h.head hi).left (h.head hi).right)
      (a i (Finset.mem_insert_self ..))
      (ih h.tail t (fun j hj => a j (Finset.mem_insert_of_mem hj)))

end OAI.NumberTheory.Langlands.BlochKato.Section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

omit [Scene F] [Gates F] in
lemma paste_admit (h : F.Affine)
    {ι : Type*} {s : Finset ι} {g : ι → B.D} {X : ι → F.Model}
    (hg : Section.Split s g) (n : ∀ i ∈ s, Near (g i) F.free (X i))
    (a : ∀ i ∈ s, (X i).Admissible) :
    (paste F.free s g X).Admissible :=
  paste_accum hg n (fun _ => (0 : ℕ)) (fun m _ => m.Admissible) h.free a (by
    intro _ _ _ _ _ _ _ d _ _ g ax ay
    exact h.glue ax ay d g)

variable [Fam.BasicAPI] [Fam.AxisAPI]

theorem Cart.Valid.regular_hom {C : Cart F} (h : C.Valid) (x) :
    F.Regular (C.hom x) :=
  letI := h.sound
  C.ext.regular_inc ((C.ext.standard C.exact h.localized).focused x)

namespace Kit.Snap

theorem fuel_regular (k : K.Valid) (S : K.Snap A) (d t r) :
    F.Regular ((S.fuel d t).ge r) :=
  k.cart.regular_hom ((S.clip d t).ge r)

namespace Valid

variable {S : K.Snap A} (h : S.Valid) (k : K.Valid) {C : Script.Chart B A}
include h k

omit [Fam.BasicAPI] [Fam.AxisAPI] in
theorem deep_admit (z) : (S.deep z).Admissible :=
  paste_admit k.affine K.split_far (fun _ _ => (h.out ..).near) (fun _ _ => (h.out ..).adm)

variable [Fam.RRAPI] [Fam.OrdinaryAPI]

theorem coat_admit {d} (hd : B.Slot d) {t : Tone A} (ht : t.Good) :
    (S.coat d t).Admissible :=
  letI := k.cart.sound
  k.affine.free.paint k.affine hd.nonneg (h.fuel_step hd ht) (S.fuel_regular k d t)

theorem close_admit (hc : C.Good) : (S.close C).Admissible :=
  letI := k.cart.sound
  paste_admit k.affine hc.split (fun j _ => h.near_coat (hc.slot j) (hc.tone j))
    (fun j _ => h.coat_admit k (hc.slot j) (hc.tone j))

theorem cast_admit (hc : C.Good) (z) : (S.cast C z).Admissible :=
  letI := k.cart.sound
  k.affine.glue (h.close_admit k hc) (h.deep_admit k z)
    (hc.separate_deepSlot K) (h.glue_close hc z)

end Valid
end Kit.Snap
end OAI.NumberTheory.Langlands.BlochKato

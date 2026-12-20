module

public import OAI.NumberTheory.ShaFiniteness.Flags.Push
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs

/-!
# Full embedding of degrees

All regular cuts of the target correspond bijectively to those of the source;
the ambient lattice need not coincide.
-/

@[expose] public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Degree

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

structure FullEmbedding (D : Degree L) (E : Degree M) (f : L → M) : Prop where
  embed : Embed 1 f
  reg (x) : E.reg (f x) ↔ D.reg x
  d (x) : E.d (f x) = D.d x
  surj {y} : E.reg y → ∃ x, f x = y

namespace FullEmbedding

variable {D : Degree L} {E : Degree M} {H : Degree N} {f : L → M} {g : M → N}

lemma refl (D : Degree L) : D.FullEmbedding D id where
  embed := Embed.id
  reg _ := Iff.rfl
  d _ := rfl
  surj _ := ⟨_, rfl⟩

lemma trans (h : D.FullEmbedding E f) (k : E.FullEmbedding H g) :
    D.FullEmbedding H (g ∘ f) where
  embed := by simpa only [one_mul] using k.embed.comp h.embed
  reg x := (k.reg _).trans (h.reg x)
  d x := (k.d _).trans (h.d x)
  surj hz := by
    obtain ⟨y, rfl⟩ := k.surj hz
    obtain ⟨x, rfl⟩ := h.surj ((k.reg y).mp hz)
    exact ⟨x,rfl⟩

lemma mk' (he : Embed 1 f)
    (hr : ∀ x, D.reg x → E.reg (f x) ∧ E.d (f x) = D.d x)
    (hs : ∀ y, E.reg y → ∃ x, D.reg x ∧ f x = y) :
    D.FullEmbedding E f := by
  have h (x) : E.reg (f x) ↔ D.reg x := by
    refine ⟨fun hx => ?_, fun hx => (hr _ hx).1⟩
    obtain ⟨x',hx',eq⟩ := hs _ hx
    exact he.injective zero_lt_one eq ▸ hx'
  refine ⟨he,h,fun x => ?_, fun hy => ?_⟩
  · by_cases hx : D.reg x
    · exact (hr x hx).2
    · rw [D.d_eq_zero hx, E.d_eq_zero ((h x).not.mpr hx)]
  obtain ⟨x,-,eq⟩ := hs _ hy
  exact ⟨x,eq⟩

variable (h : D.FullEmbedding E f)
include h

lemma len (x) : HeckeWeil.AR.len (f x) = HeckeWeil.AR.len x :=
  (h.embed.len_eq x).trans (one_mul _)

lemma le_iff {x y} : f x ≤ f y ↔ x ≤ y := by
  refine ⟨fun le => ?_, fun le => h.embed.mono le⟩
  rw [← inf_eq_left]
  exact h.embed.injective zero_lt_one ((h.embed.inf x y).trans (inf_eq_left.mpr le))

lemma isometry : Isometry f :=
  Isometry.of_dist_eq fun x y => (h.embed.dist_eq x y).trans (one_mul _)

lemma top_deg : E.d ⊤ = D.d ⊤ :=
  h.embed.top ▸ h.d ⊤

lemma callBetween (a b) : E.callBetween (f a) (f b) = D.callBetween a b := by
  funext s
  unfold Degree.callBetween
  congr 1
  ext z
  constructor
  · rintro ⟨y,⟨hy,ha,hb⟩,rfl⟩
    obtain ⟨x,rfl⟩ := h.surj hy
    refine ⟨x,⟨(h.reg _).mp hy,h.le_iff.mp ha,h.le_iff.mp hb⟩,?_⟩
    simp only [h.d,h.len]
  · rintro ⟨x,⟨hx,ha,hb⟩,rfl⟩
    refine ⟨f x,⟨(h.reg _).mpr hx,h.le_iff.mpr ha,h.le_iff.mpr hb⟩,?_⟩
    simp only [h.d,h.len]

lemma call : E.call = D.call := by
  simpa only [h.embed.toPush.bot, h.embed.top, callBetween_bot, callOn_top]
    using h.callBetween ⊥ ⊤

lemma lawBetween (a b) : E.lawBetween (f a) (f b) = D.lawBetween a b :=
  E.lawBetween_congr (h.callBetween a b)

lemma law : E.law = D.law :=
  E.law_congr h.call

lemma closed_iff : E.Closed ↔ D.Closed := by
  have eq : E.hypograph = Prod.map f id '' D.hypograph := by
    ext ⟨y,t⟩
    constructor
    · rintro ⟨hy,ht⟩
      obtain ⟨x,rfl⟩ := h.surj hy
      exact ⟨(x,t),⟨(h.reg _).mp hy,ht.trans_eq (h.d x)⟩,rfl⟩
    · rintro ⟨⟨x,t'⟩,⟨hx,ht⟩,he⟩
      rw [← he]
      exact ⟨(h.reg _).mpr hx,ht.trans_eq (h.d x).symm⟩
  rw [Closed, Closed, eq]
  exact (h.isometry.isClosedEmbedding.prodMap .id).isClosed_iff_image_isClosed.symm

lemma shifted (a : ℝ) : (D.shift a).FullEmbedding (E.shift a) f :=
  mk' h.embed
    (fun x hx => ⟨(h.reg _).mpr hx,
      by rw [D.d_shift hx, E.d_shift ((h.reg _).mpr hx), h.d, h.len]⟩)
    (fun _ hy => by
      obtain ⟨x,rfl⟩ := h.surj hy
      exact ⟨x,(h.reg x).mp hy,rfl⟩)

end FullEmbedding
end OAI.NumberTheory.BSD.Degree

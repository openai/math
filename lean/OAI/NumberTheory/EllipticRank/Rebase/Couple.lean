module
public import OAI.NumberTheory.EllipticRank.Rebase.Stitch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

/-- Product relation. -/
def couple (r : Trace X X') (s : Trace Y Y') : Trace (X ×ₕ Y) (X' ×ₕ Y') :=
  ((Hom.fst X Y).prod (Hom.fst X' Y')).preimage r ⊓
  ((Hom.snd X Y).prod (Hom.snd X' Y')).preimage s

@[simp] theorem match_couple {x : (X ×ₕ Y).El o} {x'} :
    Match (couple r s) x x' ↔ Match r x.fst x'.fst ∧ Match s x.snd x'.snd := by
  simp [Match,couple]

theorem Frames.prod (h : Frames r L U) (k : Frames s K V) :
    Frames (couple r s) (L.prod K) (U.prod V) := by
  apply Frames.of_match
  · simp only [match_couple]
    rintro _ _ _ ⟨a,b⟩ ⟨c,d⟩
    exact El.ext (h.eq a c) (k.eq b d)
  · intro x'
    obtain ⟨x,i⟩ := h.lift x'.fst
    obtain ⟨y,j⟩ := k.lift x'.snd
    exact ⟨x.pair y, by simp [i,j]⟩
  · simp [h.lower,k.lower]
  · intro x
    simp only [match_couple,Sub.mem_prod]
    constructor
    · rintro ⟨_,a,b⟩; exact ⟨h.upper a,k.upper b⟩
    rintro ⟨a,b⟩
    obtain ⟨x',i⟩ := h.post a
    obtain ⟨y',j⟩ := k.post b
    exact ⟨x'.pair y', by simp [i,j]⟩

theorem Partial.prod (h : Partial r) (k : Partial s) : Partial (couple r s) :=
  (h.frame.prod k.frame).toPartial

namespace Sends

theorem pair {g g'} (h : Sends r s f f') (k : Sends r t g g') :
    Sends r (couple s t) (f.pair g) (f'.pair g') :=
  ⟨h.source,h.target.prod k.target,fun m => by simp [h.sends m,k.sends m]⟩

theorem copair {g g'} (h : Sends r s f f') (k : Sends t s g g') :
    Sends (couple r t) s (f.copair g) (f'.copair g') :=
  ⟨h.source.prod k.source,h.target,fun m => by
    obtain ⟨a,b⟩ := match_couple.mp m
    simpa using (h.sends a).add (k.sends b)⟩

theorem bij (h : Sends r s f f') (hr : Frames r L U) (hs : Frames s K V)
    (inj : f.Injective) (lo : L.dim = K.dim) (hi : U.dim = V.dim) :
    f'.Bijective := by
  have e : f.image U = V :=
    Sub.eq_of_le_of_dim_ge (h.high hr hs) (by rw [inj.dim_image,hi])
  exact (h.surj hr hs e).bijective (by rw [hr.dim,hs.dim,lo,hi])

theorem auto {f f'} (h : Sends r r f f') (inj : f.Injective) : f'.Bijective :=
  h.bij h.source.frame h.target.frame inj rfl rfl

theorem self {f f'} (h : Sends r r f f') (e : f = Hom.id _) : f' = Hom.id _ :=
  h.eq (id h.source) e

end Sends

end OAI.NumberTheory.RankCircuits.Square

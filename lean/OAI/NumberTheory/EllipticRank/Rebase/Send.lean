module
public import OAI.NumberTheory.EllipticRank.Rebase.Frames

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

namespace Sends
variable (h : Sends r s f f')

theorem id (h : Partial r) : Sends r r (Hom.id _) (Hom.id _) :=
  ⟨h,h,by simp⟩
theorem zero (h : Partial r) (k : Partial s) : Sends r s 0 0 :=
  ⟨h,k,by simp [Match.zero]⟩

include h

theorem eq {g g'} (k : Sends r s g g') (e : f = g) : f' = g' := by
  subst g
  ext x'
  obtain ⟨x,m⟩ := h.source.lift x'
  exact h.target.eq (h.sends m) (k.sends m)

theorem zero_of (e : f = 0) : f' = 0 :=
  h.eq (zero h.source h.target) e

theorem add {g g'} (k : Sends r s g g') : Sends r s (f+g) (f'+g') :=
  ⟨h.source,h.target,fun m => by simpa using (h.sends m).add (k.sends m)⟩

theorem sub {g g'} (k : Sends r s g g') : Sends r s (f-g) (f'-g') :=
  ⟨h.source,h.target,fun m => by simpa using (h.sends m).sub (k.sends m)⟩

theorem comp {g g'} (k : Sends t r g g') : Sends t s (f.comp g) (f'.comp g') :=
  ⟨k.source,h.target,fun m => by simpa using h.sends (k.sends m)⟩

theorem high (hr : Frames r L U) (hs : Frames s K V) : f.image U ≤ V :=
  Hom.image_le.mpr (fun _ _ u => by
    obtain ⟨_,m⟩ := hr.post u
    exact Hom.mem_preimage.mpr (hs.upper (h.sends m)))

theorem low (hr : Frames r L U) (hs : Frames s K V) : f.image L ≤ K :=
  Hom.image_le.mpr (fun _ _ l => Hom.mem_preimage.mpr <|
    hs.lower.mp (by simpa using h.sends (hr.lower.mpr l)))

theorem down_le (D : X.Sub) : f'.image (r.down D) ≤ s.down (f.image D) := by
  rw [Hom.image_le]
  intro _ _ a
  obtain ⟨_,d,m⟩ := mem_down.mp a
  exact Hom.mem_preimage.mpr <| (h.sends m).down (f.mem_image_of_mem d)

theorem image_down (hr : Frames r L U) {D} (d : D ≤ U) :
    f'.image (r.down D) = s.down (f.image D) := by
  refine le_antisymm (h.down_le D) ?_
  intro _ _ a
  obtain ⟨_,i,m⟩ := mem_down.mp a
  obtain ⟨x,l,rfl⟩ := Hom.mem_image.mp i
  obtain ⟨_,n⟩ := hr.post (d l)
  exact Hom.mem_image.mpr ⟨_,n.down l,h.target.eq (h.sends n) m⟩

theorem range (hr : Frames r L U) : f'.range = s.down (f.image U) := by
  rw [← h.image_down hr le_rfl,hr.down,Hom.image_top]

theorem surj (hr : Frames r L U) (hs : Frames s K V) (e : f.image U = V) :
    f'.Surjective := by
  rw [Hom.surjective_iff_dim_le_rank,Hom.rank,h.range hr,e,hs.down,Sub.dim_top]

/-- Preimage descends when lower and upper are strict. -/
theorem ker
    (hr : Frames r L U) (hs : Frames s K V)
    (i : f.image U ⊓ K ≤ f.image L) :
    f'.ker = r.down f.ker := by
  ext x'
  rw [Hom.mem_ker,mem_down]
  constructor
  · intro e
    obtain ⟨x,m⟩ := h.source.lift x'
    obtain ⟨y,l,eq⟩ := Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
      ⟨f.mem_image_of_mem (hr.upper m),(hs.lower_iff (h.sends m)).mpr e⟩
    exact ⟨x-y,by simp [eq],by simpa using m.sub (hr.lower.mpr l)⟩
  · rintro ⟨_,a,m⟩
    exact (hs.lower_iff (h.sends m)).mp (by simp [Hom.mem_ker.mp a])

theorem dim_range
    (hr : Frames r L U) (hs : Frames s K V)
    (i : f.image U ⊓ K ≤ f.image L) :
    f'.range.dim = (f.image U).dim - (f.image L).dim := by
  have le : L ≤ U := fun _ _ l => hr.upper (hr.lower.mpr l)
  rw [h.range hr,hs.dim_down,inf_eq_left.mpr (h.high hr hs),le_antisymm i
    (le_inf (f.image_mono le) (h.low hr hs))]

end Sends

/-- Condition to descend an arrow `f`. -/
structure Preserves (r : Trace X X') (s : Trace Y Y') (f : X ⟶ₕ Y) : Prop where
  source : Partial r
  target : Partial s
  dom_lower : DomLower f r s

theorem Preserves.between
    (hr : Frames r L U) (hs : Frames s K V)
    (low : f.image L ≤ K) (high : f.image U ≤ V) :
    Preserves r s f :=
  ⟨hr.toPartial,hs.toPartial,by rw [DomLower,hr.dom,hr.ker,hs.dom,hs.ker]; exact ⟨high,low⟩⟩

open Classical in
theorem Preserves.graph (h : Preserves r s f) :
    (s.after (f.graph.after r.inv)).IsGraph ⊤ := by
  have mem (x' y') : El.pair (s := ⊤) x' y' ∈ₕ s.after (f.graph.after r.inv) ↔
      ∃ x, Match r x x' ∧ Match s (f x) y' := by
    simp [Sub.mem_after,Match]
  refine ⟨?_,?_⟩
  · intro x'
    obtain ⟨x,m⟩ := h.source.lift x'
    obtain ⟨_,y⟩ := Sub.mem_dom.mp (h.dom_lower.1 (f.mem_image_of_mem m.dom))
    exact ⟨_, (mem ..).mpr ⟨_,m,y⟩⟩
  intro x' y' z' a b
  obtain ⟨x,m,p⟩ := (mem ..).mp a
  obtain ⟨u,n,q⟩ := (mem ..).mp b
  apply sub_eq_zero.mp
  apply h.target.eq (p.sub q)
  rw [← Hom.apply_sub]
  exact Sub.mem_ker.mp (h.dom_lower.2 (f.mem_image_of_mem (m.diff n)))

open Classical in
/-- Legal map constructor under a legal activation predicate. -/
def etch (r : Trace X X') (s : Trace Y Y') (f : X ⟶ₕ Y)
    (P : Prop) (h : P → Preserves r s f) : X' ⟶ₕ Y' :=
  if p : P then (s.after (f.graph.after r.inv)).toHom (h p).graph else 0

@[legal] theorem legal_etch : Legal (@etch G κ C) := by unfold etch; legal

theorem etch_spec {P : Prop} {h} (p : P) : Sends r s f (etch r s f P h) := by
  rw [etch,dite_eq_left p]
  refine ⟨(h p).source,(h p).target,?_⟩
  intro _ x x' m
  obtain ⟨y,a⟩ := Sub.mem_dom.mp ((h p).dom_lower.1 (f.mem_image_of_mem m.dom))
  have e : x'.pair y ∈ₕ s.after (f.graph.after r.inv) :=
    Sub.mem_after.mpr ⟨f x,Sub.mem_after.mpr ⟨x,by simpa [Match] using m, by simp⟩,by simpa using a⟩
  rw [Sub.toHom_apply.mpr e]
  exact a

end OAI.NumberTheory.RankCircuits.Square

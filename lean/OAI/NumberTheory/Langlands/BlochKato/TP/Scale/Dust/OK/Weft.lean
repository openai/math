module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Basic

/-!
# Balls on fabric stalks

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [PartialOrder T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

namespace OK

variable (h : a.OK)


include h

lemma b_le (r) : a.b r ≤ a.parent := h.le (h.cloud _)

lemma b_mono {r s} (hr : 1 ≤ r) (hrs : r ≤ s) : a.b r ≤ a.b s :=
  fun _ hx => h.ruler.ball.mono hr hrs (x := ⟨_, h.b_le _ hx⟩) hx

lemma nested : a.b 1 ≤ a.b topCut :=
  h.b_mono le_rfl topCut_ge

lemma elig_zone (p) : a.elig (a.zone p) := h.map _ h.root

lemma elig_axle : a.elig a.axle := h.inf (h.cloud _) (h.elig_zone _)

lemma axle_eq {p} (hp : 1 < p) : a.axle = a.b topCut ⊓ a.zone p :=
  le_antisymm
    (fun _ hx => ⟨hx.1, h.ruler.sync (by decide) hp hx⟩)
    (fun _ hx => ⟨hx.1, h.ruler.sync hp (by decide) hx⟩)

lemma axle_zone {p} (hp : 1 < p) : a.axle ≤ a.zone p :=
  (h.axle_eq hp).trans_le inf_le_right

lemma axle_le : a.axle ≤ a.b 1 :=
  h.ruler.gap (by decide : 1 < 2)

lemma strict_root (s t) : F.w t ⊓ a.parent.map (a.act s) = (F.w t).map (a.act s) :=
  (h.strict s h.root t).trans (by rw [inf_eq_left.mpr (h.cover _)])

lemma zone_lift (p) {v : F.A} (ht : v ∈ (F.w t).space)
    (hp : v ∈ (a.zone p).space) :
    ∃ y ∈ (F.w t).space, a.hz (Level p) y = v := by
  have x : v ∈ (F.w t ⊓ a.zone p).space := ⟨ht,hp⟩
  rw [zone, h.strict_root] at x
  exact x

lemma w_cover {d} (hd : Den d) {v : F.A} (ht : v ∈ (F.w t).space) :
    ∃ y ∈ (F.w t).space, v - a.hz d y ∈ (a.b d.intReal).space := by
  have x : v ∈ (F.w t ⊓ (a.b d.intReal ⊔ a.parent.map (a.act d))).space := by
    obtain ⟨y,hy,k⟩ := h.ruler.cover hd (h.cover t ht)
    refine ⟨ht, ?_⟩
    rw [Sub.sup_space]
    exact Submodule.mem_sup.mpr ⟨_,k,_,⟨y,hy,rfl⟩,sub_add_cancel ..⟩
  rw [h.split (h.cloud _) (h.map _ h.root), h.strict_root, Sub.sup_space] at x
  obtain ⟨u,hu,_,⟨y,hy,rfl⟩,huv⟩ := Submodule.mem_sup.mp x
  exact ⟨y,hy, (sub_eq_of_eq_add huv.symm).symm ▸ hu.2⟩

/-- Ball on the stalk. Membership is simply membership in ambient ball. -/
def weft (t : T) : Ball R (F.w t).cx where
  hz := {
    toFun := fun d => (a.hz d).restrict (fun _ e => h.goes d t e)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  b r := (a.b r).space.submoduleOf (F.w t).space
  small hr hs hc he hv := h.ruler.small hr hs hc he hv
  reflect hd _ hr v := h.ruler.reflect hd hr (h.cover _ v.2)
  cover hd v := by
    obtain ⟨y,hy,k⟩ := h.w_cover hd v.2
    exact ⟨⟨_,hy⟩,k⟩

lemma weft_hz (s) (v : (F.w t).cx) :
    ((h.weft t).hz s v).val = (a.act s).f v.val := rfl

lemma mem_weft (r) (v : (F.w t).cx) :
    v ∈ (h.weft t).b r ↔ v.val ∈ (a.b r).space := Iff.rfl

lemma weft_zone (p) (v : (F.w t).cx) :
    v.val ∈ (a.zone p).space ↔ ∃ u, (h.weft t).hz (Level p) u = v := by
  constructor
  · intro e
    obtain ⟨u,hu,f⟩ := h.zone_lift p v.2 e
    exact ⟨⟨_,hu⟩,Subtype.ext f⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,h.cover _ u.2,rfl⟩

end OK

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Bridge

/-!
# Dust-preserving endomorphisms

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

/-- Compatibility of an ambient endomorphism with the scale balls. -/
structure Wand (a : Dust F) (f : F.A.End) : Prop extends a.OK where
  whole : a.parent ≤ a.parent.comap f
  low (r) : a.b r ≤ (a.b r).comap f
  comm (z : HZ) {x} : x ∈ a.parent.space → f.f (a.hz z x) = a.hz z (f.f x)

namespace Wand

variable {f : F.A.End} (h : a.Wand f)

def liftPost : a.post.A.End :=
  f.restrict (a.b topCut) (a.b topCut) (fun _ hv => h.low topCut hv)

include h

lemma zone (p) : a.zone p ≤ (a.zone p).comap f := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h.whole hx,(h.comm (Level p) hx).symm⟩

lemma axle : a.axle ≤ a.axle.comap f := fun _ hx =>
  ⟨h.low _ hx.1, h.zone 2 hx.2⟩

def liftBridge : a.bridge.A.End :=
  f.interval _ _ _ _ h.axle (h.low _)

def liftX : a.X.A.End :=
  f.interval _ _ _ _ (h.low _) (h.low _)

lemma prior (v) : a.prior.f (h.liftPost.f v) = f.f (a.prior.f v) := rfl

lemma gate (v) : a.gate.f (h.liftPost.f v) = h.liftBridge.f (a.gate.f v) := rfl

lemma pass (v) :
    h.toOK.pass.f (h.liftBridge.f v) = h.liftX.f (h.toOK.pass.f v) := by
  obtain ⟨x,rfl⟩ := a.gate_surj v
  rfl

lemma liftPost_w {t u} (c : F.w t ≤ (F.w u).comap f) :
    a.post.w t ≤ (a.post.w u).comap h.liftPost :=
  fun _ hv => c hv

lemma liftBridge_w {t u} (c : F.w t ≤ (F.w u).comap f) :
    a.bridge.w t ≤ (a.bridge.w u).comap h.liftBridge :=
  fun _ ⟨v,hv,e⟩ => by
    subst_vars
    exact ⟨h.liftPost.f v,c hv,rfl⟩

lemma liftX_w {t u} (c : F.w t ≤ (F.w u).comap f) :
    a.X.w t ≤ (a.X.w u).comap h.liftX := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨h.liftPost.f v,c hv,rfl⟩

/-- Preservation on stalks for a specified twist shift. -/
lemma rep_w {t u} (c : F.w t ≤ (F.w u).comap f)
    {d v x} (hv : (h.toOK.wWin t).Rep d v x) :
    (h.toOK.wWin u).Rep d ⟨f.f v.val,c v.2⟩
      ⟨h.liftX.f x.val,h.liftX_w c x.2⟩ := by
  obtain ⟨y,rfl,hy⟩ := hv
  refine ⟨⟨⟨_,c y.val.2⟩,h.low _ y.2⟩,rfl,?_⟩
  change f.f v.val - a.hz d (f.f y.val.val) ∈ (a.b _).space
  rw [← h.comm d (h.cover t y.val.2), ← map_sub]
  exact h.low _ hy

variable [AddCommGroup T] {r : T}

lemma carriesPost (c : F.Carries F f r) :
    a.post.Carries a.post h.liftPost r :=
  fun e => h.liftPost_w (c e)

lemma carriesBridge (c : F.Carries F f r) :
    a.bridge.Carries a.bridge h.liftBridge r :=
  fun e => h.liftBridge_w (c e)

lemma carriesX (c : F.Carries F f r) :
    a.X.Carries a.X h.liftX r :=
  fun e => h.liftX_w (c e)

end Wand

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale

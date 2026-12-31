module

public import OAI.NumberTheory.Langlands.AG.Orbit.Fork
public import OAI.NumberTheory.Langlands.AG.Calibration

/-!
# An abstract pro-calibration lemma
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

variable {S T X Y Z : Nest G}
variable {s : Set S.space.Pt} {t : Set T.space.Pt}
variable {u : Set X.space.Pt} {v : Set Y.space.Pt}

lemma Fits.closed {f : X ⟶ Y} (h : Fits f u v) (hv : IsClosed v) : IsClosed u :=
  h.eq ▸ hv.preimage (continuous_ptMap f.obj)

variable [ChowBM k] [Biv (Space k)]

abbrev Fits.op {f : X ⟶ Y} (h : Fits f u v) := EO.pull f.map h.eq

lemma Fits.op_square {f : S ⟶ X} {g : S ⟶ Y} {a : X ⟶ T} {b : Y ⟶ T}
    (hf : Fits f s u) (ha : Fits a u t) (hg : Fits g s v) (hb : Fits b v t)
    (e : f ≫ a = g ≫ b) (x) : hf.op (ha.op x) = hg.op (hb.op x) := by
  have h {a b : S ⟶ T} (ha : Fits a s t) (hb : Fits b s t)
      (e : a = b) : ha.op x = hb.op x := by subst b; rfl
  exact h (hf.trans ha) (hg.trans hb) e

lemma Fits.charge [ChowCharge k] [ChargeAPI k] [WK.StackAPI k]
    {f : X ⟶ Y} (h : Fits f u v) (hv : IsClosed v) (x) :
    h.op (EO.charge x) = EO.charge (h.wk x) :=
  EO.pull_charge hv f.map h.eq x

namespace Probe

def Senses (P : Probe G) (X : Nest G) (u) :=
  Function.Injective (P.fits X u).op

variable [ChowCharge k] [ChargeAPI k] [WK.StackAPI k]
variable [BMLaws (Space k)] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)] [CycleAPI k]

lemma calibrate (E P : Probe G) {r : Set E.self.space.Pt} (hr : IsClosed r)
    (one : EO.Calibrated (E.on P.self).gd (ptMap (E.see P.self).obj ⁻¹' r))
    (two : EO.Calibrated (E.on (P.on P.self)).gd (ptMap (E.see (P.on P.self)).obj ⁻¹' r))
    {f : X ⟶ E.self} (a : Fits f u r) (split : P.ExactK X u) (sense : P.Senses X u) :
    EO.Calibrates f.map a.eq := by
  let v (Y) := ptMap (E.see Y).obj ⁻¹' r
  have s (Y) : Fits (E.see Y) (v Y) r := ⟨rfl⟩
  have p := P.fits X u
  have l := P.left X u
  have r' := P.right X u
  let b := E.pair (P.proj X ≫ f) (P.see X)
  have eb : b ≫ E.see P.self = P.proj X ≫ f := E.pair_see ..
  have q : Fits b (P.shade X u) (v P.self) :=
    Fits.of_trans (by rw [eb]; exact p.trans a) (s _)
  have c := (s P.self).closed hr
  have c' := a.closed hr
  constructor
  · intro α
    obtain ⟨d,h⟩ := (one.finiteParts ((s P.self).op α)).pull b.map c q.eq
    change ∀ i ∉ d, EO.part i (q.op _) = 0 at h
    rw [q.op_square (s _) p a eb] at h
    exact ⟨d, fun i hi => sense (by
      rw [map_zero, Fits.op, EO.pull_part _ c']
      exact h i hi)⟩
  · intro α
    obtain ⟨x, ex⟩ := one.bijective.surjective ((s _).op α)
    suffices kx : l.wk (q.wk x) = r'.wk (q.wk x) by
      obtain ⟨y, ey⟩ := split.lift _ kx
      refine ⟨y, sense ?_⟩
      change p.op _ = p.op (a.op α)
      rw [← q.op_square (s _) p a eb, p.charge c', ey, ← q.charge c, ex]

    have i (a : P.on P.self ⟶ P.self) :
        Fits (E.map a) (v (P.on P.self)) (v P.self) :=
      Fits.of_trans (by rw [E.map_see]; exact s _) (s _)
    have eq : (i (P.proj _)).wk x = (i (P.see _)).wk x :=
      two.bijective.injective (by
        rw [← Fits.charge _ c, ← Fits.charge _ c, ex]
        exact Fits.op_square _ _ _ _ (by simp) α)

    let b₂ := E.pair (P.first X ≫ b ≫ E.see P.self)
      (P.pair (P.second X ≫ b ≫ E.proj P.self) (P.first X ≫ b ≫ E.proj P.self))
    have el : P.first X ≫ b = b₂ ≫ E.map (P.proj _) :=
      E.ext (by simp [b₂]) (by simp [b₂])
    have er : P.second X ≫ b = b₂ ≫ E.map (P.see _) :=
      E.ext (by simp [b₂, eb]) (by simp [b₂])
    have j : Fits b₂ (P.shade _ (P.shade X u)) (v (P.on P.self)) :=
      Fits.of_trans (by rw [← el]; exact l.trans q) (i (P.proj _))
    rw [l.k_square q j (i _) el, r'.k_square q j (i _) er, eq]
  · intro x h
    have e : (s P.self).wk x = 0 :=
      one.bijective.injective (by rw [← Fits.charge _ hr, h, map_zero, map_zero])
    apply split.injective
    change p.wk (a.wk x) = _
    rw [← q.k_square (s _) p a eb, e, map_zero, map_zero]

end Probe
end Orbit
end OAI.NumberTheory.Langlands.AG

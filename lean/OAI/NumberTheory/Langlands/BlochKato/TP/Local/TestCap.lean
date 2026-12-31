module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.TestAct
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap

/-! Action of a test ring on caps by limit. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}

variable {S S' : List (ℝ →+o Paint K)} {n : ℕ} {s s' : Set (Paint K)}
  {d d' : Paint K} {V : Venue p W}

namespace Venue

structure OverCap (V : Venue p W) (n : ℕ) (S : List (ℝ →+o Paint K))
    (s : Set (Paint K)) (d : Paint K) : Prop where
  guard : (W.F n).Guard s V.cut
  left : (W.F n).CapSeen V.tx S s d
  right : (W.F n).CapSeen V.ty S s d

lemma OverCap.panes (h : V.OverCap n S s d) (t : ℝ) (ht : 0 ≤ t) :
    V.Over n (panes S s t) d :=
  ⟨⟨h.guard.nonneg, fun _ => (h.guard.le _).trans ((W.F n).den_subset (subset_panes ..) _)⟩,
    h.left t ht, h.right t ht⟩

end Venue

namespace TestAct

variable {b : ℝ} {I J : Gap p} {i : ℤ} (D : TestAct V b I J i)
  (h : V.OverCap n S s d)

private def capElem (a : D.A) : End ((W.F n).cap S s d) :=
  (W.F n).capLift S s d
    (fun t ht => (D.act (h.panes t ht) a).comp ((W.F n).capEval S s d t ht))
    (by
      intro t u ht k x
      simp only [Hom.comp_f,LinearMap.comp_apply]
      rw [D.natural _ (h.panes t ht) le_rfl ((W.F n).panesTo S s d ht k),
        (W.F n).capEval_short S s d ht k])

private lemma elem_eval (a : D.A) (t : ℝ) (ht : 0 ≤ t) (x) :
    ((W.F n).capEval S s d t ht).f ((D.capElem h a).f x) =
      (D.act (h.panes t ht) a).f (((W.F n).capEval S s d t ht).f x) := by
  rw [capElem,Fabric.capEval_lift,Hom.comp_f,LinearMap.comp_apply]

def capAct : D.A →ₙ+* End ((W.F n).cap S s d) where
  toFun := D.capElem h
  map_zero' := by ext; simp [elem_eval]
  map_mul' _ _ := by ext; simp [elem_eval]
  map_add' _ _ := by ext; simp [elem_eval]

lemma capAct_eval (a : D.A) (t : ℝ) (ht : 0 ≤ t) (x) :
    ((W.F n).capEval S s d t ht).f ((D.capAct h a).f x) =
      (D.act (h.panes t ht) a).f (((W.F n).capEval S s d t ht).f x) :=
  D.elem_eval h a t ht x

lemma cap_natural (h' : V.OverCap n S' s' d') (k : (W.F n).CapTo S s d S' s' d')
    (a : D.A) (x) :
    k.map.f ((D.capAct h a).f x) = (D.capAct h' a).f (k.map.f x) := by
  ext t ht
  obtain ⟨u,hu,g⟩ := k.step t ht
  rw [k.eval_map hu ht g, capAct_eval, capAct_eval, k.eval_map hu ht g]
  exact D.natural (h.panes u hu) (h'.panes t ht) k.le g a _

private lemma use {X : DC R} {f g : End X} (e : f = g) (x) : f.f x = g.f x := e ▸ rfl

lemma capPass :
    D.toTrial.Pass I J i ((V.lx n).capAct h.left) ((V.ly n).capAct h.right) (D.capAct h) where
  uv a b := by
    show _ * _ = _
    ext x t ht
    simp only [Hom.mul_f,LinearMap.comp_apply,Lit.capAct_eval]
    exact use ((D.pass (h.panes t ht)).uv a b) _
  left a b := by
    show _ * _ = _
    ext x t ht
    simp only [Hom.mul_f,LinearMap.comp_apply,capAct_eval,Lit.capAct_eval]
    exact use ((D.pass (h.panes t ht)).left a b) _
  right a b := by
    show _ * _ = _
    ext x t ht
    simp only [Hom.mul_f,LinearMap.comp_apply,capAct_eval,Lit.capAct_eval]
    exact use ((D.pass (h.panes t ht)).right a b) _
  one := by
    ext x t ht
    simp only [Hom.mul_f,LinearMap.comp_apply,capAct_eval,Lit.capAct_eval]
    exact use ((D.pass (h.panes t ht)).one) _
  x a := by
    ext x t ht
    simp only [Hom.mul_f,LinearMap.comp_apply,capAct_eval,Lit.capAct_eval]
    exact use ((D.pass (h.panes t ht)).x a) _
  y a := by
    ext x t ht
    simp only [Hom.mul_f,LinearMap.comp_apply,capAct_eval,Lit.capAct_eval]
    exact use ((D.pass (h.panes t ht)).y a) _

lemma capReads {F : GField} {σ : F.G} (tag : V.Tagged n s F σ) :
    D.toTrial.Reads n F σ ((V.lx n).capAct h.left) ((V.ly n).capAct h.right) (D.capAct h) := by
  intro r u U hU a ha
  ext x t ht
  have tag' : V.Tagged n (panes S s t) F σ :=
    ⟨tag.nonneg, fun _ => (tag.le _).trans ((W.F n).den_subset (subset_panes ..) _)⟩
  simp only [Hom.mul_f,Hom.zero_f,LinearMap.comp_apply,LinearMap.zero_apply,map_zero,
    capAct_eval,Lit.capAct_eval]
  exact use (D.reads (h.panes t ht) tag' r u U hU a ha) _

lemma cap_down {m} (h' : V.OverCap m S s d) (le : m ≤ n)
    (f : (W.F n).cap S s d → (W.F m).cap S s d)
    (hf : ∀ t ht x, ((W.F m).capEval S s d t ht).f (f x) =
      ((W.slot _ d).down le).f (((W.F n).capEval S s d t ht).f x))
    (a : D.A) (x) :
    f ((D.capAct h a).f x) = (D.capAct h' a).f (f x) := by
  ext t ht
  rw [hf,capAct_eval,capAct_eval,hf]
  exact D.down _ _ le a _

end TestAct
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

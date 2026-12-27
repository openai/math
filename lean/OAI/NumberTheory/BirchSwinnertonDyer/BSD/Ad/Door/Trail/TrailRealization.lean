module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail.TrailInduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Web.WebCriterion

/-!
# Tracks realize finite actions

In the connected Ardy setting, maps of represented webs are exactly
the Track-equivariant maps in one fiber. Every continuous Track action
on a finite set is realized by such a web: one pointed test suffices
to control the action, so its orbit lets us realize the web as a
quotient of one already represented.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail
open Plate CategoryTheory Filter _root_.Topology Topology

variable {R : Type} [CommRing R] {a b c : R →+* ℂ} {E F : Web R}

public lemma faithful [IsDomain R] (hr : Ardy R) (he : E.Representable) (hf : F.Representable)
    {u v : E ⟶ F} (h : u.app a = v.app a) : u = v := by
  refine Web.hom_ext fun b x => ?_
  obtain ⟨p⟩ := nonempty hr a b
  obtain ⟨x,rfl⟩ := (p.act E he).surjective x
  rw [p.naturality u he hf,p.naturality v he hf,h]

public lemma full [IsDomain R] (hr : Ardy R) (he : E.Representable) (hf : F.Representable)
    (f : E.F a → F.F a) (h : ∀ (p : Track a) x, f (p.act E he x) = p.act F hf (f x)) :
    ∃ u : E ⟶ F, u.app a = f := by
  let t b := (nonempty hr a b).some
  let g b (x : E.F b) := (t b).act F hf (f ((t b).act E he |>.symm x))
  have hg {b} (p : Trail a b) (x) : g _ (p.act E he x) = p.act F hf (f x) := by
    simpa [g] using congrArg ((t b).act F hf) (h (p.trans (t b).symm) x)
  have heq {b c} (p : Trail b c) (x) : g _ (p.act E he x) = p.act F hf (g _ x) := by
    obtain ⟨x,rfl⟩ := ((t b).act E he).surjective x
    rw [hg]
    exact hg ((t b).trans p) x
  exact ⟨⟨g,fun r => heq (path r),fun r σ τ => heq (gal r σ τ)⟩,
    funext (hg (refl a))⟩

variable {X : Type}

structure Flow (R X : Type) [CommRing R] where
  run {a b : R →+* ℂ} : Trail a b → Equiv.Perm X
  run_refl (a : _) (x) : run (refl a) x = x
  run_trans {a b c : _} (p : Trail a b) (q : Trail b c) (x) :
    run (p.trans q) x = run q (run p x)

lemma spread [IsDomain R] (hr : Ardy R) (ρ : Track a →* Equiv.Perm X) :
    ∃ F : Flow R X, ∀ p, F.run p = ρ p := by
  classical
  have ref (b) : ∃ p : Trail a b, ∀ h : a=b, p = ofEq h := by
    by_cases h : a=b
    · exact ⟨ofEq h,fun _ => rfl⟩
    · exact ⟨(nonempty hr a b).some,fun e => (h e).elim⟩
  choose t ht using ref
  let w {b c} (p : Trail b c) := ρ ((t b).trans (p.trans (t c).symm))
  have wr (b) (x) : w (refl b) x = x := by
    unfold w; rw [refl_trans,trans_symm,← one_def,map_one]; rfl
  have wt {b c d} (p : Trail b c) (q : Trail c d) (x) :
      w (p.trans q) x = w q (w p x) := by
    unfold w; rw [← Equiv.Perm.mul_apply, ← map_mul, mul_def]
    simp [trans_assoc]
  have we (p : Track a) : w p = ρ p := by unfold w; rw [ht a rfl]; rfl
  exact ⟨⟨w,wr,wt⟩,we⟩

variable (w : Flow R X)

@[instance_reducible] def Flow.web : Web R where
  F _ := X
  tr r := w.run (path r)
  tr_refl _ := by rw [path_refl,w.run_refl]
  tr_trans _ _ _ := by rw [path_trans,w.run_trans]
  tr_homotopic h _ := by rw [path_homotopic h]
  gal r σ τ := w.run (gal r σ τ)

def orbit (he : E.Representable) (x : E.F a) (b) (y : E.F b) : Prop :=
  ∃ p : Trail a b, p.act E he x = y

lemma orbit_act (he : E.Representable) (x : E.F a) (p : Trail b c) (y) :
    orbit he x b y ↔ orbit he x c (p.act E he y) := by
  constructor
  · rintro ⟨q,rfl⟩; exact ⟨q.trans p,rfl⟩
  · rintro ⟨q,h⟩; exact ⟨q.trans p.symm,by simp [h]⟩

lemma realize_flow [Finite X] [IsDomain R] (hr : Ardy R)
    (hc : ∀ᶠ p in 𝓝 (refl a), w.run p = w.run (refl a)) :
    ∃ hw : w.web.Representable, ∀ p : Track a, p.act _ hw = w.run p := by
  obtain ⟨E,he,x,hx⟩ := pointed hr _ hc
  have st : E.Stable (orbit he x) :=
    ⟨fun r => orbit_act he x (path r), fun r σ τ => orbit_act he x (gal r σ τ)⟩
  let F := Web.sub st
  let G := F.prod (Web.const R X)
  have hf : F.Representable := he.sub hr st
  have hg : G.Representable := hf.prod (Web.representable_const R X) hr
  choose t ht using fun b (y : F.F b) => show ∃ p : Trail a b, p.act _ he x = y.val from y.property
  let f (b) (y : F.F b) := w.run (t b y)
  have key {b} (p : Trail a b) (y : F.F b) (hy : p.act _ he x = y.val) (z : X) :
      f b y z = w.run p z := by
    have hp := hx ((t b y).trans p.symm) (by simp [ht,← hy])
    calc
      _ = w.run (((t b y).trans p.symm).trans p) z := by rw [trans_assoc,symm_trans_self]; rfl
      _ = _ := by rw [w.run_trans,hp,w.run_refl]
  let g b (yz : G.F b) := f b yz.1 yz.2
  have compat {b c} (q : Trail b c) (yz : G.F b) :
      g c (q.act G hg yz) = w.run q (g b yz) := by
    obtain ⟨y,z⟩ := yz
    have h : (q.act F hf y).val = q.act E he y.val :=
      q.naturality (Web.subι st) hf he y
    have hk := key ((t b y).trans q) (q.act F hf y) (by simp [ht,h]) z
    rw [w.run_trans] at hk
    rw [act_prod q hf (Web.representable_const R X), act_const]
    exact hk
  let u : G ⟶ w.web := ⟨g, fun p => compat (path p), fun r σ τ => compat (gal r σ τ)⟩
  have surj (b) : Function.Surjective (u.app b) := by
    obtain ⟨p⟩ := nonempty hr a b
    let y : F.F b := ⟨_,p,rfl⟩
    exact fun z => ⟨(y,(f b y).symm z),(f b y).apply_symm_apply z⟩
  have hw := hg.of_surjective hr u surj
  refine ⟨hw,fun p => Equiv.ext fun z => ?_⟩
  obtain ⟨v,rfl⟩ := surj a z
  exact (p.naturality u hg hw v).symm.trans (compat p v)

/-- Realize a finite action by a represented web. -/
public lemma realize [Finite X] [IsDomain R] (hr : Ardy R)
    (ρ : Track a →* Equiv.Perm X)
    (hc : ∀ᶠ p in 𝓝 1, ρ p = 1) :
    ∃ (E : Web R) (h : E.Representable) (e : X ≃ E.F a),
      ∀ p x, e (ρ p x) = p.act E h (e x) := by
  obtain ⟨w,hw⟩ := spread hr ρ
  obtain ⟨h,hp⟩ := realize_flow w hr (a := a) (hc.mono fun _ e => by rw [hw,hw,e,← one_def,map_one])
  exact ⟨_,h,.refl _,fun p x => by rw [hp,hw]; rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail

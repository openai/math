module
public import OAI.NumberTheory.EllipticRank.Low.Lit
public import OAI.NumberTheory.EllipticRank.Low.Frames

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Lamp

variable {b : Booth} {ℓ : Lamp b} {a c : b.W}
variable {U : ℓ.H.Zone (core a)} {u : ℓ.L.Zone a}
variable {V : ℓ.H.Zone (core c)} {v : ℓ.L.Zone c}
variable {X : Band ℓ.H (core a)} {x : Band ℓ.L a}
variable {Y : Band ℓ.H (core c)} {y : Band ℓ.L c}

abbrev beam (ℓ : Lamp b) (f : b.reel.sig.Arr a c) (p : ℓ.Ray a) : ℓ.Ray c :=
  ℓ.H.act (Knobs.block (fun _ : b.J => up f)) p

variable {f : b.reel.sig.Arr a c}

theorem shot_view (d : Descends X.obj Y.obj (up f)) (p : ℓ.Ray a)
    (hp : p ∈ₕ (ℓ.film X).num) :
    b.tune.shot d.hom ((ℓ.film X).view p hp) =
      (ℓ.film Y).view (ℓ.beam f p) ((Descends.block (fun _ : b.J => d)).num hp) := by
  rw [Tune.shot, ← Descends.hom_block (fun _ : b.J => d)]
  exact Descends.hom_view ..

theorem light_beam (f : b.reel.sig.Arr a c) (p : ℓ.Ray a)
    (hp : p ∈ₕ (ℓ.ambient a).num) :
    ℓ.L.act f (ℓ.light p) = ℓ.light (ℓ.beam f p) := by
  have h : ℓ.beam f p ∈ₕ (ℓ.ambient c).num := (Descends.block (fun _ => ℓ.desc f)).num hp
  rw [shines hp,shines h, ← shot_view (ℓ.desc f) p hp, ← Hom.comp_apply,
      ← ℓ.natural, Hom.comp_apply]
  try rfl

theorem Hit.carries (e : ℓ.Hit U u) (f : b.reel.sig.Arr a c) (g : ℓ.Hit V v)
    (k : U.image (up f) ≤ V) : u.image f ≤ v := by
  let X : Band ℓ.H (core a) := ⟨U,U,le_rfl⟩
  let Y : Band ℓ.H (core c) := ⟨V,V,le_rfl⟩
  have d : Descends X.obj Y.obj (up f) := ⟨k,k⟩
  rw [Zone.image_le_iff]
  intro x hx
  obtain ⟨p,hp,rfl⟩ := e.lift hx
  rw [light_beam _ p (admitted e.has hp)]
  exact g.light_mem ((Descends.block (fun _ => d)).den hp)

namespace Lit
variable (i : ℓ.Lit X x) (j : ℓ.Lit Y y)

include i j in
theorem descend (d : Descends X.obj Y.obj (up f)) :
    Descends x.obj y.obj f :=
  ⟨i.n.carries f j.n d.num_image,i.d.carries f j.d d.den_image⟩

theorem maps (f : b.reel.sig.Arr a c) (d : Descends X.obj Y.obj (up f)) :
    i.gate.Maps j.gate d.hom (i.descend j d).hom := by
  intro z
  induction z using El.ind with | view p hp =>
  rw [shot_view d p hp,j.view, i.view hp,Descends.hom_view,view_eq,
      light_beam f p (i.admits hp),sub_self]
  exact Zone.zero_mem _

theorem gate_prod :
    i.gate.prod j.gate = (i.prod j).gate := by
  have fst : (i.prod j).gate.Maps i.gate (Hom.fst X.obj Y.obj) (Hom.fst x.obj y.obj) :=
    (i.prod j).maps i (Knobs.fst a c) (Descends.fst X.obj Y.obj)
  have snd : (i.prod j).gate.Maps j.gate (Hom.snd X.obj Y.obj) (Hom.snd x.obj y.obj) :=
    (i.prod j).maps j (Knobs.snd a c) (Descends.snd X.obj Y.obj)
  apply Portal.ext
  apply AddEquiv.ext
  intro z
  apply El.ext
  · simpa using! ((i.gate.fst j.gate z).symm.trans (fst z))
  · simpa using! ((i.gate.snd j.gate z).symm.trans (snd z))

variable {W : X.obj.Sub} {w : x.obj.Sub} (e : i.gate.Matches W w)

include e

theorem sub : ℓ.Lit (X.sub W) (x.sub w) :=
  ⟨i.test.mp e,i.d⟩

theorem quo : ℓ.Lit (X.quo W) (x.quo w) :=
  ⟨i.n,i.test.mp e⟩

theorem gate_sub : (i.sub e).gate = e.obj := by
  have h : (i.sub e).gate.Maps i.gate W.inc w.inc :=
    (i.sub e).maps i (Knobs.id a) W.desc_inc
  apply Portal.ext
  apply AddEquiv.ext
  intro z
  exact w.inc_injective ((h z).symm.trans (e.inc z))

theorem gate_quo : (i.quo e).gate = e.quo := by
  have h : i.gate.Maps (i.quo e).gate W.proj w.proj :=
    i.maps (i.quo e) (Knobs.id a) W.desc_proj
  apply Portal.ext
  apply AddEquiv.ext
  intro z
  obtain ⟨_,rfl⟩ := b.tune.shot_epi W.proj_surjective z
  exact (h _).trans (e.proj _).symm

end Lit
end Lamp

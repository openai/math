module
public import OAI.NumberTheory.EllipticRank.Low.Lamp

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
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

abbrev film (ℓ : Lamp b) (X : Band ℓ.H (core a)) :=
  b.tune.film X.obj
abbrev ambient (ℓ : Lamp b) (a : b.W) := ℓ.film (ℓ.room a)
abbrev Ray (ℓ : Lamp b) (a : b.W) := ℓ.H.Pin b.tune.obs (ℓ.ambient a).wire
abbrev rays (ℓ : Lamp b) (U : ℓ.H.Zone (core a)) :=
  Zone.pi fun _ : b.J => U

theorem num : (ℓ.film X).num = ℓ.rays X.n := Obj.pi_num ..
theorem rays_mono {U V : ℓ.H.Zone (core a)} (k : U ≤ V) : ℓ.rays U ≤ ℓ.rays V :=
  Zone.pi_mono (fun _ => k)
theorem cell (W : X.obj.Sub) : (b.tune.cell W).zone = ℓ.rays W.zone := Sub.zone_pi (by legal) (by legal)

open Classical in
def light (ℓ : Lamp b) (p : ℓ.Ray a) : ℓ.L.Pin ⊤ a :=
  if h : p ∈ₕ (ℓ.ambient a).num then ℓ.pad a ((ℓ.ambient a).view p h) else 0

variable {p q : ℓ.Ray a}

theorem shines (hp : p ∈ₕ (ℓ.ambient a).num) :
    ℓ.light p = ℓ.pad a ((ℓ.ambient a).view p hp) := dite_eq_left hp

theorem light_sub (hp : p ∈ₕ (ℓ.ambient a).num) (hq : q ∈ₕ (ℓ.ambient a).num) :
    ℓ.light p - ℓ.light q = ℓ.light (p-q) := by
  rw [shines hp,shines hq,shines (Zone.sub_mem _ hp hq)]
  exact (Hom.apply_sub _ _ _).symm

theorem light_add (hp : p ∈ₕ (ℓ.ambient a).num) (hq : q ∈ₕ (ℓ.ambient a).num) :
    ℓ.light p + ℓ.light q = ℓ.light (p+q) := by
  rw [shines hp,shines hq,shines (Zone.add_mem _ hp hq)]
  exact (Hom.apply_add _ _ _).symm

theorem admitted (k : (ℓ.room a).Has U) (hp : p ∈ₕ ℓ.rays U) :
    p ∈ₕ (ℓ.ambient a).num := by rw [num]; exact rays_mono k.2 hp

theorem reflect (k : (ℓ.room a).Has U) (hp : p ∈ₕ (ℓ.ambient a).num) :
    ℓ.light p ∈ₕ (ℓ.echo U).montage ↔ p ∈ₕ ℓ.rays U := by
  rw [shines hp,ℓ.montage k,Hom.mem_image]
  simp only [(ℓ.mono a).eq_iff,exists_eq_right, Sub.view_mem, cell]

theorem lift_member (k : (ℓ.room a).Has U) {t : ℓ.L.Pin ⊤ a}
    (ht : t ∈ₕ (ℓ.echo U).montage) :
    ∃ p, p ∈ₕ ℓ.rays U ∧ ℓ.light p = t := by
  rw [ℓ.montage k,Hom.mem_image] at ht
  rw [exists_view] at ht
  obtain ⟨p,hp,k,rfl⟩ := ht
  rw [Sub.view_mem,cell] at k
  exact ⟨p,k,shines hp⟩

theorem Hit.react (e : ℓ.Hit U u) (hp : p ∈ₕ (ℓ.ambient a).num) :
    ℓ.light p ∈ₕ u ↔ p ∈ₕ ℓ.rays U :=
  (e.screens.mem _).trans (reflect e.has hp)

theorem Hit.light_mem (e : ℓ.Hit U u) (hp : p ∈ₕ ℓ.rays U) :
    ℓ.light p ∈ₕ u := (e.react (admitted e.has hp)).mpr hp

theorem Hit.lift (e : ℓ.Hit U u) {t : ℓ.L.Pin ⊤ a} (ht : t ∈ₕ u) :
    ∃ p, p ∈ₕ ℓ.rays U ∧ ℓ.light p = t :=
  lift_member e.has ((e.screens.mem _).mp ht)

theorem Hit.le {W : ℓ.H.Zone (core a)} {w : ℓ.L.Zone a}
    (e : ℓ.Hit U u) (d : ℓ.Hit W w) (h : U ≤ W) : u ≤ w :=
  Zone.le_iff.mpr fun _ ht =>
    let ⟨_,k,r⟩ := e.lift ht
    r ▸ d.light_mem (rays_mono h k)

end Lamp

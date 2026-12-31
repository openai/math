module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pebble.Image
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.DrawSES

/-!
# Kernel and image pebbles of a local arrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble
variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
  [Clear E A] [Clear E F]

-- Use a local instance (avoid searching through general submodule types).
local instance clearPebble (x : Pebble E A) : Clear E x.sub := clear_sub _

def totalPeb (x : Pebble E A) : Pebble E x.sub :=
  of_range x.stone x.finite ⊤ LinearMap.id LinearMap.range_id

theorem total_send (x : Pebble E A) : send x.sub.subtype (totalPeb x) = x :=
  ext_sub (show (⊤ : Submodule E.R x.sub).map x.sub.subtype = x.sub by
    rw [Submodule.map_top,Submodule.range_subtype])

theorem embed_rk (x : Pebble E A) (u : Pebble E x.sub) :
    rk (send x.sub.subtype u) = rk u :=
  (send_rk_eq _ _).mpr x.sub.subtype_injective.injOn

namespace Draw

variable {x x' : Pebble E A} {y y' : Pebble E F} {f : A → F}
variable (h : Draw x.sub y.sub f)

def dab (h : Draw x.sub y.sub f) := y.sub.subtype.comp h.lin

def blot (h : Draw x.sub y.sub f) := send h.dab (totalPeb x)

def wipe (h : Draw x.sub y.sub f) :=
  send x.sub.subtype (shade h.dab.ker (totalPeb x))

theorem split : rk h.blot + rk h.wipe = rk x := by
  rw [blot,wipe,embed_rk,send_rk,← embed_rk,total_send]

theorem mem_blot {a} : a ∈ h.blot.sub ↔ a ∈ f '' x.sub :=
  ⟨fun ⟨b,_,e⟩ => ⟨b.val,b.property,e⟩,
    fun ⟨b,m,e⟩ => ⟨⟨b,m⟩,trivial,e⟩⟩

theorem mem_wipe {a} : a ∈ h.wipe.sub ↔ a ∈ x.sub ∧ f a = 0 := by
  rw [wipe,sub_send,shade_ker]
  constructor
  · rintro ⟨b,⟨_,m⟩,rfl⟩; exact ⟨b.property,m⟩
  · rintro ⟨m,e⟩; exact ⟨⟨a,m⟩,⟨trivial,e⟩,rfl⟩

theorem blot_le : h.blot ≤ y := by
  apply sub_le.mp; intro a m
  obtain ⟨_,b,rfl⟩ := h.mem_blot.mp m
  exact h.mem b

theorem surj : Set.SurjOn f x.sub y.sub ↔ rk h.blot = rk y := by
  have e : Set.SurjOn f x.sub y.sub ↔ y ≤ h.blot :=
    ⟨fun g => sub_le.mp fun _ m => h.mem_blot.mpr (g m),
      fun g _ m => h.mem_blot.mp ((sub_le.mpr g) m)⟩
  rw [e]
  exact ⟨fun g => congrArg rk (le_antisymm h.blot_le g),
    fun e => (eq_of_le_of_rk_ge h.blot_le e.ge).ge⟩

theorem inj : Set.InjOn f x.sub ↔ rk h.blot = rk x := by
  have e : rk (totalPeb x) = rk x := by rw [← embed_rk,total_send]
  rw [blot,← e,send_rk_eq]
  exact ⟨fun j a _ b _ eq => Subtype.ext (j a.property b.property eq),
    fun j a m b n eq => congrArg Subtype.val
      (j (x₁ := ⟨a,m⟩) (x₂ := ⟨b,n⟩) trivial trivial eq)⟩

theorem blot_mono (k : Draw x'.sub y'.sub f) (l : x ≤ x') : h.blot ≤ k.blot :=
  sub_le.mp fun _ m => k.mem_blot.mpr (Set.image_mono (sub_le.mpr l) (h.mem_blot.mp m))

theorem wipe_mono (k : Draw x'.sub y'.sub f) (l : x ≤ x') : h.wipe ≤ k.wipe :=
  sub_le.mp fun _ m => k.mem_wipe.mpr
    ⟨(sub_le.mpr l) (h.mem_wipe.mp m).1,(h.mem_wipe.mp m).2⟩

theorem blot_sup {x'' : Pebble E A} {y'' : Pebble E F}
    (k : Draw x'.sub y'.sub f) (l : Draw x''.sub y''.sub f) (e : x = x' ⊔ x'') :
    h.blot = k.blot ⊔ l.blot := by
  subst x
  apply le_antisymm _ (sup_le (k.blot_mono h le_sup_left) (l.blot_mono h le_sup_right))
  apply sub_le.mp; intro a m
  obtain ⟨b,v,rfl⟩ := h.mem_blot.mp m
  obtain ⟨c,n,d,p,rfl⟩ := Submodule.mem_sup.mp v
  rw [h.add (Submodule.mem_sup_left n) (Submodule.mem_sup_right p)]
  exact Submodule.mem_sup.mpr ⟨_,k.mem_blot.mpr ⟨c,n,rfl⟩,_,l.mem_blot.mpr ⟨d,p,rfl⟩,rfl⟩

theorem all_zero : rk h.blot = 0 ↔ ∀ a ∈ x.sub, f a = 0 := by
  rw [← Valley.zero (L := Pebble E F)]
  constructor
  · intro e a m
    have n := h.mem_blot.mpr ⟨a,m,rfl⟩
    rw [← eq_of_le_of_rk_ge bot_le e.le] at n
    exact n
  intro w
  refine congrArg rk (bot_unique (sub_le.mp ?_))
  intro a m
  obtain ⟨b,n,rfl⟩ := h.mem_blot.mp m
  exact w b n

variable {G : Type} [AddCommGroup G] [Module E.R G] [Clear E G]
  {z : Pebble E G} {g : F → G}

theorem ses (k : Draw y.sub z.sub g) :
    DrawSES x.sub y.sub z.sub f g ↔
      rk h.blot = rk x ∧ rk k.blot = rk z ∧ rk (k.comp h).blot = 0 ∧
        rk h.blot = rk k.wipe := by
  rw [← h.inj, ← k.surj,(k.comp h).all_zero]
  constructor
  · intro p
    refine ⟨p.inj,p.surj, fun a m => (p.exact (h.mem m)).mpr ⟨a,m,rfl⟩,
      congrArg rk (ext_sub (Submodule.ext fun b => ?_))⟩
    rw [h.mem_blot,k.mem_wipe]
    constructor
    · rintro ⟨a,m,rfl⟩; exact ⟨h.mem m,(p.exact (h.mem m)).mpr ⟨a,m,rfl⟩⟩
    · exact fun v => (p.exact v.1).mp v.2
  rintro ⟨inj,surj,zero,r⟩
  have e : h.blot = k.wipe := by
    apply eq_of_le_of_rk_ge _ r.ge
    apply sub_le.mp; intro b m
    obtain ⟨a,n,rfl⟩ := h.mem_blot.mp m
    exact k.mem_wipe.mpr ⟨h.mem n,zero a n⟩
  refine ⟨inj,fun b m => ?_,surj⟩
  rw [← h.mem_blot,e,k.mem_wipe,and_iff_right m]

end Draw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

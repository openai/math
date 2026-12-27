module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.CanonLayer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.LayerSub
public import Mathlib.Basic.Complex.Basic

/-!
# Extending filtrations along a strict embedding

In application we have two filtered complexes and a map which is a strict
embedding for the weight filtration. If a secondary filtration step on
the target is either literally the image of the corresponding step on
the source, or everything on both sides, then the same is true on
each graded piece for weight. This criterion simplifies checks of
filtered quasi-isomorphism for our enlarged filtration.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace DG

open Function
variable {A B C : DG} {i j k m n : ℤ} {s : A.Sub} {t : B.Sub} {x : A} {y : B}

theorem Sub.layerSub_tail (s t : A.Sub) (i) :
    s.layerSub t (A.tail i) = (s.layer t).tail i := by
  unfold layerSub
  rw [comap_ι_tail, (s.π t).map_tail_surj (add_zero i) (s.surjective_π t)]

/-- A step t is the image of s under f, or s and t are both full. -/
def Grown (f : A.Hom B k) (s : A.Sub) (t : B.Sub) : Prop :=
  s.map f = t ∨ (s = ⊤ ∧ t = ⊤)

namespace Grown

variable {f : A.Hom B k}

theorem mem (h : Grown f s t) (hx : x ∈ s) : f x ∈ t := by
  rcases h with rfl | ⟨_, rfl⟩
  · exact ⟨x, hx, rfl⟩
  · exact Sub.mem_top

theorem comap (h : Grown f s t) (hf : Injective f) : t.comap f = s := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact Sub.comap_map_of_injective hf
  · exact Sub.comap_top

theorem qi (h : Grown f s t) (hf : Injective f) (qf : f.QI) :
    (f.restrict s t (fun _ => h.mem)).QI := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · apply Hom.qi_of_bijective
    refine ⟨fun _ _ e => Sub.dg_ext (hf (congrArg (s.map f).ι e)), ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · let p : ((⊤ : A.Sub).dg.Hom (⊤ : B.Sub).dg k) :=
      f.restrict ⊤ ⊤ (fun _ _ => Sub.mem_top)
    have top (D : DG) : (⊤ : D.Sub).ι.QI := Sub.qi_iff.mpr (by simp)
    apply ((top B).compose_left_iff (f := p)).mp
    have e : (⊤ : B.Sub).ι.compose p =
        (f.compose (⊤ : A.Sub).ι).cast (add_comm _ _) :=
      Hom.ext fun _ => rfl
    rw [e, Hom.qi_cast]
    exact qf.compose (top A)

theorem layer {a a₀ : A.Sub} {b b₀ : B.Sub} (h : Grown f s t)
    (top : ∀ x, f x ∈ b → x ∈ a) (F G) :
    Grown (f.layer a a₀ b b₀ F G) (a.layerSub a₀ s) (b.layerSub b₀ t) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · left
    apply le_antisymm
    · exact Sub.map_le.mpr (f.layerSub F G (fun x _ hx => ⟨x, hx, rfl⟩))
    · rintro _ ⟨⟨_, hy⟩, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a.π a₀ ⟨x, top x hy⟩, Sub.π_layerSub _ hx, f.layer_π ..⟩
  · right; simp

end Grown

section Involution

variable {s₀ u v : A.Sub} {c : A.Hom A}

theorem Hom.involutive_layer (hc : Involutive c) (F G) :
    Involutive (c.layer s s₀ s s₀ F G) := by
  intro x
  obtain ⟨x, rfl⟩ := s.surjective_π s₀ x
  rw [layer_π, layer_π]
  exact congrArg _ (Sub.dg_ext (hc _))

theorem Hom.mem_layer_involution (hc : Involutive c)
    (e : ∀ x, c x ∈ v ↔ x ∈ u) (F G x) :
    c.layer s s₀ s s₀ F G x ∈ s.layerSub s₀ v ↔ x ∈ s.layerSub s₀ u := by
  constructor
  · intro hx
    rw [← Hom.involutive_layer hc F G x]
    exact c.layerSub F G (fun y _ hy => (e (c y)).mp (by rwa [hc])) _ hx
  · exact c.layerSub F G (fun y _ => (e y).mpr) x

end Involution

end DG

end BSD.Plate

/-!
# Extension of a complex carrying log weights into a real complex
-/

namespace BSD.Plate

namespace Sheaf

open Function
open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : CMap Y X}
  {A B : Sheaf X} {A' B' : Sheaf Y} {x : X} {y : Y}
  {i j r p : ℤ}

structure Beam (A B : Sheaf X) where
  emit : A.Hom B
  bar : B.Hom B
  invol (x : X) : Involutive (bar x)
  scale : ℤ → A.Sub

namespace Beam

variable (b : Beam A B)

/-- Real enlargement of weights. -/
@[instance_reducible]
def W (r : ℤ) : B.Sub :=
  B.tau r ⊔ ((b.scale r).map b.emit ⊔ ((b.scale r).map b.emit).map b.bar)

/-- F on target: the strict image in positive filtration. -/
@[instance_reducible]
def F (p : ℤ) : B.Sub := if p ≤ 0 then ⊤ else (A.tail p).map b.emit

@[instance_reducible]
def G (p : ℤ) : B.Sub := (b.F p).map b.bar

theorem W_stalk (r x) :
    b.W r x = DG.annex (b.emit x) (b.bar x) (b.scale r x) r := rfl


theorem emit_w (r) : b.emit.Maps (b.scale r) (b.W r) :=
  fun _ _ hx => DG.Annex.send hx

theorem tau_le (r) : B.tau r ≤ b.W r := le_sup_left

theorem bar_w (r) : b.bar.Maps (b.W r) (b.W r) :=
  fun x _ hx => DG.Annex.conj (b.invol x) hx

theorem emit_f (p) : b.emit.Maps (A.tail p) (b.F p) := by
  unfold F
  split
  · exact fun _ _ _ => DG.Sub.mem_top
  · exact fun _ _ hx => ⟨_,hx,rfl⟩

theorem bar_fg (p) : b.bar.Maps (b.F p) (b.G p) :=
  fun _ _ hx => ⟨_,hx,rfl⟩

theorem bar_gf (p) : b.bar.Maps (b.G p) (b.F p) := by
  rintro x _ ⟨a,ha,rfl⟩
  rwa [b.invol x]

theorem f_top (hp : p ≤ 0) : b.F p = ⊤ := _root_.ite_eq_left hp

theorem g_top (hp : p ≤ 0) : b.G p = ⊤ := by
  rw [G,b.f_top hp,Sub.map_top,Map.range_eq_top]
  exact fun x => (b.invol x).surjective

theorem f_anti : Antitone b.F := by
  intro p q le
  rcases le_or_gt p 0 with h|h
  · rw [b.f_top h]; exact le_top
  · rw [F,F,_root_.ite_eq_right h.not_ge, _root_.ite_eq_right (h.trans_le le).not_ge]
    exact Sub.map_mono (A.tail_anti le)

theorem g_anti : Antitone b.G := fun _ _ le => Sub.map_mono (b.f_anti le)

abbrev grA (r) := (b.scale r).layer (b.scale (r-1))
abbrev gr (r) := (b.W r).layer (b.W (r-1))
abbrev grF (r p) := (b.W r).layerSub (b.W (r-1)) (b.F p)
abbrev grG (r p) := (b.W r).layerSub (b.W (r-1)) (b.G p)

theorem tail_grA (r p) :
    (b.scale r).layerSub (b.scale (r-1)) (A.tail p) = (b.grA r).tail p :=
  Sub.ext fun x => (b.scale r x).layerSub_tail _ _

abbrev ray (r) : (b.grA r).Hom (b.gr r) :=
  b.emit.layer _ _ _ _ (b.emit_w _) (fun x _ hx => b.emit_w _ x _ hx.2)

abbrev mirror (r) : (b.gr r).Hom (b.gr r) :=
  b.bar.layer _ _ _ _ (b.bar_w _) (fun x _ hx => b.bar_w _ x _ hx.2)

theorem ray_f (r p) : (b.ray r).Maps ((b.grA r).tail p) (b.grF r p) := by
  rw [← b.tail_grA]
  exact (b.emit_f p).layerSub _ _

theorem mirror_fg (r p) : (b.mirror r).Maps (b.grF r p) (b.grG r p) :=
  (b.bar_fg p).layerSub _ _

theorem mirror_gf (r p) : (b.mirror r).Maps (b.grG r p) (b.grF r p) :=
  (b.bar_gf p).layerSub _ _

theorem mirror_invol (r x) : Involutive (b.mirror r x) := by
  rw [mirror,Map.layer_apply]
  exact DG.Hom.involutive_layer (b.invol x) _ _

structure Morphism (b' : Beam A' B') (u : A.Map f A') (v : B.Map f B') : Prop where
  emit (y : Y) (a : A.stalk (f y)) : v y (b.emit (f y) a) = b'.emit y (u y a)
  bar (y : Y) (a : B.stalk (f y)) : v y (b.bar (f y) a) = b'.bar y (v y a)
  scale (r : ℤ) : u.Maps (b.scale r) (b'.scale r)

namespace Morphism

variable {b} {b' : Beam A' B'} {u : A.Map f A'} {v : B.Map f B'}
  (m : b.Morphism b' u v)
include m

theorem maps_w (r) : v.Maps (b.W r) (b'.W r) :=
  fun y _ hx => DG.Annex.natural _ _ (m.scale r y) (m.emit y) (m.bar y) hx

theorem maps_f (p) : v.Maps (b.F p) (b'.F p) := by
  unfold F
  split
  · exact fun _ _ _ => DG.Sub.mem_top
  · rintro y _ ⟨a,ha,rfl⟩
    exact ⟨_,(u y).mem_tail₀ ha,(m.emit y a).symm⟩

theorem maps_g (p) : v.Maps (b.G p) (b'.G p) := by
  rintro y _ ⟨a,ha,rfl⟩
  exact ⟨_,m.maps_f p y a ha,(m.bar y a).symm⟩

end Morphism

section

variable [∀ x, Module ℂ (A.stalk x)] [∀ x, Module ℂ (B.stalk x)]

class Chromatic : Prop where
  emit_linear' : b.emit.Linear ℂ
  bar_semilinear' : b.bar.Semilinear (starRingEnd ℂ)
  scale_linear (r : ℤ) : (b.scale r).Linear ℂ

attribute [instance] Chromatic.scale_linear

variable [b.Chromatic]

theorem emit_linear : b.emit.Linear ℂ := Chromatic.emit_linear'
theorem bar_semilinear : b.bar.Semilinear (starRingEnd ℂ) := Chromatic.bar_semilinear'

instance [B.Linear ℂ] (r) : (b.W r).Linear ℂ :=
  ⟨fun x => DG.Annex.linear (b.emit_linear x) (b.bar_semilinear x)
    (fun z => ⟨star z,star_star z⟩) _⟩

instance [A.Linear ℂ] (p) : (b.F p).Linear ℂ := by
  unfold F
  split
  · infer_instance
  · exact Sub.linear_map b.emit_linear

instance [A.Linear ℂ] (p) : (b.G p).Linear ℂ :=
  Sub.semilinear_map b.bar_semilinear (fun z => ⟨star z,star_star z⟩)

theorem ray_linear [B.Linear ℂ] (r) : (b.ray r).Linear ℂ :=
  b.emit_linear.layer _ _ _ _ _ _

theorem mirror_semilinear [B.Linear ℂ] (r) :
    (b.mirror r).Semilinear (starRingEnd ℂ) :=
  b.bar_semilinear.layer _ _ _ _ _ _

end

structure Regular : Prop where
  ge_A : A.GE 0
  ge_B : B.GE 0
  le_A : ∃ i, A.LE i
  le_B : ∃ i, B.LE i
  injective : b.emit.Injective
  tau_le (r : ℤ) : A.tau r ≤ b.scale r
  mono : Monotone b.scale
  neg {r : ℤ} : r < 0 → b.scale r = ⊥

namespace Regular

variable {b} (h : b.Regular)
include h

theorem w_mono : Monotone b.W :=
  fun _ _ le x => DG.Annex.mono (h.mono le x) le

theorem w_bot (hr : r < 0) : b.W r = ⊥ := by
  rw [W,h.neg hr, tau_eq_bot (h.ge_B.mono (by omega))]
  simp

theorem w_top : ∃ r, b.W r = ⊤ := by
  obtain ⟨r,le⟩ := h.le_B
  exact ⟨r, top_le_iff.mp ((tau_eq_top.mpr le) ▸ b.tau_le r)⟩

theorem scale_top : ∃ r, b.scale r = ⊤ := by
  obtain ⟨r,le⟩ := h.le_A
  exact ⟨r, top_le_iff.mp ((tau_eq_top.mpr le) ▸ h.tau_le r)⟩

theorem f_bot : ∃ p, b.F p = ⊥ := by
  obtain ⟨r,le⟩ := h.le_A
  refine ⟨max r 0 + 1,?_⟩
  rw [F,_root_.ite_eq_right (by omega),tail_eq_bot.mpr (le.mono (by omega)),Sub.map_bot]

theorem g_bot : ∃ p, b.G p = ⊥ := by
  obtain ⟨p,hp⟩ := h.f_bot
  exact ⟨p,by rw [G,hp,Sub.map_bot]⟩

theorem grown (x p) : DG.Grown (b.emit x) (A.tail p x) (b.F p x) := by
  unfold F
  split
  · rename_i hp
    rw [tail_eq_top.mpr (h.ge_A.mono hp)]
    right; exact ⟨rfl,rfl⟩
  · left; rfl

end Regular

end Beam

end Sheaf

end BSD.Plate

/-!
# Layer comparison along the beam map
-/

namespace BSD.Plate

namespace Sheaf

open Function
open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : CMap Y X}
  {A B : Sheaf X} {A' B' : Sheaf Y} {x : X} {y : Y}
  {i j r p : ℤ}

/-- A sheaf with all cohomology concentrated in the indicated degree. -/
def Spotlight (A : Sheaf X) (r : ℤ) : Prop :=
  ∀ x, (A.stalk x).H.Single r

namespace Beam

variable (b : Beam A B)

def Separate : Prop :=
  ∀ x, DG.Annex.Separate (b.emit x) (b.bar x) 0

structure Clear : Prop extends b.Regular where
  separate : b.Separate
  canon (x : X) (r : ℤ) : (b.scale r x).Canon r
  qi_emit (x : X) : (b.emit x).QI

namespace Clear

variable {b} (h : b.Clear)
include h

theorem w_good (x r) :
    (b.W r x).comap (b.emit x) = b.scale r x ∧ (b.W r x).Canon r :=
  DG.Annex.good (h.injective x) (h.separate x) (h.canon x r) fun hr => by rw [h.neg hr]; rfl

theorem w_comap (x r a) : b.emit x a ∈ b.W r x ↔ a ∈ b.scale r x := by
  rw [← (h.w_good x r).1]
  rfl

theorem w_canon (x r) : (b.W r x).Canon r := (h.w_good x r).2

theorem spotA (r) : (b.grA r).Spotlight r :=
  fun x => (h.canon x r).layer_single (h.mono (by omega) x) (h.canon x (r-1))

theorem spot (r) : (b.gr r).Spotlight r :=
  fun x => (h.w_canon x r).layer_single (h.w_mono (by omega) x) (h.w_canon x (r-1))

theorem qi_w (r x) : (b.emit.subMap _ _ (b.emit_w r) x).QI :=
  (h.canon x r).restrict_qi (h.w_canon x r) (h.qi_emit x) (b.emit_w r x)

theorem qi_f (p x) : (b.emit.subMap _ _ (b.emit_f p) x).QI :=
  (h.grown x p).qi (h.injective x) (h.qi_emit x)

theorem qi_ray (r x) : (b.ray r x).QI :=
  (b.emit x).qi_layer (h.mono (by omega) x) (h.w_mono (by omega) x)
    (b.emit_w r x) (b.emit_w (r-1) x) (h.qi_w r x) (h.qi_w _ x)

theorem injective_ray (r) : (b.ray r).Injective := by
  rw [ray,Map.layer_injective]
  exact fun x _ _ => (h.w_comap x _ _).mp

theorem grown_ray (r x p) :
    DG.Grown (b.ray r x) ((b.grA r).tail p x) (b.grF r p x) := by
  rw [← b.tail_grA,ray,Map.layer_apply]
  exact (h.grown x p).layer (fun a => (h.w_comap x r a).mp) _ _

theorem qi_ray_f (r p x) : ((b.ray r).subMap _ _ (b.ray_f r p) x).QI :=
  (h.grown_ray r x p).qi (h.injective_ray r x) (h.qi_ray r x)

end Clear

end Beam

end Sheaf

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

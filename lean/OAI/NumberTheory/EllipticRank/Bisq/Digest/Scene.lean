module
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Screen

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

/-- Data complementary to the ear coordinate. -/
abbrev Scene (E : EC.Env) := Tile ×ᵢ Facade E ×ᵢ Registry E ×ᵢ Radio.Dirt

@[internal] def hue (c : Scene E) := ifst (isnd c)

@[internal] def seat (c : Scene E) (i : Ear E) : Actor E :=
  satActor (ifst c) (ifst (isnd (isnd c))) (isnd (isnd (isnd c))) i

@[simp] theorem seen_seat (c : Scene E) (i : Ear E) : seen (seat c i) = i := by simp [seat]

@[simp] theorem seat_tile (c : Scene E) (i : Ear E) : ifst (seat c i) = ifst c := by simp [seat]

@[internal] def watch (c : Scene E) (i : Ear E) : Span E :=
  ipair (hue c) (seat c i)

theorem watch_avg {g : Scale} (f : Span E → g.R) (l : Legal f) :
    ravg f = ravg fun c => ravg fun i => f (watch c i) := by
  let k := opack (fun x : Scene E ×ᵢ Ear E => watch (ifst x) (isnd x))
  have bij : Function.Bijective k := by
    unfold Function.Bijective Function.Injective Function.Surjective
    standardize
    constructor
    · rintro ⟨⟨t,f,r,d⟩,i⟩ ⟨⟨t',f',r',d'⟩,i'⟩ e
      obtain ⟨rfl,h⟩ := Prod.mk.inj e
      have h' : (t,r,d,i) = (t',r',d',i') := (Rack.stationSeat ..).injective h
      cases h'; rfl
    · rintro ⟨f,a⟩
      obtain ⟨⟨t,r,d,i⟩,rfl⟩ := (Rack.stationSeat ..).surjective a
      exact ⟨((t,f,r,d),i),rfl⟩
  rw [← ravg_reindex k (by legal) bij l,ravg_prod (by legal)]
  have eq c i : k (ipair c i) = watch c i := by standardize; rfl
  simp only [eq]

variable {I : NSA.Obj.{0}}

@[internal] def scene (x : Film E I) (c : Scene E) : OnEar E I :=
  opack fun i => x (watch c i)

@[simp] theorem scene_eval (x : Film E I) (c i) :
    scene x c i = x (watch c i) := by standardize; rfl

namespace Pad

/-- The scene has these dabs and this show. -/
def Sceneplays (p : Pad z I) (X : z.Z.Pt) (x : Scene z.E → z.Z.Pt) :=
  ∃ v, p.showreel v = X ∧ ∀ c, p.dab (scene v c) = x c

namespace Sceneplays

open Arena.Pt

variable {p : Pad z I} {X Y W : z.Z.Pt} {x y w : Scene z.E → z.Z.Pt}
variable (h : p.Sceneplays X x) (k : p.Sceneplays Y y)

include h

theorem legal : Legal x := by
  obtain ⟨v,_,e⟩ := h
  rw [← funext e]; legal

include k

theorem pair : X.pair Y = ravg fun c => (x c).pair (y c) := by
  obtain ⟨v,rfl,e⟩ := h
  obtain ⟨u,rfl,e'⟩ := k
  rw [pair_show,watch_avg]
  swap
  · legal
  simp only [← e,← e',pair_dab,scene_eval]

theorem tail (a) : X.tail Y a ^ 2 = ravg fun c => (x c).tail (y c) a ^ 2 := by
  obtain ⟨v,rfl,e⟩ := h
  obtain ⟨u,rfl,e'⟩ := k
  rw [tail_show,watch_avg]
  swap
  · legal
  simp only [← e,← e',tail_dab,scene_eval]

theorem d : X.d Y ^ 2 = ravg fun c => (x c).d (y c) ^ 2 := by
  have lx : Legal x := h.legal
  have ly : Legal y := k.legal
  rw [d_sq_pair,h.pair h,k.pair k,h.pair k]
  focus_sum; intro; rw [d_sq_pair]

theorem add (m : p.Sceneplays W w) (e : ∀ c, w c = x c + y c) : W = X + Y := by
  have lx : Legal x := h.legal
  have ly : Legal y := k.legal
  have lw : Legal w := m.legal
  symm
  rw [← d_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [d_sq,norm_add_sq,← pair_self,← pair_self,← pair_self]
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (X.pair_superadd Y W) (by rtrop : (0 : topS.R) ≤ 2)) _)
  rw [h.pair h,k.pair k,h.pair k,m.pair m,h.pair m,k.pair m]
  focus_sum
  intro i
  rw [e]
  flat (x i) (y i)
  cash

theorem d_trap :
    ∃ c c', (x c).d (y c) ≤ X.d Y ∧ X.d Y ≤ (x c').d (y c') := by
  have lx : Legal x := h.legal
  have ly : Legal y := k.legal
  obtain ⟨c,c',a,b⟩ := ravg_trap (fun c => (x c).d (y c) ^ 2)
  rw [← h.d k] at a b
  exact ⟨c,c',(sq_le_sq₀ (d_nonneg ..) (d_nonneg ..)).mp a,
    (sq_le_sq₀ (d_nonneg ..) (d_nonneg ..)).mp b⟩

theorem tail_trap (t) :
    ∃ c, X.tail Y t ≤ (x c).tail (y c) t := by
  have lx : Legal x := h.legal
  have ly : Legal y := k.legal
  obtain ⟨_,c,_,a⟩ := ravg_trap (fun c => (x c).tail (y c) t ^ 2)
  rw [← h.tail k] at a
  exact ⟨c,(sq_le_sq₀ (tail_nonneg ..) (tail_nonneg ..)).mp a⟩

theorem pair_trap :
    ∃ c c', (x c).pair (y c) ≤ X.pair Y ∧ X.pair Y ≤ (x c').pair (y c') := by
  have lx : Legal x := h.legal
  have ly : Legal y := k.legal
  rw [h.pair k]
  exact ravg_trap _

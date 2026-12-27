module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Seat.Pair

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open MarkDivision Function

namespace FrameGrid.Seat

variable {R A : Type} [CommRing R] [AddCommGroup A]
variable {P : FrameGrid R A A} {r : ℕ}
variable {S B : Type} [CommRing S] [AddCommGroup B] {Q : FrameGrid S B B}
variable {M : Seat P r} {N : Seat Q r} {n : ℕ}

/-- Homomorphism of grids preserving markings. -/
structure Arrow (M : Seat P r) (N : Seat Q r) where
  unit : Rˣ →* Sˣ
  g : A →+ B
  f : P.Hom Q unit g g
  maps (i j) : f.app (M.h i j) = N.h i j

namespace Arrow

variable (a : M.Arrow N)

@[simp] lemma g_y (i) : a.g (M.y i) = N.y i := by
  rw [← M.fst i i, ← a.f.fst_app, a.maps,N.fst]

@[simp] lemma g_point (y) : a.g (M.point y) = N.point y := by simp [point,dot_apply]

def points : M.J →+ N.J :=
  AddMonoidHom.mk' (fun x => ⟨a.g x.base,fun i => a.f.app (x.frame i), by simp,by simp⟩)
    (fun _ _ => BlochPt.ext (map_add ..) (funext fun _ => a.f.app_h (by simp)))

@[simp] lemma points_base (x) : (a.points x).base = a.g x.base := rfl
@[simp] lemma points_frame (x i) : (a.points x).frame i = a.f.app (x.frame i) := rfl

lemma app_eval (x y) : a.f.app (x.eval y) = (a.points x).eval y := by
  unfold BlochPt.eval
  rw [a.f.app_v_sum (by simp)]
  simp

@[simp] lemma points_hit (i) : a.points (M.hit i) = N.hit i := by
  ext <;> simp [a.maps]

@[simp] lemma points_u (y) : a.points (M.u y) = N.u y := by simp [u,dot_apply]

lemma points_tor (t) : a.points (M.tor t) = N.tor (fun i => a.unit.toAdditive (t i)) := by
  refine BlochPt.ext (by simp [tor]) (funext fun i => ?_)
  rw [points_frame,tor,BlochPt.torus_frame,a.f.app_smul,a.f.app_h_zero,a.g_y]
  rfl

abbrev wmap (n : ℕ) : M.GroupW n →+ N.GroupW n := send n a.points a.points_u

lemma points_injective (hu : Injective a.unit) (hg : Injective a.g) : Injective a.points :=
  fun _ _ h => BlochPt.ext (hg congr(($h).base))
    (funext fun i => a.f.injective hu hg hg congr(($h).frame i))

/-- The integral-source case. -/
lemma wmap_bijective (hs : Surjective (BlochPt.base (P := P) (q := M.y)))
    (hu : Injective a.unit) (hg : Bijective a.g)
    (hroot : ∀ x : Sˣ, (∃ b, a.unit b = x ^ n) → ∃ c, a.unit c = x) :
    Bijective (a.wmap n) := by
  have hi := a.points_injective hu hg.injective
  refine ⟨send_injective _ _ _ hi, ?_⟩
  intro w
  obtain ⟨d,rfl⟩ := emit_onto w
  obtain ⟨b,hb⟩ := hg.surjective d.pt.base
  obtain ⟨x,rfl⟩ := hs b
  obtain ⟨t,ht⟩ := BlochPt.exists_torus_add (x := a.points x) (y := d.pt) hb
  have h : (M.u d.y).base = (n • x).base := by
    apply hg.injective
    rw [u_base,g_point,BlochPt.nsmul_base,map_nsmul,hb,bound_base]

  obtain ⟨t',ht'⟩ := BlochPt.exists_torus_add h.symm
  have e := congrArg a.points ht'
  rw [map_add,map_nsmul,a.points_u,← d.bound,← ht,smul_add,add_left_inj,
      ← map_nsmul,a.points_tor] at e
  have eq := BlochPt.torus_injective _ _ e
  choose f hf using fun i => hroot (t i).toMul ⟨(t' i).toMul,congrFun eq i⟩
  let z := M.tor (fun i => .ofMul (f i)) + x
  have hz : a.points z = d.pt := by
    unfold z
    rw [map_add,a.points_tor,← ht]
    exact congrArg (fun s => N.tor s + a.points x) (funext fun i => Additive.toMul.injective (hf i))
  have k : n • z = M.u d.y := hi (by rw [map_nsmul,hz,d.bound,a.points_u])
  exact ⟨emit ⟨d.y,z,k⟩,(send_emit ..).trans (congrArg emit (Rep.ext rfl hz))⟩

lemma map_pair (m : Mirror M) (m' : Mirror N)
    (h : ∀ x, a.f.app (m.reflect x) = m'.reflect (a.f.app x)) (w z : M.GroupW n) :
    a.unit (m.pair w z).toMul = (m'.pair (a.wmap n w) (a.wmap n z)).toMul := by
  obtain ⟨d,rfl⟩ := emit_onto w
  obtain ⟨e,rfl⟩ := emit_onto z
  obtain ⟨t⟩ := m.populated d e
  rw [m.pair_emit,wmap,send_emit,send_emit,m'.pair_emit,m.by_datum d e t,map_div]
  symm
  apply m'.raw_eq _ _ (x := a.f.app t.x) (by simp [t.left]) (by simp [t.right])
  · rw [← a.f.app_h_mul,t.hor,a.f.app_smul,h,a.app_eval]
    rfl
  · rw [← a.f.app_v_mul,t.vert,a.f.app_smul,a.app_eval]
    rfl

lemma tors_bijective [NeZero n] (h : Bijective (a.wmap n)) :
    Bijective (ntors.map n a.points) := by
  constructor
  · intro x y e
    exact incl_injective n M.u (h.injective (by rw [wmap,send_incl,send_incl,e]))
  · intro y
    obtain ⟨w,hw⟩ := h.surjective (incl n N.u y)
    have hl := congrArg leaf hw
    rw [wmap,leaf_send] at hl
    have hz := (exact_incl_leaf n N.u _).mpr ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (exact_incl_leaf n M.u _).mp (hl.trans hz)
    exact ⟨x,incl_injective n N.u ((send_incl ..).symm.trans hw)⟩

variable (f : Arrow M M) (f' : Arrow N N)
    (hff : ∀ x, a.points (f.points x) = f'.points (a.points x))

abbrev motion (n : ℕ) := delta n f.points f.points_u

include hff

lemma motion_wmap (w : M.GroupW n) :
    f'.motion n (a.wmap n w) = ntors.map n a.points (f.motion n w) := by
  obtain ⟨d,rfl⟩ := emit_onto w
  apply Subtype.ext
  rw [motion,wmap,send_emit,delta_emit,repMap_pt,ntors.map_val,motion,delta_emit,map_sub,hff]

lemma motion_onto [NeZero n] (h : Bijective (a.wmap n)) :
    Surjective (f.motion n) ↔ Surjective (f'.motion n) := by
  unfold Surjective
  rw [(a.tors_bijective h).surjective.forall]
  apply forall_congr' fun t => ?_
  rw [h.surjective.exists]
  apply exists_congr fun w => ?_
  rw [a.motion_wmap f f' hff,(a.tors_bijective h).injective.eq_iff]

end Arrow

end FrameGrid.Seat

open FrameGrid

namespace Biext

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {r : ℕ}
variable {A : GS R} (P : Biext A A) (M : (P.obj (.id _)).Seat r)
variable {f : R →+* S} {g : R →+* T}

/-- Moving markings from the base. -/
@[instance_reducible]
def moveSeat (f : R →+* S) : M.Arrow (P.atSeat M f) :=
  ⟨_,_,P.mapHom f rfl,fun _ _ => rfl⟩

/-- Moving markings further. -/
@[instance_reducible]
def stepSeat (i : S →+* T) (hi : i.comp f = g) :
    (P.atSeat M f).Arrow (P.atSeat M g) :=
  ⟨_,_,P.mapHom i hi,fun u v => by
    change P.map i hi (P.map f rfl (M.h u v)) = P.map g rfl (M.h u v)
    subst g; exact P.map_map f rfl i rfl _⟩

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

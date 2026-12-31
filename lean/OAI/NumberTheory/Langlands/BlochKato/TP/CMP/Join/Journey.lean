module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Long
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Low

/-!
# The join retraction and edge detection

Go from a firm test to a tiny one, and then back to full faces.
In particular firm restriction is bijective in degree one and injective
in degree two (for at least three labels). This detects edge cocycles.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

variable {I : Finset ℕ} {P : Plan I} {b : ℕ → ℝ} {h U : ℝ}

structure Journey (S : Spring P b h U) where
  K : Finset ℕ
  size : K.card = I.card
  camp : Camp b h K I.card
  trip : Trip S camp.test
  trail : Trail I camp

theorem Spring.journey (S : Spring P b h U) (width : ∀ i, 0 < b i) (hp : 0 < h) :
    Nonempty (Journey S) := by
  obtain ⟨K,out,e⟩ := (Set.infinite_univ.sdiff I.finite_toSet).exists_subset_card_eq I.card
  have d : Disjoint I K := disjoint_right.mpr fun _ i ↦ (out i).2
  obtain ⟨n⟩ := S.nest K
  obtain ⟨C,tiny⟩ := Camp.find b hp K I.card n.pos
  obtain ⟨t⟩ := n.trip width d tiny
  obtain ⟨r⟩ := C.trail d.symm
  exact ⟨K,e,C,t,r⟩

namespace Journey

variable {S : Spring P b h U} (J : Journey S) {X Y : Sys R Area} {e : ℤ}

def first (p : X.Palm b h) (lo : e < I.card) :=
  J.trip.send 0 0 p lo

def second (p : X.Palm b h) (lo : e < I.card) :=
  J.trail.bridge.transfer (J.trail.active p) (show e < J.K.card by rwa [J.size])


/-- The natural retraction supplied by the join argument. -/
def back (p : X.Palm b h) (lo : e < I.card) :
    (X.cx P).H e →ₗ[R] X.formal.H e :=
  (LinearEquiv.ofBijective _ ((p.omission I).bij e lo)).symm.toLinearMap.comp
    ((J.second p lo).comp (J.first p lo))

theorem back_eq (p : X.Palm b h) (lo : e < I.card) (x) :
    (X.project (.full I)).H e (J.back p lo x) = J.second p lo (J.first p lo x) := by
  exact (LinearEquiv.ofBijective _ ((p.omission I).bij e lo)).apply_symm_apply _

theorem back_zero (p : X.Palm b h) (lo : e < I.card) (x)
    (hx : J.first p lo x = 0) : J.back p lo x = 0 := by
  apply (p.omission I).inj e lo.le
  rw [back_eq,hx,map_zero,map_zero]

theorem back_proj (p : X.Palm b h) (lo : e < I.card) (x) :
    J.back p lo ((X.project P).H e x) = x := by
  apply (p.omission I).inj e lo.le
  rw [back_eq,first,Trip.send,Bridge.proj,second,Bridge.proj]

theorem natural (f : X.Hom Y) (p : X.Palm b h) (q : Y.Palm b h)
    (lo : e < I.card) (x) :
    J.back q lo ((f.cx P).H e x) = f.formal.H e (J.back p lo x) := by
  apply (q.omission I).inj e lo.le
  rw [back_eq, ← LinearMap.comp_apply ((Y.project _).H e), ← Hom.comp_H,
    ← f.cx_project, Hom.comp_H,LinearMap.comp_apply,back_eq]
  unfold first Trip.send second
  rw [Bridge.natural,Bridge.natural]

theorem back_injective_one (p : X.Palm b h) (lo : (1:ℤ) < I.card) :
    Injective (J.back p lo) := by
  have ne := card_pos.mp (show 0 < I.card by omega)
  have ne' := card_pos.mp (show 0 < J.K.card by rw [J.size]; omega)
  have i : Injective (J.first p lo) :=
    Bridge.injective _ (J.trip.spies p ne') (J.trip.active _ _ p) lo
  have k : Injective (J.second p lo) :=
    Bridge.injective _ (J.trail.spies p ne) (J.trail.active p) (by rwa [J.size])
  intro x y e
  apply i
  apply k
  rw [← back_eq, ← back_eq, e]

end Journey

theorem fromBlock (P : Plan I) : (Plan.full I).Arrow P :=
  ⟨le_rfl,fun _ ↦ P.bound⟩

namespace Firm
variable {X : Sys R Area} {pad : ℕ → Win}

theorem injective (f : Firm P b h pad) (p : X.Palm b h) (e : ℤ) (lo : e < I.card) :
    Injective ((X.restrict (fromBlock P)).H e) := by
  intro x y g
  obtain ⟨U,_,S⟩ := spring f
  obtain ⟨J⟩ := S.some.journey p.width p.horizon
  obtain ⟨a,rfl⟩ := (p.omission I).surj e lo x
  obtain ⟨c,rfl⟩ := (p.omission I).surj e lo y
  simp only [← LinearMap.comp_apply,← Hom.comp_H, X.restrict_project] at g
  have q := congrArg (J.back p lo) g
  rw [J.back_proj,J.back_proj] at q
  rw [q]

theorem surjective (f : Firm P b h pad) (p : X.Palm b h) (lo : (1:ℤ) < I.card) :
    Surjective ((X.restrict (fromBlock P)).H 1) := by
  intro x
  obtain ⟨U,_,S⟩ := spring f
  obtain ⟨J⟩ := S.some.journey p.width p.horizon
  refine ⟨(X.project _).H 1 (J.back p lo x), ?_⟩
  apply J.back_injective_one p lo
  rw [← LinearMap.comp_apply ((X.restrict _).H 1), ← Hom.comp_H,X.restrict_project,J.back_proj]

theorem detects_two (f : Firm P b h pad) (p : X.Palm b h) (many : 3 ≤ I.card)
    (x : X.block I) (c : (X.block I).d x = 0) (d : (X.block I).p 2 x = x)
    (zero : (X.restrict (fromBlock P)).f x = 0) :
    x = 0 := by
  let g := X.restrict (fromBlock P)
  have q : (X.block I).cls 2 x = 0 := by
    apply f.injective p 2 (by omega)
    rw [map_zero,Hom.H_cls _ _ c,zero,cls_zero]
  obtain ⟨y,k,v⟩ := (X.block I).exists_primitive 1 (show (1:ℤ)+1=2 from rfl) d c q
  have closed : (X.cx P).d (g.f y) = 0 := by
    rw [g.d_f,v]; exact zero
  obtain ⟨z,r⟩ := f.surjective p (by omega) ((X.cx P).cls 1 (g.f y))
  obtain ⟨a,ka,ca,rfl⟩ := (X.block I).exists_cls z
  have e : g.f a = g.f y := by
    rw [Hom.H_cls _ _ ca] at r
    apply sub_eq_zero.mp
    apply X.cls_one P.scene (fun h ↦ not_nonempty_empty h.1)
    · rw [map_sub,g.homog ka,g.homog k]
    · rw [map_sub,g.cycle ca,closed,sub_self]
    · rw [cls_sub _ _ (g.cycle ca) closed]
      exact sub_eq_zero.mpr r
  have ay : a = y := by
    apply X.ext_one _ _ _ ka k
    intro i l
    apply (X.bijective_res (P.bound l.down) (f.one i l.down).ge).1
    exact (X.restrict_apply (fromBlock P) a {i} l).symm.trans
      ((congrArg (fun t ↦ t {i} l) e).trans (X.restrict_apply (fromBlock P) y {i} l))
  rw [← v,← ay,ca]

end Firm

def Accepts (pad : ℕ → Win) (D : Fan) : Prop :=
  ∀ x d, Under pad x D.face d → x ∈ D.mask

def wall (I : Finset ℕ) (pad : ℕ → Win) : Plan I where
  area s _ := Area.full s ⊓ ⨅ D : Fan, ⨅ _ : D.face ⊆ s, ⨅ _ : Accepts pad D, D.area
  bound _ := inf_le_left
  anti _ _ h := inf_le_inf (Area.full_anti h) (iInf_mono (fun _ ↦
    le_iInf (fun e ↦ iInf_le _ (e.trans h))))

theorem firm_wall {pad : ℕ → Win} (sm : ∀ i ∈ I, (pad i).Short h)
    (mass : ∀ i ∈ I, b i < (pad i).mass) :
    Firm (wall I pad) b h pad where
  small := sm
  mass := mass
  one i p := by
    apply le_antisymm ((wall I pad).bound p)
    refine le_inf le_rfl (le_iInf (fun D ↦ le_iInf (fun e ↦ le_iInf (fun _ ↦ ?_))))
    have eq : D.face = {i} :=
      (subset_singleton_iff.mp e).resolve_left (nonempty_iff_ne_empty.mp ⟨_,D.rooted⟩)
    exact (vertex_full D eq).ge
  fits _ _ D sub g := by
    refine le_inf (Fan.area_le_full.mpr sub)
      (le_iInf (fun E ↦ le_iInf (fun e ↦ le_iInf (fun a ↦ ?_))))
    refine Fan.area_mono ⟨e.trans sub,fun x hx ↦ ?_⟩
    obtain ⟨d,k⟩ := g x hx
    exact a x d (fun i hi ↦ k i (e hi))

theorem edge (X : Sys R Area) {b h} (p : X.Palm b h)
    (J : Finset ℕ) (many : 3 ≤ J.card)
    (x : X.block J) (cycle : (X.block J).d x = 0) (deg : (X.block J).p 2 x = x)
    (pad : ℕ → Win) (small : ∀ i ∈ J, (pad i).Short h)
    (mass : ∀ i ∈ J, b i < (pad i).mass)
    (tests : ∀ i ∈ J, ∀ j ∈ J, i < j → ∀ hs : Live ↑J {i,j},
      ∃ D : Fan, ∃ e : D.face = {i,j},
        (∀ z : Box, z.a i < pad i (z.t i) → z.a j < pad j (z.t j) → z ∈ D.mask) ∧
        X.res (Fan.area_le_full.mpr e.ge) (x {i,j} ⟨hs⟩) = 0) :
    x = 0 := by
  let W := wall J pad
  let f := X.restrict (fromBlock W)
  apply (firm_wall small mass).detects_two p many x cycle deg
  apply X.ext_two _ _ _ (f.homog deg) (map_zero _)
  intro i j lt hj
  have l := hj.down
  obtain ⟨D,e,g,z⟩ := tests i (l.2 (mem_insert_self ..)) j
    (l.2 (by simp)) lt l
  have a : Accepts pad D := by
    intro y d k
    rw [e] at k
    let t : Box := { y with t := fun n ↦ y.t n - d }
    have v := g t (k i (by simp)) (k j (by simp))
    intro n hn
    have eq : t.lag n D.root = y.lag n D.root := by simp [Box.lag,t]
    rw [← eq]
    exact v n hn
  have w : W.area {i,j} l ≤ D.area :=
    inf_le_of_right_le (iInf_le_of_le D (iInf_le_of_le e.le (iInf_le _ a)))
  rw [X.restrict_apply, ← X.res_res w (Fan.area_le_full.mpr e.ge), z, map_zero]
  rfl

end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Visor

/-!
# Pull the division cover up to the elliptic powers

This is the space on which to make the arithmetic single moment
before tracing. Use full level to present points.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {d₀ : Smoother s}
variable (r : Shard d₀)

namespace Shard

variable (j t : ℕ)

lemma veilSmooth : QP.FiberSmooth (foot (s.D 0) t) (r.blind 0 j) :=
  (r.blind_cover 0 j).fiberSmooth' _

/-- Pullback of division cover. -/
def veil := QP.fiberProd _ _ (r.veilSmooth j t)

def drape : r.veil j t ⟶ vine (s.D 0) t := QP.fiberFst _

def hem : r.veil j t ⟶ r.visor 0 j := QP.fiberSnd _

lemma veilPB : QP.PB (r.drape j t) (r.hem j t) (foot _ _) (r.blind _ _) :=
  QP.fiberSquare _

lemma drape_cover : (r.drape j t).IsEtCover :=
  (r.blind_cover 0 j).pull (r.veilPB j t).flip

/-- Unit on the division cover. -/
def velvet : r.veil j t ⟶ QP.gm ℚ :=
  r.hem j t ≫ r.disc (Nat.zero_le j)

/-- The covering from full level. -/
def mask : vine (s.D j) t ⟶ r.veil j t := QP.fiberLift _
  (down (s.base j) t) (foot (s.D j) t ≫ r.across (Nat.zero_le j))
  (by rw [down_foot,Category.assoc,r.across_blind])

lemma mask_drape : r.mask j t ≫ r.drape j t = down (s.base j) t := rfl

lemma mask_hem : r.mask j t ≫ r.hem j t = foot (s.D j) t ≫ r.across (Nat.zero_le j) := rfl

lemma mask_velvet : r.mask j t ≫ r.velvet j t = foot (s.D j) t ≫ r.gem j := by
  rw [velvet,← Category.assoc,r.mask_hem,Category.assoc,r.across_disc]

lemma mask_cover : (r.mask j t).IsEtCover :=
  .of_comp (by rw [r.mask_drape]; exact down_cover _ _) (r.drape_cover j t)

variable {j t} (b : ℚ →+* ℂ)

lemma drape_mask_ch (m) {z : ℂ} (hz : 0 < z.im) (x) :
    (r.drape j t).hom.app b ((r.mask j t).hom.app b (ch b m z x)) =
      ch b (redLabel (s.base j) m) z x :=
  down_ch _ _ _ hz x

lemma hem_mask_ch (m) {z : ℂ} (hz : 0 < z.im) (x) :
    (r.hem j t).hom.app b ((r.mask j t).hom.app b (ch b m z x)) =
      shadePt b _ z _ (r.spot_high (Nat.zero_le j) m) := by
  rw [← Sch.comp_app,← QP.comp_hom,r.mask_hem,QP.comp_hom,Sch.comp_app,
    foot_ch _ _ hz,r.across_rootPt _ _ _ hz]

variable (j)

/-- A chart on the veil. -/
def veilPt (M : Label (s.D 0)) (z : ℂ) (x : Fin t → Tor)
    (v) (hv : (p.val ^ j) • v = spot M (r.P 0)) : (r.veil j t).space.pt b :=
  (r.mask j t).hom.app b (ch b (r.lift_spot (Nat.zero_le j) M v hv).choose z x)

lemma drape_veilPt (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) (v)
    (hv : (p.val ^ j) • v = spot M (r.P 0)) :
    (r.drape j t).hom.app b (r.veilPt j b M z x v hv) = ch b M z x := by
  rw [veilPt,drape_mask_ch _ _ _ hz]
  exact congrArg (fun m => ch b m z x) (r.lift_spot (Nat.zero_le j) M v hv).choose_spec.1

private lemma shadePt_congr (M M') (e : M = M') (z) (v v') (f : v = v')
    (hv : (p.val ^ j) • v = spot M (r.P 0)) (hv' : (p.val ^ j) • v' = spot M' (r.P 0)) :
    shadePt b M z v hv = shadePt b M' z v' hv' := by subst M' v'; rfl

lemma hem_veilPt (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) (v)
    (hv : (p.val ^ j) • v = spot M (r.P 0)) :
    (r.hem j t).hom.app b (r.veilPt j b M z x v hv) = shadePt b M z v hv := by
  rw [veilPt,hem_mask_ch _ _ _ hz]
  have h := (r.lift_spot (Nat.zero_le j) M v hv).choose_spec
  exact shadePt_congr _ _ _ _ _ h.1 _ _ _ h.2 _ _

lemma velvet_veilPt (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) (v)
    (hv : (p.val ^ j) • v = spot M (r.P 0)) :
    gmval ((r.velvet j t).hom.app b (r.veilPt j b M z x v hv)) =
      thetaAt d₀.c z v := by
  rw [velvet,QP.comp_hom,Sch.comp_app,hem_veilPt _ _ _ _ hz]
  exact shadeUnit_pt _ d₀.coprime6 (r.c_ne_zero 0) b M hz v hv

lemma continuousAt_veilPt (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) (v)
    (hv : (p.val ^ j) • v = spot M (r.P 0)) :
    ContinuousAt (fun zx => r.veilPt j b M zx.1 zx.2 v hv) (z,x) :=
  ((r.mask j t).hom.continuous_app b).continuousAt.comp
    (continuousAt_ch b (r.lift_spot (Nat.zero_le j) M v hv).choose hz x)

lemma inj_veilPt (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) (v v')
    (hv : (p.val ^ j) • v = spot M (r.P 0)) (hv' : (p.val ^ j) • v' = spot M (r.P 0))
    (e : r.veilPt j b M z x v hv = r.veilPt j b M z x v' hv') : v = v' := by
  have h := congrArg ((r.hem j t).hom.app b) e
  rw [hem_veilPt _ _ _ _ hz,hem_veilPt _ _ _ _ hz] at h
  exact inj_shadePt _ _ hz h

lemma fiber_veilPt (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) (q) :
    (r.drape j t).hom.app b q = ch b M z x ↔
      ∃ v hv, r.veilPt j b M z x v hv = q := by
  constructor
  · intro h
    have pb := (r.veilPB j t).top b
    have e := (pb.w q).symm
    rw [h,foot_ch _ _ hz] at e
    obtain ⟨v,hv,he⟩ := (fiber_shadePt b M hz ((r.hem j t).hom.app b q)).mp e
    refine ⟨v,hv,pb.ext ?_ ?_⟩
    · rw [h,drape_veilPt _ _ _ _ hz]
    · rw [hem_veilPt _ _ _ _ hz]; exact he
  · rintro ⟨v,hv,rfl⟩
    exact drape_veilPt _ _ _ _ hz _ _ _

lemma onto_veilPt (q : (r.veil j t).space.pt b) :
    ∃ M z x v hv, 0 < z.im ∧ r.veilPt j b M z x v hv = q := by
  obtain ⟨M,z,x,hz,e⟩ := onto_ch b ((r.drape j t).hom.app b q)
  obtain ⟨v,hv,he⟩ := (r.fiber_veilPt j b M hz x q).mp e.symm
  exact ⟨_,_,_,_,_,hz,he⟩

lemma mask_surjective (t) : Function.Surjective ((r.mask j t).hom.app b) := by
  intro q
  obtain ⟨M,z,x,v,hv,hz,rfl⟩ := r.onto_veilPt j b q
  exact ⟨_,rfl⟩

lemma mask_ch (m) {z : ℂ} (hz : 0 < z.im) (x) :
    (r.mask j t).hom.app b (ch b m z x) =
      r.veilPt j b _ z x _ (r.spot_high (Nat.zero_le j) m) := by
  apply ((r.veilPB j t).top b).ext
  · rw [drape_mask_ch _ _ _ hz,drape_veilPt _ _ _ _ hz]
  · rw [hem_mask_ch _ _ _ hz,hem_veilPt _ _ _ _ hz]

lemma mask_fiber (M) {z : ℂ} (hz : 0 < z.im) (x : Fin t → Tor) (v)
    (hv : (p.val ^ j) • v = spot M (r.P 0)) (q) :
    (r.mask j t).hom.app b q = r.veilPt j b M z x v hv ↔
      ∃ m, redLabel (s.base j) m = M ∧ spot m (r.P j) = v ∧ ch b m z x = q := by
  constructor
  · intro h
    have d : (down (s.base j) t).hom.app b q = ch b M z x := by
      rw [← r.mask_drape,QP.comp_hom,Sch.comp_app,h,drape_veilPt _ _ _ _ hz]
    obtain ⟨m,rfl,rfl⟩ := (down_fiber _ _ _ hz _ _).mp d
    rw [mask_ch _ _ _ _ hz] at h
    exact ⟨m,rfl,inj_veilPt _ _ _ _ hz _ _ _ _ _ h,rfl⟩
  · rintro ⟨m,rfl,rfl,rfl⟩
    exact mask_ch _ _ _ _ hz x

end Shard

namespace Kite

variable (k : Kite g) (j t : ℕ)

private lemma mask_both (b : ℚ →+* ℂ)
    (l : (k.left.veil j t).space.pt b) (q : (k.right.veil j t).space.pt b)
    (h : (k.left.drape j t).hom.app b l = (k.right.drape j t).hom.app b q) :
    ∃! a, (k.left.mask j t).hom.app b a = l ∧ (k.right.mask j t).hom.app b a = q := by
  obtain ⟨M,z,x,u,hu,hz,rfl⟩ := k.left.onto_veilPt j b l
  rw [k.left.drape_veilPt j b M hz] at h
  obtain ⟨v,hv,rfl⟩ := (k.right.fiber_veilPt j b M hz x q).mp h.symm
  obtain ⟨m,rfl,rfl,rfl⟩ := k.spot_both (Nat.zero_le j) M u v hu hv
  refine ⟨ch b m z x,⟨k.left.mask_ch j b m hz x,k.right.mask_ch j b m hz x⟩,?_⟩
  rintro a ⟨hl,hq⟩
  obtain ⟨n,en,fn,rfl⟩ := (k.left.mask_fiber j b _ hz _ _ _ _).mp hl
  obtain ⟨n',en',fn',e⟩ := (k.right.mask_fiber j b _ hz _ _ _ _).mp hq
  obtain ⟨rfl,_⟩ := down_inj _ _ (en'.trans en.symm) hz e
  obtain rfl := k.spot_unique (Nat.zero_le j) en fn fn'
  rfl

lemma veil_pb : QP.PB (k.left.mask j t) (k.right.mask j t)
    (k.left.drape j t) (k.right.drape j t) := by
  let b := algebraMap ℚ ℂ
  apply QP.PB.of_bijOn (σ := b) (k.left.drape_cover j t) (k.right.mask_cover j t)
  intro q
  have h (a) (e : (k.right.mask j t).hom.app b a = q) :
      (k.left.drape j t).hom.app b ((k.left.mask j t).hom.app b a) =
        (k.right.drape j t).hom.app b q := by
    subst q
    rfl
  refine ⟨fun _ => h _,?_,?_⟩
  · intro a ha a' ha' e
    exact (k.mask_both j t b _ q (h a ha)).unique ⟨rfl,ha⟩ ⟨e.symm,ha'⟩
  · intro l hl
    obtain ⟨a,⟨ha,ha'⟩,_⟩ := k.mask_both j t b l q hl
    exact ⟨a,ha',ha⟩

end Kite

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Shade

/-!
# The one-division covers

Over a lower level these covers are complementary, giving together the
higher level. The modular units descend to them with controlled norm.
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

variable (i j : ℕ)

/-- Division cover for a shard. -/
abbrev visor := shade (p.val ^ (j-i)) (r.P i)

def blind : r.visor i j ⟶ vine (s.D i) 0 := shadeMap _ _

lemma blind_cover : (r.blind i j).IsEtCover := shade_cover _ _

/-- Unit at this level. -/
def gem : vine (s.D i) 0 ⟶ QP.gm ℚ := unit d₀.c (r.P i)

variable {i j} (h : i ≤ j)

/-- Division unit. -/
def disc (_h : i ≤ j) : r.visor i j ⟶ QP.gm ℚ := shadeUnit _ d₀.c _

def across : vine (s.D j) 0 ⟶ r.visor i j :=
  shadeFull (s.step h) (s.gap h) (r.P_down h)

lemma across_blind : r.across h ≫ r.blind i j = down (s.step h) 0 :=
  shadeFull_map _ _ _

lemma across_cover : (r.across h).IsEtCover := shadeFull_cover _ _ _

lemma across_disc : r.across h ≫ r.disc h = r.gem j := by
  rw [across,disc,gem,
    shadeFull_unit _ _ _ d₀.coprime6 (r.c_ne_zero i)]

variable (b : ℚ →+* ℂ)

lemma norm_disc (q) :
    ∏ᶠ y : {y // (r.blind i j).hom.app b y = q}, gmval ((r.disc h).hom.app b y) =
      gmval ((r.gem i).hom.app b q) := by
  exact norm_shadeUnit _ d₀.coprime6 (d₀.coprime_p.pow_right _) (r.c_ne_zero i) b q

lemma across_rootPt (m) {z : ℂ} (hz : 0 < z.im) :
    (r.across h).hom.app b (rootPt b m z) =
      shadePt b _ z _ (r.spot_high h m) :=
  shadeFull_rootPt _ _ _ _ m hz

lemma across_rootPt_iff (m) (M) (hm : redLabel (s.step h) m = M)
    {z : ℂ} (hz : 0 < z.im) (v) (hv : p.val^(j-i) • v = spot M (r.P i)) :
    (r.across h).hom.app b (rootPt b m z) = shadePt b M z v hv ↔ spot m (r.P j) = v := by
  subst M
  rw [across_rootPt _ _ _ _ hz]
  exact ⟨inj_shadePt _ _ hz,by rintro rfl; rfl⟩

lemma across_fiber (M) {z : ℂ} (hz : 0 < z.im)
    (v) (hv : p.val^(j-i) • v = spot M (r.P i)) (q) :
    (r.across h).hom.app b q = shadePt b M z v hv ↔
      ∃ m, redLabel (s.step h) m = M ∧ spot m (r.P j) = v ∧ rootPt b m z = q := by
  constructor
  · intro e
    have d : (down (s.step h) 0).hom.app b q = rootPt b M z := by
      rw [← r.across_blind h, QP.comp_hom, Sch.comp_app, e]
      exact map_shadePt b M hz v hv
    obtain ⟨m,hm,rfl⟩ := (down_root_fiber _ b M hz q).mp d
    exact ⟨m,hm,(r.across_rootPt_iff h b m M hm hz v hv).mp e,rfl⟩
  · rintro ⟨m,rfl,rfl,rfl⟩
    exact r.across_rootPt h b m hz

end Shard

namespace Kite

variable (k : Kite g) {i j : ℕ}

lemma visor_pb (h : i ≤ j) :
    QP.PB (k.left.across h) (k.right.across h) (k.left.blind i j) (k.right.blind i j) := by
  let b := algebraMap ℚ ℂ
  apply QP.PB.of_bijOn (σ := b) (k.left.blind_cover i j) (k.right.across_cover h)
  intro y
  obtain ⟨M,z,v,hv,hz,rfl⟩ := onto_shadePt b y
  have e : (k.right.blind i j).hom.app b (shadePt b M z v hv) = rootPt b M z :=
    map_shadePt b M hz v hv
  rw [e]
  constructor
  · intro q hq
    obtain ⟨m,rfl,_,rfl⟩ := (k.right.across_fiber h b M hz v hv q).mp hq
    rw [k.left.across_rootPt h b m hz]
    exact map_shadePt _ _ hz _ _
  constructor
  · intro q hq q' hq' eq
    obtain ⟨m,hmV,hvm,rfl⟩ := (k.right.across_fiber h b M hz v hv q).mp hq
    obtain ⟨n,rfl,hvn,rfl⟩ := (k.right.across_fiber h b M hz v hv q').mp hq'
    rw [k.left.across_rootPt h b n hz, k.left.across_rootPt_iff h b m _ hmV hz] at eq
    obtain rfl := k.spot_unique h hmV eq (hvm.trans hvn.symm)
    rfl
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := (fiber_shadePt b M hz x).mp hx
    obtain ⟨m,rfl,rfl,rfl⟩ := k.spot_both h M u v hu hv
    exact ⟨_, k.right.across_rootPt h b m hz, k.left.across_rootPt h b m hz⟩

end Kite

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer

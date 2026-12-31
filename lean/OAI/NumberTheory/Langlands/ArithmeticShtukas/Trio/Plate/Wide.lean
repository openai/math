module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Quiet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate.Catch

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Post
public import OAI.NumberTheory.Langlands.Active.ActiveBasic

import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Wide tape and crossing jets
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

namespace Plate
variable {c} (P : c.Plate) (z : c.Pt) {t : ℝ} (ht : 0 < t)

/-- Wide jet, or tight jet if w=P.size. -/
def wide (w) (x : c.S.pred X) : Sb (c.EV t (c.G X ⊗ₒ c.Wire w)) :=
  c.post (c.G.mul _ _).inv (c.sp z ht (P.jet w x))

abbrev tight (x : c.S.pred X) := P.wide z ht P.size x

abbrev den (w) (X) := c.tape.den w P.f X

variable [HaveTight] {w : NNReal}

lemma den_cover (hw : P.size ≤ w) (X) : c.J.mem (P.den w X) :=
  c.J.map _ (c.J.cyl _ (P.ker_cover hw))

lemma den_le (hw : P.size ≤ w) (x : c.S.pred X) :
    c.sp z ht (P.den w X) ≤ c.sp z ht (P.jet w x) := by
  apply c.sp_mono _ _ (P.den_cover hw _) (P.jet_cover hw _)
  exact sup_eq_left.mp (c.genericLaw.restrict_jet hw le_rfl x)

lemma den_ker (hw : P.size ≤ w) (X) :
    c.post (c.G.mul _ _).inv (c.sp z ht (P.den w X)) =
      ((c.EV t).map (c.G X ◁ₐ P.proj w z)).ker := by
  change c.post _ (c.sp _ _ (c.S.ten.lcyl X (P.kernel w))) = _
  rw [c.sp_lcyl _ _ _ (P.ker_cover hw), ← P.ker_proj z ht hw]
  exact (c.post_inv _ _).trans (c.lcyl_ker ..)

lemma tight_up (hw : P.size ≤ w) (x : c.S.pred X) :
    c.pre (c.G X ◁ₐ c.up P.size w) (P.wide z ht w x) = P.tight z ht x := by
  have e : c.pre (c.G.map (X ◁ₐ c.tape.rad c.q P.size w)) (c.sp z ht (P.jet w x)) =
      c.sp z ht (P.jet P.size x) :=
    ((c.echo z ht (P.jet_cover hw x)).pre (X ◁ₐ c.tape.rad c.q P.size w)).eq
      (c.echo z ht (P.jet_cover le_rfl x)) ((c.readLaw z t).pre_jet le_rfl hw x)
  unfold tight wide
  rw [c.post_pre,up,ride,← c.pre_seq,c.G.mul_nat_left,c.pre_seq,e,c.post_pre]

omit [HaveTight] [GenericKit] [Wires.ExtensionKit] in
private lemma epi_split {D : Ac} [Abel D] {X Y : D}
    (f : Mor X Y) (g : Mor Y X) (p : Sb X) (e : g ≫ₐ f = aid _)
    (h : f.ker ≤ p) :
    f.pull (g.pull p) = p := by
  have j : p = f.pull (f.push p) := by rw [f.pull_push,sup_eq_left.mpr h]
  rw [j, ← Mor.seq_pull g, e,Mor.aid_pull]

lemma wide_tight (hw : P.size ≤ w) (x : c.S.pred X) :
    P.wide z ht w x = c.pre (c.G X ◁ₐ P.proj w z) (P.tight z ht x) := by
  rw [← P.tight_up _ _ hw]
  symm
  apply epi_split
  · rw [← AF.map_seq, ← wl_seq, P.cancel hw, tMap_aid, AF.map_aid]
  · rw [← P.den_ker z ht hw]
    exact c.post_mono _ (P.den_le z ht hw x)

lemma tight_shift {s} (hs : 0 ≤ s) (x : c.S.pred X) :
    c.post (c.G X ◁ₐ P.shift s z) (P.tight z ht x) ≤ P.tight z ht x := by
  let w := P.size + s.toNNReal
  have hw : P.size ≤ w := le_self_add
  have ep := P.proj_shift le_rfl hs z
  rw [show P.proj P.size z = aid _ from P.cut_self z, Mor.aid_seq] at ep
  rw [c.post_le, ep, wl_seq, c.pre_seq, ← P.wide_tight _ _ hw]
  have e : c.post (c.G.map (X ◁ₐ c.tape.rad c.d.p P.size w))
      (c.sp z ht (P.jet P.size x)) ≤ c.sp z ht (P.jet w x) :=
    ((c.echo z ht (P.jet_cover le_rfl x)).map (X ◁ₐ c.tape.rad c.d.p P.size w)).le
      (c.echo z ht (P.jet_cover hw x))
      ((c.readLaw z t).carry_jet (c.uses _) le_rfl hw x)
  unfold tight wide
  rw [c.post_pre,c.post_pre,pShift,ride,← c.pre_seq,c.G.mul_nat_left,c.pre_seq]
  exact c.pre_mono _ ((c.post_le ..).mp e)

variable [LevelSourceAPI]

lemma Catch.included {P Q : c.Plate} {y} (h : P.Catch Q z y t) (hw : P.size ≤ w)
    (x : c.S.pred X) {k} (hx : c.lvl.CanGenerate x k) (hk : P.f.mass ≤ w + k) :
    P.wide z ht w x ≤ Q.wide y ht w x := by
  apply c.post_mono
  have e (P : c.Plate) (z : c.Pt) (hw : P.size ≤ w) (hk : P.f.mass ≤ w + k) :
      c.sp z ht (P.jet w x) =
        c.sp z ht (c.tape.sections w x) ⊔ c.sp z ht (P.den w X) :=
    (c.echo z ht (P.jet_cover hw x)).eq ((c.echo z ht (c.section_cover w x)).sup
      (c.echo z ht (P.den_cover hw X))) ((c.readLaw z t).generated hw hx hk)
  have hw' := (size_le h.le).trans hw
  rw [e P z hw hk,e Q y hw' ((Profile.mass_le_mass h.le).trans hk), c.sp_section z y]
  apply sup_le_sup le_rfl
  change c.sp z ht (c.S.ten.lcyl _ _) ≤ c.sp y ht (c.S.ten.lcyl _ _)
  rw [c.sp_lcyl _ _ _ (P.ker_cover hw), c.sp_lcyl _ _ _ (Q.ker_cover hw')]
  exact Mor.push_mono _ (Mor.push_mono _ (c.A.R.cyl_mono _ (h.ker ht hw)))

omit [LevelSourceAPI] in
lemma tight_dist (x y : c.S.pred X) :
    dist (P.tight z ht x) (P.tight z ht y) ≤ t * (P.f.mass * dist x y) := by
  apply (c.post_dist ..).trans
  apply (c.dist_sp _ _ (P.jet_cover le_rfl _) (P.jet_cover le_rfl _)).trans
  have e := c.tightLaws.dist_jet (f := P.f) (w := P.size) le_rfl x y
  rw [c.atlas.mult,one_mul] at e
  exact mul_le_mul_of_nonneg_left e ht.le

omit [LevelSourceAPI] in
lemma tight_cont : Continuous (P.tight (X := X) z ht) := by
  let r : NNReal := ⟨t * P.f.mass,mul_nonneg ht.le (Profile.mass_nonneg _)⟩
  have h : LipschitzWith r (P.tight (X := X) z ht) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact (P.tight_dist z ht x y).trans (mul_assoc ..).symm.le
  exact h.continuous

attribute [local instance] RankMetric.orderClosedTopology

lemma Catch.jet {P Q : c.Plate} {y} (h : P.Catch Q z y t) (x : c.S.pred X) :
    c.post (c.G X ◁ₐ P.cut Q y) (P.tight z ht x) ≤ Q.tight y ht x := by
  let S := {x : c.S.pred X | c.post (c.G X ◁ₐ P.cut Q y) (P.tight z ht x) ≤ Q.tight y ht x}
  have hs : IsClosed S := by
    apply isClosed_le _ (Q.tight_cont y ht)
    have hc : LipschitzWith 1 (c.post (t := t) (c.G X ◁ₐ P.cut Q y)) := by
      refine LipschitzWith.of_dist_le_mul fun _ _ => ?_
      rw [NNReal.coe_one,one_mul]
      exact c.post_dist ..
    exact hc.continuous.comp (P.tight_cont z ht)
  refine closure_minimal ?_ hs (c.tightLaws.dense X x)
  · intro x hx
    change c.post _ _ ≤ _
    obtain ⟨k,hk⟩ := hx
    let w := max P.size (P.f.mass-k).toNNReal
    have hw : P.size ≤ w := le_max_left ..
    have hy := h.included z ht hw x hk
      (sub_le_iff_le_add.mp (Real.toNNReal_le_iff_le_coe.mp (le_max_right ..)))
    rw [Q.wide_tight y ht ((size_le h.le).trans hw)] at hy
    rw [c.post_le, ← P.tight_up z ht hw]
    rw [cut, ← Q.travel (size_le h.le) hw, wl_seq,c.pre_seq]
    exact c.pre_mono _ hy

end Plate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

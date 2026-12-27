module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lifter.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 Filter

universe u

open _root_.CategoryTheory CategoryTheory P2.H BoardMat

attribute [-simp] End.one_def End.mul_def

namespace Lifter

variable {A : Arith.{u}} [Shifts A]
variable {k : Knob} {s : Stage k} {K : Level} {Y : Type} {b : BinGame s K Y}
variable {d : Grain} {menu : Type} {M : A.C} {X : Axis}

/-!
# Transport and local relations

From simulation of one packet and agreement on the pilot axes,
we build the rig and prove lifting provided the certificate
transfer is available. This includes the walk relation and
the skips relation.
-/

structure Run (μ : Mesh s) (p : Packet d b menu) (P : Simulator K probe M) where
  S : Simulator K p.axis.lab M
  align {B : BoardMat probe K} (h : Moderate B) :
    S.eval (B.sideL p.axis) = P.eval B
  m_one : mass M = 1

namespace Run

variable [Neutral M] {μ : Mesh s} {P : Simulator K probe M}
variable {p : Packet d b menu} (r : Run μ p P)


def rig : Rig p (μ.pilot P b) where
  sites := r.S.blocks (fun n i => p.coord n i.2)
  V z := r.S.auto (p.V z).onProbe
  Active G := ∃ B, Moderate B ∧ G.hom = r.S.eval B

def Certified [AddCommGroup Y] : Prop :=
  ∀ {B C e v}, p.Compare B C e → UnitAt B v → UnitAt C v →
    Cert b d p.label r.rig.sites (μ.pilot P b).off (r.S.auto C * (r.S.auto B)⁻¹) e

lemma site (i : p.Site) :
    r.rig.sites.rat.p i = r.S.eval
      (project K (fun n t => p.coord n t = i)).onProbe := by
  rw [Blocks.rat_p, onProbe_project]; exact r.S.map_blocks ..

lemma sites_sel (t : Set p.Site) :
    r.rig.sites.rat.sel t = r.S.eval (p.select (· ∈ t)) := by
  rw [Blocks.rat_sel]; exact r.S.map_blocks_sel ..

lemma moderate_static (p : Packet d b menu) (z) : Moderate (p.V z) :=
  let ⟨_,_,_,h⟩ := p.fits z
  h.moderate

lemma static (z : menu) :
    (r.rig.V z).hom = r.S.eval (p.V z).onProbe := by
  obtain ⟨v,h⟩ := b.test_ne
  exact r.S.auto_hom (moderate_static ..).onProbe (p.unit z v h).onProbe

lemma still {W : BoardMat p.axis K} (h : Moderate W) :
    (μ.pilot P b).Still (r.S.eval W.onProbe) := by
  have go {B} (k : Moderate B) : Commute (P.eval B) (r.S.eval W.onProbe) := by
    rw [← r.align k]
    exact r.S.commute (k.sideL _) h.onProbe (commute_side ..)
  exact ⟨fun i => by rw [μ.pilot_p]; exact go (moderate_project _),
         by rw [μ.pilot_swap]; exact go (turn_bound _).moderate,
         fun q => by rw [μ.pilot_H]; exact go (drift_moderate _)⟩

lemma still_site (i : p.Site) : (μ.pilot P b).Still (r.rig.sites.rat.p i) := by
  rw [site]; exact r.still (moderate_project _)

lemma across {d' : Grain} {menu' : Type} {p' : Packet d' b menu'} (t : Run μ p' P)
    (h : ∀ {U V}, Moderate U → Moderate V → Commute (t.S.eval U) (r.S.eval V.onProbe)) :
    r.rig.Across t.rig := by
  have go {U} (k : Moderate U) : r.rig.Aside (t.S.eval U) :=
    ⟨fun i => by rw [site]; exact (h k (moderate_project _)).symm,
     fun z => by rw [static]; exact (h k (moderate_static ..)).symm⟩
  exact ⟨fun i => by rw [site]; exact go (moderate_project _).onProbe,
         fun z => by rw [static]; exact go (moderate_static ..).onProbe,
         fun ⟨_,k,e⟩ => e.symm ▸ go k⟩

/-! ### Skips -/

private lemma skip_rows {v : FPlace K} {z z' : menu} (h : p.Skips v z z') :
    ∃ T : ∀ n, p.axis.idx n → Prop,
      Low (project K T) (s.P ^ (-100 * d.x k)) ∧
      ∀ a : p.Site,
        let R := (1 - project K T) * (p.V z * (p.V z')⁻¹)
        let W := project K (fun n i => p.coord n i = a)
        Deep (R * W - W * R) v s.P := by
  classical
  unfold Packet.Skips at h
  obtain ⟨U,u,h⟩ := eventually_iff_exists_mem.mp h
  choose! S low far using h
  refine ⟨fun n i => i ∈ S n, ?_, fun a => ?_⟩
  · filter_upwards [u] with n hn
    rw [rank_project]
    simpa [Nat.card_eq_fintype_card] using low n hn
  · dsimp only
    rw [← project_not]
    filter_upwards [u] with n hn i j
    rw [Pi.sub_apply, Matrix.sub_apply, project_mul_apply, mul_project_apply, project_mul_apply]
    by_cases t : i ∈ S n
    · simp [t,Real.exp_nonneg]
    simp only [_root_.ite_eq_left t]
    by_cases e : p.coord n i = p.coord n j
    · simp [e, Real.exp_nonneg]
    have f := far n hn i j t e
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, map_zero, AbsoluteValue.map_neg,
      Real.exp_nonneg] <;> exact f

private lemma skips {v : FPlace K} {z z' : menu} (hv : v ∈ b.test) (h : p.Skips v z z') :
    ∃ E, r.rig.Exception v ((r.rig.V z).hom * (r.rig.V z').inv) E := by
  obtain ⟨T,hT,ht⟩ := skip_rows h
  let C := r.S.restrict (expandR probe)
  have ev (u) : r.rig.V u = C.auto (p.V u) := by
    apply RIso.ext
    rw [static, C.auto_hom (moderate_static ..) (p.unit u v hv)]
    rfl
  rw [ev,ev]
  refine ⟨C.eval (project K T), ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ (RHom.pole_nonneg ..)
    simpa using C.pole_le le_rfl (bound_project T)
  · rw [← C.eval_mul (moderate_project _) (moderate_project _), project_mul_project]
    simp
  · apply (C.rank_eval (moderate_project _) hT).trans
    rw [r.m_one,mul_one]
    gcongr; norm_num
  · intro i
    rw [site]
    exact C.commute (moderate_project _) (moderate_project _) (commute_project ..)
  · intro i D pos le
    rw [site]
    have proj (T) := C.clean_eval (v := v) (moderate_project T) (localMat_project _)
    have e := ((C.clean_one v).sub (proj T)).mul
        ((C.clean_auto (moderate_static ..) (p.unit z v hv)).mul
        (C.clean_auto_inv (moderate_static ..) (p.unit z' v hv)))
    exact (e.mul (proj _)).red_eq ((proj _).mul e) pos.le ((ht i).weaken le)

/-! ### Walk matrices -/

private abbrev half (K : Level) (X : Axis) : BoardMat X.lab K :=
  (lowHalf K).sideL X

private abbrev scale (π : K) (X : Axis) : BoardMat X.lab K :=
  (zoom π).sideL X

private lemma scale_apply (π : K) (X) (n) :
    scale π X n = Matrix.diagonal fun i => π⁻¹ ^ i.1.val := by
  ext ⟨i,j⟩ ⟨u,v⟩ : 1
  unfold scale
  rw [sideL_apply]
  by_cases a : i=u <;> by_cases b : j=v <;>
    simp [a,b,zoom]

private lemma tri_rescale (π : K) {F : BoardMat X.lab K} (h : Lower F) :
    Lower (F.rescale π) := by
  filter_upwards [h] with n h i j hij
  change (scale π X n * F n * scale π⁻¹ X n) i j = 0
  simp [scale_apply, h i j hij]

private lemma cut_inv {G : BoardMat X.lab K} {v} (u : UnitAt G v) (h : Lower G) :
    ∀ᶠ n in atTop, (half K X * G⁻¹ * half K X) n = (half K X * G⁻¹) n := by
  filter_upwards [h,u.isUnit] with n h hu
  let := hu.invertible
  have hg : (G n).BlockTriangular (fun i => OrderDual.toDual i.1.val) :=
    fun _ _ hh => h _ _ hh
  ext i j : 1
  unfold half lowHalf
  rw [sideL_project,mul_project_apply,project_mul_apply]
  split_ifs with hj _ hi
  · rfl
  · rfl
  · exact (Matrix.blockTriangular_inv_of_blockTriangular hg
      (show i.1.val < j.1.val from hi.trans_le (le_of_not_gt hj))).symm
  · rfl

private lemma identity {R : Type*} [Ring R] (p H G G' I I' : R)
    (left : G * I = 1) (right : I' * G' = 1) (tri : p * I' * p = p * I') :
    -((p * I') * (p * (H * G - G' * H)) * I) =
      p * H * I - p * I' * H := by
  rw [← mul_assoc (p * I'), tri, mul_sub, sub_mul, neg_sub]
  simp [mul_assoc,left, ← mul_assoc I' G', right]

private lemma deepen {H G G' : BoardMat X.lab K} {v t}
    (u : UnitAt G v) (u' : UnitAt G' v) (h : Lower G')
    (k : Deep (half K X * (H * G - G' * H)) v t) :
    Deep (half K X * H * G⁻¹ - half K X * G'⁻¹ * H) v t := by
  have hm : LocalMat (half K X) v := (localMat_project _).sideL _
  apply (((k.mul_left (hm.mul u'.intInv)).mul_right u.intInv).neg).congr
  filter_upwards [u.mul_inv,u'.inv_mul,cut_inv u' h] with n l r t
  exact identity _ _ _ _ _ _ l r t

private lemma half_clean (v) : r.S.Clean v (half K p.axis) (μ.pilot P b).first := by
  have m : Moderate (lowHalf K) := moderate_project _
  rw [μ.pilot_first, ← r.align m]
  exact r.S.clean_eval (m.sideL _) ((localMat_project _).sideL _)

private lemma knot {G G' : BoardMat p.axis.lab K} (q : Request b)
    (u : UnitAt G q.v) (u' : UnitAt G' q.v) (h : Lower G')
    (m : Moderate G) (m' : Moderate G')
    (k : Deep (half K p.axis * ((drift q.π).sideL p.axis * G - G' * (drift q.π).sideL p.axis))
      q.v (2*q.κ)) :
    (μ.pilot P b).Knot q (r.S.auto G) (r.S.auto G') := by
  intro D pos le
  rw [μ.pilot_H, ← r.align (drift_moderate _)]
  have t := r.half_clean q.v
  have hq := r.S.clean_eval ((drift_moderate _).sideL _) ((drift_unit q).int.sideL _)
  exact ((t.mul hq).mul (r.S.clean_auto_inv m u)).red_eq
    ((t.mul (r.S.clean_auto_inv m' u')).mul hq) pos.le
    ((deepen u u' h k).weaken le)

lemma moderate_slanted {F : BoardMat X.lab K} {b h}
    (hh : 0 ≤ h) (l : Slanted F b h) : Moderate F := by
  refine ⟨b + (8:ℝ) • h, ?_⟩
  filter_upwards [l] with n l v i j
  apply (l ..).trans
  rw [slant, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    mul_add (R := ℝ), ← mul_assoc _ 8]
  apply Real.exp_le_exp.mpr
  gcongr
  · exact hh v
  · rw [mul_comm _ 8]
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast i.1.isLt.le)

variable [AddCommGroup Y] {q : Request b} {z : menu} {F : BoardMat p.axis.lab K}

private lemma moderate_F (f : p.Path q z F) : Moderate F := by
  obtain ⟨_,_,_,hh,_,_,_,l,_⟩ := f.2.2.2.2
  exact moderate_slanted hh l

private lemma moderate_rescale (f : p.Path q z F) : Moderate (F.rescale q.π) :=
  (((zoom_moderate _).sideL _).mul (moderate_F f)).mul ((zoom_moderate _).sideL _)

private lemma thread (c : r.Certified) (f : p.Path q z F) :
    r.rig.Thread q z (r.S.auto (F.rescale q.π)) := by
  have m := moderate_rescale f
  have u := f.2.1
  have eq := r.S.auto_hom m u
  refine ⟨⟨_,m,eq⟩, r.S.auto_valid m u, ?_, ?_⟩
  · have l := r.half_clean q.v
    have t := l.mul (r.S.clean_auto_inv m u)
    exact (t.mul l).eq t (cut_inv u (tri_rescale _ f.2.2.2.1))
  have mm := (zoom_moderate q.π).sideL p.axis
  have mn := (zoom_moderate q.π⁻¹).sideL p.axis
  obtain ⟨hom,inv⟩ := r.S.auto_of_inverse mm mn (by
    refine .of_forall fun n => ?_
    change scale _ _ n * scale _ _ n = 1
    rw [scale_apply,scale_apply,Matrix.diagonal_mul_diagonal]
    simp [q.ne])
  refine ⟨r.S.auto F * (r.rig.V z)⁻¹, r.S.auto ((zoom q.π).sideL p.axis),
    c f.2.2 (p.unit z _ q.test).onProbe f.1, ?_, ?_, ?_⟩
  · intro i
    rw [site,hom]
    exact (r.S.commute mm (moderate_project _).onProbe (commute_side ..)).symm
  · intro i
    rw [μ.pilot_p,hom,r.align (zoom_moderate _)]
    apply P.commute (moderate_project _) (zoom_moderate _)
    rw [commute_iff_eq]
    funext n
    simp [project, zoom, Matrix.diagonal_mul_diagonal, mul_comm]
  · have e : Commute (r.S.eval ((zoom q.π⁻¹).sideL p.axis)) (r.rig.V z).inv := by
      apply RIso.commute_inv_of_commute_hom
      rw [static]
      exact r.S.commute mn (moderate_static ..).onProbe (commute_side ..)
    apply RIso.ext
    simp only [RIso.mul_hom, show ∀ i : RIso M M, (i⁻¹).hom = i.inv from fun _ => rfl,
      hom, inv, eq, r.S.auto_hom (moderate_F f) f.1]
    rw [rescale, r.S.eval_mul (mm.mul (moderate_F f)) mn, r.S.eval_mul mm (moderate_F f)]
    simp only [mul_assoc,e.eq]

lemma lifted (c : r.Certified) : r.rig.Lifted := by
  constructor
  · exact r.still_site
  · intro z
    rw [static]
    exact r.still (moderate_static ..)
  · intro z v hv
    exact r.S.auto_valid (moderate_static ..).onProbe (p.unit z v hv).onProbe
  · intro z
    obtain ⟨_,h,k,m⟩ := p.fits z
    rw [static]
    exact (r.S.pole_le h m.onProbe).trans (by simpa [r.m_one])
  · intro z e h
    obtain ⟨v,t⟩ := b.test_ne
    exact c h (p.unit _ v t).onProbe (p.unit _ v t).onProbe
  · rintro q z z' ⟨_,_,f,g,k⟩
    exact ⟨_,_,r.thread c f,r.thread c g,
      r.knot q f.2.1 g.2.1 (tri_rescale _ g.2.2.2.1) (moderate_rescale f) (moderate_rescale g) k⟩
  · exact fun h => r.skips h

end Run

end Lifter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RadicalMaps
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.Adjoint

/-!
# Factors of centerless reductive groups

Reuse OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Adjoint on rational normal subgroups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

open OAI.NumberTheory.Transcendence.MixedTate.Jets OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura

namespace QGrp

variable {G H J : QGrp} {S : G.QSub}

structure AdjointReductive (G : QGrp) : Prop where
  conn : G.Conn
  red : G.Red
  centerless : G.Centerless

lemma Hom.Adjoint.crest {f : G.Hom H} (hf : f.Adjoint)
    (hc : G.Conn) (hr : G.Red) : H.AdjointReductive :=
  ⟨f.conn hf.1 hc,f.red hf.1 hr,hf.centerless hc hr⟩

lemma centerless_iff (G : QGrp) :
    G.Centerless ↔ subgroupCenter G.sub = ⊥ := by
  rw [Centerless,← subgroupCenter_subgroupOf]
  constructor
  · intro h; refine bot_unique (fun g hg => ?_)
    have h' : (⟨g,subgroupCenter_le _ hg⟩ : G) = 1 :=
      Subgroup.mem_bot.mp (h.le hg)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val h')
  · intro h; simp [h]

lemma minimal_iff (G : QGrp) :
    G.Minimal ↔ ∀ S : G.QSub, S.Conn → S.Normal → S = ⊥ ∨ S = ⊤ :=
  ⟨fun h S hc hn => (h S.sub S.le S.closed S.rational hc hn).imp QSub.ext QSub.ext,
   fun h S hs hz hr hc hn => (h ⟨S,hz,hr,hs⟩ hc hn).imp (congrArg QSub.sub) (congrArg QSub.sub)⟩

namespace Hom

structure Factor (f : G.Hom H) (i : H.Hom G) : Prop where
  section_eq (y) : f (i y) = y
  comm (y x) : f x = 1 → Commute (i y) x

namespace Factor
variable {f : G.Hom H} {i : H.Hom G} (h : f.Factor i)
include h

lemma inj : Function.Injective i := Function.LeftInverse.injective h.section_eq
lemma surj : Function.Surjective f := Function.RightInverse.surjective h.section_eq

lemma conj (x y) : x * i y * x⁻¹ = i (f x * y * (f x)⁻¹) := by
  have hc := h.comm y ((i (f x))⁻¹ * x) (by rw [map_mul,map_inv,h.section_eq,inv_mul_cancel])
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul,mul_assoc (_ * _), mul_assoc (i _), hc.eq,
    ← mul_assoc, mul_inv_cancel_left]

lemma normal : i.im.Normal := by
  rw [QSub.normal_iff]
  refine ⟨?_⟩
  intro a ha x
  obtain ⟨y,rfl⟩ := (i.mem_im a).mp ha
  rw [h.conj,i.mem_im]; exact ⟨_,rfl⟩

lemma crest (cg : G.AdjointReductive) : H.AdjointReductive := by
  refine ⟨f.conn h.surj cg.conn,f.red h.surj cg.red,bot_unique (fun y hy => ?_)⟩
  apply Subgroup.mem_bot.mpr
  apply h.inj
  rw [map_one,← Subgroup.mem_bot,← cg.centerless,Subgroup.mem_center_iff]
  intro x
  rw [← mul_inv_eq_iff_eq_mul,h.conj,Subgroup.mem_center_iff.mp hy (f x),mul_inv_cancel_right]

lemma compact_iff (hs : Function.Surjective i) :
    G.CompactType ↔ H.CompactType := by
  unfold CompactType
  constructor
  · intro hg
    have e : f '' (G.pts ℝ : Set G) = H.pts ℝ :=
      Set.ext fun y => ⟨by rintro ⟨x,hx,rfl⟩; exact f.mem_pts hx,
        fun hy => ⟨_,i.mem_pts hy,h.section_eq y⟩⟩
    exact e ▸ (show IsCompact _ from hg.image f.continuous)
  · intro hh
    have e : i '' (H.pts ℝ : Set H) = G.pts ℝ := by
      ext x
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨by rintro ⟨_,hy,e⟩; rw [← e]; exact i.mem_pts hy,
        fun hx => ⟨y, h.section_eq y ▸ f.mem_pts hx, rfl⟩⟩
    exact e ▸ (show IsCompact _ from hh.image i.continuous)

lemma cartan {t} (ct : G.Cartan t) : H.Cartan (f t) := by
  constructor
  · rw [Subgroup.mem_center_iff,← map_mul,h.surj.forall]
    intro x; rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp ct.1 x]
  · refine (congrArg IsCompact ?_).mp (ct.2.image f.continuous)
    ext y
    simp only [mem_image,mem_ofPred_eq]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← f.gal, ← map_inv,← map_mul,← map_mul,hx]
    · intro hy; exact ⟨i y, by rw [← i.gal,h.conj,hy],h.section_eq y⟩

end Factor

lemma normal_kernel (f : G.Hom H) : f.kernel.Normal :=
  QSub.normal_pull f QSub.drop_bot.normal

end Hom

namespace AdjointReductive
variable (cg : G.AdjointReductive)
include cg

lemma factor (f : G.Hom H) (hf : Function.Surjective f) :
    ∃ i, f.Factor i := by
  let S := f.kernel
  have d : QRed G.sub := ⟨G.closed,G.rational,cg.conn,cg.red⟩
  have n : RationalNormalSubgroup G.sub S.sub := ⟨S.le,S.closed,S.rational,f.normal_kernel⟩
  have c := n.fixedCentralizer_normal d
  let C : G.QSub := ⟨_,c.closed,c.rational,c.le⟩
  have inj : Function.Injective (f.comp C.inc) := by
    refine (injective_iff_map_eq_one _).mpr (fun x hx => Subtype.ext ?_)
    exact n.eq_one_of_mem_fixedCentralizer d ((G.centerless_iff).mp cg.centerless)
      ((f.mem_kernel (C.inc x)).mpr hx) x.property
  have surj : Function.Surjective (f.comp C.inc) := by
    intro y
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨b,hb,a,ha,e⟩ := n.exists_mul_mem_fixedCentralizer d x.property
    refine ⟨⟨a,ha⟩,?_⟩
    have eq : S.inc ⟨b,hb⟩ * C.inc ⟨a,ha⟩ = x := Subtype.ext e
    rw [← eq,map_mul,(f.mem_kernel _).mp (S.inc_mem _),one_mul]; rfl
  obtain ⟨g,-,hg⟩ := (f.comp C.inc).inverse ⟨inj,surj⟩
  exact ⟨C.inc.comp g,hg,fun y x hx => (show _ = _ from Subtype.ext
    (commute_of_mem_fixedCentralizer (N := S.sub) ((f.mem_kernel x).mpr hx) (g y).property).symm.eq)⟩

lemma quotient (f : G.Hom H) (hf : Function.Surjective f) : H.AdjointReductive :=
  let ⟨_,h⟩ := cg.factor f hf
  h.crest cg

lemma retract (hn : S.Normal) : ∃ f, Hom.Factor f S.inc := by
  have d : QRed G.sub := ⟨G.closed,G.rational,cg.conn,cg.red⟩
  have n : RationalNormalSubgroup G.sub S.sub := ⟨S.le,S.closed,S.rational,hn⟩
  obtain ⟨r,h,e,-⟩ := n.exists_directFactorProjection d ((G.centerless_iff).mp cg.centerless)
  let f : G.Hom S.group :=
    ⟨r.codRestrict _ (fun g => e.le ⟨g,rfl⟩), h.regular.subtype_mk _,
      fun σ g => Subtype.ext (h.rat σ (.rat _) _ g.property _).symm⟩
  exact ⟨f,fun y => Subtype.ext (h.fixes (S.inc y) (e.ge y.property)),
    fun y x hx => Subtype.ext (h.centralizes _ (e.ge y.property) x
      (show r x = 1 from congrArg Subtype.val hx))⟩

lemma normal (hn : S.Normal) : S.group.AdjointReductive :=
  let ⟨_,h⟩ := cg.retract hn
  h.crest cg

lemma noCompact_iff :
    G.NoCompactFactor ↔ ∀ (H : QGrp) (f : G.Hom H),
      Function.Surjective f → H.CompactType → Subsingleton H :=
  ⟨fun h H f hf => let ⟨i,hi⟩ := cg.factor f hf; h H f i hi.section_eq hi.comm,
   fun h H f _ e _ => h H f (Function.RightInverse.surjective e)⟩

lemma noCompact_quotient (hn : G.NoCompactFactor) (f : G.Hom H) (hf : Function.Surjective f) :
    H.NoCompactFactor := by
  rw [(cg.quotient f hf).noCompact_iff]
  exact fun J g hg => cg.noCompact_iff.mp hn J (g.comp f) (hg.comp hf)

lemma minimal_quotient (hm : G.Minimal) (f : G.Hom H) (hf : Function.Surjective f) :
    H.Minimal := by
  rw [H.minimal_iff]
  intro T _ hn
  have n := QSub.normal_pull f hn
  have eq : f.push (f.pull T) = T := by rw [f.push_pull,f.im_top.mpr hf,top_inf_eq]
  rw [← eq]
  rcases G.minimal_iff.mp hm _ (cg.normal n).conn n with hb|ht
  · exact Or.inl (by rw [hb,f.push_bot])
  · exact Or.inr (by rw [ht,f.push_top,f.im_top.mpr hf])

lemma noCompact_of_minimal (hm : G.Minimal) (hn : ¬ G.CompactType) : G.NoCompactFactor := by
  intro H f i hi hk hc
  have h : f.Factor i := ⟨hi,hk⟩
  rcases G.minimal_iff.mp hm _ (cg.normal h.normal).conn h.normal with hb|ht
  · have e (y) : i y = 1 :=
      (QSub.mem_bot _).mp (hb.le ((i.mem_im _).mpr ⟨y,rfl⟩))
    exact ⟨fun y z => h.inj ((e y).trans (e z).symm)⟩
  · exact (hn ((h.compact_iff (i.im_top.mp ht)).mpr hc)).elim

open Module

lemma kernel_eq_bot (f : G.Hom H) (hf : Function.Surjective f)
    (hle : finrank ℂ G.lie ≤ finrank ℂ H.lie) : f.kernel = ⊥ := by
  have surj : Function.Surjective f.d.toLinearMap := f.surj_d hf
  have eq := le_antisymm hle (LinearMap.finrank_le_finrank_of_surjective surj)
  refine bot_unique ((QSub.skin_le _ _ (cg.normal f.normal_kernel).conn).mp ?_)
  rw [f.skin_kernel,QSub.skin_bot,le_bot_iff,LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq]; exact surj

lemma minimal_of_detect (X : G.lie)
    (hX : X ≠ 0)
    (hmin : ∀ (H : QGrp) (f : G.Hom H), Function.Surjective f → f.d X ≠ 0 →
        finrank ℂ G.lie ≤ finrank ℂ H.lie) : G.Minimal := by
  rw [G.minimal_iff]
  intro S _ hn
  obtain ⟨H,f,hf⟩ := hn.quotient
  by_cases hz : f.d X = 0
  swap
  · exact Or.inl (hf.ker.symm.trans (cg.kernel_eq_bot f hf.1 (hmin _ f hf.1 hz)))
  right
  rw [hf.d_eq_zero,S.mem_skin] at hz
  obtain ⟨Y,rfl⟩ := hz
  obtain ⟨r,hr⟩ := cg.retract hn
  have hy : Y ≠ 0 := fun h => hX (by rw [h,map_zero])
  have he : r.comp S.inc = S.group.id := Hom.ext_fun hr.section_eq

  have hle := hmin _ r hr.surj (by rw [← Hom.d_comp,he,d_id]; exact hy)
  have hi : Function.Injective S.inc.d.toLinearMap := S.inc.inj_d S.injective
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hle
  apply top_unique
  rw [← QSub.skin_le _ _ cg.conn,QSub.skin_top,S.skin_eq_range,top_le_iff,
    LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq]
  exact hi

lemma exists_minimal_factor (X : G.lie) (hX : X ≠ 0) :
    ∃ (H : QGrp) (f : G.Hom H), Function.Surjective f ∧ f.d X ≠ 0 ∧ H.Minimal := by
  classical
  let p (n : ℕ) := ∃ (H : QGrp) (f : G.Hom H),
    Function.Surjective f ∧ f.d X ≠ 0 ∧ n = finrank ℂ H.lie
  have ex : ∃ n, p n := ⟨_,G,G.id, fun x => ⟨x,rfl⟩, by rwa [d_id],rfl⟩
  obtain ⟨H,f,hf,hx,e⟩ := Nat.find_spec ex
  refine ⟨H,f,hf,hx,(cg.quotient f hf).minimal_of_detect _ hx (fun J g hg hy => ?_)⟩
  rw [← e]
  exact Nat.find_min' ex ⟨J,g.comp f,hg.comp hf, by rwa [Hom.d_comp],rfl⟩

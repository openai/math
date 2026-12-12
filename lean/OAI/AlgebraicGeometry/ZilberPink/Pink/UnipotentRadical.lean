module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.SubgroupLie
import OAI.NumberTheory.Transcendence.Groups.Structure.JordanGroup

/-!
# Normal subgroups, unipotent radical, reality modulo a subgroup
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp} {S : G.QSub}

namespace QSub

lemma Normal.quotient (hn : S.Normal) :
    ∃ (R : QGrp) (q : G.Hom R), q.QuotientBy S.sub :=
  G.exists_quotient S.sub S.closed S.rational hn

lemma Normal.ad_skin (hn : S.Normal) (g : G) (X) :
    G.ad g X ∈ S.skin ↔ X ∈ S.skin := by
  refine ⟨fun h => ?_, G.ad_slice g (hn g.property)⟩
  have := G.ad_slice g⁻¹ (hn g⁻¹.property) h
  rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one] at this

lemma normal_iff : S.Normal ↔ S.inside.Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer S.le).symm

lemma normal_pull (f : G.Hom H) {T : H.QSub} (hn : T.Normal) :
    (f.pull T).Normal :=
  relComap_normal _ (f.im.le.trans hn)

abbrev plus (S : G.QSub) := G.plus S.sub

lemma real_le_plus (S : G.QSub) : G.pts ℝ ≤ S.plus := le_sup_left
lemma le_plus (S : G.QSub) : S.inside ≤ S.plus := le_sup_right

end QSub

/-- Unipotent radical. -/
abbrev unipRad (G : QGrp) : G.QSub where
  sub := G.W
  le := unipotentRadical_le _
  closed := G.theory.radical_closed
  rational := G.theory.radical_definedOver G.rational

structure QSub.Drop (S : G.QSub) : Prop where
  normal : S.Normal
  le : S ≤ G.unipRad

lemma rind_drop (G : QGrp) : G.unipRad.Drop := ⟨G.theory.radical_normal,le_rfl⟩

lemma red_iff (G : QGrp) : G.Red ↔ G.unipRad = ⊥ :=
  G.theory.reductive_iff.trans ⟨fun h => QSub.ext h,congrArg QSub.sub⟩

lemma Hom.real_of_plus {f : G.Hom H} (hk : S ≤ f.kernel)
    {g} (hg : g ∈ S.plus) : f g ∈ H.pts ℝ := by
  suffices S.plus ≤ (H.pts ℝ).comap f.hom from this hg
  refine sup_le (fun _ h => f.mem_pts h) ?_
  intro x hx
  change f x ∈ H.pts ℝ
  rw [(f.mem_kernel x).mp (hk hx)]; exact one_mem _

namespace Hom.QuotientBy
variable {q : G.Hom H} (hq : q.QuotientBy S.sub)
include hq

lemma eq_iff (a b) : q a = q b ↔ a⁻¹ * b ∈ S.inside := by
  rw [← inv_mul_eq_one, ← map_inv,← map_mul]; exact hq.2 _

lemma ker : q.kernel = S := ((q.quotientBy_iff _).mp hq).2

lemma real_iff (a) : q a ∈ H.pts ℝ ↔ (G.gal cc a)⁻¹ * a ∈ S.inside := by
  rw [H.real_iff, ← q.gal,hq.eq_iff]

lemma d_eq_zero (X) : q.d X = 0 ↔ X ∈ S.skin := by rw [← hq.ker,q.skin_kernel]; rfl

end Hom.QuotientBy

namespace QSub

lemma drop_bot : (⊥ : G.QSub).Drop := by
  refine ⟨normal_iff.mpr ?_,bot_le⟩
  rw [show (⊥ : G.QSub).inside = ⊥ from Subgroup.ext (fun _ =>
    (mem_bot _).trans Subgroup.mem_bot.symm)]
  infer_instance

namespace Drop

variable (hs : S.Drop)
include hs

lemma leW : S.sub ≤ G.W := (le_iff _ _).mp hs.le

lemma unip : Unipotent S.sub :=
  fun _ h => G.theory.radical_unipotent (hs.leW h)

lemma conn : S.Conn := hs.unip.connected S.closed

lemma half {a : G} (ha : a ∈ S.inside) (hc : G.gal cc a = a⁻¹) :
    ∃ v ∈ S.inside, v*v = a ∧ G.gal cc v = v⁻¹ := by
  have hu : IsUnip a.val := hs.unip ha
  have hn := isNilpotent_nilLog hu
  have hm := S.closed.nilExp_smul_mem_of_mem hn (by rw [nilExp_nilLog hu]; exact ha) (1/2)
  refine ⟨⟨_,S.le hm⟩,hm,Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Subgroup.coe_mul]
    dsimp
    rw [← nilExp_add (hn.smul (1/2 : ℂ)) (hn.smul _) (Commute.refl _), ← add_smul,
      add_halves,one_smul,nilExp_nilLog hu]
  · change twist cc (nilExp _) = (nilExp _)⁻¹
    have e : twist cc a.val = a.val⁻¹ := congrArg Subtype.val hc
    rw [twist_nilExp,twist_smul,twist_nilLog,e,nilLog_inv hu,smul_neg,nilExp_neg]
    rw [twist_complex,map_div₀,map_one,map_ofNat]

lemma mem_plus (g : G) :
    g ∈ S.plus ↔ (G.gal cc g)⁻¹ * g ∈ S.inside := by
  constructor
  · obtain ⟨R,q,hq⟩ := hs.normal.quotient
    intro hg
    exact (hq.real_iff g).mp (Hom.real_of_plus hq.ker.ge hg)
  · intro hg
    obtain ⟨v,hv,e,hc⟩ := hs.half hg (by
      rw [G.gal_mul,G.gal_inv,G.gal_cc_invol _,_root_.mul_inv_rev,inv_inv])
    have hr : g * v⁻¹ ∈ G.pts ℝ := by
      rw [G.real_iff, G.gal_mul,G.gal_inv,hc,inv_inv, eq_mul_inv_iff_mul_eq,mul_assoc,e,
        mul_inv_cancel_left]
    exact (mul_mem_cancel_right (S.plus.inv_mem (S.le_plus hv))).mp (S.real_le_plus hr)

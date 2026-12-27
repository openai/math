module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneColors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates

/-!
# Sending colors along spokes

Given a guard (`costPin`), it can be decreased arbitrarily off
labels implied by positive interactions of the two inputs. Thus
if each input has only one color at level F, so may the guard (at
most one, if the inputs have at most one).

Similarly we trim triangles to the implied color.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
open P2 SharedCat Filter

variable {e f : Cut Seam} {q : Cut Pole}

lemma trimCostPin {a b : Cut Pole}
    (h : costPin e.val q.val a.val)
    (hp : b.val.IsPin)
    (hle : ∀ (z : TimeAxis) (w : AbsPlace), 0 < e.val z →
      0 < q.val (.inl (z.g • w)) → a.val (.inl w) ≤ b.val (.inl w)) :
    costPin e.val q.val b.val := by
  rw [Seam.costPin_pole] at h ⊢
  obtain ⟨F,hF,hb⟩ := (h.2.2.eventually.and b.val.eventually_atLevel).exists
  have he : e.val.AtLevel F := hF.left.seam
  have hq : q.val.AtLevel F := hF.right.x
  refine ⟨h.1,h.2.1,F,b.2,hp,hF.left,hF.right,hb,fun w => ?_⟩
  obtain ⟨w,rfl⟩ := AbsPlace.surjective_res F w
  by_cases hw : a.val (.inl w) ≤ b.val (.inl w)
  · exact (hF.bound _).trans (ENNReal.ofReal_le_ofReal <| by rwa [hF.level.down_res,hb.down_res])
  · rw [cost_zero_pin]
    · exact zero_le
    intro x hx hw'
    obtain ⟨z,rfl⟩ := F.surjective_resTime x
    rw [he.down_resTime] at hx
    change 0 < q.val.down F ((z.g • w).res F) at hw'
    rw [hq.down_res] at hw'
    exact hw (hle z w hx hw')

variable {F : Level} {v : Place ℚ}

lemma Over.isPin (h : Over v q) : q.val.IsPin :=
  fun _ => h.off (by simp)

lemma over_piecePin (c : Place F) : Over v (piecePin F v q c) :=
  over_of_off fun _ => piecePin_off _ _ _ _

lemma rev_mem_edgeColors (F : Level) {z : TimeAxis} (h : 0 < (revCut e).val z) :
    F.res (z.g⁻¹) ∈ edgeColors F e := by
  change 0 < e.val.toProfile.transpose z at h
  rw [Profile.transpose_apply] at h
  exact ⟨z⁻¹, pos_of_mul_pos_right h (inv_pos.mpr z.R_pos).le,rfl⟩

lemma guard_pin_color
    (he : (revCut e).val.Compact) (hq : Over v q)
    {c : Place F}
    (hc : ∀ g ∈ edgeColors F e, ∀ w ∈ pinColors F v q, g • w = c) :
    ∃ t, costPin (revCut e).val q.val
      (piecePin F v (WKey.duration v t) c).val := by
  obtain ⟨s,hs⟩ := hq
  obtain ⟨t,ht⟩ := RefinesPole.exists_costPin Pole _
    (Seam.Capped.of_edge he) v s
  have hq' : Over v q := ⟨s,hs⟩
  have hg : costPin (revCut e).val q.val (WKey.duration v t).val :=
    (Seam.costPin_pole ..).mpr ⟨q.2,hq'.isPin,
      ((Seam.costPin_pole ..).mp ht).2.2.weaken le_rfl ⟨le_rfl,hs,le_rfl⟩⟩
  refine ⟨t, trimCostPin hg (over_piecePin _).isPin (fun z w hz hw => ?_)⟩
  have hl : Sum.inl (z.g • w) ∈ Label.baseSet v :=
    by_contra fun hn => hw.ne' (hq'.off hn)
  have hv : w.base = v := by simpa using hl
  have eq : w.res F = c := by
    simpa using hc _ (rev_mem_edgeColors F hz) ((z.g • w).res F)
      ⟨⟨z.g • w, hv⟩,hw,rfl⟩
  rw [show (Sum.inl w : Label) = PlaceOver.lab ⟨w,hv⟩ from rfl, piecePin_lab, _root_.ite_eq_left eq]

lemma triangle_color {a : Cut Seam}
    (ht : Triangles.triangle (revCut e).val (revCut f).val a.val)
    {c : F.G}
    (hc : ∀ g ∈ edgeColors F e, ∀ h ∈ edgeColors F f, g / h = c) :
    Triangles.triangle (revCut e).val (revCut f).val (pieceEdge F a c).val := by
  intro x y z hy hz
  have eq : F.res (y/z).g = c := by
    have := hc _ (rev_mem_edgeColors F ((Profile.thick_pos ..).mp hy))
      _ (rev_mem_edgeColors F ((Profile.thick_pos ..).mp hz))
    simpa only [TimeType.div_g,inv_div,← map_div,div_div_div_cancel_right] using this
  apply (ht x y z hy hz).trans
  rw [Profile.thick,Profile.thick,pieceEdge_apply,_root_.ite_eq_left eq]

lemma triangle_mono {a e' f' : Cut Seam}
    (ht : Triangles.triangle (revCut e).val (revCut f).val a.val)
    (he : e' ≤ e) (hf : f' ≤ f) :
    Triangles.triangle (revCut e').val (revCut f').val a.val :=
  Profile.Triangle.mono ht (revCut_mono he) (revCut_mono hf) le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone

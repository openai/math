module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Cycles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Deflected

/-!
# Through a cloud — exact formulation on raw sections
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Scale

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {L : Dust F} {g w v edge : D}

omit [IsOrderedAddMonoid D] in
lemma cast_zero (he : 0 ≤ edge) (z : F.W v) :
    (F.castZ {edge} v z).val = 0 ↔ z.val ∈ F.W (v-edge) := by
  rw [Fabric.castZ_val, F.rf_zero, F.den_singleton he]
  exact ⟨fun t => ⟨t, z.property.2⟩, And.left⟩

lemma up_castZ (le : g ≤ v) (x : F.W g) :
    (F.up {edge} le).f (F.castZ {edge} g x).val =
      (F.castZ {edge} v (F.Wup le x)).val := by
  rw [Fabric.castZ_val, Fabric.up_rf]
  rfl

variable (hg : g ≤ v) (hw : w ≤ v)

lemma deflected_iff (he : 0 ≤ edge)
    (gg : (F.w (g-edge)).cx.Van 1)
    (ww : (F.w (w-edge)).cx.Van 1)
    (z : F.W v) :
    Deflected hg hw (F.castZ {edge} v z).val ↔
      ∃ (a : F.W g) (b : F.W w), z.val - a.val - b.val ∈ F.W (v-edge) := by
  have eq (a : F.W g) (b : F.W w) :
      (F.up {edge} hg).f (F.castZ {edge} g a).val +
        (F.up {edge} hw).f (F.castZ {edge} w b).val = (F.castZ {edge} v z).val ↔
        z.val - a.val - b.val ∈ F.W (v-edge) := by
    rw [up_castZ, up_castZ]
    have h := cast_zero he (z - (F.Wup hg a + F.Wup hw b))
    rw [map_sub, map_add, Submodule.coe_sub, Submodule.coe_add, sub_eq_zero] at h
    rw [eq_comm, h, sub_sub]
    rfl
  constructor
  · rintro ⟨x, hx, y, hy, e⟩
    obtain ⟨a, ha⟩ := castZ_surj he gg ⟨x, hx⟩
    obtain ⟨b, hb⟩ := castZ_surj he ww ⟨y, hy⟩
    exact ⟨a, b, (eq a b).mp (by rw [ha, hb]; exact e)⟩
  · rintro ⟨a, b, e⟩
    exact ⟨_, (F.castZ _ _ a).property, _, (F.castZ _ _ b).property, (eq a b).mpr e⟩

variable (h : L.OK) (r : HR)

lemma dim_snared (he : 0 ≤ edge) (van : ((F.piece (L.b r)).w (v-edge)).cx.Van 1)
    (z : F.W v) :
    (dim h r v z).val ∈ (L.fog r).W (v-edge) ↔
      ∃ ε : F.W v, ε.val ∈ (L.b r).space ∧ z.val - ε.val ∈ F.W (v-edge) := by
  have le := sub_le_self v he
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := dim_surj h r van ⟨_, hz⟩
    refine ⟨z - F.Wup le u, (dim_zero h ..).mp ?_, ?_⟩
    · rw [map_sub, dim_up, hu]
      exact sub_self _
    · rw [Submodule.coe_sub, sub_sub_cancel]
      exact u.property
  · rintro ⟨ε, hε, hz⟩
    have eq : z = F.Wup le ⟨_, hz⟩ + ε := Subtype.ext (sub_add_cancel _ _).symm
    rw [eq, map_add, dim_up, (dim_zero ..).mpr hε, add_zero]
    exact (dim h _ _ _).property

lemma deflected_fade_iff (he : 0 ≤ edge)
    (gg : ((L.fog r).w (g-edge)).cx.Van 1)
    (ww : ((L.fog r).w (w-edge)).cx.Van 1)
    (vg : ((F.piece (L.b r)).w g).cx.Van 1)
    (vw : ((F.piece (L.b r)).w w).cx.Van 1)
    (ve : ((F.piece (L.b r)).w (v-edge)).cx.Van 1)
    (z : F.W v) :
    Deflected hg hw (((h.fade r {edge}).diag v).f (F.castZ {edge} v z).val) ↔
      ∃ (a : F.W g) (b : F.W w) (ε : F.W v),
        ε.val ∈ (L.b r).space ∧ z.val - a.val - b.val - ε.val ∈ F.W (v-edge) := by
  rw [Fabric.castZ_val, h.fade_rf]
  change Deflected hg hw ((L.fog r).castZ {edge} v (dim h r v z)).val ↔ _
  rw [deflected_iff hg hw he gg ww, (dim_surj h r vg).exists]
  refine exists_congr fun a => ?_
  rw [(dim_surj h r vw).exists]
  refine exists_congr fun b => ?_
  have t := dim_snared h r he ve (z - F.Wup hg a - F.Wup hw b)
  rw [map_sub, map_sub, dim_up, dim_up] at t
  exact t

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

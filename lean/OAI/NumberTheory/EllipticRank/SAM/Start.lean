module
public import OAI.NumberTheory.EllipticRank.SAM.Cue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

theorem Rig.Laser.error_nonneg {r : Rig I D c X Z} {P p h} [Nonempty D] (L : r.Laser P p h) :
    0 ≤ h :=
  le_trans (add_nonneg (sub_nonneg.mpr (Sub.dim_mono le_top)) (Sub.dim_nonneg _))
    (L.loss Classical.ofNonempty)

@[internal] def monoRow (T : A ⟶ᵢ Play I D) : A ⟶ᵢ Choir I D 1 :=
  ★(fun a _ _ => T a)

/-- Repeat one Phase entry across columns. One-step interval benchmark
only tests a single column. -/
theorem first_row {P ε} [c.Fast] [G.Small (HFin 1)] (ok : OK c P)
    (i : Short c I) (d : Short c D) (s : Supply c V)
    (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ T : Draw c (Choir I D 1), Ticketed V P ε T := by
  obtain ⟨T,good⟩ := phase ok i d s pos low
  have := d.slim.ne
  let S : Draw c (Choir I D 1) := ⟨T.U,T.slim,monoRow T.read⟩
  refine ⟨S,?_⟩
  intro k _ _ X Z embed r p h L U stable v
  rw [hnatCast_one,Scale.res_one,one_mul,cool_one L.nonneg L.le_one _ _,diagonal,
    bot_inf_eq,Sub.dim_bot,mul_zero,zero_add]
  rcases em (hval v = 0) with e|e
  · rw [band,empty X e,bot_inf_eq,bot_inf_eq,Sub.dim_bot,mul_zero]
    focus_sum; intro
    exact AlmostLE.of_le ((sub_le_self _ (Sub.dim_nonneg _)).trans (add_nonneg L.error_nonneg pos.le))

  obtain ⟨j,ej⟩ : ∃ j : HFin k, hval v = hval j + 1 := by
    standardize with e
    exact ⟨⟨v.val-1,by omega⟩,by simp; omega⟩
  obtain ⟨o⟩ : Nonempty (HFin 1) := by standardize; infer_instance
  have em : Embeds X V := Embeds.trans ⟨_,key_inj X j⟩ embed
  let W := (key X j).preimage U
  apply AlmostLE.trans _ (good r L em W (stable.preimage (r.u.key_lock j)))
  apply AlmostLE.of_le
  apply sub_le_sub
  · refine mul_le_mul_of_nonneg_left ?_ (by rtrop only [L.nonneg,L.le_one])
    rw [←(key_inj X j).dim_image W]
    unfold W; rw [Hom.image_preimage]
    exact Sub.dim_mono (inf_le_inf (band_key X v j ej) le_rfl)
  · change _ ≤ ravg (fun a : T.U => ((r.run k (S.read a)).image U).dim)
    focus_sum; intro a
    have eq : S.read a o (hval j) = T.read a := by
      change monoRow T.read a o (hval j) = _
      standardize; rfl
    rw [←eq, ←Rig.entry,Hom.image_comp,Hom.image_comp]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (Hom.image_mono _ (Hom.image_le.mpr le_rfl)))

end OAI.NumberTheory.EllipticRank.SAM

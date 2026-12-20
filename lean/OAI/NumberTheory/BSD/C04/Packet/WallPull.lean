module
public import OAI.NumberTheory.BSD.C04.Packet.Mode
public import OAI.NumberTheory.BSD.Cat.Qlen
public import OAI.NumberTheory.BSD.C04.Stab.PacketGap
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

@[expose] public section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.PktMode

variable {ι : Type} [Finite ι] {m : PktMode}
    {A B : Herm ι ℚ} {v : Col ι}

theorem PD.add_ray (h : m.PD A) (hv : m.Ray v) {s : ℚ} (hs : 0 ≤ s) :
    m.PD (A + s • v.sq ℚ) :=
  ⟨h.width.add (hv.sq.smul _), h.pd.add_nonneg (smul_nonneg hs (v.sq_nonneg _))⟩

theorem delta_shorten (hv : m.Ray v) {s : ℚ} (hs : 0 ≤ s) (e : A + s • v.sq ℚ = B) :
    (m.delta A : ℝ) = (m.delta B : ℝ) * (1 - min 1 ((s : ℝ) / B.span (v.vec ℚ))) := by
  by_cases hB : m.PD B
  swap
  · rw [delta_non_pd hB, delta_non_pd (A := A) (fun h => hB (e ▸ h.add_ray hv hs))]
    simp
  rw [← eq_sub_iff_add_eq] at e
  subst A
  rw [(hB.width.sub (hv.sq.smul _)).delta, Col.sq,
    hB.pd.delta_sub_outer (v.vec_ne_zero ℚ), hB.width.delta]
  have ha : (0 : ℝ) < B.span (v.vec ℚ) := by exact_mod_cast hB.pd.span_pos (v.vec_ne_zero ℚ)
  push_cast
  cash only [ha]

variable {C : Stage} {W : Herm ι ℚ → C.Obj}

structure WallPacket (m : PktMode) (D : WallAct WallPos.weight W) (c : ℝ)
    (v : Col ι) (U : ∀ A, ℝ → (W A).Cut) : Prop extends m.WallOK D c where
  wall_mono (p) (hp : m.Active p) : (D p).Mono
  ray : m.Ray v
  anti (A : _) : Antitone (U A)
  length (A : _) (d) : qlen (U A d) =
    (W A).vol * min 1 (max d 0 / (A.span (v.vec ℚ) : ℝ))
  respects (p) (A B : _) (d) : ((D p).run A B).map (U A d) ≤ U B d
  complement {A B : _} (hB : m.PD B) (j : ℤ) (s : Thick ℚ) (hs : s.val ≤ B.span (v.vec ℚ))
    (e : A + s.val • v.sq ℚ = B) :
    U B ((B.span (v.vec ℚ) : ℝ) - s.val) ⊓ ((D.single (v.wall j) s).run A B).range = ⊥

theorem WallOK.subsingle_cut [C.Strict] {D : WallAct WallPos.weight W} {c}
    (h : m.WallOK D c) (ha : ¬m.PD A) : Subsingleton (W A).Cut :=
  subsingleton_of_top_eq_bot (eq_of_len_eq bot_le (Cut.len_bot.trans (h.vol_zero ha).symm)).symm

namespace WallPacket

variable {D : WallAct WallPos.weight W} {c : ℝ} {U}
    (h : WallPacket m D c v U)

include h

theorem length_shift (s : Thick ℚ) (e : A + s.val • v.sq ℚ = B) :
    HeckeWeil.AR.len (U B s.val) = c * (m.delta A : ℝ) := by
  have E := h.length B s.val
  rw [qlen, len_top, h.vol, max_eq_left (Rat.cast_nonneg.mpr s.property)] at E
  rw [delta_shorten h.ray s.property e]
  cash only [E]

private theorem normal_gap (hA : m.PD A) (s : Thick ℚ) (e : A + s.val • v.sq ℚ = B) (d) :
    gap (U B d) (U B ((B.span (v.vec ℚ) : ℝ) - s.val)) ≤ len (U A d) := by
  rcases le_total ((B.span (v.vec ℚ) : ℝ) - s.val) d with hd|hd
  · rw [gap_of_le (h.anti _ hd)]
    exact Cut.len_nonneg _
  rw [gap_eq, inf_of_le_right (h.anti _ hd), ← qlen_sub_qlen,
    ← sub_sub_cancel (W A).vol (len (U A d))]
  change _ ≤ (W A).vol - qlen _
  rw [h.length, h.length, h.length, h.vol, h.vol, delta_shorten h.ray s.property e]
  have hspan : (B.span (v.vec ℚ) : ℝ) = (A.span (v.vec ℚ) : ℝ) + s.val := by
    subst B
    exact_mod_cast hA.pd.span_add_outer (v.vec_ne_zero ℚ) (hA.add_ray h.ray s.property).pd
  have ha : (0 : ℝ) < A.span (v.vec ℚ) := by exact_mod_cast hA.pd.span_pos (v.vec_ne_zero ℚ)
  have hs : (0 : ℝ) ≤ s.val := Rat.cast_nonneg.mpr s.property
  rw [hspan, add_sub_cancel_right] at hd ⊢
  have ha' := le_add_of_nonneg_right (a := (A.span (v.vec ℚ) : ℝ)) hs
  have hs' := le_add_of_nonneg_left (a := (s.val : ℝ)) ha.le
  have hd' := max_le hd ha.le
  rw [max_eq_left ha.le, min_eq_right (div_le_one_of_le₀ ha' (ha.le.trans ha')),
    min_eq_right (div_le_one_of_le₀ hs' (ha.le.trans ha')),
    min_eq_right (div_le_one_of_le₀ (hd'.trans ha') (ha.le.trans ha')),
    min_eq_right (div_le_one_of_le₀ hd' ha.le)]
  refine le_of_eq ?_
  field_simp
  ring

variable [C.Strict]

private theorem normal (j : ℤ) (s : Thick ℚ) (e : A + s.val • v.sq ℚ = B) (d) :
    ((D.single (v.wall j) s).run A B).comap (U B d) = U A d := by
  by_cases hA : m.PD A
  swap; · exact (h.subsingle_cut hA).elim ..
  have hB : m.PD B := e ▸ hA.add_ray h.ray s.property
  have hs : s.val ≤ B.span (v.vec ℚ) := by
    subst B
    change s.val ≤ (A + s.val • Herm.outer (v.vec ℚ)).span _
    rw [hA.pd.span_add_outer (v.vec_ne_zero ℚ) hB.pd]
    exact le_add_of_nonneg_left (hA.pd.span_pos (v.vec_ne_zero ℚ)).le
  let f := (D.single (v.wall j) s).run A B
  have inj : Function.Injective f := by
    apply h.wall_mono _ (((m.ray_wall _).mpr h.ray).active _)
    rwa [WallAct.deg, WallPos.weight_single, Wall.sq_wall]
  let V := U B ((B.span (v.vec ℚ) : ℝ) - s.val)
  have comp : f.comap V = ⊥ := by
    rw [← Hom.comap_map_of_injective inj (f.comap V), Hom.map_comap,
      inf_comm, h.complement hB j s hs e, Hom.comap_bot]
    exact Hom.ker_eq_bot.mpr inj
  have l := (f.gap_comap_le_comap (U B d) V).trans (h.normal_gap hA s e d)
  rw [comp, gap_eq, inf_bot_eq, Cut.len_bot, sub_zero] at l
  exact (eq_of_qlen_le ((f.gc _ _).mp (h.respects ..)) (qlen_le_qlen_iff.mpr l)).symm

variable [PacketPullGap]

private theorem single (a : Wall ι) (ha : m.Ray a.col) (s : Thick ℚ)
    (e : A + s.val • a.sq ℚ = B) (d) :
    ((D.single a s).run A B).comap (U B d) = U A d := by
  by_cases hva : v.Parallel a.col
  · obtain ⟨j, he⟩ := Wall.exists_wall_eq hva.symm
    subst a
    rw [Wall.sq_wall] at e
    exact h.normal j s e d
  by_cases hA : m.PD A
  swap; · exact (h.subsingle_cut hA).elim ..
  obtain ⟨b, hab⟩ := a.exists_alt
  have H : D.TransverseTest m.Width (fun B => U B d) v a b c (max d 0) :=
    { transverse := hva
      alt := hab
      d_nonneg := le_max_right ..
      normal := fun hB _ => hB.add (h.ray.sq.smul _)
      ray := fun hB _ => hB.add (ha.wall_sq.smul _)
      vol := fun hB => by rw [h.length, h.vol_delta hB]
      comap_normal := fun _ s _ e => h.normal 0 s e d
      map := fun _ _ _ _ => h.respects ..
      map' := fun _ _ _ _ => h.respects ..
      cover := fun _ => h.cover ha hab _ }
  exact H.pulls hA.width s e

theorem pull {p} (hp : m.Active p) (e : A + WallPos.weight p = B) (d) :
    ((D p).run A B).comap (U B d) = U A d := by
  revert A B
  change ∀ (A B : Herm ι ℚ), A + WallPos.weight p = B →
    ((D p).run A B).comap (U B d) = U A d
  refine hp.induction ?_ ?_ ?_
  · intro A B e
    rw [map_zero, add_zero] at e
    subst B
    rw [D.zero, GOp.run_one, Hom.id_comap]
  · intro a ha s A B e
    rw [WallPos.weight_single] at e
    exact h.single a ha s e d
  · intro p q _ _ ip iq A B e
    rw [map_add, add_comm (WallPos.weight p), ← add_assoc] at e
    rw [D.add, GOp.run_mul_right _ _ rfl, D.deg, Hom.comp_comap, ip _ _ e, iq _ _ rfl]

end WallPacket
end OAI.NumberTheory.BSD.PktMode

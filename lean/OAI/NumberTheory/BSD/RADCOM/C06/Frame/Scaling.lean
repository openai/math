module
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Laws
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Homog
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! Basic frame laws, including scaling. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Sheet
variable {T : Tower} {C : Sheet} {F G : Frame T C}
  {Ω : Set Pos} {p q : Finset Pos} {u v : HMat ℕ}

section
variable [C.Linear KB]
lemma anchor [T.Laws] [Pen.Laws] {a b}
    (hf : F.Valid Ω) (hg : G.Valid Ω) (ha : F.Hom Ω G a) (hb : F.Hom Ω G b) (h : a 0 = b 0)
    (hu : Good Ω u) : a u = b u := by
  obtain ⟨p,hp,hu⟩ := hu
  exact (ha.pen hp).anchor (hb.pen hp) (hf.ex hp) (hg.ex hp).toLex
    ⟨Ok.zero, Ok.zero⟩ h ⟨hu, hu⟩

section
variable [C.Tensor] [C.Biexact] [C.Compatible KB]

lemma tensor_valid (h : F.Valid Ω) (X) : (F.tensor X).Valid Ω where
  ex hp := (h.ex hp).tensR X.flat
  linear hp := (h.linear hp).tensR X
  sw_iso s hu := (h.sw_iso s hu).mul (by simp)
  sw_nat s hu hv hs := by
    simp only [tensor_map, tensor_sw]
    rw [← Arr.comp_mul_comp, ← Arr.comp_mul_comp, h.sw_nat s hu hv hs]
    all_goals simp

lemma tensor_ready [C.Rectangle] [C.Length] [C.ProductLength]
    (h : F.Ready Ω) (X) : (F.tensor X).Ready Ω := by
  refine ⟨tensor_valid h.valid X, fun p hp t ht => ?_⟩
  simp only [r, tensor_obj, Ob.rk_mul]
  rw [← mul_assoc, ← h.tame hp _ ht]

end

variable [T.Laws] [C.Length]

lemma Valid.rank_mono (h : F.Valid Ω) (hu : Good Ω u) (hv : Good Ω v) (he : u ≤ v) :
    F.r u ≤ F.r v := by
  obtain ⟨p,hp,hu,hv⟩ := hu.pair hv
  exact (h.ex hp).rk_mono hu hv he

private lemma pure_aux (h : F.Valid Ω) (hp : (↑p : Set Pos) ⊆ Ω) {n : ℕ} {c : ℝ}
    (ok : ∀ t : ℚ, 0 < t → Ok p (t • u + v))
    (bound : ∀ t : ℚ, 0 < t → F.r (t • u + v) ≤ c * (t:ℝ)^n)
    {t : ℚ} (ht : 0 < t) :
    F.r (t • u + v) = (t:ℝ)^n * F.r ((1 : ℚ) • u + v) := by
  let g (x : ℝ) := (F.pen p).ep Ob.rk (x • u + v)
  have e (t : ℚ) (ht : 0 < t) : g t = F.r (t • u + v) := by
    unfold g
    rw [Rat.cast_smul_eq_qsmul]
    exact (h.ex hp).ep_rank (ok _ ht)
  have poly : Eul.IsPoly g := by
    refine ((F.pen p).ep Ob.rk).isPoly.comp fun L => ?_
    simp only [map_add, map_smul, smul_eq_mul]
    exact .add (.mul .id (.const _)) (.const _)
  have eq := poly.eq_pow_of_bound (k := n) (c := c) (by
    intro r hr
    rw [e _ hr, abs_of_nonneg (F.r_nonneg _)]
    exact bound _ hr) (t:ℝ)
  rw [e _ ht, ← Rat.cast_one (α := ℝ), e _ one_pos] at eq
  exact eq

private lemma pure_scale (h : F.Valid Ω) (hp : (↑p : Set Pos) ⊆ Ω) {c : ℝ}
    (hu : Ok p u)
    (bound : ∀ t : ℚ, 0 < t → F.r (scale p u t) ≤ c * (t:ℝ)^p.card)
    {t : ℚ} (ht : 0 < t) :
    F.r (scale p u t) = (t:ℝ)^p.card * F.r u := by
  nth_rw 2 [← scale_one p u]
  unfold scale
  simp_rw [sub_eq_add_neg]
  exact pure_aux h hp (fun _ hr => hu.scale hr) bound ht

lemma tame_of_le (h : F.Valid Ω) (g : G.Ready Ω)
    (hle : ∀ u, Good Ω u → F.r u ≤ G.r u) : F.Tame Ω := by
  intro p hp t ht
  rw [← scale_zero_left]
  apply pure_scale h hp (c := G.r 0) .zero _ ht
  intro t ht
  rw [mul_comm, scale_zero_left, ← g.tame hp _ ht]
  exact hle _ ((ok_radial _ ht).good hp)

private lemma scale_mul (p u t s) :
    scale p (scale p u s) t = scale p u (t*s) := by simp [scale, mul_smul]

private lemma scale_mono {t : ℚ} (ht : 0 < t) (h : u ≤ v) :
    scale p u t ≤ scale p v t := by
  simp only [scale, sub_le_sub_iff_right]
  exact smul_le_smul_of_nonneg_left (by simpa) ht.le

lemma Ready.rank_scale_single (h : F.Ready Ω) (hp : (↑p : Set Pos) ⊆ Ω) (hu : Ok p u)
    {t : ℚ} (ht : 0 < t) :
    F.r (scale p u t) = (t:ℝ)^p.card * F.r u := by
  obtain ⟨s,hs,hb⟩ := hu.exists_le_radial
  refine pure_scale h.valid hp (c := (s:ℝ)^p.card * F.r 0) hu ?_ ht
  intro t ht
  apply (h.valid.rank_mono ((hu.scale ht).good hp)
    (((ok_radial _ hs).scale ht).good hp) (scale_mono ht hb)).trans
  rw [← scale_zero_left, scale_mul, scale_zero_left, h.tame hp _ (mul_pos ht hs),
    Rat.cast_mul, mul_pow, mul_assoc, mul_comm]

lemma Ready.rank_scale (h : F.Ready Ω) (hp : (↑p : Set Pos) ⊆ Ω) (hq : (↑q : Set Pos) ⊆ Ω)
    (d : Disjoint p q) (hu : Ok p u) (hv : Ok q v) {t : ℚ} (ht : 0 < t) :
    F.r (scale p u t + v) = (t:ℝ)^p.card * F.r (u + v) := by
  obtain ⟨s,hs,hb⟩ := hv.exists_scale_nonpos
  let c := F.r (scale p u s) / (s:ℝ)^(p ∪ q).card
  have bound (t : ℚ) (ht : 0 < t) : F.r (scale p u t + v) ≤ c * (t:ℝ)^p.card := by
    unfold c
    rw [mul_comm, ← mul_div_assoc, le_div_iff₀' (by positivity),
      ← h.rank_scale_single (union_sub hp hq) ((hu.scale ht).add hv d) hs,
      ← h.rank_scale_single hp (hu.scale hs) ht, scale_union d,
      scale_mul, scale_mul, mul_comm t]
    have hx := hu.scale (mul_pos hs ht)
    exact h.valid.rank_mono ((hx.add (hv.scale hs) d).good (union_sub hp hq))
      (hx.good hp) (add_le_of_nonpos_right hb)
  have eq (t) : scale p u t + v = t • (u+base p) + (-base p + v) := by
    rw [scale, sub_eq_add_neg, add_assoc]
  nth_rw 2 [← scale_one p u]
  rw [eq, eq]
  refine pure_aux h.valid (union_sub hp hq) (c := c) ?_ ?_ ht
  · simp_rw [← eq]
    exact fun _ ht => (hu.scale ht).add hv d
  · simpa only [← eq]

end

lemma valid_fin [C.Linear KB] (ex : (F.pen p).Ex) (lin : (F.pen p).Linear)
    (iso : ∀ ⦃x y u⦄, Sw p x y → Ok p u → (F.sw x y u).Iso)
    (nat : ∀ ⦃x y u v s⦄, Sw p x y → Ok p u → Ok p v → s ∈ T.H (v-u) →
      F.map (u.ren (swapAxes x y)) (v.ren (swapAxes x y)) (T.ren (swapAxes x y) s)
        ⊚ F.sw x y u = F.sw x y v ⊚ F.map u v s) :
    F.Valid p where
  ex {q} h := by
    have e := Finset.coe_subset.mp h
    have d : (F.pen q).dom ⊆ (F.pen p).dom := fun _ hu => Ok.mono hu e
    have s : (F.pen q).supp ⊆ (F.pen p).supp := marks_mono e
    exact { box_domain q with
      map_one hu := ex.map_one (d hu)
      map_add hu hv := ex.map_add (d hu) (d hv)
      map_comp hu hv hw := ex.map_comp (d hu) (d hv) (d hw)
      lexAt hu hon hstep ht := by
        obtain ⟨h₁,h₂⟩ := ex.lexAt (d hu) (hon.mono s) hstep ht
        exact ⟨h₁,h₂⟩
      epi hu hon := ex.epi (d hu) (hon.mono s) }
  linear h := ⟨fun hu => lin.map_sca (Ok.mono hu (Finset.coe_subset.mp h))⟩
  sw_iso s hu := iso s (good_finset.mp hu)
  sw_nat s hu hv := nat s (good_finset.mp hu) (good_finset.mp hv)


/-! Freeze one probe. -/

open scoped Classical in
@[expose] noncomputable def freeze (F : Frame T C) (u : HMat ℕ) : Frame T C where
  obj v := F.obj (v + u)
  map v w := F.map (v+u) (w+u)
  sw x y v :=
    if u.ren (swapAxes x y) = u then F.sw x y (v+u)
    else (F.obj (v+u)).zero (F.obj (v.ren (swapAxes x y) + u))
  map_on _ _ _ := F.map_on ..
  sw_on x y v := by
    split
    · rename_i h
      simp [h]
    exact ⟨rfl, rfl⟩

lemma ext_data (o : ∀ u, F.obj u = G.obj u)
    (m : ∀ u v s, F.map u v s = G.map u v s)
    (s : ∀ x y u, F.sw x y u = G.sw x y u) : F = G := by
  cases F; cases G
  congr
  · exact funext o
  · exact funext fun _ => funext fun _ => funext (m _ _)
  · exact funext fun _ => funext fun _ => funext (s _ _)

@[simp] lemma freeze_zero (F : Frame T C) : F.freeze 0 = F := by
  apply ext_data <;> simp [freeze]

lemma freeze_pen (F : Frame T C) (u) (q p) :
    (F.freeze u).pen q =
      ((F.pen (q ∪ p)).slice (marks q) u).over (box q) := rfl

lemma freeze_default (F : Frame T C) (u) : (F.freeze u).obj 0 = F.obj u := by
  simp [freeze]

variable {x y : Pos}

lemma swap_away (d : Disjoint q p) (s : Sw q x y) :
    Set.EqOn (swapAxes x y) id (marks p) := by
  rw [← axisMap_id]
  refine axisMap_eq_on fun z hz => Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · exact ne_of_mem_of_not_mem hz (Finset.disjoint_left.mp d s.left)
  · exact ne_of_mem_of_not_mem hz (Finset.disjoint_left.mp d s.right)

lemma ok_swap_away (d : Disjoint q p) (s : Sw q x y) (hu : Ok p u) :
    u.ren (swapAxes x y) = u := by
  rw [hu.on.ren_congr (swap_away d s), HMat.ren_id]

lemma freeze_sw (F : Frame T C) (d : Disjoint q p) (s : Sw q x y) (hu : Ok p u) (v) :
    (F.freeze u).sw x y v = F.sw x y (v+u) := by
  simp [freeze, ok_swap_away d s hu]

variable [T.Laws] [C.Linear KB]

lemma Ready.freeze [C.Length] (h : F.Ready Ω)
    (hq : (↑q : Set Pos) ⊆ Ω) (hp : (↑p : Set Pos) ⊆ Ω)
    (d : Disjoint q p) (hu : Ok p u) : (F.freeze u).Ready q := by
  have b := union_sub hq hp
  have sub : box q ⊆ ((F.pen (q ∪ p)).slice (marks q) u).dom :=
    fun _ hv => ⟨Ok.width hv, Ok.add hv hu d⟩
  refine ⟨valid_fin ?_ ?_ ?_ ?_, ?_⟩
  · rw [freeze_pen F u q p]
    exact ((h.ex b).slice (marks_mono Finset.subset_union_left) u).over sub (box_domain q)
  · rw [freeze_pen F u q p]
    exact ((h.linear b).slice _ u).over sub
  · intro x y v s hv
    rw [freeze_sw F d s hu]
    exact h.sw_iso (s.mono hq) ((hv.add hu d).good b)
  · intro x y v w t s hv hw ht
    rw [freeze_sw F d s hu, freeze_sw F d s hu]
    simpa only [HMat.ren_add, ok_swap_away d s hu, Frame.freeze] using
      h.sw_nat (s.mono hq) ((hv.add hu d).good b) ((hw.add hu d).good b)
        (s := t) (by simpa using ht)
  · intro q' hq' t ht
    rw [← scale_zero_left]
    exact h.rank_scale (hq'.trans hq) hp
      (d.mono_left (Finset.coe_subset.mp hq')) .zero hu ht

lemma Valid.freeze_ent (h : F.Valid Ω)
    (hq : (↑q : Set Pos) ⊆ Ω) (hp : (↑p : Set Pos) ⊆ Ω)
    (d : Disjoint q p) (hu : Ok p u) (hv : Ok p v) {t} (ht : t ∈ T.H (v-u)) :
    (F.freeze u).Ent q (F.freeze v) (F.map u v t) := by
  have b := union_sub hq hp
  refine ⟨fun w => F.map (w+u) (w+v) t, ⟨fun _ => F.map_on .., ?_, ?_⟩, by simp⟩
  · intro w z s hw hz hs
    rw [good_finset] at hw hz
    simpa only [pen_map, freeze] using calc
      _ = _ := (h.ex b).map_comp (hw.add hu d) (hw.add hv d) (hz.add hv d)
        (s:=t) (by simpa) (t:=s) (by simpa)
      _ = _ := by rw [mul_comm]
      _ = _ := ((h.ex b).map_comp (hw.add hu d) (hz.add hu d) (hz.add hv d)
        (s:=s) (by simpa) (t:=t) (by simpa)).symm
  · intro x y w s hw
    rw [good_finset] at hw
    rw [freeze_sw F d s hv, freeze_sw F d s hu,
      ← h.sw_nat (s.mono hq) ((hw.add hu d).good b) ((hw.add hv d).good b) (by simpa),
      T.ren_congr ht (hv.width.sub hu.width).on (swap_away d s), T.ren_id ht,
      HMat.ren_add, HMat.ren_add, ok_swap_away d s hv, ok_swap_away d s hu]

end OAI.NumberTheory.BSD.RADCOM.SF.Frame

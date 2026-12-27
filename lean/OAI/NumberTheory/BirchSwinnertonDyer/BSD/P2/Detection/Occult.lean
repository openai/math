module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Probe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-! Finite-place detection, including a comparison rule for leakage
under pin inclusions. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Real _root_.CategoryTheory CategoryTheory Limits

noncomputable section

namespace BSD.P2.Detection
open H SharedCat

lemma carry {A : Arith} {X Y : A.C} (d m : Depth A) (f : X ⟶ Y)
    (h : imageSubobject f ≤ m.down Y) :
    ∃ g, d.π X ≫ g = f ≫ (m+d).π Y := by
  refine ⟨_,d.π_desc _ ?_⟩
  rw [← Category.assoc, ← Subobject.image_le_kernel_iff, Depth.kernel_π,
    ← Depth.onSub_image,Depth.add_down]
  exact d.onSub_mono h

namespace Probe

variable (r : Probe) {A : Arith} [Shifts A] (T : Tape A) [T.Good] [Good A]
variable {P : Pole} {s t w u : ℝ} (v : FPlace r.F) (n : ℕ)

lemma lands (hs : 0 ≤ s) (hw : s ≤ w)
    (ht : t ≤ r.window v n s) (h : P.Drop u w)
    (hp : s • (Cell.place r.F (.finite v)).pole ≤ P) :
    imageSubobject (T.incl u w P ≫ r.e T w n) ≤
      (r.line A (.finite v) t).down _ := by
  let m := r.line A (.finite v) t
  have z : m.leak (r.e T w n) (T.cut w P) = 0 :=
    m.leak_zero _ (T.rational_cut w (r.tag_nn n)) (r.ker T n)
      ((T.spec_cut_antitone _ _ (smul_nonneg hs (Cell.pole_nonneg _)) hp).trans
        (r.digit T v n hw ht))
  rw [m.leak_eq,size_eq_zero,m.thru_eq_bot] at z
  rw [Subobject.image_comp,T.image_incl h]
  exact z

def page (w) (d : Depth A) := r.e T w n ≫ d.π _

lemma carries_wide (hs : 0 ≤ s) (hw : s ≤ w)
    (active : (r.B n).Active (r.g⁻¹ • v).p u)
    (ht : t ≤ r.window v n s) (h : P.Drop u w)
    (hp : s • (Cell.place r.F (.finite v)).pole ≤ P)
    (x : ℝ) :
    let l := r.line A (.finite v)
    ∃ g, r.page T n u (l x) ≫ g = T.incl u w P ≫ r.page T n w (l t + l x) := by
  let m := r.line A (.finite v) t
  let d := r.line A (.finite v) x
  let K := T.kernel u (r.wave n)
  let V := T.kernel w (r.wave n)
  let i := T.incl u w P
  let f := faceMap i K V ≫ T.toSlot w (r.wave n)
  have k (z) : T.kernel z (r.wave n) = r.K T z n := T.kernel_pulse ..
  have vk : Rational V := (r.spoken T n).rational _
  have ik : pushCut i K ≤ V := by
    rw [show K = _ from k _,show V = _ from k _]
    exact T.push_incl_cut_le h (r.tag_nn _)
  have eq : faceπ K ≫ f = i ≫ r.e T w n :=
    faceπ_faceMap_assoc vk ik _
  have lands : imageSubobject f ≤ m.down _ := by
    rw [← Subobject.image_comp_epi (faceπ K),eq]
    exact r.lands T v n hs hw ht h hp
  obtain ⟨g,hg⟩ := carry d m f lands
  have : IsIso (d.redMap (T.toSlot u (r.wave n))) :=
    T.iso_red_toSlot_pulse _ _ _ active (A.shiftAt_le_shiftP _ _ x)
  refine ⟨inv (d.redMap (T.toSlot u (r.wave n))) ≫ g,?_⟩
  rw [page,page,e,Tape.eval,Category.assoc, Category.assoc,
    ← Depth.π_redMap_assoc,IsIso.hom_inv_id_assoc,hg,
    ← Category.assoc,eq,Category.assoc]

lemma advance (d : Depth A) {q : Nat.Primes} (hq : ∀ s, d.Coprm (A.shiftP q s)) (h : u ≤ w) :
    ∃ g, IsIso g ∧ r.page T n u d ≫ g = T.radix q u w ≫ r.page T n w d := by
  obtain ⟨b,e,i⟩ := r.stride T n hq h
  refine ⟨_,i,?_⟩
  rw [page,page,Category.assoc,d.π_redMap,← Category.assoc,e,Category.assoc]

lemma carries (hs : 0 ≤ s)
    (ht : t ≤ r.window v n s) (h : P.Drop u w)
    (hp : s • (Cell.place r.F (.finite v)).pole ≤ P)
    (x : ℝ) :
    let l := r.line A (.finite v)
    ∃ g, r.page T n u (l x) ≫ g = T.incl u w P ≫ r.page T n w (l t + l x) := by
  intro l
  let p := (r.g⁻¹ • v).p
  let u' := max u (max s ((r.B n).h*logPeriod p))
  let w' := u'+P.width
  have h' : P.Drop u' w' := ⟨h.nonneg,h.isPin,rfl⟩
  have hu : u ≤ u' := le_max_left ..
  have hw : w ≤ w' := h.eq.trans_le (by unfold w';gcongr)
  obtain ⟨f,hf⟩ := r.carries_wide T v n hs
    (((le_max_left ..).trans (le_max_right ..)).trans
      (show u' ≤ w' from le_add_of_nonneg_right (Pole.width_nonneg h.nonneg)))
    ((le_max_right ..).trans (le_max_right ..)) ht h' hp x
  obtain ⟨q,hq⟩ := exists_ne p
  have off (y a) : (l y).Coprm (A.shiftP q a) :=
    (A.shiftP_coprm hq.symm y a).of_le_left (A.shiftAt_le_shiftP _ _ _)
  obtain ⟨g,_,hg⟩ := r.advance T n _ (off x) hu
  obtain ⟨b,i,hb⟩ := r.advance T n _ (fun a => (off t a).add_left (off x a)) hw
  have comm : T.radix q u u' ≫ T.incl u' w' P = T.incl u w P ≫ T.radix q w w' := by
    rw [Tape.radix,Tape.radix,T.incl_comp (Pole.radix_drop q hu) h',
      T.incl_comp h (Pole.radix_drop q hw), add_comm _ P,
      show w'-w=u'-u by rw [h'.eq,h.eq];abel]
  refine ⟨g ≫ f ≫ inv b,?_⟩
  rw [← cancel_mono b,Category.assoc, Category.assoc,Category.assoc,
    IsIso.inv_hom_id,Category.comp_id, ← Category.assoc,hg,Category.assoc,hf,
    ← Category.assoc, comm,Category.assoc,Category.assoc,hb]

lemma leak_incl (hs : 0 ≤ s)
    (ht : t ≤ r.window v n s) (h : P.Drop u w)
    (hp : s • (Cell.place r.F (.finite v)).pole ≤ P)
    (x : ℝ) {U : Cut (T.obj u)} (hU : Clear U) :
    let l := r.line A (.finite v)
    (l t + l x).leak (r.e T w n) (pushCut (T.incl u w P) U)
      ≤ (l x).leak (r.e T u n) U := by
  intro l
  obtain ⟨f,e⟩ := r.carries T v n hs ht h hp x
  rw [page,page] at e
  rw [Depth.leak_eq,Depth.thru,hU.sat_push,← Subobject.push_comp,
    ← e,Subobject.push_comp]
  simpa using! (Torsion.dirDist_push_le f ((l x).thru (r.e T u n) U) ⊥)

@[expose] public def Pass (v : FPlace r.F) (x : ℝ) (U : Cut (T.obj u)) :=
  Tendsto (fun n => (r.line A (.finite v) x).leak (r.e T u n) U / r.vol n) atTop (𝓝 0)

public lemma pass_incl (hs : 0 ≤ s) (h : P.Drop u w)
    (hp : s • (Cell.place r.F (.finite v)).pole ≤ P)
    (x : ℝ) (hx : 0 ≤ x)
    {U : Cut (T.obj u)} (hU : Clear U) (pass : r.Pass T v x U) :
    r.Pass T v (r.ρ*s + x) (pushCut (T.incl u w P) U) := by
  let l := r.line A (.finite v)
  let t := r.ρ*s
  let dur (n) := min t (r.window v n s)
  have ht : Tendsto dur atTop (𝓝 t) := by
    simpa using! (tendsto_const_nhds (x := r.ρ*s)).min (r.tends_window v s)
  have fee : Tendsto (fun n => (l t).cost - (l (dur n)).cost) atTop (𝓝 0) := by
    simp_rw [Shift.cost_apply']
    have hc := (ht.max (tendsto_const_nhds (x := 0))).const_mul l.weight
    simpa using hc.const_sub (l.weight * max t 0)
  unfold Pass at *
  have lim := pass.add fee
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall (fun _ => div_nonneg (Depth.leak_nonneg ..) (r.vol_pos _).le))
    (.of_forall (fun n => ?_))
  have h1 := r.leak_incl T v n hs (show dur n ≤ _ from min_le_right ..) h hp x hU
  have h2 := Depth.leak_depth (r.e T w n) (show l (dur n) + l x ≤ l t + l x from
    add_le_add_left (l.monotone (min_le_left ..)) _) (pushCut (T.incl u w P) U)
  rw [r.mass_S,Depth.cost_add,Depth.cost_add,add_sub_add_right_eq_sub] at h2
  rw [l.map_add' _ _ (mul_nonneg r.ρ_pos.le hs) hx,
    div_le_iff₀' (r.vol_pos _),mul_add,mul_div_cancel₀ _ (r.vol_pos _).ne']
  exact h2.trans (add_le_add h1 le_rfl)

omit [Good A] [T.Good] in
lemma pass_zero (U : Cut (T.obj u)) : r.Pass T v 0 U := by
  refine tendsto_const_nhds.congr fun n => ?_
  have : (r.line A (.finite v) 0).leak (r.e T u n) U = 0 := by
    rw [Depth.leak_eq,size_eq_zero,Depth.thru_eq_bot]
    simp
  rw [this,zero_div]

variable {δ : ℝ}

public lemma finite (hs : 0 < s) (hδ : 0 ≤ δ) :
    Tendsto (r.leak T (.finite v) s δ w) atTop (𝓝 0) := by
  let P := r.drop (.finite v) s δ
  have hp : s • (Cell.place r.F (.finite v)).pole ≤ P :=
    le_add_of_nonneg_right (smul_nonneg hδ Pole.H_nonneg)
  have dr : P.Drop (w-P.width) w := ⟨(smul_nonneg hs.le (Cell.pole_nonneg _)).trans hp,
    ((Cell.isPin_place _ _).smul _).add (Pole.isPin_H.smul _), by ring⟩
  have a := r.pass_incl T v hs.le dr hp 0 le_rfl (clear_top _) (r.pass_zero T v _)
  rw [T.push_incl_top dr,add_zero] at a
  exact a

end Probe

variable {A : Arith} [Shifts A] (T : Tape A) [T.Good] [Good A]

/-- Target left for the archimedean estimate. -/
@[expose] public def Arch : Prop :=
  ∀ r : Probe, ∀ v, ∀ s δ, 0 < s → 0 < δ → ∀ w,
    (r.drop (.infinite v) s δ).width < w →
    Tendsto (r.leak T (.infinite v) s δ w) atTop (𝓝 0)

public lemma of_arch (h : Arch T) : T.Detection where
  sense F v g {s w δ} hs _ hδ {x B} thin := by
    let r : Probe := ⟨F,g,x,B,thin⟩
    have tend : Tendsto (r.leak T v s δ w) atTop (𝓝 0) := by
      have h0 : 0 ≤ δ := hδ.elim le_of_lt (fun h => h.1.ge)
      cases v with
      | finite v => exact r.finite T v hs h0
      | infinite v =>
        have hd := hδ.resolve_right (by rintro ⟨_,_,e⟩; cases e)
        rcases lt_or_ge (r.drop (.infinite v) s δ).width w with lt|ge
        · exact h r v s δ hs hd w lt
        have nn : 0 ≤ r.drop (.infinite v) s δ :=
          add_nonneg (smul_nonneg hs.le (Cell.pole_nonneg _)) (smul_nonneg h0 Pole.H_nonneg)
        refine tendsto_const_nhds.congr fun n => ?_
        simp [Probe.leak,Depth.leak_eq,Depth.thru,T.cut_eq_bot nn ge, sat_bot,Subobject.push_bot]
    have hn : (r.hue.deg:ℝ) ≠ 0 := by exact_mod_cast r.hue.deg_pos.ne'
    simpa only [Probe.leak,r.vol_eq,div_div_eq_mul_div,div_right_comm (_ * _) _ (r.hue.deg:ℝ),
      mul_div_cancel_right₀ _ hn,zero_div] using!
      (tend.div_const r.hue.deg)

end BSD.P2.Detection

end
end OAI.NumberTheory.BirchSwinnertonDyer

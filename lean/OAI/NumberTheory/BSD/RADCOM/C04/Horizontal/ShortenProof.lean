module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Shorten
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetBase
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.PacketMap
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
namespace ShortenProof

open Sheet HMat LitMult

section Shortens

variable {Λ : Type*} {C : Sheet} {X Y : C.Ob} {f : C.Arr} {g j : Λ}
variable {w r : ℝ} {P Q : Λ → ℝ → C.Cut}

private lemma pair (p : IsFan ⊥ X.full w P) (ne : j ≠ g) {b c : ℝ} (h : b+c=w) :
    IsComplOn ⊥ X.full (P j b) (P g c) := by
  rcases le_total b 0 with hb|hb
  · rw [p.of_nonpos j hb, p.of_full_le g (by linarith : w ≤ c)]
    exact ⟨by simp, by simp⟩
  rcases le_total c 0 with hc|hc
  · rw [p.of_nonpos g hc, p.of_full_le j (by linarith : w ≤ b)]
    exact ⟨by simp, by simp⟩
  exact p.compl (p.pair_two ne hb hc h)

lemma shortens [Nontrivial Λ] (p : IsFan ⊥ X.full (w-r) P) (q : IsFan ⊥ Y.full w Q)
    (t : f :ₒ X ⟶ Y) (m : f.Mono) (im : f.im = Q g r)
    (same : ∀ b, f.map (P g b) ≤ Q g (b+r))
    (all : ∀ j b, f.map (P j b) ≤ Q j b) :
    Shortens X Y P Q g r f := by
  have h (j) (ne : j ≠ g) {b c : ℝ} (e : b+c=w) :
      SplitMap X Y f (P j b) (P g (c-r)) (Q j b) (Q g c) :=
    ⟨t, pair p ne (by linarith), pair q ne e, all .., by simpa using same (c-r)⟩
  refine ⟨t,m,im,?_,?_⟩
  · intro b
    obtain ⟨j,n⟩ := exists_ne g
    rw [(h j n (sub_add_cancel w b)).symm.comap, m.ker, bot_sup_eq]
  · intro j n b
    rw [(h j n (add_sub_cancel b w)).comap, m.ker, bot_sup_eq]

end Shortens

variable (W : Coh) [W.Coords] (E : Curve)

structure Witness (t u w r : ℝ) (g : E.dyadic) (f : W.G.Arr) : Prop where
  on : f :ₒ W.η.ob (W.unary t u) ⟶ W.η.ob (W.unary t w)
  mono : f.Mono
  im : f.im = W.jet E t w g r
  same (b) : f.map (W.jet E t u g b) ≤ W.jet E t w g (b+r)
  all (j : E.dyadic) (b) : f.map (W.jet E t u j b) ≤ W.jet E t w j b
  specializes {p h} : E.Good p → 0 ≤ h →
    ∃ f', (W.place p).Specializes h (W.unary t u) (W.unary t w) f f' ∧ f'.Mono

variable [JetLaw] {W E} in
open Arr in
lemma Witness.retag {t u w r g f} (k : Witness W E t u w r g f) (s : ℝ) :
    ∃ f, Witness W E s u w r g f := by
  have on := k.on
  have a := W.iso_unaryTag s t u
  have b := W.iso_unaryTag t s w
  refine ⟨W.η.arr (W.unaryTag t s w) ⊚ (f ⊚ W.η.arr (W.unaryTag s t u)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wt
  · exact (W.η.iso_arrT b).mono.comp (k.mono.comp (W.η.iso_arrT a).mono (by wt)) (by wt)
  · rw [im_comp, (W.η.iso_arrT a).epi.im_comp (by wt), k.im, W.unaryTag_jet]
  · intro d
    rw [map_comp, map_comp, W.unaryTag_jet, ← W.unaryTag_jet E t s]
    exact map_mono _ (k.same d)
  · intro j d
    rw [map_comp, map_comp, W.unaryTag_jet, ← W.unaryTag_jet E t s]
    exact map_mono _ (k.all j d)
  · intro p h hp hh
    obtain ⟨f',sp,m⟩ := k.specializes hp hh
    have tag := fun x y z => (W.place p).specializes_arr hh (W.bundle_unary x z)
      (W.bundle_unary y z) (W.unaryTag_on x y z)
    have e := W.extended p
    exact ⟨_, (tag ..).comp (sp.comp (tag ..) e) e,
      ((W.place p).iso_redArr h b).mono.comp
        (m.comp ((W.place p).iso_redArr h a).mono (by wt)) (by wt)⟩

-- Use a single E axis.
local notation "I" => (0 : ℕ)
local notation "S" => ({I} : Finset ℕ)
local notation "v" => QMat.unitRow I
local notation "A" => diagId S

lemma hi : I ∈ S := by simp
lemma hc : color I = .E := rfl
lemma hv : (v).HorizontalRay .E S := .unitRow hi hc
lemma tor (g : E.dyadic) : IsOfFinAddOrder g.val := E.dyadic_le_tors g.property

variable {u w r : ℚ}

lemma dp (hu : 0 < u) : (u • A).DP S := HJetProof.axis I hu

lemma diag (h : r < w) : (r : ℝ) < (w • A).diagonal I := by
  rw [HJetProof.diag_axis]; exact_mod_cast h

section
variable [HJetAPI]

lemma jet (hu : 0 < u) (g : E.dyadic) (d) :
    W.jet E I u g d = W.hjet E .E (u • A) I g.val d :=
  (W.hjet_axis E hc hu g.val d).symm

lemma image (hr : 0 ≤ r) (lt : r < w) (g : E.dyadic) :
    (W.act E ((w-r) • A) (w • A) (wall E .E v g.val r)).im = W.jet E I w g r := by
  have hw := hr.trans_lt lt
  rw [sub_smul, jet W E hw, W.act_axis_im E (dp hw) hi hc (tor E g) hr (diag lt)]
end

variable [Arithmetic] in
lemma adm (g : E.dyadic) (w : ℚ) (hr : 0 ≤ r) :
    Adm (w • A - (w-r) • A) (wall E .E v g.val r) := by
  rw [sub_smul, sub_sub_cancel, ← QMat.sq_unitRow]
  exact hv.adm (tor E g) hr

section
variable [Arithmetic] [HJetAPI] [HWallsAPI] [MarkerAPI] [JetLaw]

lemma witness (t : ℝ) (g : E.dyadic) (hr : 0 ≤ r) (lt : r < w) :
    ∃ f, Witness W E t (w-r) w r g f := by
  rw [← Rat.cast_sub]
  refine Witness.retag (t := I)
    (f := W.act E ((w-r) • A) (w • A) (wall E .E v g.val r)) ?_ t
  have hw := hr.trans_lt lt
  have hu := sub_pos.mpr lt
  have h1 := (dp hu).toPD
  have h2 := (dp hw).toPD
  have e : (w-r) • A + r • (v).sq = w • A := by
    rw [QMat.sq_unitRow, sub_smul, sub_add_cancel]
  have ad := adm E g w hr
  refine ⟨?_, ?_, image W E hr lt g, ?_, ?_, ?_⟩
  · rw [← W.horiz_axis E I hu, ← W.horiz_axis E I hw]; wt
  · have := W.act_wall_mono E h1 hv g.property hr
    rwa [e] at this
  · apply (W.fan_jet E I (Rat.cast_pos.mpr hu)).map_le_from_rat
      (by rw [src_act, W.horiz_axis E I hu])
      ((W.jet_antitone E I w g).comp_monotone (monotone_id.add_const _))
    intro b hb hbu
    have l := Rat.cast_lt.mp hbu
    have l' : b+r < w := lt_sub_iff_add_lt.mp l
    have hr' := add_nonneg hb hr
    have es : w-(b+r) = w-r-b := by abel
    have comp := W.act_congr ((dp (sub_pos.mpr l')).toPD) h2 (adm E g w hr')
      (wall_add E hv.integral (tor E g) hb hr)
    change _ ≤ W.jet E I w g ((b : ℝ) + r)
    rw [← image W E hb l, ← Rat.cast_add, ← image W E hr' l',
      ← Arr.im_comp, W.act_comp (dp (sub_pos.mpr l)).toPD h1 h2 (adm E g _ hb) ad,
      comp, es, mul_comm]
  · intro j b
    have le : (w-r) • A ≤ w • A := by
      rw [sub_smul]
      exact sub_le_self _ (smul_nonneg hr (diagId_nonneg _))
    rw [jet W E hu, jet W E hw]
    exact W.act_hjet E (dp hu) (dp hw) le hi hc ad (tor E j) b
  · intro p h hp hh
    rw [← W.horiz_axis E I hu, ← W.horiz_axis E I hw]
    have mono := W.actAt_wall_mono E hp hh h1 hv g.property hr
    rw [e] at mono
    exact ⟨_, W.spec_act p hh h1 h2 ad, mono⟩

end

local notation "N" => (-QMat.diagId S)

lemma neg_v : v * N = -v := by rw [QMat.mul_neg, hv.cols.mul_diagId]

lemma integral : (N).Integral True color color := .neg (.diagId _)

lemma negPull (q : ℚ) : (q • A).pull N = q • A := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, smul_pull, ← QMat.sq_unitRow, ← QMat.sq_mul, neg_v, QMat.sq_neg]

variable [HJetAPI]

lemma neg_match (g : E.dyadic) (hr : 0 ≤ r) (lt : r < w) :
    (W.act E ((w-r) • A) (w • A) (wall E .E (-v) (-g).val r)).im ≤ W.jet E I w g r := by
  have axes : ∀ i ∈ S, color i = .E := by simp
  have m : MatchedWall E .E S S (-v) (-g).val r (fun _ => g.val) (fun _ => r) :=
    ⟨le_rfl,axes,hv.neg,(-g).property,hr,fun _ _ => g.property,
      (E.hit I (a := .E) (fun _ => g.val) hi hc).neg.matches axes,
      fun _ _ => Rat.cast_nonneg.mpr hr,by simp⟩
  have hw := hr.trans_lt lt
  have e : w • A - r • (-v).sq = (w-r) • A := by rw [QMat.sq_neg, QMat.sq_unitRow, sub_smul]
  have h := W.act_wall_matched E (dp hw)
    (by rw [e]; exact (dp (sub_pos.mpr lt)).toPD) m
  rwa [e, Finset.sup_singleton, ← jet W E hw] at h

variable [MarkerAPI]

lemma motion_neg [JetLaw] [Arithmetic] (hw : 0 < w) :
    ∃ f : W.C.Arr, (f :ₒ W.unary I w ⟶ W.unary I w) ∧ f.Iso ∧
      ∀ (g : E.dyadic) b, (W.η.arr f).map (W.jet E I w g b) = W.jet E I w (-g : E.dyadic) b := by
  let f := W.hpull E (w • A) N
  have t : f :ₒ W.unary I w ⟶ W.unary I w := by
    simp [f, negPull, W.horiz_axis E _ hw]
  have h := (dp hw).toPD
  have i : f.Iso := by
    have can : CanPull (w • A) N := ⟨integral, S, S, h, by rwa [negPull], rfl⟩
    have n : N * N = QMat.diagId S := by
      rw [QMat.neg_mul, QMat.mul_neg, neg_neg, QMat.diagId_mul_diagId, Finset.inter_self]
    have c := W.hpull_comp E can (Q := N) (by rwa [negPull])
    rw [negPull, n, W.hpull_diagId E h] at c
    have d : (f ⊚ f).Iso := by rw [show f ⊚ f = _ from c]; wt
    exact ⟨d.mono.of_comp,d.epi.of_comp⟩
  refine ⟨f,t,i,?_⟩
  intro g
  apply (W.fan_jet E I (Rat.cast_pos.mpr hw)).map_eq_from_rat (by wt) (W.η.iso_arrT i).mono
  intro r hr lr
  have lt := Rat.cast_lt.mp lr
  have k := (dp (sub_pos.mpr lt)).toPD
  have ad := adm E g w hr
  have p := W.hpull_act k h ad integral rfl (by rwa [negPull]) (by rwa [negPull])
  rw [negPull, negPull] at p
  have ad' := ad.pull integral
  rw [sub_pull, negPull, negPull] at ad'
  have pw := pull_wall E hv.integral (tor E g) hr integral
  have e : w • A - (w-r) • A = r • (v).sq := by rw [QMat.sq_unitRow, sub_smul, sub_sub_cancel]
  rw [← e, neg_v] at pw
  have m := neg_match W E (-g) hr lt
  rw [neg_neg] at m
  unfold f
  rw [← image W E hr lt, ← Arr.im_comp, p, W.act_congr k h ad' pw]
  exact (Arr.im_comp_le_im ..).trans m

lemma motion_add (hw : 0 < w) (g : E.dyadic) :
    ∃ f : W.C.Arr, (f :ₒ W.unary I w ⟶ W.unary I w) ∧ f.Iso ∧
      ∀ (j : E.dyadic) b, (W.η.arr f).map (W.jet E I w j b) = W.jet E I w (g+j : E.dyadic) b := by
  obtain ⟨t,ht,e⟩ := E.exists_unitRow_torsion (a := .E) (-g).val hc (tor E (-g))
  refine ⟨_, ?_, W.deck_iso E (dp hw).toPD ht, ?_⟩
  · rw [← W.horiz_axis E I hw]; wt
  · intro j b
    rw [add_comm, ← sub_neg_eq_add, jet W E hw, jet W E hw]
    exact W.deck_hjet E (dp hw) hi hc ht (tor E j) e b

lemma signed [JetLaw] [Arithmetic] (hw : 0 < w) (t t' : ℝ) (g : E.dyadic) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    ∃ f : W.C.Arr, (f :ₒ W.unary t w ⟶ W.unary t' w) ∧ f.Iso ∧
      ∀ (j : E.dyadic) b, (W.η.arr f).map (W.jet E t w j b) =
        W.jet E t' w (g + z • j : E.dyadic) b := by
  obtain ⟨f,on,i,h⟩ := motion_add W E hw g
  obtain ⟨m,on',i',h'⟩ :
      ∃ m : W.C.Arr, (m :ₒ W.unary I w ⟶ W.unary I w) ∧ m.Iso ∧
        ∀ (j : E.dyadic) b, (W.η.arr m).map (W.jet E I w j b) =
          W.jet E I w (g + z • j : E.dyadic) b := by
    rcases hz with rfl|rfl
    · exact ⟨f,on,i,by simpa only [one_smul] using h⟩
    obtain ⟨n,tn,ni,hn⟩ := motion_neg W E hw
    refine ⟨f ⊚ n, by wt, by wt, ?_⟩
    intro j b
    rw [neg_smul, one_smul, W.η.arr_compT (by wt), Arr.map_comp, hn, h]
  refine ⟨W.unaryTag I t' w ⊚ (m ⊚ W.unaryTag t I w), by wt, by wt, ?_⟩
  intro j b
  rw [W.η.arr_compT (by wt), Arr.map_comp, W.η.arr_compT (by wt), Arr.map_comp,
    W.unaryTag_jet, h', W.unaryTag_jet]

end ShortenProof

open ShortenProof Sheet

public theorem jetShortenAPI [LitMult.Arithmetic] [JetLaw]
    [MarkerAPI] [HJetAPI] [HWallsAPI] : JetShortenAPI where
  jet_shorten := by
    rintro W _ E t _ _ g ⟨w, rfl⟩ ⟨r, rfl⟩ hr lt
    obtain ⟨f,k⟩ := witness W E t g (Rat.cast_nonneg.mp hr) (Rat.cast_lt.mp lt)
    exact ⟨f, shortens (W.fan_jet_dyadic E t (sub_pos.mpr lt))
      (W.fan_jet_dyadic E t (hr.trans_lt lt)) k.on k.mono k.im k.same k.all⟩
  spec_jet_shorten := by
    rintro W _ E t _ _ g p h ⟨w, rfl⟩ ⟨r, rfl⟩ hr lt hp hh
    obtain ⟨f,k⟩ := witness W E t g (Rat.cast_nonneg.mp hr) (Rat.cast_lt.mp lt)
    obtain ⟨f',sp,m⟩ := k.specializes hp hh
    refine ⟨f', shortens (W.fan_spec_jet E t hp hh (sub_pos.mpr lt))
      (W.fan_spec_jet E t hp hh (hr.trans_lt lt)) sp.on' m ?_ ?_ ?_⟩
    · have h := sp.spec_map_of_mono (W.extended p) m le_rfl
      rw [Arr.map_full k.on.src, k.im, (W.place p).spec_full hh sp.left, Arr.map_full sp.on'.src] at h
      exact h.symm
    · intro b
      exact sp.map_spec (W.extended p) (W.reg_jet ..).le (W.reg_jet ..).le (k.same b)
    · intro j b
      exact sp.map_spec (W.extended p) (W.reg_jet ..).le (W.reg_jet ..).le (k.all j b)
  jet_signed := by
    rintro W _ E t t' _ g z ⟨w, rfl⟩ hw hz
    exact signed W E (Rat.cast_pos.mp hw) t t' g z hz

end OAI.NumberTheory.BSD.RADCOM.Coh

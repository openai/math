module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Local
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Rows
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowSpec
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Fronts
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact

/-!
# Independence after reduction
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Tape First OAI.NumberTheory.RankCircuits Filter OAI.NumberTheory.HeckeWeil.AR C04.FA

variable {κ : Type}


private lemma independent_of_proj {L : Type*} [RankLat L] [DecidableEq κ]
    (x : κ → L)
    (h : ∀ k, ∃ f : Pull L L, ∀ j, f.map (x j) = if j = k then x j else ⊥) :
    iSupIndep x := by
  intro k
  obtain ⟨f,hf⟩ := h k
  have d : Disjoint (x k) f.ker :=
    f.len_map_eq.mp (by rw [hf, ite_eq_left rfl])
  refine d.mono_right (iSup₂_le fun j hj => ?_)
  rw [← f.map_eq_bot_iff, hf, ite_eq_right hj]

private lemma indep_map {L N : Type*} [RankLat L] [RankLat N] [Fintype κ]
    (f : Pull L N) {b} (h : len (f.map b) = len b)
    {x : κ → L} (hb : ∀ j, x j ≤ b) (hi : iSupIndep x) :
    iSupIndep (fun j => f.map (x j)) := by
  rw [iSupIndep_iff_len, ← f.map_iSup, f.len_map_eq_of_le (iSup_le hb) h, hi.len_iSup]
  exact Finset.sum_congr rfl fun j _ => (f.len_map_eq_of_le (hb j) h).symm

variable [Fintype κ]

universe u v

private lemma disjoint_biSup [AngleAPI.{u,v}] {ι : Type v} {ν : ι → ℝ}
    {A : Arith.{u} ν} {i z} {x : κ → A.L}
    (h : iSupIndep (fun j => A.red i z (x j))) (j) :
    Disjoint (A.red i z (x j)) (A.red i z (⨆ k, ⨆ (_ : k ≠ j), x k)) := by
  have e := A.red_iSup i (h.comp (Subtype.val_injective (p := fun k => k ≠ j)))
  simp only [iSup_subtype] at e
  rw [e]
  exact h j

variable {E : Curve} {q : Nat.Primes}

private lemma separate_gal {P Q} (h : Separate E q P Q) (σ : Gal(KB/ℚ)) :
    Separate E q (E.gal σ P) (E.gal σ Q) := by
  refine ⟨?_,fun v => ?_⟩
  · intro he
    apply h.1
    simpa only [E.gal_inv_gal] using congrArg (E.gal σ⁻¹) he
  rw [← map_sub, Curve.contact, E.x_gal]
  exact h.2 (v.comp σ.toRingHom)

private lemma separate_swap {P Q} (h : Separate E q P Q) :
    Separate E q Q P :=
  ⟨Ne.symm h.1,fun v => (E.contact_sub_swap v Q P).trans (h.2 v)⟩

namespace Page

variable {T : First} {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Page T E ι} {v : T.Place}

lemma sticker_semi [DecidableEq κ] {i d k}
    (P : κ → E.Point KB) {B : p.RackBack i d k} (h : ∀ x y, B x y ∈ semi T.K q) (j x y) :
    p.sticker i q P d B j x y ∈ semi T.K q := by
  rw [sticker,Slot.blade_apply]
  split
  case isFalse => exact zero_mem _
  rw [stackProj,Matrix.mul_apply]
  refine sum_mem fun l _ => mul_mem (h ..) ?_
  rw [Matrix.of_apply]
  split
  case isFalse => exact zero_mem _
  rw [stackRows_apply,cutRows_apply]
  split
  · exact jets_semi ..
  · exact zero_mem _

namespace Germ

variable [RowLocal.{0}] (h : p.Germ v)
    {A B : Box} {w z : ℝ} (i : ι)
include h

lemma thumb_sep [DecidableEq κ]
    (P : κ → E.Point KB) (hP : ∀ j, P j ∈ E.rational T.K)
    (sep : Pairwise (fun j k => Separate E v.1 (P j) (P k)))
    (d : κ → ℝ) (hd : 0 ≤ d) (hs : ∑ j, d j < p.span i)
    (l : κ) :
    let M j := p.thumb i v.1 (P j) (d j)
    ∃ D : IMat p.dim p.dim, D.IntegralAt T.K v.1 ∧
      ∀ j, ∀ᶠ k in limFilter, (M j).mul D k = (if j = l then M j else 0) k := by
  intro M
  have inj : Function.Injective P :=
    fun _ _ e => by_contra fun hne => (sep hne).1 e
  have aux (k) (hk : ∑ j, p.sizes i d k j < p.deg k i) :
      ∃ B : p.RackBack i d k, p.pile i v.1 P d k * B = 1 ∧
        ∀ x y, B x y ∈ semi T.K v.1 :=
    semi.rightInverse fun σ =>
      RowLocal.stack E hP h.good (Finset.mem_singleton_self _) σ inj
        (fun _ _ hne => (sep hne).2 σ) hk
  choose! B e f using aux
  refine ⟨fun k => p.sticker i v.1 P d (B k) l, integralAt ?_, fun j => ?_⟩
  · filter_upwards [h.sum_sizes i d hd hs] with k hk using sticker_semi P (f k hk) l
  filter_upwards [h.sum_sizes i d hd hs] with k hk
  exact (h.thumb_sticker i v.1 P d (e k hk) j l).trans (by split <;> rfl)

variable [T.Valid] [AngleAPI.{1,0}] [JetRowThm]

omit [RowLocal] in
lemma finger_red (hw : Wide v.1 z w B) (g)
    {P} (hP : P ∈ E.rational T.K) (d) :
    (p.A w).red v z (T.cyl w B g (p.finger i P d)) =
      (T.radial (p.thumb i v.1 P d) w v z).map (T.beta p.dim w B g v z) :=
  (h.ray_pick hw g (fun _ => hP) (lower_axisTest i d)
    (readsOnly_axisTest (Finset.mem_singleton_self i) d) 0).symm

lemma indep_finger (hw : Wide v.1 z w B) (g)
    (P : κ → E.Point KB) (hP : ∀ j, P j ∈ E.rational T.K)
    (sep : Pairwise (fun j k => Separate E v.1 (P j) (P k)))
    (d : κ → ℝ) (hd : 0 ≤ d) (hs : ∑ j, d j ≤ p.span i) :
    iSupIndep (fun j => (p.A w).red v z (T.cyl w B g (p.finger i (P j) (d j)))) := by
  classical
  refine independent_endpoint (h.pos i)
    (fun j t => (p.A w).red v z (T.cyl w B g (p.finger i (P j) t)))
    (z * (p.dim.ratio / p.span i * B.mass)) ?_ ?_ ?_ d hd hs
  · intro j
    exact ((p.A w).red_mono v z).comp (h.finger_cyl_mono hw.fit g i (hP j))
  · intro j t ht
    rw [Arith.len_red _ _ _ hw.nonneg, h.finger_cyl_len hw.fit g i (hP j) ht, mul_assoc z]

  intro d hd hs
  simp_rw [h.finger_red i hw g (hP _)]
  apply independent_of_proj
  intro l
  obtain ⟨D,hD,e⟩ := h.thumb_sep i P hP sep d hd hs l
  refine ⟨T.radial D w v z, fun j => ?_⟩
  have m : (p.thumb i v.1 (P j) (d j)).IntegralAt T.K v.1 := p.slice_int ..
  rw [← T.radial_mul v m hD, T.radial_congr (e j)]
  split
  · rfl
  · exact T.radial_zero ..

omit [RowLocal] in
lemma red_front (hw : B.h * logPrime v.1 ≤ w)
    {P : T.Color → E.Point KB} (hP : ∀ g, P g ∈ E.rational T.K) (d z) :
    (p.A w).red v z (p.front w B univ i P d) =
      ⨆ g, (p.A w).red v z (T.cyl w B g (p.finger i (P g) d)) := by
  rw [front, h.red_event hw univ (fun g _ => hP g) (lower_axisTest ..)]
  have f := (B.mass_le_period v.1).trans hw
  simp only [mem_univ, iSup_true, rows_axisTest,
    T.paint_const f _ (h.finger_good i (hP _) _)]

lemma indep_front (hw : B.h * logPrime v.1 ≤ w)
    (P : κ → T.Color → E.Point KB) (hP : ∀ j g, P j g ∈ E.rational T.K)
    (sep : ∀ g, Pairwise (fun j k => Separate E v.1 (P j g) (P k g)))
    (d : κ → ℝ) (hd : 0 ≤ d) (hs : ∑ j, d j ≤ p.span i)
    (z) :
    iSupIndep (fun j => (p.A w).red v z (p.front w B univ i (P j) (d j))) := by
  rcases le_total z 0 with hz|hz
  · let := Win.subsingleton ((p.A w).Y v) hz
    exact fun _ _ _ _ => (Subsingleton.elim ..).le
  obtain ⟨W,hW,fw⟩ := ((eventually_ge_atTop w).and (wide v.1 hz B)).exists
  have named (j) : Named T (fun g (_ : ι) => P j g) := fun g _ => hP j g
  have lo (j) := desc (lower_axisTest i (d j))
  have dr (j) :
      (p.A w).red v z (p.front w B univ i (P j) (d j)) =
      ((T.drop p.dim W w).loc v z).map ((p.A W).red v z (p.front W B univ i (P j) (d j))) :=
    (h.drop_red_event hw hW univ (named j) (lo j) z).symm
  simp_rw [dr]
  apply indep_map _ (p.len_drop_full h.unram hw hW z)
  · exact fun j => (p.A W).red_mono v z
      (h.event_le_full fw.fit univ (named j) (lo j))
  simp_rw [h.red_front i fw.active (hP _)]
  apply independent_assemble (T.indep_red_slot _ v h.unram fw.active z)
  · exact fun j g => (p.A W).red_mono v z (T.cyl_le fw.fit g (h.finger_good i (hP j g) _))
  · exact fun g => h.indep_finger i fw g _ (fun j => hP j g) (sep g) d hd hs

end Germ

variable [T.Valid] [JetRowThm] {A B : Box} {w β d : ℝ}

public lemma Valid.cone_le_front (h : p.Valid) (i : ι) (hw : B.mass ≤ w) (hab : A ≤ B)
    (C) {P} (hP : P ∈ E.rational T.K) (hβ : 0 < β) (hd : A.h / β ≤ d) :
    p.cone w i C P β A ≤ p.front w B C i (fun g => E.gal (NF.liftGal g)⁻¹ P) d := by
  have hp := named_horiz (single_mem_rational hP i)
  refine (h.event_le hw hab C hp
    (desc (lower_levelTest (Pi.single_nonneg.mpr hβ.le) A.h))
    (desc (lower_axisTest i d)) ?_).trans_eq (p.event_congr' w B
      (readsOnly_axisTest (mem_singleton i) d) ?_)
  · intro u hu _ _ h
    rw [mem_levelTest_single] at h
    rw [mem_axisTest]
    exact le_trans ((le_div_iff₀' hβ).mpr ((le_add_of_nonneg_left hu.1.le).trans h.le)) hd
  · rintro g _ j (rfl : j = i)
    simp [horiz]

namespace Germ

variable [AngleAPI.{1,0}] [RowLocal.{0}] (h : p.Germ v) (i : ι)
include h

lemma free {P : κ → E.Point KB} {B : κ → Box} {I : Band}
    (hP : ∀ j, P j ∈ E.rational T.K)
    (sep : Pairwise (fun j k => Separate E v.1 (P j) (P k)))
    (e : ∀ j, (B j).band = I) (hw : ∀ j, (B j).h * logPrime v.1 ≤ w)
    (hb : 0 < β) (hs : ∑ j, (B j).h / β ≤ p.span i) (j z) :
    Disjoint
      ((p.A w).red v z (p.cone w i univ (P j) β (B j)))
      ((p.A w).red v z (⨆ k, ⨆ (_ : k ≠ j), p.cone w i univ (P k) β (B k))) := by
  apply disjoint_biSup (x := fun j => p.cone w i univ (P j) β (B j)) _ j
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ (fun k => (B k).h)
    ⟨j,Finset.mem_univ _⟩
  apply (h.indep_front i (hw l) (fun k g => E.gal (NF.liftGal g)⁻¹ (P k))
    (fun _ _ => E.gal_rational_normal _ (hP _)) (fun g _ _ h => separate_gal (sep h) _)
    _ (fun _ => div_nonneg (Box.h_nonneg _) hb.le) hs z).mono
  exact fun k => (p.A w).red_mono v z (h.cone_le_front i
    ((Box.mass_le_period ..).trans (hw l))
    ⟨(e k).le.trans (e l).ge,hl k (Finset.mem_univ _)⟩ univ (hP k) hb le_rfl)

lemma mixed {P} {Q : κ → E.Point KB}
    (hP : P ∈ E.rational T.K) (hQ : ∀ j, Q j ∈ E.rational T.K)
    (sq : Pairwise (fun j k => Separate E v.1 (Q j) (Q k)))
    (sp : ∀ (σ : Gal(KB/ℚ)) j, Separate E v.1 (E.gal σ P) (Q j))
    (hab : A ≤ B) (hw : B.h * logPrime v.1 ≤ w)
    (hb : 0 < β) (hd : 0 ≤ d) (hs : A.h / β + Fintype.card κ * d ≤ p.span i) (z) :
    Disjoint
      ((p.A w).red v z (p.cone w i univ P β A))
      ((p.A w).red v z (⨆ j, p.front w B univ i (fun _ => Q j) d)) := by
  let X (j : Option κ) (g : T.Color) := j.elim (E.gal (NF.liftGal g)⁻¹ P) Q
  let f (j : Option κ) := j.elim (A.h / β) (fun _ => d)
  have rat : ∀ j g, X j g ∈ E.rational T.K := by
    rintro (_|j) g
    · exact E.gal_rational_normal _ hP
    · exact hQ j
  have sep : ∀ g, Pairwise (fun j k => Separate E v.1 (X j g) (X k g)) := by
    rintro g (_|j) (_|k) hjk
    · exact (hjk rfl).elim
    · exact sp _ k
    · exact separate_swap (sp _ j)
    · exact sq (fun e => hjk (congrArg some e))
  have nn : 0 ≤ f := by
    rintro (_|j)
    · exact div_nonneg A.h_nonneg hb.le
    · exact hd
  have sum : ∑ j, f j ≤ p.span i := by simpa [f, Fintype.sum_option]
  have disj := disjoint_biSup (h.indep_front i hw X rat sep f nn sum z) none
  refine disj.mono ((p.A w).red_mono v z
    (h.cone_le_front i ((B.mass_le_period _).trans hw) hab univ hP hb le_rfl))
    ((p.A w).red_mono v z ?_)
  exact iSup_le fun j => le_iSup₂_of_le (some j) (by simp) le_rfl

lemma local_laws [RowContact] : p.Local w v i where
  cross := h.cone_cross i
  contact := h.cone_contact i
  free := h.free i
  mixed := h.mixed i

end Germ
end Page

public theorem localAPI [JetRowThm] [RowContact] [RowLocal.{0}] : LocalAPI where
  laws hp _ _ hg hu i := Page.Germ.local_laws ⟨hp,hg.1,hu⟩ i

end OAI.NumberTheory.BSD.RADCOM.Jet

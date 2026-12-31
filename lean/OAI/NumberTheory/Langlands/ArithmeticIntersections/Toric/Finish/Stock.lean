module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Pipeline
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.StructureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map.Valid.MapSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Packets as steep limits

Inputs to Finishing (extraction after assembly), the candidate packet,
and first steps of the proof.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish
open Mixed Filter
open scoped Ac

/-- Loom after assembly with triangle and completion properties. -/
structure Stock (B : Base) [B.Valid] extends Loom B where
  T : toLoom.Triangles
  has : toLoom.Has T
  closes (a) : (spindle a).Closes B.pal Set.univ a.mult
  maps {a b} (f : Slice a b) : (toLoom.projMap f).Valid

namespace Stock

variable {B : Base} [B.Valid] (s : Stock B)
variable {a b : Shape} {I K : Box 0.54} {i : ℕ} {P Q : Site} {k d u w : ℝ}

abbrev S (a) := (s.tape a).S
abbrev ev (a) := (s.tape a).evG
abbrev rad (a) := (s.tape a).radSG
abbrev res (a) := (s.tape a).resG

theorem valid (a) : (s.tape a).Valid := (s.closes a).valid

theorem laws (a) : (s.tape a).Laws := (s.valid a).toLaws

/-- Pull back a triangle. Only for sufficiently broad widths. -/
abbrev pull (a I) (i : ℕ) (P : Site) (k d : ℝ) : (s.tape a).CutFam I :=
  fun w => (s.ev a I w).pull (s.T a w I.band i P k d)

/-- Slot approximant to the packet, descended by radices to all widths. -/
def E (a I) (i : ℕ) (P : Site) (k d : ℝ) : (s.tape a).CutFam I :=
  (s.pull a I i P k d).transport

def packets : s.Packets :=
  fun a I w i P d => ⨆ n : ℕ, s.E a I i P (n+1) d w

@[implicit_reducible]
def J := s.jets s.packets

/-- Slot packet. -/
abbrev M (a I) (i : ℕ) (P : Site) (d : ℝ) : (s.tape a).CutFam I :=
  fun w => s.packets a I w i P d

theorem M_def (a I i P d w) :
    s.M a I i P d w = ⨆ n : ℕ, s.E a I i P (n+1) d w := rfl

abbrev map (f : Slice a b) (I w) :=
  (s.S a I w).map (s.S b I w) ((s.projMap f).S I w)

/-! ## Monomial -/

omit [B.Valid] in
lemma maps_of [ETape.MapTheory] {l : Loom B} (hl : l.Valid)
    (hc : ∀ a, (l.spindle a).Closes B.pal Set.univ a.mult) (f : Slice a b) :
    (l.projMap f).Valid := by
  apply ETape.MapTheory.extend_valid (hc a).valid.places
    (hc a).valid.toLaws (hc b).valid.toLaws
  refine ⟨fun p _ _ hu huw => hl.rad f (Spindle.hop p hu huw), ?_⟩
  intro I
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [(hc a).ev I hw, (hc b).ev I hw]
  exact (hl.push f _ _ hw).le

lemma monomial : s.J.Monomial where
  tape := s.laws
  mult _ := rfl
  valid := s.maps
  idT := s.has.id
  idS a I w := congrFun (congrFun ((s.maps (.id a)).unique (ETape.Map.valid_id _)
    (s.laws _) (s.laws _) (fun _ => s.has.id _)) I) w
  transT := s.has.comp
  transS f g I w := congrFun (congrFun (((s.maps f).seq (s.maps g)).unique (s.maps (f.trans g))
    (s.laws _) (s.laws _) (fun _ => s.has.comp f g)) I) w
  splitT := s.has.split
  splitS _ _ h := (s.maps _).split (s.maps _) (s.valid _) (s.valid _) (s.valid _)
    ((eventually_ge_atTop 0).mono (fun _ => s.has.split h)) _ _

/-! ## Width quantifiers -/

lemma site (P : Site) : ∃ F : GField, P.Over F.toLField := by
  obtain ⟨_,h⟩ := DyadRoot.site_cyclo P; exact ⟨_, h⟩

lemma fits (a) (I : FBand 0.54) (i) {F : GField} (hP : P.Over F.toLField) (hk : 0 < k) (d) :
    ∀ᶠ w in atTop, Tri.Fits F a w I i P k d :=
  (eventually_gt_atTop _).mono fun _ hw => ⟨hP,hk,hw⟩

lemma broad (a I f P k d) :
    ∀ᶠ w in atTop, Tri.Broad a w I f P k d := by
  simp only [Tri.Broad, eventually_and, eventually_all_finset]
  exact ⟨eventually_gt_atTop _, fun _ _ => eventually_gt_atTop _⟩

/-! ## Invariance on tail -/

lemma range (a I) (hw : 0 ≤ w) :
    (s.ev a I w).range = Tri.box ((s.spindle a).hub w) I := (s.closes a).ev I hw

lemma tail (a) (I : Box 0.54) (i P) (hk : 0 < k) (d) :
    (s.pull a I i P k d).InvariantTail := by
  obtain ⟨F,hP⟩ := site P
  have rkPull : ∀ᶠ w in atTop, rk (s.pull a I i P k d w) =
      a.mult * I.mass * Tri.density a I.age {i} k (fun _ => d) := by
    filter_upwards [eventually_gt_atTop I.mass, fits a I.band i hP hk d,
      broad a I {i} (fun _ => P) k (fun _ => d)] with w hw h hb
    have w0 := (I.mass_pos.trans hw).le
    have z := ((s.has.triangles F a w0).rank_cost hk
      (by simpa using h) hb).1
    rw [Tri.crop, Finset.inf_singleton, ← s.range a I w0, inf_comm, ← Mor.push_pull] at z
    exact ((len _).sb_push_monic ((s.laws a).evG_monic hw) _).symm.trans z
  rw [ETape.CutFam.InvariantTail]
  obtain ⟨v,hv⟩ := eventually_atTop.mp (rkPull.and (fits a I.band i hP hk d))
  filter_upwards [eventually_ge_atTop v, eventually_ge_atTop 0] with u hu u0
  intro p w huw
  obtain ⟨ru,fu⟩ := hv u hu
  obtain ⟨rw,fw⟩ := hv w (hu.trans huw)
  refine (len_faithful _).sb_eq ?_ (((len _).sb_push_monic
    ((s.laws a).radSG_iso p I huw).monic _).trans (rw.trans ru.symm))
  have e : d - (Slice.id a).dropAt i P = d := by
    cases P <;> simp [Slice.dropAt, Slice.id, Slice.hi]
  have z := s.has.projects_rad F a (Spindle.hop p u0 huw) trivial fw (by rwa [e])
  rw [e] at z
  rw [pull, ← Mor.push_le_iff, ← Mor.seq_push, ← (s.laws a).ev_radTG p I u0 huw,
    Mor.seq_push, Mor.push_pull]
  exact (Mor.push_mono _ inf_le_left).trans z.le

lemma invariant (a I i P) (hk : 0 < k) (d) : (s.E a I i P k d).Invariant :=
  (s.tail _ _ _ _ hk _).transport_invariant (s.laws a)

lemma eq_pull (a I i P) (hk : 0 < k) (d) :
    ∀ᶠ w in atTop, s.E a I i P k d w = (s.ev a I w).pull (s.T a w I.band i P k d) :=
  (s.tail _ _ _ _ hk _).eventually_transport (s.laws a)

/-! ## Region comparison -/

abbrev age (a I) (h : ℝ) : (s.tape a).CutFam I :=
  fun w => if hh : 0 < h then (s.res a I ⟨I.band,h,hh⟩ w).range else ⊥

lemma age_invariant (a) {h} (le : h ≤ I.age) : (s.age a I h).Invariant := by
  intro p u w huw
  simp only [age]
  split
  · rename_i ht
    have hle : (⟨I.band,h,ht⟩ : Box _) ≤ I := ⟨le_rfl,le⟩
    rw [← Mor.range_seq, (s.laws a).res_radSG p hle huw, Mor.range_seq,
      ((s.laws a).radSG_iso p _ huw).epic.range, Mor.push_top]
  · exact Mor.push_bot _

lemma age_ev (a) {h} (le : h ≤ I.age) (hw : 0 ≤ w) :
    (s.ev a I w).push (s.age a I h w) =
      Tri.strip ((s.spindle a).hub w) I.band h := by
  simp only [age, Tri.strip]
  split
  · rename_i ht
    have hle : (⟨I.band,h,ht⟩ : Box _) ≤ I := ⟨le_rfl,le⟩
    rw [← Mor.range_seq, (s.laws a).res_evG hle hw, s.range _ _ hw]
  · exact Mor.push_bot _

lemma region (a) (I : Box 0.54) (i P) {k' d' h} (hk : 0 < k) (hk' : 0 < k')
    (le : h ≤ I.age)
    (H : ∀ u y : ℝ, 0 < u → u < I.age → 0 ≤ y → u < k * (d - y) →
        u < h ∨ u < k' * (d' - y)) (w) :
    s.E a I i P k d w ≤ s.E a I i P k' d' w ⊔ s.age a I h w := by
  let D : (s.tape a).CutFam I := fun w => s.E a I i P k' d' w ⊔ s.age a I h w
  have inv : D.Invariant := by
    intro p u v huv
    rw [show D v = _ from rfl, Mor.push_sup, s.invariant a I i P hk' d' p huv,
      s.age_invariant a le p huv]
  refine (s.invariant _ _ _ _ hk _).le_of_eventually inv ?_ w
  obtain ⟨F,hp⟩ := site P
  filter_upwards [s.eq_pull a I i P hk d,s.eq_pull a I i P hk' d',
    fits a I.band i hp hk d, fits a I.band i hp hk' d',eventually_gt_atTop I.mass,
    eventually_gt_atTop (h * I.band.len)] with v eq eq' f f' hv hv'
  have v0 := (I.mass_pos.trans hv).le
  have hh := (s.has.triangles F a v0).region trivial f f' hv hv' H
  rw [← s.age_ev a le v0, Tri.strip, dite_eq_left I.pos] at hh
  dsimp only [D]
  rw [eq, eq', sup_comm, ← Mor.pull_sup_push, sup_comm, ← Mor.push_le_iff, Mor.push_pull, s.range a I v0]
  exact hh

lemma region' (a) (I : Box 0.54) (i P) {k' d'} (hk : 0 < k) (hk' : 0 < k')
    (H : ∀ u y : ℝ, 0 < u → u < I.age → 0 ≤ y → u < k * (d - y) →
        u < k' * (d' - y)) (w) :
    s.E a I i P k d w ≤ s.E a I i P k' d' w := by
  simpa [age] using s.region a I i P hk hk' I.pos.le
    (fun u y h j l r => Or.inr (H u y h j l r)) w

lemma E_mono (a I i P) {k' d'} (hk : 0 < k) (hk' : k ≤ k') (hd : d ≤ d') (w) :
    s.E a I i P k d w ≤ s.E a I i P k' d' w := by
  refine s.region' _ _ _ _ hk (hk.trans_le hk') ?_ _
  intro _ _ h _ _ g
  exact g.trans_le (mul_le_mul hk' (sub_le_sub hd le_rfl)
    (pos_of_mul_pos_right (h.trans g) hk.le).le (hk.le.trans hk'))

lemma E_steps (a I i P d w) : Monotone fun n : ℕ => s.E a I i P (n+1) d w :=
  fun _ _ h => s.E_mono _ _ _ _ (by positivity) (by gcongr) le_rfl w

lemma mono (a I i P) {d'} (hd : d ≤ d') (w) :
    s.M a I i P d w ≤ s.M a I i P d' w := by
  rw [M_def,M_def]
  exact iSup_mono fun _ => s.E_mono _ _ _ _ (by positivity) le_rfl hd _

lemma E_le_M (a I i P) (hk : 0 < k) (d w) :
    s.E a I i P k d w ≤ s.M a I i P d w := by
  rw [M_def]
  obtain ⟨n,hn⟩ := exists_nat_gt k

  exact le_iSup_of_le n (s.E_mono _ _ _ _ hk (by linarith) le_rfl w)

lemma M_invariant (a I i P d) : (s.M a I i P d).Invariant := by
  intro p u w huw
  rw [M_def,M_def,(Mor.gc (s.rad a p I u w)).l_iSup]
  exact iSup_congr fun n => s.invariant a I i P (by positivity) d p huw

/-! ## Box and projection arrows -/

lemma E_res (a i P) (hk : 0 < k) (d) (le : K ≤ I) (w) :
    (s.res a I K w).push (s.E a K i P k d w) ≤ s.E a I i P k d w := by
  let D : (s.tape a).CutFam I := fun w => (s.res a I K w).push (s.E a K i P k d w)
  have inv : D.Invariant := by
    intro p u v huv
    dsimp only [D]
    rw [← Mor.seq_push,(s.laws a).res_radSG p le huv,Mor.seq_push,s.invariant a K i P hk d p huv]
  refine inv.le_of_eventually (s.invariant a I i P hk d) ?_ w
  obtain ⟨F,hp⟩ := site P
  filter_upwards [s.eq_pull a K i P hk d,s.eq_pull a I i P hk d,
    fits a K.band i hp hk d, fits a I.band i hp hk d,eventually_ge_atTop 0]
    with v eq eq' f f' v0
  dsimp only [D]
  rw [eq, eq', ← Mor.push_le_iff, ← Mor.seq_push,(s.laws a).res_evG le v0,Mor.push_pull]
  exact inf_le_left.trans ((s.has.triangles F a v0).band trivial f f' le.1)

lemma M_res_le (a i P d) (le : K ≤ I) (w) :
    (s.res a I K w).push (s.M a K i P d w) ≤ s.M a I i P d w := by
  rw [M_def,M_def,(Mor.gc (s.res a I K w)).l_iSup]
  exact iSup_mono fun _ => s.E_res _ _ _ (by positivity) _ le _

abbrev mapT (f : Slice a b) (w) :=
  (s.X a w).map (s.X b w) (s.proj f w)

open Arith.Bundle in
lemma map_ev (f : Slice a b) (I) (hw : 0 ≤ w) :
    s.map f I w ≫ₐ s.ev b I w = s.ev a I w ≫ₐ s.mapT f w := by
  rw [map_seq_map, ← (s.maps f).ev I hw,map_seq _ ((s.tape a).T w)]; rfl

open Arith.Bundle in
lemma map_rad (f : Slice a b) (I p) (h : u ≤ w) :
    s.map f I w ≫ₐ s.rad b p I u w = s.rad a p I u w ≫ₐ s.map f I u := by
  rw [map_seq_map,map_seq_map, ← (s.maps f).radS p I h]

lemma E_proj (f : Slice a b) (I i P) (hk : 0 < k) (d w) :
    (s.map f I w).push (s.E a I i P k d w) ≤ s.E b I i P k (d - f.dropAt i P) w := by
  let D : (s.tape b).CutFam I := fun w => (s.map f I w).push (s.E a I i P k d w)
  have inv : D.Invariant := by
    intro p u v huv
    dsimp only [D]
    rw [← Mor.seq_push,s.map_rad _ _ _ huv,Mor.seq_push,s.invariant a I i P hk d p huv]
  refine inv.le_of_eventually (s.invariant b I i P hk _) ?_ w
  obtain ⟨F,hp⟩ := site P
  let e := d - f.dropAt i P
  filter_upwards [s.eq_pull a I i P hk d,s.eq_pull b I i P hk e,
    fits a I.band i hp hk d, fits b I.band i hp hk e,eventually_ge_atTop 0]
    with v eq eq' fa fb v0
  dsimp only [D]
  rw [eq, eq', ← Mor.push_le_iff, ← Mor.seq_push,s.map_ev f I v0,Mor.seq_push,Mor.push_pull]
  exact (Mor.push_mono _ inf_le_left).trans (s.has.projects F f v0 trivial fa fb).le

lemma M_proj_le (f : Slice a b) (I i P d w) :
    (s.map f I w).push (s.M a I i P d w) ≤ s.M b I i P (d - f.dropAt i P) w := by
  rw [M_def,M_def,(Mor.gc (s.map f I w)).l_iSup]
  exact iSup_mono fun _ => s.E_proj _ _ _ _ (by positivity) _ _

lemma range_map (f : Slice a b) (I : Box 0.54) (w) :
    (s.map f I w).range = ⊤ := by
  obtain ⟨v,hv0,hv⟩ := ((eventually_ge_atTop w).and (eventually_gt_atTop I.mass)).exists
  have p := (I.mass_pos.trans hv).le
  have r : (s.map f I v).range = ⊤ := by
    apply ((s.laws b).evG_monic hv).push_injective
    rw [← Mor.range_seq,s.map_ev f I p,Mor.range_seq,Mor.push_top,
      s.range a I p,s.range b I p]
    exact s.has.push f _ _ p
  have h := congrArg Mor.range (s.map_rad f I default hv0)
  rw [Mor.range_seq, Mor.range_seq,r,Mor.push_top,
    ((s.laws b).radSG_iso default I hv0).epic.range, ((s.laws a).radSG_iso default I hv0).epic.range,
    Mor.push_top] at h
  exact h.symm

end Stock
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish

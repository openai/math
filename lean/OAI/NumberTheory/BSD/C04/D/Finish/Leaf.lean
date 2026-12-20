module
public import OAI.NumberTheory.BSD.C04.D.Finish.Follows
public import OAI.NumberTheory.BSD.C04.D.Finish.Frame
public import OAI.NumberTheory.BSD.C04.D.Finish.Realization
public import OAI.NumberTheory.BSD.C04.D.Laws
public import OAI.NumberTheory.BSD.C04.D.Cheap
public import OAI.NumberTheory.BSD.Central.Arith.Env
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.Good
public import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.C04.Down.Rep
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C03.Strict

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual Function
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C04.Finish

abbrev env (S : ArithSys) (E : Geo) : PlaceEnv S.A (goodPrimes E) :=
  letI : Fact (goodPrimes E ∈ cofinite) := ⟨goodPrimes_cofinite E⟩
  S.env (goodPrimes E)

/-- Data used to define packets (even on other vertices). -/
structure Draft (S : ArithSys) (E : Geo) (ι : Type) where
  X : RDiag S.A (goodPrimes E)
  g (w : ℝ) : TapeSym ι (goodPrimes E) → (X.tape w).DCut

namespace Draft
variable {S : ArithSys} {E : Geo} {ι : Type} (D : Draft S E ι)

def u (B : Box) (w s : ℝ) : (D.X.slot B w).DCut :=
  D.X.projected B (fun a => D.g a (.age B.band s)) w

def prof (B : Box) (w : ℝ) (v : Col ι) (P : Pt) (β t : ℝ) : (D.X.slot B w).DCut :=
  D.X.projected B (fun a => D.g a (.pt B.band v P β t)) w

abbrev packet (B : Box) (w : ℝ) (v : Col ι) (P : Pt) : ℝ → (D.X.slot B w).DCut :=
  pkt (D.prof B w v P)
end Draft

structure Leaf (S : ArithSys) (E : Geo) (ι : Type) [Finite ι] extends Draft S E ι where
  C : ℝ
  T : AgeError.Output
  A : Herm ι ℚ
  pd : A.PD
  full : X.Full (env S E)
  rho : X.rho = (A.delta : ℝ)
  eval {B : Box} {w : ℝ} : B.m ≤ w →
    (X.eval B w).fiber.drange = g w (.box B)
  law {w : ℝ} : 0 < w →
    TapeLaws E C (A, w) (X.tape w).cost (S.tapeOverlap _) (g w)
  cheap {w : ℝ} : 0 < w →
    TapeCheap .selected E C T (A, w) (X.tape w).cost (g w)
  good {w : ℝ} : 0 < w → ∀ z, (X.tape w).DGood (g w z)
  project (p : goodPrimes E) {a b : ℝ} (ha : 0 < a) (h : a ≤ b)
    (z : TapeSym ι (goodPrimes E)) (hz : z.IsProfile)
    (hv : z.Valid E (A,a)) (hv' : z.Valid E (A,b)) :
    (X.trad p h).fiber.dmap (g b z) ≤ g a z

namespace Leaf
variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
  (L : Leaf S E ι)

abbrev span (v : Col ι) : ℝ :=
  L.A.span (v.vec ℚ)

lemma span_pos (v : Col ι) : 0 < L.span v :=
  Rat.cast_pos.mpr (L.pd.span_pos (v.vec_ne_zero ℚ))

lemma pre : L.X.Pre (env S E) := L.full.toPre

lemma total_slot (B : Box) (w : ℝ) : total (L.X.slot B w).DCut = L.X.rho * B.m :=
  (DCut.total_dcut _).trans (L.pre.slot_rank B w)

section Frame

variable {α : Type} [Fintype α] {v : α → Col ι} {P : α → Pt}
  (hv : ValidFrame L.A v) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E)

open MeasureTheory
include hv hP in
private lemma term_rank
    (B : Box) {H w : ℝ} (hh : B.h ≤ H) (hw : H * B.band.ell ≤ w)
    (t : TapeTerm (TapeAtom α)) (ht : t.All (TapeAtom.Ok H))
    {s : Set (Age α)}
    (e : ((t.eval TapeAtom.event : LowerSet (Age α)) : Set (Age α)) = s ∩ {x | x.1 < B.h}) :
    len (t.eval fun a => L.g w (a.sym B.band v P)) =
      (L.X.rho * B.m) * (ageMeasure B.h (fun i => L.span (v i))).real s := by
  have hH := B.pos.trans_le hh
  have hw' := (mul_pos hH B.band.ell_pos).trans_le hw
  calc
    _ = (L.A.delta * (H*B.band.ell : ℝ)) *
        (ageMeasure H (fun i => L.span (v i))).real ((t.eval TapeAtom.event : LowerSet (Age α)) : Set (Age α)) :=
      (L.law hw').frame_rank ⟨B.band,H,hH⟩ hw hv P hP t ht
    _ = _ := by
      rw [e, ageMeasure_real_restrict B.pos hh, L.rho]
      unfold Box.m
      field_simp

private lemma empty_frame : ValidFrame L.A (Empty.elim : Empty → Col ι) :=
  .of_subsingleton (fun i => i.elim)

lemma eval_inj {B : Box} {w : ℝ} (hw : B.m ≤ w) :
    Injective (L.X.eval B w).fiber.dapply := by
  let v := (Empty.elim : Empty → Col ι)
  let := ageMeasure_prob B.pos (a := fun i => L.span (v i)) (fun i => i.elim)
  have h := L.term_rank (v := v) L.empty_frame (P := Empty.elim) (fun i => i.elim)
    B le_rfl hw (.gen (.age B.h)) (by simp) (s := Set.univ) (by ext; simp)
  rw [probReal_univ, mul_one] at h
  change len (L.g w (.box B)) = _ at h
  have d := (L.X.eval B w).fiber.drank ⊤
  rw [Hom.dmap_top, L.eval hw, h, top_inf_eq] at d
  exact Hom.dker_eq_bot.mp ((len_eq_zero (L := (L.X.slot B w).DCut)).mp (add_eq_left.mp (d.trans (L.total_slot B w))))

include hv hP in
omit [Fintype α] in
private lemma valid_atom
    (B : Box) (a : TapeAtom α) (ha : a.PositiveWeight) {w : ℝ}
    (hw : a.threshold * B.band.ell ≤ w) :
    (a.sym (pr := goodPrimes E) B.band v P).Valid E (L.A,w) ↔ 0 < a.threshold := by
  cases a with
  | age t => exact ⟨And.left, fun h => ⟨h, hw⟩⟩
  | pt i β t => exact ⟨fun h => h.2.2.2.1, fun h => ⟨hv.allowed i,hP i,ha,h,hw⟩⟩

include hv hP in
private lemma atom_projects (B : Box) (a : TapeAtom α) (ha : a.PositiveWeight) :
    let Q := fun w => L.g w (a.sym B.band v P)
    L.X.DFollows B (L.X.projected B Q) ∧
    ∀ ⦃w⦄, B.m ≤ w → a.threshold * B.band.ell ≤ w →
      L.X.projected B Q w = (L.X.eval B w).fiber.dcomap (Q w) := by
  intro Q
  have e := (eventually_ge_atTop B.m).and (eventually_ge_atTop (a.threshold * B.band.ell))
  suffices h : L.X.DFollows B (L.X.projected B Q) ∧
      ∀ w, B.m ≤ w ∧ a.threshold * B.band.ell ≤ w →
        L.X.projected B Q w = (L.X.eval B w).fiber.dcomap (Q w) from
    ⟨h.1, fun w h₁ h₂ => h.2 w ⟨h₁,h₂⟩⟩
  refine L.pre.projects B Q e (fun w hw => Hom.injective_dapply.mp (L.eval_inj hw.1)) ?_
    ((L.X.rho * B.m) * (ageMeasure B.h (fun i => L.span (v i))).real (a.event : Set (Age α))) ?_
  · intro p w w' hw hw' h
    have hp := B.m_pos.trans_le hw.1
    by_cases ht : 0 < a.threshold
    · exact L.project p hp h _ (by cases a <;> trivial)
        ((L.valid_atom hv hP B a ha hw.2).mpr ht) ((L.valid_atom hv hP B a ha hw'.2).mpr ht)
    · have hz : Q w' = ⊥ := (L.law (hp.trans_le h)).invalid _
        (mt (L.valid_atom hv hP B a ha hw'.2).mp ht)
      rw [hz, Hom.dmap_bot]
      exact bot_le
  · intro w hw
    rw [L.eval hw.1]
    let H := max B.h a.threshold
    have hH : H * B.band.ell ≤ w := (le_total B.h a.threshold).elim
      (fun h => by rw [show H = _ from max_eq_right h]; exact hw.2)
      (fun h => by rw [show H = _ from max_eq_left h]; exact hw.1)
    exact L.term_rank hv hP B (le_max_left ..) hH (.inf (.gen (.age B.h)) (.gen a))
      ⟨⟨trivial, le_max_left ..⟩, ⟨ha, le_max_right ..⟩⟩
      (s := (a.event : Set (Age α))) (by ext; simp [and_comm])

/-- A raw event is read by one tape term in sufficiently large
thickness, given enough scalar width. Its cut witness is tracked through
all widths via radices. The event of the term is written on an unbounded
space of ages and then truncated at thickness `B.h`. -/
private def raw (B : Box) (v : α → Col ι) (P : α → Pt) (w₀ : ℝ)
    (s : Set (Age α)) (x : (L.X.slot B w₀).DCut) : Prop :=
  ∃ (U : L.X.SlotCuts B) (t : TapeTerm (TapeAtom α)),
    U w₀ = x ∧ L.X.DFollows B U ∧
    (∀ᶠ H in atTop, t.All (TapeAtom.Ok H)) ∧
    (((t.eval TapeAtom.event : LowerSet (Age α)) : Set (Age α)) = s ∩ {p | p.1 < B.h}) ∧
    ∀ᶠ w in atTop, (L.X.eval B w).fiber.dmap (U w) =
      t.eval (fun a => L.g w (a.sym B.band v P))

private def forecast (B : Box) (w₀ : ℝ)
    (hv : ValidFrame L.A v) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E) :
    Forecast B.h (fun i => L.span (v i)) (L.X.slot B w₀).DCut where
  Raw := L.raw B v P w₀
  empty := ⟨fun _ => ⊥, .bot, rfl, .bot _ _, by simp, by ext; simp,
    Eventually.of_forall fun _ => Hom.dmap_bot _⟩
  univ := by
    refine ⟨fun _ => ⊤, .gen (.age B.h), rfl, .top L.pre B, ?_, by ext; simp, ?_⟩
    · exact (eventually_ge_atTop B.h).mono fun H h => ⟨trivial,h⟩
    · exact (eventually_ge_atTop B.m).mono fun w h => L.eval h
  inf := by
    rintro s s' _ _ ⟨U,t,rfl,h,o,e,r⟩ ⟨V,t',rfl,h',o',e',r'⟩
    refine ⟨_, .inf t t', rfl, h.inf h' L.pre, o.and o', ?_, ?_⟩
    · rw [TapeTerm.eval, LowerSet.coe_inf, e, e']
      exact Set.inter_inter_distrib_right .. |>.symm
    · filter_upwards [r,r',eventually_ge_atTop B.m] with w hw hw' hm
      rw [Hom.dmap_inf_of_injective (L.eval_inj hm), hw, hw', TapeTerm.eval]
  sup := by
    rintro s s' _ _ ⟨U,t,rfl,h,o,e,r⟩ ⟨V,t',rfl,h',o',e',r'⟩
    refine ⟨_, .sup t t', rfl, h.sup h', o.and o', ?_, ?_⟩
    · rw [TapeTerm.eval, LowerSet.coe_sup, e, e', Set.union_inter_distrib_right]
    · filter_upwards [r,r'] with w hw hw'
      rw [Hom.dmap_sup, hw, hw', TapeTerm.eval]
  full := ageMeasure_ae ..
  rank := by
    rintro s _ ⟨U,t,rfl,h,o,e,r⟩
    obtain ⟨H,hH,ht⟩ := ((eventually_ge_atTop B.h).and o).exists
    obtain ⟨w,hw,hw'⟩ := ((eventually_ge_atTop (H * B.band.ell)).and r).exists
    have hm : B.m ≤ w := (mul_le_mul_of_nonneg_right hH B.band.ell_pos.le).trans hw
    rw [h.len_eq L.pre w₀ w, ← Hom.len_dmap_of_injective (L.eval_inj hm), hw', L.total_slot]
    exact L.term_rank hv hP B hH hw t ht e

include hv hP in
private lemma raw_atom (B : Box) (w₀ : ℝ) (a : TapeAtom α) (ha : a.PositiveWeight)
    (s : Set (Age α)) (e : ∀ p : Age α, p ∈ a.event ↔ p ∈ s) :
    L.raw B v P w₀ s (L.X.projected B (fun w => L.g w (a.sym B.band v P)) w₀) := by
  obtain ⟨h,r⟩ := L.atom_projects hv hP B a ha
  refine ⟨_, .inf (.gen (.age B.h)) (.gen a), rfl, h, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop B.h, eventually_ge_atTop a.threshold] with H hH ht
    exact ⟨⟨trivial,hH⟩,⟨ha,ht⟩⟩
  · ext; simp [e, and_comm]
  · filter_upwards [eventually_ge_atTop B.m, eventually_ge_atTop (a.threshold * B.band.ell)]
      with w hw ht
    rw [r hw ht, Hom.dmap_dcomap, L.eval hw]
    rfl

/-- A frame interpreted on a slot. -/
@[no_expose] def read (B : Box) (w : ℝ)
    (hv : ValidFrame L.A v) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E) :
    FrameRead B.h (fun i => L.span (v i)) (L.u B w) (fun i => L.prof B w (v i) (P i)) :=
  ⟨B.pos, fun i => L.span_pos _, L.forecast B w hv hP,
    fun s => L.raw_atom hv hP B w (.age s) trivial _ (by simp),
    fun i _ _ hβ => L.raw_atom hv hP B w (.pt i _ _) hβ _
      (fun _ => TapeAtom.mem_event_pt hβ.le)⟩
end Frame

variable {B : Box} {w : ℝ}

lemma u_follows (B : Box) (s : ℝ) : L.X.DFollows B (fun w => L.u B w s) :=
  (L.atom_projects L.empty_frame (P := Empty.elim) (fun i => i.elim) B (.age s) trivial).1

lemma u_eq (hw : B.m ≤ w) {s : ℝ} (hs : s * B.band.ell ≤ w) :
    L.u B w s = (L.X.eval B w).fiber.dcomap (L.g w (.age B.band s)) :=
  (L.atom_projects L.empty_frame (P := Empty.elim) (fun i => i.elim) B (.age s) trivial).2 hw hs

@[no_expose] def readEmpty (B : Box) (w : ℝ) :
    FrameRead B.h (fun i : Empty => L.span i.elim) (L.u B w)
      (fun i => L.prof B w i.elim i.elim) :=
  L.read B w L.empty_frame (P := Empty.elim) (fun i => i.elim)

variable {v : Col ι} {P : Pt} (hv : v.Allowed) (hP : P ∈ ShaFiniteness.Algebraic E)
  {β t : ℝ} (hβ : 0 < β)

include hv hP hβ in
lemma prof_follows (B : Box) (t : ℝ) : L.X.DFollows B (fun w => L.prof B w v P β t) :=
  (L.atom_projects (.single hv) (P := fun _ => P) (fun _ => hP) B (.pt () β t) hβ).1

include hv hP hβ in
lemma prof_eq (hw : B.m ≤ w) (ht : t * B.band.ell ≤ w) :
    L.prof B w v P β t = (L.X.eval B w).fiber.dcomap (L.g w (.pt B.band v P β t)) :=
  (L.atom_projects (.single hv) (P := fun _ => P) (fun _ => hP) B (.pt () β t) hβ).2 hw ht

include hv hP

lemma packet_follows (B : Box) (d : ℝ) : L.X.DFollows B (fun w => L.packet B w v P d) :=
  .iSup (fun n : ℕ => fun w => L.prof B w v P (n+1) ((n+1)*d))
    (fun n => L.prof_follows hv hP (by positivity) B _) L.pre

def single (B : Box) (w : ℝ) :
    FrameRead B.h (fun _ : Unit => L.span v) (L.u B w) (fun _ => L.prof B w v P) :=
  L.read B w (.single hv) (P := fun _ => P) (fun _ => hP)

lemma pkt_mono (B : Box) (w : ℝ) : Monotone (L.packet B w v P) :=
  (L.single hv hP B w).pkt_mono ()

lemma pkt_empty (B : Box) (w : ℝ) {d : ℝ} (hd : d ≤ 0) : L.packet B w v P d = ⊥ :=
  (L.single hv hP B w).pkt_empty () hd

lemma pkt_full (B : Box) (w : ℝ) {d : ℝ} (hd : L.span v ≤ d) : L.packet B w v P d = ⊤ :=
  (L.single hv hP B w).pkt_full () hd

lemma tendsto_prof (B : Box) (w d : ℝ) :
    Tendsto (fun n : ℕ => L.prof B w v P (n+1) ((n+1)*d)) atTop
      (𝓝 (L.packet B w v P d)) :=
  (L.single hv hP B w).tendsto_prof () d

include hβ in
lemma prof_empty (B : Box) (w : ℝ) (ht : t ≤ 0) : L.prof B w v P β t = ⊥ := by
  let r := L.single hv hP B w
  refine le_bot_iff.mp ((r.prof () hβ t).le r.f.bot ?_)
  intro p hp h
  exact ((add_pos hp.1.1 (mul_pos hβ (hp.2 () trivial).1)).not_ge
    ((show p.1 + _ < t from h).le.trans ht)).elim

omit hv hP
variable {D : Box}

private lemma dcomap_eval (h : B ≤ D) (x) :
    (L.X.eval B w).fiber.dcomap x =
      (L.X.res h w).fiber.dcomap ((L.X.eval D w).fiber.dcomap x) := by
  rw [← L.pre.res_eval h w, AC.Bundle.Hom.comp_fiber, Hom.comp_dcomap]

lemma u_short (h : B ≤ D) (hb : B.band = D.band) (w : ℝ) :
    L.u D w B.h = (L.X.res h w).fiber.drange := by
  apply (L.u_follows D B.h).eq ((BDiag.DFollows.top L.pre B).res L.pre.toRLaw h) L.pre _ w
  filter_upwards [eventually_ge_atTop D.m] with w hw
  have ht := (Box.m_mono h).trans hw
  rw [L.u_eq hw (by rw [← hb]; exact ht), ← hb]
  change (L.X.eval D w).fiber.dcomap (L.g w (.box B)) = _
  rw [← L.eval ht, ← L.pre.res_eval h w, AC.Bundle.Hom.comp_fiber, Hom.comp_drange,
    Hom.dcomap_dmap_of_injective (L.eval_inj hw), Hom.dmap_top]

lemma u_res (h : B ≤ D) (w₀ s : ℝ) :
    (L.X.res h w₀).fiber.dmap (L.u B w₀ s) ≤ L.u D w₀ s := by
  rcases le_or_gt s 0 with hs|hs
  · rw [(L.readEmpty B w₀).age_empty hs, Hom.dmap_bot]
    exact bot_le
  obtain ⟨r,hr,hB⟩ := Band.exists_parts_mem h.1.1 h.1.2
  apply ((L.u_follows B s).res L.pre.toRLaw h).le (L.u_follows D s) L.pre _ w₀
  filter_upwards [eventually_ge_atTop D.m, eventually_ge_atTop (s*B.band.ell),
    eventually_ge_atTop (s*D.band.ell)] with w hw h₁ h₂
  rw [L.u_eq ((Box.m_mono h).trans hw) h₁, L.u_eq hw h₂, L.dcomap_eval h,
    Hom.dmap_le_iff_le_dcomap]
  apply Hom.dcomap_mono
  apply Hom.dcomap_mono
  refine ((L.law (D.m_pos.trans_le hw)).age_parts ⟨D.band,s,hs⟩ h₂ hr).ge.trans' ?_
  exact le_iSup (fun I : r => L.g w (.age I s)) ⟨_,hB⟩

include hv hP hβ

lemma prof_res (h : B ≤ D) (w₀ s : ℝ) :
    (L.X.res h w₀).fiber.dmap (L.prof B w₀ v P β s) ≤ L.prof D w₀ v P β s := by
  rcases le_or_gt s 0 with hs|hs
  · rw [L.prof_empty hv hP hβ B w₀ hs, Hom.dmap_bot]
    exact bot_le
  obtain ⟨r,hr,hB⟩ := Band.exists_parts_mem h.1.1 h.1.2
  apply ((L.prof_follows hv hP hβ B s).res L.pre.toRLaw h).le (L.prof_follows hv hP hβ D s) L.pre _ w₀
  filter_upwards [eventually_ge_atTop D.m, eventually_ge_atTop (s*B.band.ell),
    eventually_ge_atTop (s*D.band.ell)] with w hw h₁ h₂
  rw [L.prof_eq hv hP hβ ((Box.m_mono h).trans hw) h₁, L.prof_eq hv hP hβ hw h₂, L.dcomap_eval h,
    Hom.dmap_le_iff_le_dcomap]
  apply Hom.dcomap_mono
  apply Hom.dcomap_mono
  refine ((L.law (D.m_pos.trans_le hw)).pt_parts ⟨D.band,s,hs⟩ h₂ hv hP hβ hr).ge.trans' ?_
  exact le_iSup (fun I : r => L.g w (.pt I v P β s)) ⟨_,hB⟩

lemma prof_short (h : B ≤ D) (hb : B.band = D.band) (w₀ t : ℝ) :
    (L.X.res h w₀).fiber.dmap (L.prof B w₀ v P β t) = L.u D w₀ B.h ⊓ L.prof D w₀ v P β t := by
  apply ((L.prof_follows hv hP hβ B t).res L.pre.toRLaw h).eq
    ((L.u_follows D B.h).inf (L.prof_follows hv hP hβ D t) L.pre) L.pre _ w₀
  filter_upwards [eventually_ge_atTop D.m, eventually_ge_atTop (t*B.band.ell),
    eventually_ge_atTop (t*D.band.ell)] with w hw h₁ h₂
  rw [L.prof_eq hv hP hβ ((Box.m_mono h).trans hw) h₁, L.prof_eq hv hP hβ hw h₂,
    L.dcomap_eval h, Hom.dmap_dcomap, hb, L.u_short h hb]

lemma prof_neg (B : Box) (w₀ t : ℝ) :
    L.prof B w₀ (-v) (-P) β t = L.prof B w₀ v P β t := by
  have hn := (ShaFiniteness.Algebraic E).neg_mem hP
  rcases le_or_gt t 0 with ht|ht
  · rw [L.prof_empty hv hP hβ _ _ ht, L.prof_empty hv.neg hn hβ _ _ ht]
  apply (L.prof_follows hv.neg hn hβ B t).eq (L.prof_follows hv hP hβ B t) L.pre _ w₀
  filter_upwards [eventually_ge_atTop B.m, eventually_ge_atTop (t*B.band.ell)] with w hw hu
  rw [L.prof_eq hv.neg hn hβ hw hu, L.prof_eq hv hP hβ hw hu]
  exact congrArg _ ((L.law (B.m_pos.trans_le hw)).neg ⟨B.band,t,ht⟩ hu hv hP hβ)

lemma prof_hom (L' : Leaf S E ι) (f : L'.X ⟶ᴰ L.X)
    (hf : ∀ {w : ℝ}, 0 < w → ∀ z : TapeSym ι (goodPrimes E), z.IsProfile →
      z.Valid E (L.A,w) → z.Valid E (L'.A,w) → (f.tape w).fiber.dmap (L.g w z) ≤ L'.g w z)
    (B : Box) (w₀ t : ℝ) :
    (f.slot B w₀).fiber.dmap (L.prof B w₀ v P β t) ≤ L'.prof B w₀ v P β t := by
  rcases le_or_gt t 0 with ht|ht
  · rw [L.prof_empty hv hP hβ _ _ ht, Hom.dmap_bot]
    exact bot_le
  apply ((L.prof_follows hv hP hβ B t).hom f).le (L'.prof_follows hv hP hβ B t) L'.pre _ w₀
  filter_upwards [eventually_ge_atTop B.m, eventually_ge_atTop (t*B.band.ell)] with w hw hu
  rw [L.prof_eq hv hP hβ hw hu, L'.prof_eq hv hP hβ hw hu]
  apply BDiag.dmap_dcomap_le_of_sq (f.natural_eval B w).symm
  exact hf (B.m_pos.trans_le hw) _ trivial ⟨hv,hP,hβ,ht,hu⟩ ⟨hv,hP,hβ,ht,hu⟩

omit hβ

lemma pkt_neg (B : Box) (w d : ℝ) : L.packet B w (-v) (-P) d = L.packet B w v P d :=
  iSup_congr fun n => L.prof_neg hv hP (β := n+1) (by positivity) B w _

lemma pkt_res (h : B ≤ D) (w d : ℝ) :
    (L.X.res h w).fiber.dmap (L.packet B w v P d) ≤ L.packet D w v P d := by
  unfold Draft.packet pkt
  rw [Hom.dmap_iSup]
  exact iSup_mono fun _ => L.prof_res hv hP (by positivity) h w _

lemma pkt_hom (L' : Leaf S E ι) (f : L'.X ⟶ᴰ L.X)
    (hf : ∀ {w : ℝ}, 0 < w → ∀ z : TapeSym ι (goodPrimes E), z.IsProfile →
      z.Valid E (L.A,w) → z.Valid E (L'.A,w) → (f.tape w).fiber.dmap (L.g w z) ≤ L'.g w z)
    (B : Box) (w₀ t : ℝ) :
    (f.slot B w₀).fiber.dmap (L.packet B w₀ v P t) ≤ L'.packet B w₀ v P t := by
  unfold Draft.packet pkt
  rw [Hom.dmap_iSup]
  exact iSup_mono fun _ => L.prof_hom hv hP (by positivity) L' f hf B w₀ _

lemma pkt_short (h : B ≤ D) (hb : B.band = D.band) (w d : ℝ) :
    (L.X.res h w).fiber.dmap (L.packet B w v P d) = L.u D w B.h ⊓ L.packet D w v P d :=
  tendsto_nhds_unique_of_eventuallyEq
    (((L.X.res h w).fiber.continuous_dmap.tendsto _).comp (L.tendsto_prof hv hP B w d))
    (tendsto_const_nhds.inf_nhds (L.tendsto_prof hv hP D w d))
    (Eventually.of_forall fun n => L.prof_short hv hP (β := n+1) (by positivity) h hb w _)

omit hv hP
section Add
variable {c : Bool → Col ι} (hc : ValidFrame L.A c) {p : Bool → Pt}
  (hp : ∀ i, p i ∈ ShaFiniteness.Algebraic E)
  (hs : ∀ i, v i = c false i + c true i)

include hc hp hv hs

include hβ in
lemma prof_add (B : Box) (w₀ d d' : ℝ) :
    L.prof B w₀ (c false) (p false) β d ⊓ L.prof B w₀ (c true) (p true) β d' ≤
      L.prof B w₀ v (p false + p true) β (d+d') := by
  rcases le_or_gt d 0 with h|h
  · rw [L.prof_empty (hc.allowed false) (hp false) hβ B w₀ h, bot_inf_eq]; exact bot_le
  rcases le_or_gt d' 0 with h'|h'
  · rw [L.prof_empty (hc.allowed true) (hp true) hβ B w₀ h', inf_bot_eq]; exact bot_le
  have hsum := (ShaFiniteness.Algebraic E).add_mem (hp false) (hp true)
  apply ((L.prof_follows (hc.allowed false) (hp false) hβ B d).inf
    (L.prof_follows (hc.allowed true) (hp true) hβ B d') L.pre).le
      (L.prof_follows hv hsum hβ B (d+d')) L.pre _ w₀
  filter_upwards [eventually_ge_atTop B.m, eventually_ge_atTop (d*B.band.ell),
    eventually_ge_atTop (d'*B.band.ell), eventually_ge_atTop ((d+d')*B.band.ell)]
    with w hw hd hd' hadd
  rw [L.prof_eq (hc.allowed false) (hp false) hβ hw hd, L.prof_eq (hc.allowed true) (hp true) hβ hw hd',
    L.prof_eq hv hsum hβ hw hadd, ← Hom.dcomap_inf]
  apply Hom.dcomap_mono
  exact (L.law (B.m_pos.trans_le hw)).pt_add B.band hc p hp hv hs hβ h h' hadd

lemma pkt_add (B : Box) (w d d' : ℝ) :
    L.packet B w (c false) (p false) d ⊓ L.packet B w (c true) (p true) d' ≤
      L.packet B w v (p false + p true) (d+d') := by
  apply le_of_tendsto_of_tendsto'
    ((L.tendsto_prof (hc.allowed false) (hp false) B w d).inf_nhds
      (L.tendsto_prof (hc.allowed true) (hp true) B w d'))
    (L.tendsto_prof hv ((ShaFiniteness.Algebraic E).add_mem (hp false) (hp true)) B w (d+d'))
  intro n
  rw [mul_add]
  exact L.prof_add hv (by positivity) hc hp hs B w _ _
end Add

private lemma frac {a : ℝ} (ha : 0 < a) (d : ℝ) :
    max (min d a) 0 / a = min 1 (max d 0 / a) := by
  rw [max_min_distrib_right, max_eq_left ha.le,
    ← min_div_div_right ha.le, div_self ha.ne', min_comm]

include hv hP in
lemma len_packet (B : Box) (w d : ℝ) :
    len (L.packet B w v P d) = (L.X.slot B w).rank * min 1 (max d 0 / L.span v) := by
  calc
    _ = _ := (L.single hv hP B w).len_pkt () d
    _ = _ := by rw [DCut.total_dcut, frac (L.span_pos v)]; rfl

lemma len_rect {α : Type} [Fintype α] {c : α → Col ι} (hc : ValidFrame L.A c)
    {p : α → Pt} (hp : ∀ i, p i ∈ ShaFiniteness.Algebraic E) (B : Box) (w : ℝ) (d : α → ℝ) :
    len (⨅ i, L.packet B w (c i) (p i) (d i)) =
      (L.X.slot B w).rank * ∏ i, min 1 (max (d i) 0 / L.span (c i)) := by
  calc
    _ = _ := (L.read B w hc hp).len_iInf_pkt d
    _ = _ := by
      rw [DCut.total_dcut]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => frac (L.span_pos _) _)

end Leaf

section Uniform
variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {X : RDiag A pr}
  (hx : X.Pre V) {B : Box}

include hx

lemma len_res_uniform [SlotAPI] {w : ℝ} (U : (X.slot B w).Cut)
    (k : ℝ) (hU : len U = k * B.band.ell)
    (he : ∀ (C : Box) (h : C ≤ B), C.h = B.h →
      len ((X.res h w).fiber.map U) ≤ k * C.band.ell)
    (C : Box) (h : C ≤ B) (hh : C.h = B.h) :
    len ((X.res h w).fiber.map U) = k * C.band.ell := by
  rcases C with ⟨I,c,hc⟩
  change c = _ at hh
  subst c
  obtain ⟨s,hs,hI⟩ := Band.exists_parts_mem h.1.1 h.1.2
  have hj (J : s) := hs.onBand_le J.property
  have ha : Pairwise fun J K : s => (B.onBand J).Apart (B.onBand K) :=
    fun J K n => hs.apart J.property K.property (Subtype.val_injective.ne n)
  have hm : ∑ J : s, (B.onBand J).m = B.m :=
    (Finset.sum_attach s _).trans hs.sum_onBand_m
  by_contra n
  refine (hx.len_le_sum hj ha hm U).not_gt ?_
  calc
    _ < ∑ J : s, k * J.val.ell := Finset.sum_lt_sum (fun J _ => he _ (hj J) rfl)
      ⟨⟨I,hI⟩, Finset.mem_univ _, lt_of_le_of_ne (he _ h rfl) n⟩
    _ = len U := by
      rw [← Finset.mul_sum, hU]
      exact congrArg _ ((Finset.sum_attach s _).trans hs.sum_ell)

lemma fee_le_eval {w : ℝ} (hs : Surjective (X.eval B w).fiber)
    (U : (X.slot B w).DCut) (hg : (X.slot B w).DGood U) :
    (X.slot B w).fee U ≤ (X.tape w).fee ((X.eval B w).fiber.dmap U) + X.evalLoss B w := by
  have h := (X.eval B w).price_le _ (hg.good.comap (X.eval B w))
  rw [inf_eq_right.mpr (Hom.ker_le_comap ..), AC.Bundle.Hom.price_ker,
    Hom.map_comap_of_surjective hs] at h
  unfold AC.Bundle.fee BDiag.evalLoss BDiag.kerMass
  rw [Hom.ofDual_dmap, (hx.tape_neutral w).1, zero_mul]
  unfold AC.dlen at h
  linarith only [h]

lemma follows_of_dfollows {U : X.SlotCuts B} (hU : X.DFollows B U) (p : pr) :
    (X.slotRad B).Follows p (fun w => ofDual (U w)) := by
  intro a b h
  beta_reduce
  rw [← hU p h, Hom.ofDual_dmap]
  exact Hom.map_comap_of_surjective (hx.sharp B p h).bijective.surjective _

lemma len_slot (B : Box) (w : ℝ) (u : (X.slot B w).DCut) :
    len u = X.rho * B.m - len (ofDual u) :=
  u.len_def.trans (by rw [← hx.slot_rank B w]; rfl)

lemma uniform_fee_affine [SharpAPI] [SlotAPI] (U : ∀ D, X.SlotCuts D)
    (hU : X.DFollows B (U B)) (hg : ∀ w, (X.slot B w).DGood (U B w))
    (a b k : ℝ)
    (hr : ∀ D (h : D ≤ B), D.h = B.h → (X.res h a).fiber.dmap (U D a) ≤ U B a)
    (hl : ∀ D, D ≤ B → D.h = B.h → len (U D a) = k * D.band.ell) :
    (X.slot B b).fee (U B b) - (X.slot B a).fee (U B a) =
      len (U B a) * (B.band.avg * (b - a)) := by
  have he D (h : D ≤ B) (hh : D.h = B.h) :
      len (ofDual (U D a)) = (X.rho * B.h - k) * D.band.ell := by
    have H := hl D h hh
    rw [len_slot hx, Box.m, hh] at H
    linarith only [H]
  have he' := len_res_uniform hx _ _ (he B le_rfl rfl) (fun D h hh => by
    rw [← he D h hh]
    apply len_mono
    exact Hom.dmap_le_iff_le_dcomap.mp (hr D h hh))
  obtain ⟨p⟩ := V.exists_prime
  obtain ⟨q,hqp⟩ := V.exists_ne p
  have hu := follows_of_dfollows hx hU
  have g w := (hg w).good
  have ha := (hx.isSharp B).price_affine hqp g (hu q) (hu p) a b
  rw [hx.rate_uniform hqp g (hu q) (hu p) a _ he'] at ha
  change (X.slot B b).price _ - (X.slot B a).price _ = _ at ha
  unfold AC.Bundle.fee
  rw [sub_sub_sub_comm, ha, hx.slot_mass, len_slot hx, ← B.m_mul_avg]
  ring

end Uniform

namespace Leaf
variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
  (L : Leaf S E ι)

variable {B : Box}

private lemma dgood_follows {U : L.X.SlotCuts B} (hu : L.X.DFollows B U)
    (he : ∀ᶠ w in atTop, (L.X.slot B w).DGood (U w)) (a : ℝ) :
    (L.X.slot B a).DGood (U a) := by
  obtain ⟨p⟩ := (env S E).exists_prime
  obtain ⟨w,hw,h⟩ := (he.and (eventually_ge_atTop a)).exists
  rw [← hu p h]
  exact hw.dmap _

lemma dgood_u (B : Box) (w s : ℝ) : (L.X.slot B w).DGood (L.u B w s) := by
  apply L.dgood_follows (L.u_follows B s) _ w
  filter_upwards [eventually_ge_atTop B.m, eventually_ge_atTop (s*B.band.ell)] with w hw hs
  rw [L.u_eq hw hs]
  exact (L.good (B.m_pos.trans_le hw) _).dcomap _

lemma dgood_prof {v : Col ι} (hv : v.Allowed) {P : Pt} (hP : P ∈ ShaFiniteness.Algebraic E)
    {β : ℝ} (hβ : 0 < β) (B : Box) (w t : ℝ) :
    (L.X.slot B w).DGood (L.prof B w v P β t) := by
  apply L.dgood_follows (L.prof_follows hv hP hβ B t) _ w
  filter_upwards [eventually_ge_atTop B.m, eventually_ge_atTop (t*B.band.ell)] with w hw hs
  rw [L.prof_eq hv hP hβ hw hs]
  exact (L.good (B.m_pos.trans_le hw) _).dcomap _

lemma eval_u {w s : ℝ} (hw : B.m ≤ w) (hs : s ≤ B.h) :
    (L.X.eval B w).fiber.dmap (L.u B w s) = L.g w (.age B.band s) := by
  rcases le_or_gt s 0 with h|h
  · rw [(L.readEmpty B w).age_empty h, Hom.dmap_bot]
    exact ((L.law (B.m_pos.trans_le hw)).invalid (.age _ _) (fun e => h.not_gt e.1)).symm
  let D : Box := ⟨B.band,s,h⟩
  have hd : D ≤ B := ⟨le_rfl,hs⟩
  rw [show s = D.h from rfl, L.u_short hd rfl, ← Hom.comp_drange,
    ← AC.Bundle.Hom.comp_fiber, L.pre.res_eval]
  exact L.eval ((Box.m_mono hd).trans hw)

variable {α : Type}

private def R (v : α → Col ι) (P : α → Pt) (d : α → ℝ)
    (β t : ℝ) (B : Box) (w : ℝ) : (L.X.slot B w).DCut :=
  L.u B w (B.h - t) ⊓ ⨅ i, L.prof B w (v i) (P i) β (β*d i - t)

variable {v : α → Col ι} (hv : ValidFrame L.A v) {P : α → Pt}
  {β : ℝ}
section
variable (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E)
  (hβ : 0 < β) (d : α → ℝ) (t : ℝ)
include hv hP hβ

private lemma follows (B : Box) : L.X.DFollows B (L.R v P d β t B) :=
  .inf (L.u_follows B _)
    (.iInf _ (fun i => L.prof_follows (hv.allowed i) (hP i) hβ B _) L.pre) L.pre

private lemma R_eval {w : ℝ} (hw : B.m ≤ w) (hd : ∀ i, β*d i * B.band.ell ≤ w) (ht : 0 ≤ t) :
    (L.X.eval B w).fiber.dmap (L.R v P d β t B w) =
      L.g w (.age B.band (B.h-t)) ⊓
        ⨅ i, L.g w (.pt B.band (v i) (P i) β (β*d i - t)) := by
  rw [← L.eval_u hw (sub_le_self _ ht), ← Hom.dmap_inf_dcomap,
    (L.X.eval B w).fiber.dgc.u_iInf]
  unfold R
  exact congrArg _ (congrArg _ (iInf_congr fun i =>
    L.prof_eq (hv.allowed i) (hP i) hβ hw
      ((mul_le_mul_of_nonneg_right (sub_le_self _ ht) B.band.ell_pos.le).trans (hd i))))

private lemma R_res {D : Box} (h : D ≤ B) (hh : D.h = B.h) (a : ℝ) :
    (L.X.res h a).fiber.dmap (L.R v P d β t D a) ≤ L.R v P d β t B a := by
  unfold R
  rw [hh]
  exact le_inf ((Hom.dmap_mono _ inf_le_left).trans (L.u_res h a _))
    (le_iInf fun i => (Hom.dmap_mono _ (inf_le_right.trans (iInf_le _ i))).trans
      (L.prof_res (hv.allowed i) (hP i) hβ h a _))

variable [Fintype α]

private lemma R_good (B : Box) (w : ℝ) :
    (L.X.slot B w).DGood (L.R v P d β t B w) :=
  .inf (L.dgood_u B w _) ((L.X.slot B w).dgood_iInf fun i =>
    L.dgood_prof (hv.allowed i) (hP i) hβ B w _)

private lemma R_affine [SlotAPI] [SharpAPI] (B : Box) (a b : ℝ) :
    (L.X.slot B b).fee (L.R v P d β t B b) -
      (L.X.slot B a).fee (L.R v P d β t B a) =
        len (L.R v P d β t B a) * (B.band.avg * (b - a)) := by
  let σ := (ageMeasure B.h (fun i => L.span (v i))).real
    ({p | p.1 < B.h - t} ∩ ⋂ i, {p | p.1 + β*p.2 i < β*d i - t})
  refine uniform_fee_affine L.pre _ (L.follows hv hP hβ d t B) (L.R_good hv hP hβ d t B)
    a b (L.X.rho * B.h * σ) (fun D h hh => L.R_res hv hP hβ d t h hh a) ?_
  intro D _ hh
  let r := L.read D a hv hP
  unfold R
  rw [((r.age _).inf (r.f.has_iInf fun i => r.prof i hβ _)).len_eq,
    L.total_slot, Box.m, hh]
  change _ * σ = _
  ring
end

variable [Fintype α]

private lemma tiny (d : α → ℝ) (hd : ∀ i, 0 < d i) (hβ : 0 < β) (B : Box)
    {η : ℝ} (hη : 0 < η) (r : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ε < B.h ∧ (∀ i, ε < β*d i) ∧ ε*r ≤ η/2 := by
  have H : ∀ᶠ ε in 𝓝 0,
      ε ≤ η ∧ ε < B.h ∧ (∀ i, ε < β*d i) ∧ ε*r ≤ η/2 :=
    Eventually.and (ge_mem_nhds hη) (Eventually.and (gt_mem_nhds B.pos)
      ((eventually_all.mpr fun i => gt_mem_nhds (mul_pos hβ (hd i))).and
        ((tendsto_id.mul_const r).eventually (ge_mem_nhds (by rw [zero_mul]; positivity)))))
  exact ((frequently_gt_nhds 0).and_eventually H).exists

variable (F : ShaFiniteness.Amb) [NumberField F] [IsGalois ℚ F]
  (hP : ∀ i, P i ∈ ShaFiniteness.Defined E F) (d : α → ℝ) (hd : ∀ i, 0 < d i)
  (hd' : ∀ i, d i ≤ L.span (v i))
  [SlotAPI] [SharpAPI]
include hv hP hd hd'

private lemma select (B : Box) (a : ℝ) (hβ : 0 < β) {η : ℝ} (hη : 0 < η) :
    ∃ t ∈ Set.Icc 0 η, (L.X.slot B a).cost (L.R v P d β t B a) ≤
      ↑(len (L.R v P d β t B a) *
        ageBound E L.C a B.band B.h F (fun i => L.span (v i)) P d + η) := by
  obtain ⟨H,hH,hD⟩ := ((eventually_ge_atTop B.h).and
    (eventually_all.mpr fun i => eventually_ge_atTop (β*d i))).exists
  let D : Box := ⟨B.band,H,B.pos.trans_le hH⟩
  obtain ⟨ε,hε,hεη,hεB,hεd,herr⟩ := tiny d hd hβ B hη (L.A.delta * (D.m : ℝ))
  let z : AgeTrial E α :=
    { B := D
      h := B.h
      a := fun i => L.span (v i)
      d := d
      P := P
      F := F
      β := β
      ε := ε
      δ := ε
      d_pos := hd
      d_le := hd'
      defined := hP
      β_pos := hβ
      ε_pos := hε
      δ_pos := hε
      ε_lt_h := hεB
      ε_lt_mul := hεd
      h_le := hH
      mul_le := hD }
  obtain ⟨b,hb,hz,hloss⟩ := ((eventually_ge_atTop D.m).and
    ((eventually_ge_atTop (z.threshold L.T)).and
      ((L.full.fullness B).eventually (ge_mem_nhds (half_pos hη))))).exists
  have hb' : B.m ≤ b := (Box.m_mono (show B ≤ D from ⟨le_rfl,hH⟩)).trans hb
  obtain ⟨t,ht,hcut⟩ := L.cheap (D.m_pos.trans_le hb) z v ⟨hv,fun _ => rfl,hb,hz⟩
  refine ⟨t, ⟨ht.1, ht.2.trans hεη⟩, ?_⟩

  let U := L.R v P d β t B
  have haP i := ShaFiniteness.Defined.algebraic F (hP i)
  have hg := L.R_good hv haP hβ d t B
  have eval : (L.X.eval B b).fiber.dmap (U b) = z.cut (L.g b) v t :=
    L.R_eval hv haP hβ d t hb' (fun i => (mul_le_mul_of_nonneg_right (hD i)
      B.band.ell_pos.le).trans hb) ht.1
  have htest : (L.X.slot B b).fee (U b) ≤ len (U a) * z.bound L.C b + η := by
    refine (fee_le_eval L.pre (Hom.injective_dapply.mp (L.eval_inj hb')) _ (hg b)).trans ?_
    rw [← eval, Hom.len_dmap_of_injective (L.eval_inj hb')] at hcut
    have he : len (U b) = len (U a) := (L.follows hv haP hβ d t B).len_eq L.pre b a
    rw [he] at hcut
    refine (add_le_add ((AC.Bundle.cost_le_coe.mp hcut).2.trans
      (add_le_add le_rfl herr)) hloss).trans ?_
    exact le_of_eq (by rw [add_assoc, add_halves])
  have hz : z.bound L.C b = z.bound L.C a + B.band.avg * (b - a) := by
    change ageBound E L.C b B.band B.h F _ P d =
      ageBound E L.C a B.band B.h F (fun i => L.span (v i)) P d + _
    unfold ageBound
    ring
  have haff := L.R_affine hv haP hβ d t B a b
  change _ - _ = len (U a) * _ at haff
  rw [hz, mul_add, ← haff] at htest
  refine AC.Bundle.cost_le_coe.mpr ⟨hg a, ?_⟩
  change (L.X.slot B a).fee (U a) ≤ len (U a) * z.bound L.C a + η
  linarith only [htest]

/-- Sharp height bound for rectangle cuts. -/
lemma cost_rect (B : Box) (a : ℝ) :
    let u := ⨅ i, L.packet B a (v i) (P i) (d i)
    (L.X.slot B a).cost u ≤
      ↑(len u * ageBound E L.C a B.band B.h F (fun i => L.span (v i)) P d) := by
  intro u
  let b (n : ℕ) : ℝ := n+1
  have hb (n) : 0 < b n := by unfold b; positivity
  choose t ht h using fun n => L.select hv F hP d hd hd' B a (hb n) (one_div_pos.mpr (hb n))
  have he : Tendsto (fun n => 1 / b n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hU : Tendsto (fun n => L.R v P d (b n) (t n) B a) atTop (𝓝 u) :=
    (L.read B a hv (fun i => ShaFiniteness.Defined.algebraic F (hP i))).tendsto_rect d
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) hb
      (M := 1) (fun n => ⟨(ht n).1, (ht n).2.trans (by rw [div_le_one (hb _)]; unfold b; linarith)⟩)
      (squeeze_zero (fun n => (ht n).1) (fun n => (ht n).2) he)
  by_contra! hgt
  obtain ⟨x,hx,hcx⟩ := WithTop.lt_iff_exists_coe_btwn.mp hgt
  apply hcx.not_ge
  apply ((L.X.slot B a).cost_closed x).mem_of_tendsto hU
  rw [WithTop.coe_lt_coe, ← add_zero (len _ * _)] at hx
  exact (((continuous_len.tendsto _ |>.comp hU).mul_const _ |>.add he).eventually
    (ge_mem_nhds hx)).mono (fun n hn => (h n).trans (WithTop.coe_le_coe.mpr hn))

omit hv hP hd hd'

lemma dgood_packet {c : Col ι} (hc : c.Allowed) {p : Pt} (hp : p ∈ ShaFiniteness.Algebraic E)
    (B : Box) (w t : ℝ) : (L.X.slot B w).DGood (L.packet B w c p t) := by
  rcases le_or_gt t 0 with h|h
  · rw [L.pkt_empty hc hp _ _ h]; exact AC.Bundle.dgood_bot _
  rcases le_or_gt (L.span c) t with h'|h'
  · rw [L.pkt_full hc hp _ _ h']; exact AC.Bundle.dgood_top _
  obtain ⟨K, _, hk⟩ := ShaFiniteness.exists_defined hp
  have e := L.cost_rect (.single hc) (ShaFiniteness.hull K) (P := fun _ : Unit => p)
    (fun _ => ShaFiniteness.Defined.mono (ShaFiniteness.le_hull K) hk) (fun _ => t)
    (fun _ => h) (fun _ => h'.le) B w
  have z := (AC.Bundle.cost_le_coe.mp e).1
  rwa [iInf_const] at z

end Leaf
end OAI.NumberTheory.BSD.C04.Finish

module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Tasks
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.AdmOps
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Forms
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Pressure
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

/-! ## Spans to rigidify a family over a specified limit fibre -/

structure Span (V : Coh) where
  A : V.C.Ob
  S : V.G.Ob
  p : V.G.Arr
  q : V.G.Arr

variable {V : Coh}

structure Span.Valid (x : Span V) (X : V.G.Ob) : Prop where
  bundle : V.Bundle x.A
  p : x.p :ₒ x.S ⟶ X
  q : x.q :ₒ x.S ⟶ V.η.ob x.A

def Span.shape (x : Span V) : ℝ × ℝ × ℝ × ℝ :=
  (x.S.rk, (V.η.ob x.A).rk, OAI.NumberTheory.HeckeWeil.AR.len x.p, OAI.NumberTheory.HeckeWeil.AR.len x.q)

def shape (X : V.G.Ob) : ℝ × ℝ × ℝ × ℝ := (X.rk, X.rk, X.rk, X.rk)

variable {ι : Type*} [Small.{1} ι] [UPTheory]
  {U : Ultrafilter ι} {W : ι → Coh} {L : Ultra U W V}

/-- Both legs limit to identity, and corresponding bundle limit. -/
def Spans (l : L.g.UPLink) (x : ∀ i, Span (W i)) (A : V.C.Ob) : Prop :=
  ∃ s a : L.g.UPLink, s.src = (fun i => (x i).S) ∧
    s.Arr l (fun i => (x i).p) l.tgt.id ∧
    s.Arr a (fun i => (x i).q) l.tgt.id ∧
    L.Pass (fun i => (x i).A) a A

open Map.UPLink

namespace Spans
variable {l : L.g.UPLink} {x y : ∀ i, Span (W i)} {A B : V.C.Ob}

lemma valid (h : Spans l x A) : ∀ᶠ i in U, (x i).Valid (l.src i) := by
  obtain ⟨s,a,e,p,q,pass⟩ := h
  obtain ⟨ad,src,_⟩ := L.passLaw.typed pass
  filter_upwards [ad.bundle,p.host,q.host,src] with i b hp hq h
  rw [e] at hp hq
  exact ⟨b, hp, h.symm ▸ hq⟩

lemma shape_lim (h : Spans l x A) :
    Tendsto (fun i => (x i).shape) U (𝓝 (shape l.tgt)) := by
  obtain ⟨s,a,e,p,q,pass⟩ := h
  apply Tendsto.prodMk_nhds
  · simpa only [e, ← p.src, Ob.src_id] using s.rk
  apply Tendsto.prodMk_nhds
  · refine (show Tendsto _ _ (𝓝 l.tgt.rk) from ?_).congr'
      ((L.passLaw.typed pass).2.1.mono fun _ h => congrArg Ob.rk h.symm)
    simpa only [← q.tgt, Ob.tgt_id] using a.rk
  simpa using p.len.prodMk_nhds q.len

lemma bundle (h : Spans l x A) : V.Bundle A := by
  obtain ⟨_,_,_,_,_,pass⟩ := h; exact (L.passLaw.typed pass).2.2.1

lemma eta (h : Spans l x A) : V.η.ob A = l.tgt := by
  obtain ⟨_,_,_,_,q,pass⟩ := h; exact (L.passLaw.typed pass).2.2.2.trans q.tgt.symm

lemma slope_lim [L.BundleLaws] (h : Spans l x A) :
    Tendsto (fun i => (W i).slope (x i).A) U (𝓝 (V.slope A)) := by
  obtain ⟨_,_,_,_,_,pass⟩ := h; exact BundleLaws.slope (L := L) ⟨_,_,_,pass⟩

lemma surj (ha : V.Bundle A) (e : V.η.ob A = l.tgt) :
    ∃ x, Spans l x A := by
  obtain ⟨B,a,pass⟩ := L.passLaw.exists_src ha
  have et := e.symm.trans (L.passLaw.typed pass).2.2.2
  have on : l.tgt.id.pair l.tgt.id :ₒ l.tgt ⟶ (l.plus a).tgt := by wt
  obtain ⟨Y,hy,cy⟩ := cut_surj_all (l.plus a) (u := (l.tgt.id.pair l.tgt.id).im) (by wt)
  let M := (l.plus a).src
  let f i := (M i).incl (Y i)
  obtain ⟨s, _, _, arr⟩ := (l.plus a).exists_mono
    (.of_forall fun i => (by wt : (M i).incl (Y i) :ₒ (M i).sub (Y i) ⟶ (M i))) on
    (.of_forall fun i => (M i).mono_incl (Y i)) (l.tgt.mono_id.pair_left _)
    (cy.congr (.of_forall fun i => (Ob.im_incl (hy i)).symm)).eq
  refine ⟨fun i => ⟨B i, s.src i, (l.src i).fst (a.src i) ⊚ f i,
    (l.src i).snd (a.src i) ⊚ f i⟩, s, a, rfl, ?_, ?_, pass⟩
  · have hp := (Arr.fst l a).comp arr
    rwₒ [Sheet.Arr.fst_comp_pair] at hp
    exact hp
  · have hq := (Arr.snd l a).comp arr
    rwₒ [Sheet.Arr.snd_comp_pair] at hq
    exact hq

lemma up_iso {X Y : ∀ i, (W i).G.Ob} {f} {r : ℝ}
    (on : ∀ᶠ i in U, f i :ₒ X i ⟶ Y i)
    (rx : Tendsto (fun i => (X i).rk) U (𝓝 r))
    (ry : Tendsto (fun i => (Y i).rk) U (𝓝 r))
    (rf : Tendsto (fun i => OAI.NumberTheory.HeckeWeil.AR.len (f i)) U (𝓝 r)) : (UP.arr U f).Iso := by
  have a := UP.Fits.of_tendsto rx
  have b := UP.Fits.of_tendsto ry
  have e := tendsto_nhds_unique (UP.arr_len (.of_on a b on)) rf
  constructor
  · rw [Arr.mono_iff_len, (UP.arr_on on).src, e]
    exact tendsto_nhds_unique rx (UP.ob_rk a)
  · rw [Arr.epi_iff_len, (UP.arr_on on).tgt, e]
    exact tendsto_nhds_unique ry (UP.ob_rk b)

lemma build (ev : ∀ᶠ i in U, (x i).Valid (l.src i))
    (r : Tendsto (fun i => (x i).shape) U (𝓝 (shape l.tgt)))
    (ui : SLaw.UI (fun i => (W i).slope (x i).A) U) :
    ∃ A, Spans l x A := by
  have pon := ev.mono fun _ h => h.p
  have qon := ev.mono fun _ h => h.q
  have rs := r.fst_nhds
  have ra := r.snd_nhds.fst_nhds
  have rp := r.snd_nhds.snd_nhds.fst_nhds
  have rq := r.snd_nhds.snd_nhds.snd_nhds
  obtain ⟨s,src,tgt,p⟩ := l.exists_back (.of_tendsto rs) pon
    (up_iso pon rs l.rk rp)
    (by wt : l.tgt.id :ₒ l.tgt ⟶ l.tgt) l.tgt.iso_id
  obtain ⟨a,e,_,q⟩ := s.exists_up_step
    (Y := fun i => (W i).η.ob (x i).A) (.of_tendsto ra) (by rw [src]; exact qon)
    (up_iso qon rs ra rq)
    (by wt : l.tgt.id :ₒ s.tgt ⟶ l.tgt) l.tgt.iso_id
  obtain ⟨A,pass⟩ := L.passLaw.exists_pass ⟨ev.mono fun _ h => h.bundle, ui⟩ a
    (.of_forall fun i => congrFun e.symm i)
  exact ⟨A,s,a,src,p,q,pass⟩

end Spans
/-! ## Testing order via pinning -/

def testCut (V : Coh) (A B : V.C.Ob) (U : V.G.Cut) (n : ℕ) : ℝ :=
  max 0 (V.d A + (V.D (A ⊞ B)).pinCost U n n)

def test (V : Coh) (A B : V.C.Ob) : ℕ → ℝ :=
  testCut V A B (V.η.ob A).id.graph

omit [UPTheory] in
lemma below_iff_test [V.Core] {A B : V.C.Ob}
    (a : V.Bundle A) (b : V.Bundle B) (e : V.η.ob A = V.η.ob B) :
    V.Below A B ↔ test V A B = 0 := by
  have g := (a.plus b).good
  have h := g.closedLaw.pinCost_diag_le_iff (c := -V.d A) (x := (V.η.ob A).id.graph)
  have ar (x y : ℝ) : x + y ≤ 0 ↔ y ≤ -x := by constructor <;> intro <;> linarith
  simp only [test, testCut, funext_iff, Pi.zero_apply, max_eq_left_iff, ar]
  constructor
  · intro k n
    have gap := k.comm.gap_le_iff.mpr k
    exact (h.mpr ⟨k.comm.graph, neg_le_neg (sub_nonpos.mp gap)⟩ n (by positivity))
  · intro k
    obtain ⟨reg,deg⟩ := h.mp (by
      intro t _
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact (g.feasible.monotone_pinCost _ hn).trans (k n))
    have c : V.Comm A B := ⟨⟨a,b,by wt,reg⟩⟩
    exact c.gap_le_iff.mp (sub_nonpos.mpr (neg_le_neg_iff.mp deg))

def Span.test (x y : Span V) (X : V.G.Ob) : ℕ → ℝ :=
  testCut V x.A y.A ((x.q ⊞ y.q).map ((x.p ⊞ y.p).comap X.id.graph))

lemma Spans.test_lim {l : L.g.UPLink} {x y : ∀ i, Span (W i)} {A B : V.C.Ob}
    [L.BundleLaws] (ha : Spans l x A) (hb : Spans l y B) :
    Tendsto (fun i => (x i).test (y i) (l.src i)) U (𝓝 (test V A B)) := by
  unfold test Span.test
  rw [ha.eta]
  obtain ⟨_,a,_,p,q,pass⟩ := ha
  obtain ⟨_,b,_,p',q',pass'⟩ := hb
  have cut := (q.plus q').map ((p.plus p').comap (Arr.id l).graph)
  simp at cut
  have le : l.tgt.id.graph ≤ (l.tgt ⊞ l.tgt).full := l.tgt.id.graph_le_full
  rw [Ob.comap_id, inf_eq_left.mpr le,
    Ob.map_id, inf_eq_left.mpr le] at cut
  let A' : L.BLink := ⟨_,_,_,pass⟩
  let B' : L.BLink := ⟨_,_,_,pass'⟩
  exact tendsto_pi_nhds.mpr fun n => tendsto_const_nhds.max ((BundleLaws.d A').add
    ((A'.plus B').relaxed.tendsto_pinCost cut tendsto_const_nhds tendsto_const_nhds))

/-! ## Closed projection: slope law and countable test vector -/

variable [FreeUl U] [L.BundleLaws]

omit [Small.{1} ι] [UPTheory] in
lemma diagonal {κ α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {F : Filter κ} [F.NeBot] {P : κ → ι → Prop} {f : κ → ι → α} {g : κ → α} {a : α}
    (h : ∀ k, ∀ᶠ i in U, P k i) (hl : ∀ k, Tendsto (f k) U (𝓝 (g k)))
    (hm : Tendsto g F (𝓝 a)) :
    ∃ d : ι → κ, (∀ᶠ i in U, P (d i) i) ∧ Tendsto (fun i => f (d i) i) U (𝓝 a) := by
  obtain ⟨s,b⟩ := exists_antitone_basis (𝓝 a)
  have hit (n : ℕ) : ∃ k, ∀ᶠ i in U, P k i ∧ f k i ∈ s n := by
    obtain ⟨k,hk⟩ := (hm.eventually (eventually_eventually_nhds.mpr (b.mem n))).exists
    exact ⟨k,(h k).and ((hl k).eventually hk)⟩
  choose k hk using hit
  obtain ⟨d,hd,ev⟩ := FreeUl.diagonal hk
  refine ⟨_, ev.mono fun i hi => hi.1, b.tendsto_right_iff.mpr fun n _ => ?_⟩
  filter_upwards [ev, hd.eventually (eventually_ge_atTop n)] with i hi le
  exact b.antitone le hi.2

def orient {α : Type*} {β : Sort*} (inc : Bool) (r : α → α → β) (x y : α) : β :=
  match inc with
  | true => r x y
  | false => r y x

variable (inc : Bool)

lemma close (l : L.g.UPLink) {f : ℕ → V.C.Ob} (bf : ∀ n, V.Bundle (f n))
    (e : ∀ n, V.η.ob (f n) = l.tgt)
    {F : Filter ℕ} [F.NeBot] {s : SLaw} {t : ℕ → ℕ → ℝ}
    (sl : Tendsto (fun k => V.slope (f k)) F (𝓝 s))
    (ts : Tendsto (fun k n => orient inc (test V) (f n) (f k)) F (𝓝 t)) :
    ∃ A, V.Bundle A ∧ V.η.ob A = l.tgt ∧ V.slope A = s ∧
      (∀ n, orient inc (test V) (f n) A = t n) := by
  choose x hx using fun n => Spans.surj (bf n) (e n)
  let t' i u n := orient inc Span.test (x n i) u (l.src i)
  let obs i u := (t' i u, (W i).slope u.A, u.shape)
  let Obs A := ((fun n => orient inc (test V) (f n) A), V.slope A, shape l.tgt)
  have lim y A (h : Spans l y A) : Tendsto (fun i => obs i (y i)) U (𝓝 (Obs A)) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun n => ?_)
      (h.slope_lim.prodMk_nhds h.shape_lim)
    cases inc
    · exact h.test_lim (hx n)
    · exact (hx n).test_lim h
  have tgt : Tendsto (Obs ∘ f) F (𝓝 (t, s, shape l.tgt)) :=
    ts.prodMk_nhds (sl.prodMk_nhds tendsto_const_nhds)
  obtain ⟨d,ev,td⟩ := diagonal (fun n => (hx n).valid) (fun n => lim _ _ (hx n)) tgt
  have shape := td.snd_nhds.snd_nhds
  have slope := td.snd_nhds.fst_nhds
  obtain ⟨A,hA⟩ := Spans.build ev shape (.of_tendsto slope)
  have eq := tendsto_nhds_unique (lim _ _ hA) td
  exact ⟨A,hA.bundle,hA.eta,congrArg (·.2.1) eq, fun n => congrArg (·.1 n) eq⟩

/-! ## Specialize to an increasing or decreasing chain -/

variable [V.Core]

omit [UPTheory] in
lemma slope_tail {A B : V.C.Ob} (h : V.Below A B ∨ V.Below B A)
    {t ε : ℝ} (d : dist (V.d A) (V.d B) < ε / 2)
    (c : (V.slope A).call t ≤ ε / 2)
    (p : (V.slope A).put (-t) ≤ ε / 2) :
    (V.slope B).call t ≤ ε ∧ (V.slope B).put (-t) ≤ ε := by
  have cmp {X Y : V.C.Ob} (k : V.Below X Y) (u : ℝ) :
      (V.slope X).call u - (V.slope X).put u - ((V.slope Y).call u - (V.slope Y).put u)
        = V.d X - V.d Y := by
    rw [SLaw.parity, SLaw.parity, k.left.slope_mass, k.right.slope_mass,
      k.left.slope_moment, k.right.slope_moment, Coh.r, Coh.r, k.eta]
    ring
  obtain ⟨d₁,d₂⟩ := abs_lt.mp (show |V.d A - V.d B| < _ from d)
  rcases h with h|h
  · exact ⟨by linarith [cmp h t, h.putLE t], (h.putLE _).trans (by linarith)⟩
  · exact ⟨(h.callLE _).trans (by linarith), by linarith [cmp h (-t), h.callLE (-t)]⟩

include L in
lemma bound {f : ℕ → V.C.Ob} {c : ℝ}
    (step : ∀ n, orient inc V.Below (f n) (f (n+1)))
    (d : Tendsto (V.d ∘ f) atTop (𝓝 c)) :
    ∃ A, (∀ n, orient inc V.Below (f n) A) ∧ V.d A = c := by
  have bf (n) : V.Bundle (f n) := by
    cases inc
    · exact Below.toIntegral (step n) |>.right
    · exact Below.toIntegral (step n) |>.left
  have ch (m n : ℕ) (le : m ≤ n) : orient inc V.Below (f m) (f n) := by
    induction le with
    | refl => cases inc <;> exact (bf m).below
    | @step n _ ih =>
      cases inc
      · exact Below.trans (step n) ih
      · exact Below.trans ih (step n)
  have cmp (m n) (le : m ≤ n) : V.Below (f m) (f n) ∨ V.Below (f n) (f m) := by
    cases inc
    · exact .inr (ch _ _ le)
    · exact .inl (ch _ _ le)
  obtain ⟨_,l,p⟩ := L.passLaw.exists_src (bf 0)
  have e (n) : V.η.ob (f n) = l.tgt :=
    Eq.trans ((cmp 0 n n.zero_le).elim (fun h => h.eta.symm) Below.eta)
      (L.passLaw.typed p).2.2.2
  have ui : SLaw.UI (V.slope ∘ f) atTop := by
    refine ⟨⟨l.tgt.rk, .of_forall fun n =>
      ((bf n).slope_mass.trans (congrArg Ob.rk (e n))).le⟩, fun ε hε => ?_⟩
    obtain ⟨m,dm⟩ := _root_.Metric.cauchySeq_iff.mp d.cauchySeq _ (half_pos hε)
    obtain ⟨t,ht⟩ := (SLaw.UI.const (V.slope (f m)) (pure m)).tails (half_pos hε)
    obtain ⟨_,u,v⟩ := ht.exists
    exact ⟨t, (eventually_ge_atTop m).mono fun n le =>
      slope_tail (cmp _ _ le) (dm m le_rfl n le) u v⟩
  obtain ⟨F,hF⟩ := Ultrafilter.exists_le (atTop (α := ℕ))
  obtain ⟨s,sl⟩ := (ui.mono hF).ultralimit
  have test_eq n {A} (a : V.Bundle A) (eta : V.η.ob A = l.tgt) :
      orient inc V.Below (f n) A ↔ orient inc (test V) (f n) A = 0 := by
    cases inc
    · exact below_iff_test a (bf n) (eta.trans (e n).symm)
    · exact below_iff_test (bf n) a ((e n).trans eta.symm)
  obtain ⟨A,a,eta,slope,t⟩ := close inc l bf e sl (t := fun _ => 0)
    (tendsto_pi_nhds.mpr fun n => tendsto_const_nhds.congr'
      (((eventually_ge_atTop n).filter_mono hF).mono fun k le =>
        ((test_eq n (bf k) (e k)).mp (ch n k le)).symm))
  refine ⟨A,fun n => (test_eq n a eta).mpr (t n), ?_⟩
  rw [← a.slope_moment, slope]
  exact tendsto_nhds_unique (sl.slMoment.congr fun n => (bf n).slope_moment) (d.mono_left hF)

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra

namespace OAI.NumberTheory.BSD.RADCOM.Coh

public theorem Ultra.formComplete {ι : Type*} [Small.{1} ι] [Sheet.UPTheory]
    {U : Ultrafilter ι} [FreeUl U] {W : ι → Coh} {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] : V.FormComplete where
  inc _ _ := Ultra.bound (L := L) true
  dec _ _ := Ultra.bound (L := L) false

public theorem Ultra.formTheory : Ultra.FormTheory := by
  intro ι _ _ U _ W _ V _ L _
  exact L.formComplete

end OAI.NumberTheory.BSD.RADCOM.Coh

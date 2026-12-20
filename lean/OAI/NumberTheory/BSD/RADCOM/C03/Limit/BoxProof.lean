module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Kit
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Criterion
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BundleProof
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Fullness and box laws of the relaxation chart

Passing short exact sequences of admissible bundles have tight limits
by recovery. These suffice for subquotients. Cylinder inclusions
and projections are likewise tight; hence the rectangle and strips
laws by the criterion.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {G : Sheet} [G.Length] [G.Tensor]
variable (g : (UP U (fun i => (W i).G)).Map G) [g.PP] [g.Sym]

namespace Kit
variable {g} (k : Kit g)
variable {A B C D : k.S.F} {a b c d : ∀ i, (W i).C.Ob} {l m n o : g.UPLink}
open Sheet.Map.UPLink

def Edge (a : ∀ i, (W i).C.Ob) (l : g.UPLink)
    (b : ∀ i, (W i).C.Ob) (m : g.UPLink)
    (fs : ∀ i, (W i).C.Arr) (f : G.Arr) : Prop :=
  (∀ᶠ i in U, fs i :ₒ a i ⟶ b i) ∧
    l.Arr m (fun i => (W i).η.arr (fs i)) f

variable {fs ps : ∀ i, (W i).C.Arr} {f p : G.Arr}

theorem src (ha : k.L A a l) :
    ∀ᶠ i in U, l.src i = (W i).η.ob (a i) := k.rel.src ha

theorem d_lim (ha : k.L A a l) :
    Tendsto (fun i => (W i).d (a i)) U (𝓝 (k.c.d A)) :=
  (k.rel.tendsto_d ha).congr' (.of_forall fun _ => deg_full ..)


theorem edge_mul (hf : Edge a l b m fs f) (hd : k.L D d o) :
    Edge (a*d) (l*o) (b*d) (m*o) (fun i => fs i * (d i).id) (f * (k.S.η D).id) := by
  rw [← k.rel.tgt hd]
  refine ⟨hf.1.mono fun i hi => ?_, (hf.2.mul (Arr.id o)).congr ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply]
    exact hi.mul (by wt)
  · filter_upwards [k.src hd] with i hi
    rw [hi, (W i).η.arr_mulT, (W i).η.arr_idT]

theorem recover_iff [G.Ranked] {X xs} (ha : k.L A a l) :
    k.c.Recover (fun i => (W i).chart) A a l xs X ↔
      l.Cut xs X ∧ Adm.Pieces U W a xs := by
  rw [Adm.pieces_iff]
  exact (k.fr ha).recover_iff

variable [ChartTheory]

theorem integral (ha : k.L A a l) (hb : k.L B b m) (hf : Edge a l b m fs f) :
    k.c.Integral A B f := by
  refine k.rel.integral ha hb hf.2 ?_
  filter_upwards [hf.1, (k.adm ha).bundle, (k.adm hb).bundle] with i hi u v
  exact (chart_integral _).mpr ((W i).integral u v hi rfl)

section
variable [G.Ranked]

theorem tight (ha : k.L A a l) (hb : k.L B b m) (hc : k.L C c n)
    (hf : Edge a l b m fs f) (hp : Edge b m c n ps p)
    (ex : ∀ᶠ i in U, ShortExact (fs i) (ps i)) :
    k.c.Tight A B f ∧ k.c.Tight B C p := by
  have s := hf.2.shortExact hp.2 (ex.mono fun i hi => (W i).η.shortExact_arrT hi)
  have h := (k.recover_iff hb).mpr
    ⟨hf.2.im, (k.adm ha).pieces_shortExact (k.adm hc) hf.1 hp.1 ex⟩
  have e : k.c.deg B f.im = k.c.d A := by
    refine tendsto_nhds_unique (h.lim.congr' ?_) (k.d_lim ha)
    filter_upwards [hf.1, hp.1, ex, (k.adm hc).bundle] using fun _ => deg_shortExact
  refine ⟨⟨k.integral ha hb hf, ?_⟩, ⟨k.integral hb hc hp, ?_⟩⟩
  · rw [s.mono.ker, k.rel.law.deg_bot (k.rel.ok ha), zero_add, e]
  · rw [← s.eq, e, s.epi.im, (k.integral hb hc hp).on.tgt]
    refine tendsto_nhds_unique (((k.d_lim ha).add (k.d_lim hc)).congr' ?_) (k.d_lim hb)
    filter_upwards [hf.1, hp.1, ex] with i u v w
    simpa only [u.src, u.tgt, v.tgt] using ((W i).d_shortExact w).symm

/-- Tight pair, also after tensor. -/
def StrongPair (A B C : k.S.F) (f p : G.Arr) : Prop :=
  (k.c.Tight A B f ∧ k.c.Tight B C p) ∧
    ∀ D, k.S.Ok D →
      k.c.Tight (k.P.box A D) (k.P.box B D) (f * (k.S.η D).id) ∧
      k.c.Tight (k.P.box B D) (k.P.box C D) (p * (k.S.η D).id)

theorem strongPair (ha : k.L A a l) (hb : k.L B b m) (hc : k.L C c n)
    (hf : Edge a l b m fs f) (hp : Edge b m c n ps p)
    (ex : ∀ᶠ i in U, ShortExact (fs i) (ps i)) :
    k.StrongPair A B C f p := by
  refine ⟨k.tight ha hb hc hf hp ex, fun D h => ?_⟩
  obtain ⟨_, _, hd⟩ := k.rel.exists_link h
  exact k.tight (k.mul ha hd) (k.mul hb hd) (k.mul hc hd)
    (k.edge_mul hf hd) (k.edge_mul hp hd)
    ((ex.and (k.adm hd).bundle).mono fun _ hi => hi.2.flat.shortExact_mul_id hi.1)

theorem exists_pair [G.Ab] [g.Total] {X} (x : k.c.Reg B X) :
    ∃ A C, k.StrongPair A B C ((k.S.η B).incl X) ((k.S.η B).proj X) := by
  obtain ⟨b, m, hb⟩ := k.rel.exists_link (k.rel.ok_of_reg x)
  obtain ⟨xs, h⟩ := k.rel.upper hb x
  obtain ⟨cut, pc⟩ := (k.recover_iff hb).mp h
  obtain ⟨A, ha⟩ := k.has pc.pre (m.sub xs) (by
    filter_upwards [k.src hb, pc.reg] with i hi r
    simp only [Map.UPLink.src_sub, hi, r.eta_pre])
  obtain ⟨C, hc⟩ := k.has pc.post (m.quot xs) (by
    filter_upwards [k.src hb, pc.reg] with i hi r
    simp only [Map.UPLink.src_quot, hi, r.eta_post])
  rw [← k.rel.tgt hb, ← cut.eq]
  refine ⟨A, C, k.strongPair ha hb hc ?_ ?_
    (.of_forall fun i => (W i).shortExact (b i) (xs i))⟩
  · refine ⟨.of_forall fun i => (W i).inc_on .., (Arr.incl m xs).congr ?_⟩
    filter_upwards [k.src hb, pc.reg] with i hi r
    rw [hi, r.eta_inc]
  · refine ⟨.of_forall fun i => (W i).proj_on .., (Arr.proj m xs).congr ?_⟩
    filter_upwards [k.src hb, pc.reg] with i hi r
    rw [hi, r.eta_proj]
end

omit [ChartTheory] in
theorem by_id (ha : k.L A a l) (hb : k.L B a m)
    (p : l.Arr m (fun i => (l.src i).id) f) :
    k.c.Isom A B f := by
  refine k.rel.isom ha hb p ?_
  filter_upwards [k.src ha, k.rel.laws, k.rel.ev ha] with i hi w h
  rw [hi]
  exact w.isom_id h

omit [ChartTheory] in
theorem exists_move (hA : k.S.Ok A) (s : f.src = k.S.η A) (e : f.Iso) :
    ∃ B, k.c.Isom A B f := by
  obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
  have o : f :ₒ l.tgt ⟶ f.tgt := ⟨s.trans (k.rel.tgt ha).symm, rfl⟩
  obtain ⟨B, hb⟩ := k.has (k.adm ha) (l.post o e) ((k.src ha).mono fun _ hi => hi.symm)
  have h := (Arr.id l).post o e
  rwₒ [Sheet.Arr.comp_id] at h
  exact ⟨_, k.by_id ha hb h⟩

theorem swap (hA : k.S.Ok A) (hB : k.S.Ok B) :
    k.c.Isom (k.P.box A B) (k.P.box B A) ((k.S.η A).swap (k.S.η B)) := by
  obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
  obtain ⟨b, m, hb⟩ := k.rel.exists_link hB
  rw [← k.rel.tgt ha, ← k.rel.tgt hb]
  refine k.rel.isom (k.mul ha hb) (k.mul hb ha) (Arr.swap ..) ?_
  filter_upwards [k.src ha, k.src hb, k.rel.ev ha, k.rel.ev hb] with i u v w z
  rw [u, v]
  exact (chart_monoidal _).swap w z

variable [g.LengthPreserving]

omit [ChartTheory] in
theorem rk_lim (ha : k.L A a l) :
    Tendsto (fun i => (W i).r (a i)) U (𝓝 (k.S.η A).rk) := by
  rw [← k.rel.tgt ha]
  exact l.rk.congr' ((k.src ha).mono fun _ hi => congrArg Ob.rk hi)

omit [ChartTheory] in
theorem d_box (hA : k.S.Ok A) (hB : k.S.Ok B) :
    k.c.d (k.P.box A B) =
      k.c.d A * (k.S.η B).rk + (k.S.η A).rk * k.c.d B := by
  obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
  obtain ⟨b, m, hb⟩ := k.rel.exists_link hB
  rw [add_comm]
  refine tendsto_nhds_unique ((k.d_lim (k.mul ha hb)).congr' ?_)
    (((k.rk_lim ha).mul (k.d_lim hb)).add ((k.d_lim ha).mul (k.rk_lim hb)))
  exact (k.adm ha).bundle.mono fun i hi => (W i).d_mul hi _

variable [g.Total] [G.Ranked] [G.Ab]

theorem boxes : ∃ q, k.c.Boxes k.P q := by
  have : Nonempty k.S.F := ⟨k.I⟩
  choose! sub quot pair using (fun B X (x : k.c.Reg B X) => k.exists_pair x)
  choose! move hm using (fun A (f : G.Arr) (h : k.S.Ok A) => k.exists_move (f:=f) h)
  exact ⟨⟨sub, quot, move⟩, k.rel.law,
    ⟨fun x => (pair _ _ x).1.1, fun x => (pair _ _ x).1.2, fun a => hm _ _ a⟩, k.d_box, k.swap,
    fun x b => ((pair _ _ x).2 _ b).1,
    fun x b => ((pair _ _ x).2 _ b).2.toIntegral⟩

public theorem full : ∃ q, k.c.Full q :=
  k.boxes.imp fun _ h => h.full

public theorem monoidal [G.Rectangle] [G.PureRects] : k.c.Monoidal k.P k.I where
  ok := k.rel.ok k.unit
  eta := (k.rel.tgt k.unit).symm
  left hA := by
    obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
    have u := k.mul k.unit ha
    rw [one_mul, one_mul] at u
    rw [← k.rel.tgt ha]
    exact k.by_id u ha (Arr.id l)
  right hA := by
    obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
    have u := k.mul ha k.unit
    rw [mul_one, mul_one] at u
    rw [← k.rel.tgt ha]
    exact k.by_id u ha (Arr.id l)
  assoc a b c := by
    obtain ⟨_, _, ha⟩ := k.rel.exists_link a
    obtain ⟨_, _, hb⟩ := k.rel.exists_link b
    obtain ⟨_, _, hc⟩ := k.rel.exists_link c
    have u := k.mul ha (k.mul hb hc)
    rw [← mul_assoc, ← mul_assoc] at u
    rw [← k.rel.tgt ha, ← k.rel.tgt hb, ← k.rel.tgt hc]
    exact k.by_id (k.mul (k.mul ha hb) hc) u (Arr.id _)
  swap := k.swap
  reg_mul x y := (k.boxes.choose_spec.rect x y).1
  deg_mul x y := (k.boxes.choose_spec.rect x y).2
  strips := k.boxes.choose_spec.strips
  plusMul a b c := by
    obtain ⟨_, l, ha⟩ := k.rel.exists_link a
    obtain ⟨_, m, hb⟩ := k.rel.exists_link b
    obtain ⟨_, n, hc⟩ := k.rel.exists_link c
    rw [← k.rel.tgt ha, ← k.rel.tgt hb, ← k.rel.tgt hc]
    refine k.rel.match_of (k.mul (k.rel.plus ha hb) hc)
      (k.rel.plus (k.mul ha hc) (k.mul hb hc))
      (((Arr.fst l m).mul (Arr.id n)).pair ((Arr.snd l m).mul (Arr.id n))) ?_
    filter_upwards [k.src ha, k.src hb, k.src hc, k.rel.ev ha, k.rel.ev hb, k.rel.ev hc]
      with i u v w x y z
    rw [u, v, w]
    exact (chart_monoidal _).plusMul x y z
  mulPlus a b c := by
    obtain ⟨_, l, ha⟩ := k.rel.exists_link a
    obtain ⟨_, m, hb⟩ := k.rel.exists_link b
    obtain ⟨_, n, hc⟩ := k.rel.exists_link c
    rw [← k.rel.tgt ha, ← k.rel.tgt hb, ← k.rel.tgt hc]
    refine k.rel.match_of (k.mul ha (k.rel.plus hb hc))
      (k.rel.plus (k.mul ha hb) (k.mul ha hc))
      (((Arr.id l).mul (Arr.fst m n)).pair ((Arr.id l).mul (Arr.snd m n))) ?_
    filter_upwards [k.src ha, k.src hb, k.src hc, k.rel.ev ha, k.rel.ev hb, k.rel.ev hc]
      with i u v w x y z
    rw [u, v, w]
    exact (chart_monoidal _).mulPlus x y z

end Kit
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra

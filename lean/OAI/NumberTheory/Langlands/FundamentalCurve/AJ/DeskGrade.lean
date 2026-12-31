module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Desk.DeskSlot
import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Fiber
import OAI.NumberTheory.Langlands.Profile.Weight

/-! # Epic restrictions and exact grades -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


variable {A : T.Atlas} [A.Valid] {S : Scene y L .bare} {w : NNReal}
    {a b : Date A L w}

open _root_.MeasureTheory in
omit [B.R.NeutralTensor] [A.Valid] in
private theorem Date.diff (h : a.Earlier b) :
    (b.f - a.f).mass = b.f.mass - a.f.mass ∧
    (b.f - a.f).moment = b.f.moment - a.f.moment := by
  have e : (b.f - a.f + a.f).toFun =ᵐ[TimeGroup.kappa L.K] b.f.toFun := by
    filter_upwards [h] with z hz
    rw [Profile.add_apply,Profile.sub_apply,max_eq_left (sub_nonneg.mpr hz),sub_add_cancel]
  constructor
  · rw [eq_sub_iff_add_eq, ← Profile.mass_add]
    exact integral_congr_ae e
  rw [eq_sub_iff_add_eq, ← Profile.moment_add]
  unfold Profile.moment
  apply integral_congr_ae
  filter_upwards [e] with z hz
  rw [hz]

namespace Desk.Post

variable {d : Desk S a} {e : Desk S b} (p : Post e d (aid _))

private theorem over : e.π ≫ₐ p.base = d.π := by
  rw [p.lift,S.cf_aid,Mor.aid_seq]

private theorem base_epic : p.base.Epic :=
  Mor.Epic.of_seq (by rw [p.over]; exact d.epic)

variable (h : a.Earlier b) (G : SeriesInput A S)
include h G

private theorem onto {q x} (t : Tag S (X := X) q x) :
    (p.map.app (W S X)).push (e.J.c.sub q) = d.J.c.sub q := by
  obtain ⟨_,r,_,rfl⟩ := t
  apply (d.J.ciso X).hom_monic.push_injective
  rw [← Mor.seq_push,p.fits,Mor.seq_push]
  exact d.restriction r G h e p.over

private theorem epic (l : Lamp S) (M) : (p.map.app M).Epic := by
  obtain ⟨X,V,i,g,hi,hg⟩ := l.cover M
  obtain ⟨x,t⟩ := tag_mono V i hi
  have k := p.onto h G t
  rw [e.J.exactC.sub_range,d.J.exactC.sub_range, ← Mor.range_seq,p.map.natural,
    Mor.range_seq] at k
  have ep : (p.map.app V.obj).Epic := by
    rw [Mor.epic_iff_range]
    apply (d.J.exactC.map_monic hi.monic).push_injective
    rw [k,Mor.push_top]
  exact Mor.Epic.of_seq (by rw [p.map.natural g]; exact ep.seq (d.J.exactC.map_epic hg))

include p in
theorem grade (l : Lamp S) (i : PF d) (k : PF e) :
    Nonempty (Grade i.slot k.slot h) := by
  obtain ⟨K,t,ex,s⟩ := fiber e.J.exactC d.J.exactC p.map (p.epic h G l)
  refine ⟨⟨p.between G.good l k i, K,t,ex,p.base_epic,s,?_,?_⟩⟩
  · intro M
    rw [(Date.diff h).1,sub_mul, ← d.rank, ← e.rank, S.R.rk_exact (s M)]
    ring
  · intro M
    have u : ShortExactA p.base.ker.incl p.base :=
      ⟨p.base.ker.incl_monic,p.base.exact_ker,p.base_epic⟩
    have de : e.V.deg = S.R.deg p.base.ker.obj + d.V.deg := S.R.deg_exact u
    rw [(Date.diff h).2]
    rw [← add_left_inj (S.R.deg (d.J.c M)), ← S.R.deg_exact (s M), e.degree, d.degree, de]
    change _ = (_ * S.R.deg p.base.ker.obj + _) + _
    ring

end Desk.Post

variable {u : NNReal} {c d : Date A L u}
    {i : Slot S a} {j : Slot S b} {r : Slot S c} {s : Slot S d}

namespace Between

private theorem over {f} (p : Between j r f) :
    j.π ≫ₐ p.base = S.cf f ≫ₐ r.π := p.lift

private theorem square (l : Lamp S) (g : j.Good)
    (b : Between j i (aid _)) {f} (p : Between i r f)
    (q : Between j s f) (t : Between s r (aid _)) :
    q.map.seq t.map = b.map.seq p.map := by
  have k : q.base ≫ₐ t.base = b.base ≫ₐ p.base := by
    apply g.epic.cancel.mp
    rw [← Mor.seq_assoc,q.over,Mor.seq_assoc,t.over, ← Mor.seq_assoc j.π,b.over,
      S.cf_aid,S.cf_aid,Mor.aid_seq,Mor.aid_seq,p.over]
  apply l.vertical.ext j.J.exactC r.J.exactC
  intro X
  change AT.app _ (S.bundle X).obj = AT.app _ (S.bundle X).obj
  apply (r.J.ciso X).hom_monic.cancel.mp
  simp only [AT.seq_app,Mor.seq_assoc]
  rw [t.fits,p.fits, ← Mor.seq_assoc,q.fits,Mor.seq_assoc,
    ← Mor.seq_assoc (b.map.app _),b.fits,Mor.seq_assoc, ← wl_seq, ← wl_seq,k]

theorem grade (l : Lamp S) (g : j.Good) {h k}
    (x : Grade i j h) (y : Grade r s k) {f}
    (p : Between i r f) (q : Between j s f) :
    (∀ E, q.map.app E ≫ₐ y.restrict.map.app E =
      x.restrict.map.app E ≫ₐ p.map.app E) ∧
    ∃ t : AT x.J y.J, ∀ E,
      x.incl.app E ≫ₐ q.map.app E = t.app E ≫ₐ y.incl.app E := by
  have e := square l g x.restrict p q y.restrict
  refine ⟨fun E => congrArg (fun a => a.app E) e,
    via_fiber y.short (x.incl.seq q.map) ?_⟩
  intro E
  rw [AT.seq_app,Mor.seq_assoc, ← AT.seq_app,e,AT.seq_app, ← Mor.seq_assoc,
    (x.short E).exact.seq_eq_zero,Mor.zero_seq]

end Between
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ

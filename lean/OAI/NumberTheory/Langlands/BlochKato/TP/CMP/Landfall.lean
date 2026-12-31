module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Live
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Recovery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arc.Ping.Portage
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Twin

/-!
# Normalizing the table and finishing arc recovery
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
open Studio Album

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} {J : Spine S}
variable {i j : ℕ} {X Y : Test}
variable {N : Level} {P : Finset VPlace} {B : ℝ} {M : Coef}

namespace Arc.Ping

variable (p : Ping J N P B M)

lemma unit (x) : S.nominal.map (p.a 1) x = x := by
  rw [show p.a 1 = AddMonoidHom.id M from AddMonoidHom.ext p.good.one,
    p.live.op.exact.id]

lemma one (v) : p.c v 1 = 0 := by
  simpa [p.unit] using ((p.crossed v).mul 1 1).symm

lemma cocycle {r} (lc : IsLocallyConstant r) {y : P → AbsGal ℚ → S.nominal.val M}
    (h : ∀ v g h, r g = p.c v g + S.nominal.map (p.a g) (y v h) - y v (g*h)) :
    Crossed p.a r := by
  obtain ⟨v⟩ := p.place
  refine ⟨lc, fun g t => ?_⟩
  rw [h v (g*t) 1,h v t 1,h v g (t*1), mul_assoc,(p.crossed v).mul,
    show p.a (g*t) = (p.a g).comp (p.a t) from AddMonoidHom.ext (p.good.mul g t),
    p.live.op.exact.comp,map_sub,map_add]
  abel

variable (t : p.Table)

lemma offset (i) : ∃ k, ∀ v g, t.read i v g = t.read 0 v g + k := by
  by_cases e : i = 0
  · exact ⟨0,by simp [e]⟩
  obtain ⟨r,u⟩ := t.rates i 0 e
  refine ⟨-answer N r 1, fun v g => ?_⟩
  simpa [transport,p.unit,p.one,sub_eq_add_neg] using u v 1 g

lemma record (i) :
    (J.album.curve M (Fan.vertex i).test).mkP P _ (p.y i) =
      J.album.vertices (t.read 0) i := by
  obtain ⟨k,e⟩ := p.offset t i
  erw [vertices, ← sub_eq_zero, ← map_sub, Curve.mkP_zero]
  refine ⟨J.nom M (verte i) k, (J.fil M (verte i)).reg_mer (d:=0) (fun _ _ => rfl)
    (J.reg_nom _ _ _), fun v => ?_⟩
  have l := p.live.sky.loc (Fan.vertex i).test v (fun g => t.read 0 v (g i))
    ⟨⟨(t.localize 0 v).comp_continuous (continuous_apply i),
      fun _ _ h => by rw [h i (Finset.mem_singleton_self _)]⟩,fun g => t.fixed _ _ _⟩
  apply p.live.op.at_ext
  intro φ
  have r := (t.shows i v φ).sub (l φ)
  erw [e,map_add,add_sub_cancel_left] at r
  exact r.symm


lemma flag :
    ∃ r, Crossed p.a r ∧ (∀ g ∈ N, r g = 0) ∧
      ∀ v g h, r g = p.c v g + S.nominal.map (p.a g) (t.read 0 v h) - t.read 0 v (g*h) := by
  obtain ⟨z,u⟩ := t.rates 1 0 (by decide)
  obtain ⟨k,e⟩ := p.offset t 1
  let f c := z c + k
  have law v g h :
      answer N f g = p.c v g + S.nominal.map (p.a g) (t.read 0 v h) - t.read 0 v (g*h) := by
    have a := u v g h
    rw [e,transport,eq_sub_iff_add_eq] at a
    rw [← a,add_assoc,add_sub_cancel_left,add_comm]
    rfl
  refine ⟨_,p.cocycle (answer_lc f) law,fun g m => ?_,law⟩
  obtain ⟨v⟩ := p.place
  have o := law v 1 1
  simp only [one_mul,p.one,p.unit,zero_add,sub_self,answer,map_one] at o
  rwa [answer,show chip N g = 1 from (QuotientGroup.eq_one_iff _).mpr m]

end Arc.Ping

namespace Spine.Live
open Arc

variable (l : J.Live)
include l

lemma birth (i) (x : J.album.p P M (Fan.vertex i)) :
    ∃ y : ∀ v : P, (J.curve M (verte i)).L v,
      (∀ v : P, y v ∈ J.lit M (verte i) v) ∧
      (J.album.curve M (Fan.vertex i).test).mkP P _ y = x := by
  have hv : (paperSlot (S:=S) M (verte i) 0).Van 1 := by
    unfold paperSlot Hold
    rw [Ping.nil,map_zero,neg_zero]
    exact Clear.white l.r.toPrimed M (Clear.base_wide l.r.toPrimed) _ (by decide)
  have here : Here P 0 := fun _ _ => rfl
  obtain ⟨y,r⟩ := ((J.on M (verte i)).prefix_exact here x).mp (hv.elim _ _)
  exact ⟨_,fun v => (y v).property,r⟩

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] [HaveSpray]
variable (rdy : S.Ready) (r : Pixel.ReceiptAPI K) {L : J.album.Library} (book : L.Book)
include rdy r book

lemma leg (hinge : ∀ g, S.P.Hinge (cask K N) g B) :
    J.album.Recovers N B := by
  intro P s M a ag n c crossed quiet x links
  choose y w e using fun i => l.birth _ (x i)
  let p : Ping J N P B M :=
    ⟨l,s,a,ag,n,c,crossed,quiet,y,w,(funext e).symm ▸ links⟩
  obtain ⟨t⟩ := p.decoded (rdy.weft M).toBasicWeft (rdy.elite M) r book hinge
  obtain ⟨_,cr,z,k⟩ := p.flag t
  exact ⟨_,_,cr,z,t.localize 0,t.fixed 0,k,
    funext fun i => (e i).symm.trans (p.record t i)⟩

public theorem recovery : J.album.RecoversArcs where
  any N := by
    obtain ⟨_,b,h⟩ := S.P.hinges (cask K N)
    exact ⟨_,b,l.leg rdy r book h⟩
  cubic N c := l.leg rdy r book (rdy.compensates _ (fun g h => c _ h))

end Spine.Live
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

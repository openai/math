module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryMixed
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.FitsSolar
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic
import OAI.Analysis.Langlands.Age.Score

/-!
# Combining disjoint earnings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

def shine (F : Fam B.D) (f : Age G) (x : Score2 F.Generic) : F.Model :=
  F.free.paint (B.rel f) x

namespace Valid

variable (h : S.Valid) (p : Split B f g)
include h p

variable [F.Sound] [PaintAPI]

private lemma split_net (hm : On f M) (hn : On g N) :
    S.net (f+g) (duo f g M N) =
      S.price (duo f g M N) -
        (S.mint.torque f (f+g) (S.spot M) 0 + S.mint.torque g (f+g) (S.spot N) 0) := by
  rw [net, ← Mint.torque_zero, S.mint.torque_ae _ (h.spot_duo p hm hn)
    (.of_forall fun _ => rfl), Mint.torque_paste _ _ _ _ _ _ p.disj]

variable [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI]

omit [PaintAPI] in
private lemma shine_duo
    {x : Score2 F.Generic} (hx : F.Trial x) :
    duo f g (shine F f x) (shine F g x) = shine F (f+g) x := by
  unfold shine
  rw [paint_sum p.fst.nonneg p.snd.nonneg hx]
  exact (paint_glue (h.sunlight p.fst.nonneg hx) p.snd.nonneg hx).eq p.apart

variable [Scope.RoomAPI] [Scope.SunAPI] [Scope.MeasAPI] [Radar.BlendAPI] [Slate.API]
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private lemma arm (hm : On f M) {x : Score2 F.Generic} (hx : F.Trial x) :
    S.net f M + S.mint.fare g x - S.mint.charge f (S.spot M) x g ≤
      S.net (f+g) (duo f g M (shine F g x)) := by
  have hn : On g (shine F g x) := h.sunlight p.snd.nonneg hx
  rw [h.split_net p hm hn]
  have eq : duo f g M (shine F g x) = M.paint (B.rel g) x :=
    (paint_glue hm p.snd.nonneg hx).eq p.apart
  have spot : ∀ᵐ z ∂kappa G, S.spot (shine F g x) z = S.mint.solar g x z :=
    h.spot_solar p.snd.nonneg hx
  rw [eq, S.mint.torque_ae _ spot (.of_forall fun _ => rfl),
    Mint.torque_add_kernel h.sound p.fst p.snd,
    Mint.torque_add_kernel h.sound p.fst p.snd,
    h.keeps.torque_solar p.snd p.snd, h.keeps.torque_solar p.snd p.fst,
    h.keeps.charge_eq p.fst p.snd (h.localEdit hm),
    B.score.I_comm g f, net, ← Mint.torque_zero]
  linear_combination h.solar_gain hm p.fst.compact p.snd hx

variable [T2Space G]

private lemma net_rectangle {M' N' : F.Model} (hm : On f M) (hm' : On f M')
    (hn : On g N) (hn' : On g N') :
    -(S.through f g M M' + S.through g f N N') ≤
      S.net (f+g) (duo f g M' N') - S.net (f+g) (duo f g M' N) -
      S.net (f+g) (duo f g M N') + S.net (f+g) (duo f g M N) := by
  rw [h.split_net p hm' hn',h.split_net p hm' hn,
    h.split_net p hm hn',h.split_net p hm hn]
  have w := h.rectangle p hm hm' hn hn'
  unfold diff at w
  linear_combination w

private lemma through_le_charge (hm : On f M) {x : Score2 F.Generic} (hx : F.Trial x) :
    S.through f g (shine F f x) M ≤ S.mint.charge f (S.spot M) x g := by
  rw [through, shine,S.mint.torque_ae _ (h.spot_solar p.fst.nonneg hx)
    (.of_forall fun _ => rfl)]
  exact h.keeps.torque_le_charge p.fst (h.tight hm)
    (h.nonneg_kernel p.fst p.snd p.sep) x

private lemma trialCost (hm : On f M) (hn : On g N)
    {x : Score2 F.Generic} (hx : F.Trial x) :
    S.net f M + S.net g N + S.mint.fare (f+g) x -
      2 * (S.mint.charge f (S.spot M) x g + S.mint.charge g (S.spot N) x f) -
      S.net (f+g) (duo f g M N) ≤ S.net (f+g) (shine F (f+g) x) := by
  have mf : On f (shine F f x) := h.sunlight p.fst.nonneg hx
  have ng : On g (shine F g x) := h.sunlight p.snd.nonneg hx
  have v := h.arm p.swap hn hx
  rw [p.swap.duo_comm hn mf,add_comm g f] at v
  rw [Mint.fare_add_profile, ← h.shine_duo p hx]
  linear_combination h.arm p hm hx + v + h.net_rectangle p mf hm ng hn +
    h.through_le_charge p hm hx + h.through_le_charge p.swap hn hx

lemma duo_lower (hm : On f M) (hn : On g N) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x) :
    let z := HS.joint S.mint.d a b x
    S.net f M + S.net g N - S.mint.d.surplus a b x / (a*b) -
      2 * (S.mint.charge f (S.spot M) z g + S.mint.charge g (S.spot N) z f) ≤
      S.net (f+g) (duo f g M N) := by
  intro z
  obtain ⟨u,tu,t,v⟩ := h.trials (show z ∈ S.mint.d.dom from HS.joint_mem ..) (f+g)
  have s := p.fst.add p.snd
  have cf := h.keeps.charge_limit p.fst t (h.tight hm) g
  have cg := h.keeps.charge_limit p.snd t (h.tight hn) f
  have cap := h.keeps.solar_cap s ha hb x _ (Mint.Fits.limit
      h.keeps s (h.keeps.solar_backed s z).tight
      (h.tracks_solar s tu t)
      (((v.const_add _).sub ((cf.add cg).const_mul _)).sub_const _)
      (fun i => (h.fits s (h.sunlight s.nonneg (tu i))).mono
        (h.trialCost p hm hn (tu i))))
  unfold z
  linear_combination cap

lemma combine {m n : S.mint.Edit} {r s : ℝ}
    (u : S.mint.Earn f m r) (v : S.mint.Earn g n s)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x) :
    let z := HS.joint S.mint.d a b x
    S.mint.Earn (f + g) (S.mint.paste f m n)
      (r+s - S.mint.d.surplus a b x / (a*b) -
        2 * (S.mint.charge f m z g + S.mint.charge g n z f)) := by
  intro z
  obtain ⟨A,c,am,t,t',le⟩ := h.earn_sequence p.fst u
  obtain ⟨D,d,dn,w,w',le'⟩ := h.earn_sequence p.snd v
  have bm := (S.earns_iff.mp u).1
  have bn := (S.earns_iff.mp v).1
  have ch := (t.charge h.keeps p.fst bm.tight z g).add
    (w.charge h.keeps p.snd bn.tight z f)
  refine h.earn_limit (p.fst.add p.snd) (bm.paste bn p.fst p.snd)
    (fun i => h.duo_on p (am i) (dn i))
    ((t.paste w p.fst p.snd).congr (.of_forall fun i =>
      (h.spot_duo p (am i) (dn i)).mono fun _ => Eq.symm))
    (((t'.add w').sub_const _).sub (ch.const_mul _))
    (fun i => le_trans ?_ (h.duo_lower p (am i) (dn i) ha hb x))
  exact sub_le_sub_right (sub_le_sub_right (add_le_add (le i) (le' i)) _) _

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

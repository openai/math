module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Piece
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold
public import OAI.NumberTheory.EllipticRank.Inv.Route.Deficit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

theorem Wallet.Sound.delta_le {w : P.Wallet} (hw : Sound E w)
    {α} (a b : Bundle P.W α) (h : w.Has (a.slots.prod b.slots)) :
    w.delta a b ≤ wr a + wr b + 12 * (we a + we b) := by
  have e : w.q.diff a b ≤ wr (a.prod b) + we (a.prod b) :=
    hw.ent_upper (a.prod b).ctx (by rwa [Bundle.slots_ctx,Bundle.slots_prod]) _
  rw [wr_prod,we_prod] at e
  unfold delta; cash only [e]

namespace Seal
variable (s : Seal W B)

/-- Stock one token: use primitive or zero supply.
For seed with primitive credit, discrepancy with itself small by diagonal absorption.
For volume credit, use free zero-rate supply and crude discrepancy bound. -/
theorem one {t} (h : B.Visible t) :
    ∃ a : Bundle P.W t.shape, a.l.All Port.Native ∧ a.slots.size = 1 ∧
      we a ≤ 1 / (P.s.T : ℝ)^500 ∧
      a.slots.total toll + P.s.L * s.base.w.delta a (s.port t) ≤
        P.credit t + t.shape.vol / (P.s.G : ℝ)^57 + 1 / (P.s.T : ℝ)^300 := by
  have err : we (s.port t) ≤ 1 / (P.s.T : ℝ)^500 :=
    (s.we_port _).trans_le (s.near_base.ready.err h)
  have v := t.shape.vol_nonneg
  rcases credit_cases t with c|⟨k,rfl,c⟩
  · obtain ⟨k,⟨e⟩,r,z⟩ := P.zero t.shape h.good.vol
    let a := (Bundle.single P.W (P.supplier k)).turn e
    have native : a.l.All Port.Native := fun _ => ⟨_,rfl⟩
    have err' : we a ≤ 1 / (P.s.T : ℝ)^500 := by
      rw [we_turn,we_single]; change P.s.dust ≤ _; pay
    refine ⟨a,native,by simp only [a,slot_simp],err',?_⟩
    have free : a.slots.total toll = 0 := by simp only [a,slot_simp]; exact z
    have rate : wr a = 0 := by rw [wr_turn,wr_single]; exact r
    have d := s.base.sound.delta_le a (s.port t)
      (Wallet.Has.swap (.native (s.near_base.ready.port h) native))
    rw [s.wr_port] at d
    pay [c,d,v,free,rate,s.near_base.ready.rate_high h,err,err']
  · refine ⟨s.port (.seed k),fun _ => s.mask.seed_native k,by simp only [port,slot_simp],err,?_⟩
    have cost : (s.port (.seed k)).slots.total toll = P.cost (.key k) := by
      simp only [port,slot_simp]; rfl
    pay [c,cost,v,s.near_base.diag h]

/-- Stock whole cargo against credit, using discrepancy subadditivity. -/
theorem stock (c : P.Cargo) (on : B.On c) (size : c.card ≤ P.s.T^40) :
    ∃ (α : Shape P.g) (a b : Bundle P.W α),
      s.mask.Represents b c ∧ s.base.Free a ∧ we a ≤ 1 / (P.s.T : ℝ)^400 ∧
      s.base.equity 0 a b ≤ s.base.pot + dot P.credit c +
        volume c / (P.s.G : ℝ)^57 + 1 / (P.s.T : ℝ)^200 := by
  obtain ⟨l,rfl⟩ := SlotList.bag_onto c
  choose a native small err cost using
    fun j => s.one (t := l.slot j) (.inl (on _ (l.slot_mem j)))
  let b j := s.port (l.slot j)
  have e : s.mask.Represents (.pi b) l.bag := by
    unfold Mask.Represents
    rw [Bundle.l_pi,SlotList.bag_pi]
    change ∑ j, (b j).l.bag = s.mask.load (∑ j, {l.slot j})
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => s.port_rep _)
  have count : Fintype.card l.I ≤ P.s.T^40 := l.card_bag.symm.trans_le size
  have all : (Bundle.pi a).l.All Port.Native :=
    (SlotList.all_pi ..).mpr native
  have f : s.base.Free (.pi a) := by
    refine ⟨fun j => Or.inl (all j), ?_, (Wallet.Has.native ?_ ?_).swap⟩
    · rw [Bundle.slots_pi,SlotList.size_pi]
      simpa only [small,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using count
    · exact s.base.has
    · exact all

  refine ⟨_,.pi a,.pi b,e,f,?_,?_⟩
  · rw [we_pi]
    exact (sum_bound err).trans (by pay [count])
  · have d := s.base.sound.delta_pi a b
      (f.available s.near_base (s.frame e on size))
    have c := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cost j)
    simp only [Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul] at c
    rw [State.equity,weight,Bundle.slots_pi,SlotList.total_pi,dot_bag,volume,dot_bag]
    conv_rhs => simp only [SlotList.total]
    pay [d,c,count]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

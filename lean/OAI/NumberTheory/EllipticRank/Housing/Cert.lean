module

public import OAI.NumberTheory.EllipticRank.Housing.Block

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Pack
open OAI.NumberTheory.EllipticRank Wind Apex ACT

variable {e : Env} {S : Stock e.d} (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

variable (v : e.Valid)
include v

theorem range (hf : Fits e S) (hh : ∀ d, |h d| ≤ 1) :
    (M.prob h).Range ((1 - e.s^2)*e.delta) ((1 + e.s^2)*e.delta) := by
  rintro ⟨x,d⟩ y ⟨z,d'⟩ ⟨hd,he⟩ p hp q hq hz hu
  change d = d' at hd
  subst d'
  obtain ⟨hl,hr⟩ := M.out_good.gate.range v hf (hh d) he hp hq hz hu
  have hs : e.s^8 ≤ e.s^2 := by housing v
  exact ⟨by cash only [v.delta_pos,hl,hs], by cash only [v.delta_pos,hr,hs]⟩

/-- Group edge here forces common panel and repetition consistency. -/
private theorem cross {a b c : M.K} {i j d r i' u r' j' d'}
    (he : (M.grp h).E (M.gx h a i j d) (M.gy h b r i' u) (M.gz h c r' j' d')) :
    a = c ∧ b = c ∧ d = d' ∧
    ∃ x ∈ (M.A a).X i j, ∃ y ∈ (M.A b).Y r i' u, ∃ z ∈ (M.A c).Z r' j', (M.P c).edge x y z := by
  obtain ⟨x,hx⟩ := (M.valid a).x_nonempty v i j
  obtain ⟨y,hy⟩ := (M.valid b).y_nonempty v r i' u
  obtain ⟨z,hz⟩ := (M.valid c).z_nonempty v r' j'
  rw [← M.gx_eq h _ hx, ← M.gy_eq h hy, ← M.gz_eq h _ hz] at he
  obtain ⟨hd,he⟩ := (M.edge_iff h ..).mp ((Canon.valid _ _ _ _).mpr he)
  rw [M.out_iff_z ((M.valid c).inside_z _ _ hz)] at he
  exact ⟨M.split.x ((M.valid a).inside_x _ _ hx) ((M.good c).x he),
    M.split.y ((M.valid b).inside_y _ _ _ hy) ((M.good c).y he), hd,x,hx,y,hy,z,hz,he⟩

/-- Whole ACT certificate valid, including selection across blocks
(by panel scores on ballast). -/
theorem cert_valid (hf : Fits e S) (hh : ∀ d, |h d| ≤ 1)
    {N : ℝ} (hN : 1 ≤ N) (hcap : Nat.card U * N ≤ e.repeatCap) :
    (M.cert h).Valid N where
  range := M.range h v hf hh
  spec := valid_spec v
  grouping := Canon.valid _
  block k := M.block_valid h v hf hh hN hcap k.1 k.2
  chi := by
    rintro ⟨a,u⟩ ⟨b,u'⟩ ⟨c,t⟩ i j r i' r' j' he
    obtain ⟨rfl,rfl,_⟩ := M.cross h v he
    exact ⟨rfl,rfl⟩
  select := by
    rintro ⟨a,u⟩ ⟨b,u'⟩ ⟨c,t⟩ i j r i' r' j' he p hp q hq hz hs
    obtain ⟨ha,hb,hd,ht⟩ := M.cross h v he
    change a = c at ha
    change b = c at hb
    subst a b
    have hc := M.valid c
    have hx := (M.wide_x h v hp).core v (hc.gx v _)
    have hy := (M.thin h v hq).core v (hc.gy v _)
    have hz' := (M.wide_z h v hz).core v (hc.gz v _)
    obtain ⟨hi,hr,hj,hu'⟩ := hc.select ht _ _ hx hy hz' hs
    have hu : u = t := j.1.prop.symm.trans ((congrArg _ hj).trans j'.1.prop)
    have hu' : u = u' := j.1.prop.symm.trans hu'
    subst t u'
    exact ⟨rfl,rfl,heq_of_eq hi,heq_of_eq hr,heq_of_eq (Prod.ext (Subtype.ext hj) hd)⟩

end Pack
end OAI.NumberTheory.EllipticRank.Housing

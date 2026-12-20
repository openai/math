module

import OAI.NumberTheory.BSD.C03.Strict
public import OAI.NumberTheory.BSD.C04.B.Complete.Tail
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.B.Complete.TailOffsetMass
import OAI.NumberTheory.BSD.C04.B.Complete.TailChain

noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {B D : Box} {a b c w t : ℝ}

@[implicit_reducible] def chain (B : Box) (w : ℝ) : Chain A where
  x := H.obj B w
  u := H.up B w
  refl := H.up_id B w
  trans := H.up_comp B w

structure System where
  lim (B : Box) (w : ℝ) : Chain.Limit (H.chain B w)

theorem exists_system [SharpAPI] [A.ChainComplete] : Nonempty H.System := by
  refine ⟨⟨fun B w => Classical.choice ((H.chain B w).exists_limit ?_ (H.mass_lim B w))⟩⟩
  exact (H.late B w).mono fun _ h _ hk => H.up_bij h hk

namespace System

variable {H} (S : H.System) {p : pr} {n : ℕ}

def slot (B : Box) (w : ℝ) := (S.lim B w).y

def j (B : Box) (w : ℝ) (n : ℕ) : H.obj B w n ⟶ᵦ S.slot B w := (S.lim B w).j n

theorem ext {Y : A.Bundle} {f g : S.slot B w ⟶ᵦ Y}
    (h : ∀ n, f ∘ᵦ S.j B w n = g ∘ᵦ S.j B w n) : f = g :=
  (S.lim B w).ext f g h

def srad (B : Box) (p : pr) (h : a ≤ b) : S.slot B a ⟶ᵦ S.slot B b :=
  (S.lim B a).map (S.lim B b) (H.orad B p h)

def sres (h : D ≤ B) (w : ℝ) : S.slot B w ⟶ᵦ S.slot D w :=
  (S.lim B w).map (S.lim D w) (H.ores h w)

def compare (B : Box) (w : ℝ) : H.U B w ⟶ᵦ S.slot B w :=
  S.j B w 0 ∘ᵦ H.start B w 0

def seval (B : Box) (w : ℝ) : H.T.obj w ⟶ᵦ S.slot B w :=
  S.compare B w ∘ᵦ H.eval B w

theorem j_up (B : Box) (w : ℝ) {k} (h : n ≤ k) :
    S.j B w k ∘ᵦ H.up B w h = S.j B w n :=
  (S.lim B w).compat h

theorem compare_eq (B : Box) (w : ℝ) (n) :
    S.compare B w = S.j B w n ∘ᵦ H.start B w n := by
  rw [compare, ← S.j_up B w (Nat.zero_le n), comp_assoc, up_start]

theorem srad_j (B : Box) (p : pr) (h : a ≤ b) (n) :
    S.srad B p h ∘ᵦ S.j B a n = S.j B b n ∘ᵦ H.orad B p h n :=
  (S.lim B a).map_j (S.lim B b) _ (H.orad_up B p h) n

theorem sres_j (h : D ≤ B) (w) (n) :
    S.sres h w ∘ᵦ S.j B w n = S.j D w n ∘ᵦ H.ores h w n :=
  (S.lim B w).map_j (S.lim D w) _ (H.ores_up h w) n

theorem slot_rank (B : Box) (w) : (S.slot B w).rank = H.rho * B.m := by
  obtain ⟨n,h,hj⟩ := ((H.late B w).and (S.lim B w).bij).exists
  exact (Hom.rk_of_surjective hj.2).symm.trans ((Hom.rk_of_injective hj.1).trans (H.obj_rank h))

def completion : Completion H.T :=
  .mk (fun B => RadDiag.mk (S.slot B) (fun p _ _ h => S.srad B p h)) S.seval S.sres

abbrev diag := S.completion.diag

theorem rlaw : S.diag.RLaw where
  tape_law := H.tail.tape.toRadLaw
  slot_law B := {
    rad_id p w := by
      change S.srad B p (le_refl w) = (S.slot B w).id
      apply S.ext; intro n
      rw [srad_j, orad_id, comp_id, id_comp]
    rad_comp p _ _ _ h k := by
      change S.srad B p k ∘ᵦ S.srad B p h = S.srad B p (h.trans k)
      apply S.ext; intro n
      rw [comp_assoc, srad_j, ← comp_assoc, srad_j, srad_j, comp_assoc, orad_comp]
    rad_comm p q _ _ _ _ h k r s e := by
      change S.srad B q k ∘ᵦ S.srad B p h = S.srad B p s ∘ᵦ S.srad B q r
      apply S.ext; intro n
      rw [comp_assoc, srad_j, ← comp_assoc, srad_j, comp_assoc, H.orad_comm B p q h k r s e,
          ← comp_assoc, ← srad_j, comp_assoc, ← srad_j, comp_assoc]
  }
  res_id B w := by
    change S.sres (le_refl B) w = (S.slot B w).id
    apply S.ext; intro n
    rw [sres_j, ores_id, comp_id, id_comp]
  res_comp h k w := by
    change S.sres h w ∘ᵦ S.sres k w = S.sres (h.trans k) w
    apply S.ext; intro n
    rw [comp_assoc, sres_j, ← comp_assoc, sres_j, sres_j, comp_assoc, ores_comp]
  res_rad {B D} h p a b hab := by
    change S.sres h b ∘ᵦ S.srad B p hab = S.srad D p hab ∘ᵦ S.sres h a
    apply S.ext; intro n
    rw [comp_assoc, srad_j, ← comp_assoc, sres_j, comp_assoc, ores_orad,
        ← comp_assoc, ← srad_j, comp_assoc, ← sres_j, comp_assoc]
  res_eval {B D} h w := by
    change S.sres h w ∘ᵦ S.seval B w = S.seval D w
    unfold seval compare
    rw [← comp_assoc, ← comp_assoc, sres_j, comp_assoc (S.j ..), ores_start,
        ← comp_assoc, comp_assoc (_ ∘ᵦ _), res_eval]
  eval_rad B p a b hab := by
    change S.seval B b ∘ᵦ H.T.rad p hab = S.srad B p hab ∘ᵦ S.seval B a
    symm
    unfold seval compare
    rw [← comp_assoc, ← comp_assoc, srad_j, comp_assoc (S.j ..), orad_start,
        ← comp_assoc, comp_assoc (_ ∘ᵦ _), rad_eval, ← comp_assoc]

variable [SharpAPI]

theorem mass (B : Box) (w) : (S.slot B w).mass = H.target B w :=
  tendsto_nhds_unique (S.lim B w).tendsto (H.mass_lim B w)

theorem bound : S.diag.DegreeBound H.C :=
  fun B w => (S.mass B w).trans_le (H.target_bound B w)

/-- At every good prime, offsets large enough already compare isomorphically. -/
theorem j_red (h : H.high B ≤ w + n) (hp : B.h * logp p ≤ w + n) (t) :
    Bijective (H.r p t (S.j B w n)) := by
  apply bij_of_inj _ (by rw [vol_R, vol_R, H.obj_rank h, S.slot_rank])
  rw [← H.drop_zero]
  apply le_antisymm _ (H.drop_nonneg ..)
  have lim : Tendsto (fun m => (S.slot B w).mass - (H.obj B w m).mass) atTop (𝓝 0) := by
    have lim₀ : Tendsto (fun m => (H.obj B w m).mass) atTop (𝓝 (S.slot B w).mass) :=
      (S.lim B w).tendsto
    simpa only [sub_self] using lim₀.const_sub (S.slot B w).mass
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop n, (S.lim B w).bij] with m hm bij
  rw [← S.j_up B w hm]
  refine (H.drop_comp ..).trans ?_
  rw [(H.drop_zero ..).mpr (H.up_red h hp hm t).1, zero_add]
  exact (S.j B w m).drop_le _ bij _

theorem compare_red (hp : B.h * logp p ≤ w) (t) :
    Bijective (H.r p t (S.compare B w)) := by
  obtain ⟨n, h⟩ := (H.late B w).exists
  rw [S.compare_eq B w n, H.r_comp]
  exact (S.j_red h (hp.trans (add_nat ..)) t).comp (H.start_red hp h t)

/-- Generic isogenies (can be seen locally at another prime). -/
theorem srad_bij (B : Box) (p : pr) (hab : a ≤ b) :
    Bijective (S.srad B p hab).fiber := by
  obtain ⟨q,hqp⟩ := H.V.exists_ne p
  obtain ⟨i,hi⟩ := H.exists_side q
  obtain ⟨n,h,hq⟩ := ((H.late B a).and
    ((tendsto_width a).eventually (eventually_ge_atTop (B.h * logp q)))).exists
  have le := shift hab n
  apply H.bij_fiber q
  apply (bij_sq (H.r_sq q 1 (S.srad_j B p hab n).symm) (S.j_red h hq 1)
      (S.j_red (h.trans le) (hq.trans le) 1)).mp
  exact (bij_sq (H.r_sq q 1 (H.π_orad B p hab n i)) (H.π_red hi h hq 1)
    (H.π_red hi (h.trans le) (hq.trans le) 1)).mpr (H.other hqp.symm hq le 1)

theorem drop_srad (hab : a ≤ b)
    (h : H.high B ≤ a + n) (hp : B.h * logp p ≤ a + n) (t) :
    (S.srad B p hab).drop (H.v p) t = (H.rad B p (shift hab n)).drop (H.v p) t := by
  obtain ⟨i,hi⟩ := H.exists_side p
  have le := shift hab n
  refine (H.drop_sq p t (S.srad_j B p hab n).symm (S.j_red h hp t)
      (S.j_red (h.trans le) (hp.trans le) t)).symm.trans ?_
  exact H.drop_sq p t (H.π_orad B p hab n i) (H.π_red hi h hp t)
    (H.π_red hi (h.trans le) (hp.trans le) t)

theorem sharp (B : Box) (p : pr) (hab : a ≤ b) : (S.srad B p hab).Sharp (H.v p) := by
  have hb := S.srad_bij B p hab
  refine ⟨hb, ?_⟩
  obtain ⟨n,h,hp⟩ := ((H.late B a).and
    ((tendsto_width a).eventually (eventually_ge_atTop (B.h * logp p)))).exists
  have lim := (H.tendsto_loss h p (shift hab n)).congr (fun t => (S.drop_srad hab h hp t).symm)
  refine lim.trans_eq (congrArg nhds ?_)
  apply le_antisymm (le_of_tendsto lim (Eventually.of_forall ((S.srad B p hab).drop_le _ hb)))
  rw [mass, mass, H.target_sub]
  simpa using H.lower_loss hp h (shift hab n)

theorem lower (B : Box) (p : pr) (hab : a ≤ b) :
    (S.srad B p hab).red (H.v p) (B.depthLo p (b-a)) = 0 := by
  obtain ⟨n,h,hp⟩ := ((H.late B a).and
    ((tendsto_width a).eventually (eventually_ge_atTop (B.h * logp p)))).exists
  have ha := (H.high_m B).trans h
  rw [show b-a = (b+n) - (a+n) by ring, ← H.r_zero, ← Hom.rk_eq_zero,
      Hom.rk_eq_sub, ← H.drop_len, S.drop_srad hab h hp,
      H.drop_red_zero _ _ _ (H.lower B p (B.m_pos.trans_le ha) (shift hab n)),
      vol_R, slot_rank, H.rank_U ha, sub_self]

omit [SharpAPI] in
private theorem joint_transport {C : Stage} {ι : Type} [Finite ι]
    {X : C.Obj} {Y Z : ι → C.Obj} {f : ∀ i, X ⟶ₒ Y i} {g : ∀ i, X ⟶ₒ Z i}
    (hf : Bijective (Hom.pi f)) (c : ∀ i, Y i ⟶ₒ Z i) (hc : ∀ i, Bijective (c i))
    (e : ∀ i, g i = (c i).comp (f i)) : Bijective (Hom.pi g) := by
  have eq : Hom.pi g = (Hom.piMap c).comp (Hom.pi f) :=
    Hom.ext fun x => funext fun i => DFunLike.congr_fun (e i) x
  rw [eq]
  have h : Bijective (Hom.piMap c) := by
    constructor
    · intro x y h
      exact funext fun i => (hc i).1 (congrFun h i)
    · intro y
      choose x hx using fun i => (hc i).2 (y i)
      exact ⟨x,funext hx⟩
  exact h.comp hf

theorem period (p : pr) {s : Finset Band} {x h : ℝ}
    (hs : Band.Parts s x (x + logp p)) (hh : 0 < h) (t) :
    Bijective (Hom.pi fun i : s => H.r p t (S.seval ⟨i,h,hh⟩ (h * logp p))) :=
  joint_transport (H.period p hs hh t)
    (fun i : s => H.r p t (S.compare ⟨i,h,hh⟩ (h * logp p)))
    (fun _ => S.compare_red le_rfl t) (fun _ => H.r_comp ..)

theorem eval_red_ker (hp : B.h * logp p ≤ w) (t) :
    ((S.seval B w).red (H.v p) t).ker = (H.v p).spec t (H.T.obj w) (H.K B w) := by
  rw [← H.eval_ker_red ((crit B p).trans hp), seval, red_comp, Hom.ker_comp,
      Hom.ker_eq_bot.mpr (show Injective ((S.compare B w).red (H.v p) t) from
        (S.compare_red hp t).1), Hom.comap_bot]

theorem crossing (h : CrossSpec p t B D) :
    ∀ᶠ w in atTop, ((S.seval B w).red (H.v p) t).ker ≤ ((S.seval D w).red (H.v p) t).ker := by
  rcases le_or_gt t 0 with ht|ht
  · exact Eventually.of_forall fun w _ _ =>
      Hom.mem_ker.mpr (((H.v p).subsingleton_red ht (S.slot D w).obj).elim _ _)
  filter_upwards [eventually_ge_atTop (B.h * logp p), eventually_ge_atTop (D.h * logp p),
    H.tail.cross p ht h] with w hb hd hc
  rw [S.eval_red_ker hb, S.eval_red_ker hd]
  exact hc

theorem pre : S.diag.Pre H.V where
  toRLaw := S.rlaw
  tape_ok := H.tail.tape
  slot_rank := S.slot_rank
  sharp B p _ _ hab := S.sharp B p hab
  lower B p _ _ hab := S.lower B p hab
  degree_bound := ⟨_, S.bound⟩
  period p _ _ hs _ hh t := S.period p hs hh t
  crossing _ _ _ _ h := S.crossing h

variable [SlotAPI]

/-- Maximal rank identifies the kernel even at width `B.m`. -/
theorem eval_ker (hw : B.m ≤ w) : (S.seval B w).fiber.ker = H.K B w := by
  have hf : Surjective (S.seval B w).fiber := S.pre.eval_fiber_surjective hw
  rw [seval, Bundle.Hom.comp_fiber] at hf
  have hc : Surjective (S.compare B w).fiber :=
    Surjective.of_comp (g := (H.eval B w).fiber) hf
  have hr : (H.U B w).rank = (S.slot B w).rank := by rw [slot_rank, H.rank_U hw]
  rw [seval, Bundle.Hom.comp_fiber, Hom.ker_comp, Hom.ker_eq_bot.mpr (bij_of_surj hc hr).1,
      Hom.comap_bot, H.eval_ker hw]

theorem full : S.diag.Full H.V where
  toPre := S.pre
  fullness B := by
    have lim := (H.tendsto_corrected B).const_sub (H.intercept B)
    rw [sub_self] at lim
    apply lim.congr'
    filter_upwards [eventually_ge_atTop B.m] with w hw
    change H.intercept B - H.corrected B w = (S.slot B w).mass + A.dlen (S.seval B w).obj.ker
    rw [mass, ← Bundle.Hom.price_ker, S.eval_ker hw]
    have h := H.mass_adjust B w
    rw [H.mass_U hw] at h
    linarith only [h]

end System
end OAI.NumberTheory.BSD.C04.TailData

namespace OAI.NumberTheory.BSD.C04

public theorem CompletionAPI.fill [SharpAPI] [SlotAPI] : CompletionAPI := by
  constructor
  intro A _ _ pr V C T K h
  obtain ⟨p⟩ := V.exists_prime
  obtain ⟨q,hq⟩ := V.exists_ne p
  let H : TailData A pr := ⟨V,C,T,K,h,p,q,hq.symm⟩
  obtain ⟨S⟩ := H.exists_system
  exact ⟨S.completion, S.full, S.bound, fun _ _ hw => S.eval_ker hw⟩

end OAI.NumberTheory.BSD.C04

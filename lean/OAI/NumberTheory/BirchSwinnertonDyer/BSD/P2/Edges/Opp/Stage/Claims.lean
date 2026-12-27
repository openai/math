module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Needle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Dup

/-!
# Prescriptions on a seam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp.Stage
open SharedCat

variable {O : H.Arith} {S : Stage O}

/-- One axis of a prescription: widths after the radix drop,
limiting slot profile (profiles used are obtained by scaling by
a sequence of scalars tending to one). -/
structure Claim (S : Stage O) (a : ℝ) where
  x : ℕ → ℝ
  width : ℝ
  lim : Tendsto x atTop (𝓝 width)
  hx n : x n ≤ a
  f : Profile
  phase : f.Phase S.F

structure Modulator where
  r : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ r n
  lim : Tendsto r atTop (𝓝 1)

def unit : Modulator := ⟨fun _ => 1,fun _ => zero_le_one,tendsto_const_nhds⟩

namespace Claim
variable {a : ℝ} (U : S.Claim a) (r : Modulator)

def call : Series (S.T a) :=
  fun n => pre (S.rad (U.hx n)) (S.slot (U.x n) (r.r n • U.f))

def y (n : ℕ) := U.x n - (r.r n • U.f).mu

def room := U.width - U.f.mu

def Active (m : ℕ → ℝ) := ∀ᶠ n in atTop, m n ≤ U.y r n

lemma ylim : Tendsto (U.y r) atTop (𝓝 U.room) := by
  unfold y room
  simpa using U.lim.sub (r.lim.mul_const U.f.mu)

lemma active {m : ℕ → ℝ} (small : Tendsto m atTop (𝓝 0)) (h : 0 < U.room) :
    U.Active r m := (small.eventually_lt (U.ylim r) h).mono fun _ i => i.le

def fixed {a b : ℝ} (h : b ≤ a) {p : Profile} (hp : p.Phase S.F) : S.Claim a :=
  ⟨_,b,tendsto_const_nhds,fun _ => h,p,hp⟩

end Claim

/-- Residual rank bound for a pair with matching limiting data. -/
def Compares (S : Stage O) :=
  ∀ {z : TimeAxis} (N : S.Needle z) {a b : ℝ}, 0 < a → 0 < b →
    ∀ r (U U' : S.Claim a) (V V' : S.Claim b),
      U.Active r (fun n => z.R*N.m n) → V.Active r N.m →
      U'.Active r (fun n => z.R*N.m n) → V'.Active r N.m →
      combine z U.f V.f = combine z U'.f V'.f →
      U.room + z.R*V.room = U'.room + z.R*V'.room →
      ∀ t > U.room + z.R*V.room, ∀ᶠ n in atTop,
        dirDist (N.D a b n)
          ((U.call r n ⊞ₑ V.call r n) ⊓ (U'.call r n ⊞ₑ V'.call r n)) / N.m n ≤ t

class Local (S : Stage O) : Prop extends S.Short where
  compares : S.Compares
  focus (N : S.Needle 1) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n => H.deviation (layer ⊥ (S.slot w (N.pulse n))) w / N.m n) atTop (𝓝 0)

namespace Needle
variable [S.Laws] [S.Local] [Gigs O]
variable {z : TimeAxis} (N : S.Needle z)
variable {a b : ℝ} {r : Modulator}

lemma cap_claim {U : S.Claim a} {V : S.Claim b}
    (i : U.Active r (fun n => z.R*N.m n)) (j : V.Active r N.m) :
    cod ((N.frame a b).cap (U.call r) (V.call r)) = U.room + z.R*V.room := by
  apply ((N.frame a b).cap_cod ..).eq
  apply Tendsto.mono_left _ ultra_le
  refine (N.D_vary (U.ylim r) (V.ylim r) (i.and j)).congr fun n => ?_
  congr 1
  beta_reduce
  have f := U.phase.smul (r.nonneg n)
  have g := V.phase.smul (r.nonneg n)
  unfold frame Claim.y
  simp only [Claim.call,D]
  rw [dirDist_cod, S.delete_rad _ _ (N.phase n) f.basic g.basic,
    cod_plus,cod_pre,cod_pre,S.cod_slot _ f.nonneg,S.cod_slot _ g.nonneg]
  simp [cod]

lemma comparison (ha : 0 < a) (hb : 0 < b) {U U' : S.Claim a} {V V' : S.Claim b}
    (i : U.Active r (fun n => z.R*N.m n)) (j : V.Active r N.m)
    (i' : U'.Active r (fun n => z.R*N.m n)) (j' : V'.Active r N.m)
    (p : combine z U.f V.f = combine z U'.f V'.f)
    (e : U.room + z.R*V.room = U'.room + z.R*V'.room) :
    (N.frame a b).cap (U.call r) (V.call r) = (N.frame a b).cap (U'.call r) (V'.call r) := by
  let F := N.frame a b
  have c : cod (F.cap (U.call r) (V.call r) ⊓ F.cap (U'.call r) (V'.call r)) ≤
      U.room + z.R*V.room := by
    rw [Frame.cap,Frame.cap,← res_inf]
    exact le_of_forall_gt_imp_ge_of_dense fun t ht =>
      le_of_tendsto (F.cod_res _) (ultra_le
        (Local.compares N ha hb _ _ _ _ _ i j i' j' p e t ht))
  exact (cod_eq_of_le inf_le_left (c.trans (N.cap_claim i j).ge)).symm.trans
    (cod_eq_of_le inf_le_right (c.trans (e.le.trans (N.cap_claim i' j').ge)))

section Total
omit [Gigs O]

lemma onto (h : a ≤ b) (c : ℝ) :
    Onto (N.frame b c) (N.frame a c) (across (S.rad h) _) :=
  fun n => by simpa [frame,D] using S.pre_tri h (le_refl c) (N.phase n)

section
omit [S.Laws] [S.Local]

/-- Drop to width m. -/
def radix (ha : 0 < a) : S.Claim a where
  x n := min (N.m n) a
  width := 0
  lim := by simpa [ha.le] using N.small.min (tendsto_const_nhds (x := a))
  hx _ := min_le_right ..
  f := 0
  phase := .zero

def k (a : ℝ) : Series (S.T a) :=
  fun n => pre (S.rad (min_le_right (N.m n) a)) ⊥

lemma free_k (a : ℝ) (n) : Free (N.k a n) := free_bot.pre _

lemma active_radix (ha : 0 < a) (r) : (N.radix ha).Active r N.m := by
  filter_upwards [N.small.eventually (ge_mem_nhds ha)] with n hn
  simpa [Claim.y,radix]

lemma cheap_k (a : ℝ) : Cheap N.m (N.k a) := by
  refine ⟨fun n => (N.free_k ..).rat, ?_⟩
  simp [Scale.Goes,(N.free_k ..).cost_zero]

end
omit [S.Local]

lemma cod_k (ha : 0 < a) : ∀ᶠ n in atTop, cod (N.k a n) = N.m n := by
  filter_upwards [N.small.eventually (ge_mem_nhds ha)] with n hn
  rw [k,cod_pre,cod_bot,S.dim_T,min_eq_left hn,posPart_of_nonneg (N.m.pos n).le]

lemma k_unit (ha : 0 < a) : N.m.Goes (fun n => cod (N.k a n)) 1 :=
  tendsto_const_nhds.congr' (ultra_le ((N.cod_k ha).mono fun n h =>
    ((div_eq_one_iff_eq (N.m.pos n).ne').mpr h).symm))

lemma radix_call (ha : 0 < a) (r) : (N.radix ha).call r = N.k a := by
  funext; simp [Claim.call,radix,k]

end Total

lemma left_fill (ha : 0 < a) (hb : 0 < b) : (N.frame a b).LFill (N.k b) where
  scale := N.k_unit hb
  fill := by
    have u := Claim.active (Claim.fixed (le_refl a) (Profile.Phase.zero (F := S.F))) unit N.qm
      (by simpa [Claim.room,Claim.fixed])
    have c := N.cap_claim u (N.active_radix hb unit)
    rw [N.radix_call] at c
    unfold Claim.call at c
    simpa [Frame.Lc,Claim.room,Claim.fixed,radix,ha.le] using c

lemma twin_slot (N : S.Needle 1) (ha : 0 < a) {p : Profile} (hp : p.Phase S.F) :
    (N.frame a a).Compatible (N.k a) (S.slot a p) := by
  rcases le_or_gt a p.mu with j|j
  · rw [(S.slot_top hp.nonneg).mpr j]
    simp [Frame.Compatible,Frame.Rc,Frame.cap,res_top]
  have u := Claim.active (Claim.fixed (le_refl a) hp) unit N.small
    (show 0 < a-p.mu from sub_pos.mpr j)
  have v := N.active_radix ha unit
  have c := N.comparison ha ha (U := _) (U' := _) (by simpa using u)
    v (by simpa using v) u (by simp [radix,Claim.fixed]) (by simp [add_comm])
  rw [N.radix_call] at c
  unfold Claim.call at c
  simpa [Frame.Compatible,Frame.Rc,Frame.Lc,Claim.fixed,unit] using c

lemma twin (N : S.Needle 1) (ha : 0 < a) : (N.frame a a).Twin (N.k a) :=
  ⟨N.left_fill ha ha,N.cheap_k _,by simpa using N.twin_slot ha .zero⟩

private lemma replace (a : ℝ) (hb : 0 < b) {p : Profile} (hp : 0 ≤ p) (r : Modulator) :
    (N.frame a b).Lc (N.k b) (S.slot a p) =
      (N.frame a b).cap (fun n => S.slot a (r.r n • p)) (N.k b) := by
  have l : N.m.Goes (fun n => |r.r n • p - p|.mu * cod (N.k b n)) 0 := by
    refine Tendsto.mono_left ?_ ultra_le
    have lim := (r.lim.sub_const 1).abs.mul_const p.mu
    rw [sub_self,abs_zero,zero_mul] at lim
    refine lim.congr' ?_
    filter_upwards [N.cod_k hb] with n h
    have e : |r.r n • p - p| = |r.r n - 1| • p := by
      ext z; rw [Profile.abs_apply,Profile.sub_apply,Profile.smul_apply,Profile.smul_apply,
        ← sub_one_mul,abs_mul,abs_of_nonneg (show 0 ≤ p z from hp z)]
    rw [e,h,mul_div_cancel_right₀ _ (N.m.pos n).ne',Profile.mu_smul]
  rw [Frame.Lc]
  refine le_antisymm ?_ ?_ <;>
    refine dirDist_nonpos.mp ((Frame.cap_dr ..).le l (Eventually.of_forall fun n => ?_)) <;>
    refine (dirDist_mono_left inf_le_right _).trans ?_ <;>
    rw [dirDist_plus_left] <;>
    refine mul_le_mul_of_nonneg_right ((dirDist_le_dist ..).trans ?_) (cod_nonneg _)
  · rw [dist_comm]
    exact S.dist_slot _ (smul_nonneg (r.nonneg _) hp) hp
  · exact S.dist_slot _ (smul_nonneg (r.nonneg _) hp) hp

end Needle

/-- Duplication widths. -/
structure Spread (z : TimeAxis) (w a b : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  total : w = a + z.R*b

variable {z : TimeAxis} {w a b : ℝ}

lemma Spread.le (h : Spread z w a b) : a ≤ w := h.total.symm ▸
  le_add_of_nonneg_right (mul_pos z.R_pos h.right).le

lemma Spread.pos (h : Spread z w a b) : 0 < w := h.left.trans_le h.le

namespace Needle
variable [S.Laws] [S.Local] [Gigs O]
variable (N : S.Needle z) (h : Spread z w a b) {f g : Profile}

private lemma compare_span (hf : f.Phase S.F) (hg : g.Phase S.F)
    (r : Modulator) (ha : f.mu < a) (hb : g.mu ≤ b)
    (act : ∀ᶠ n in atTop, N.m n ≤ b - (r.r n • g).mu) :
    (N.frame w b).Lc (N.k b) (S.slot w (combine z f g)) =
      (N.frame w b).cap (fun n => pre (S.rad h.le) (S.slot a (r.r n • f)))
        (fun n => S.slot b (r.r n • g)) := by
  have p := phase_combine z hf hg
  have u := Claim.active (Claim.fixed (le_refl w) p) r N.qm (by
    change 0 < w - (combine z f g).mu
    rw [mu_combine,h.total]
    exact sub_pos.mpr (add_lt_add_of_lt_of_le ha
      (mul_le_mul_of_nonneg_left hb z.R_pos.le)))
  have v := N.active_radix h.right r
  have u' := Claim.active (Claim.fixed h.le hf) r N.qm (sub_pos.mpr ha)
  have e := N.comparison h.pos h.right u v u' (V' := Claim.fixed (le_refl b) hg)
    act (by simp [Claim.fixed,radix]) (by
      simp [Claim.fixed,radix,Claim.room]
      rw [h.total]
      ring)
  rw [radix_call] at e
  unfold Claim.call at e
  rw [N.replace w h.right p.nonneg r]
  simpa [Claim.fixed] using e

lemma dup : Dup (N.frame w b) (N.frame a b) (N.k b) (S.rad h.le) where
  fill := N.left_fill h.pos h.right
  cheap := N.cheap_k _
  onto := N.onto _ _
  kernel := by
    simpa [Frame.Lc] using N.compare_span h .zero .zero unit (by simpa using h.left)
      (by simpa using h.right.le)
      (by simpa using N.small.eventually (ge_mem_nhds h.right))

lemma chart_scaled (hf : f.Phase S.F) (hg : g.Phase S.F)
    (r : Modulator) (ha : f.mu < a) (hb : g.mu ≤ b)
    (act : ∀ᶠ n in atTop, N.m n ≤ b - (r.r n • g).mu) :
    (N.dup h).chart (S.slot w (combine z f g)) =
      (N.frame a b).cap (fun n => S.slot a (r.r n • f)) (fun n => S.slot b (r.r n • g)) :=
  ((N.dup h).eq_cap ..).mpr (N.compare_span h hf hg r ha hb act)

lemma chart_slot (hf : f.Phase S.F) (hg : g.Phase S.F)
    (ha : f.mu < a) (hb : g.mu < b) :
    (N.dup h).chart (S.slot w (combine z f g)) =
      (N.frame a b).cap (fun _ => S.slot a f) (fun _ => S.slot b g) := by
  simpa [unit] using N.chart_scaled h hf hg unit ha hb.le
    (by simpa [unit] using N.small.eventually (ge_mem_nhds (sub_pos.mpr hb)))

lemma chart_left (hf : f.Phase S.F) :
    (N.dup h).chart (S.slot w f) ≤ (N.frame a b).cap (fun _ => S.slot a f) (fun _ => ⊥) := by
  rcases le_or_gt a f.mu with e|e
  · simp [(S.slot_top hf.nonneg).mpr e,Frame.cap,res_top]
  · exact le_of_eq (by simpa using N.chart_slot h hf .zero e (by simpa using h.right))

lemma chart_right (N : S.Needle 1) (h : Spread 1 w a b) (hg : g.Phase S.F) :
    (N.dup h).chart (S.slot w g) ≤ (N.frame a b).cap (fun _ => ⊥) (fun _ => S.slot b g) := by
  rcases le_or_gt b g.mu with e|e
  · simp [(S.slot_top hg.nonneg).mpr e,Frame.cap,res_top]
  · exact le_of_eq (by simpa using N.chart_slot h .zero hg (by simpa using h.left) e)

end Needle
end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer

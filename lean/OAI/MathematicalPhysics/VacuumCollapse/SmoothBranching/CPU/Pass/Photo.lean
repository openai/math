module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Actual propagation on the aperture

We now finish the photo contract. Exposure on a day provides
a clean comparison roll, and each actual slot has leading symbol
near a **fade** of the clean leading symbol at slot center.
This is sufficient to hold all the products, allowing the
general reel estimates to apply.

To get the sharp prediction at a mark we have to turn off the frost
of trivial masks and aperture factors at the ends, and match the clean
recipe with a reader.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY
open Cal Stab Code Geo

lemma strand_clip {r : ℕ → ℝ} (h : ∀ i, |r i| ≤ 1)
    (w : ℕ → Proc) (s t : ℕ) :
    ‖strand s t (fun i => r i • w i)‖ ≤ ‖strand s t w‖ := by
  have p : ∃ c : ℝ, |c| ≤ 1 ∧ strand s t (fun i => r i • w i) = c • strand s t w := by
    induction t with
    | zero => exact ⟨1,abs_one.le,(one_smul _ _).symm⟩
    | succ t ih =>
      obtain ⟨c,b,e⟩ := ih
      rw [strand,strand]
      split
      · refine ⟨r t*c,(abs_mul ..).le.trans ((mul_le_of_le_one_left (abs_nonneg _) (h _)).trans b),?_⟩
        rw [e,smul_mul_assoc,mul_smul_comm,mul_smul]
      · exact ⟨1,abs_one.le,(one_smul _ _).symm⟩
  obtain ⟨c,b,e⟩ := p
  rw [e,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) b

lemma Held.clip [Scale] {n : Hy ℕ} {w w' : Hy (ℕ → Proc)} {X : Hy ℝ}
    (h : Held n w) (hn : ↑(n+1 : ℕ) ≲[sub] 1) (hX : X ≺[sub] 1)
    (hd : ∀ i : Hy ℕ, Ev (i ≤ n) →
      ∃ r : Hy ℝ, Ev (|r| ≤ 1) ∧ ‖w' i - r • w i‖ ≲[sub] X) :
    Held n w' := by
  have p (x y : Proc) : ∃ r : ℝ, |r| ≤ 1 ∧ ∀ s : ℝ, |s| ≤ 1 →
      ‖x - r • y‖ ≤ ‖x - s • y‖ := by
    obtain ⟨r,b,t⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
      (show Continuous (fun r : ℝ => ‖x - r • y‖) by fun_prop).continuousOn
    exact ⟨r,abs_le.mpr b, fun _ a => t (abs_le.mp a)⟩
  choose m b t using p
  have a : Held n (fun i => m (w' i) (w i) • w i) :=
    fun _ _ e => Budget.Bound.norm_of_le (.of_forall (strand_clip (fun _ => b ..) ..)) (h _ _ e)
  apply a.transfer hn hX
  intro i e
  obtain ⟨s,b,g⟩ := hd i e
  exact Budget.Bound.norm_of_le (b.mono fun b => t _ _ _ b) g

lemma cost_clip [Scale] {r : Hy ℝ} (b : Ev (|r| ≤ 1)) : Cost 0 r :=
  .of_real_one (by ugrow [b])

lemma PassPlan.ray [Built] [UIdx] (P : PassPlan) {n : ℕ} (S : Scan) (m : Masks)
    (C : W → Y n) (z : W) :
    (P.roll S m C).reel.ray z = 0 := by
  funext i x
  change (P.roll S m C).slot z 0 i x = 0
  simp [Roll.slot]

section
variable [Device] [Built] [Bench] [Scope] [Stock] [Clock] [Annual] [Gait] [Graphite]
variable [Scale] {P : Hy PassPlan} {S : Hy Scan} {n : Hy ℕ} {z : Hy W} {i : Hy ℕ}
local notation "D" => P.day S n
local notation "N" => S.negative n
local notation "N₀" => Day.film D n
variable [Cal.Program] [Master]
variable {C : Family (W → Y n)} {a η R : Hy ℝ} {m : Hy Masks} {x : Hy Patch}
local notation "F" => P.roll S m C
variable [Drum] [SketchAPI] [Fact Scale.Ok] [Tempo] [BuiltOK] [ClockOK] [Soundstage]
  [CartoonCloseAPI]

namespace Take
variable (h : Take P S C η z) (g : AllowsAt 0 S.C m S.G)
include h g

lemma frost (e : Ev (i ≤ n)) :
    ∃ r : Hy ℝ, Ev (|r| ≤ 1) ∧
      Cost (0.9*P.e) ((F).leading z (F).cast i - r • (D).seeds n z i) := by
  let E : Family (Roll n) := (D).white n
  have s := h.sync g .zero
  let a : Hy Proc := Ch.lead (lc 0) ((F).pulse i) ((F).atMix z i)
  have gap : Cost (0.9*P.e) ((F).lit z i • a - (D).seeds n z i) := by
    have k : Match (3*A) a (E.pick z (D).main i) :=
      (s.l.ready e).near_lead (s.r.ready e) s.rate h.toExposed.airs.art_near
        (h.scene.story.art _) (s.mix e) (s.pulse i)
    exact ((((s.lit e).smul k).congr (.of_forall rfl) (.of_forall ((D).lit ..))).mono
      (by upar [h.hi])).cost
  obtain ⟨r,b,v⟩ := (h.render e (s.l.ready e).asking ((F).pulse i)).tinted.value
  have q : Cost (0.9*P.e) ((F).pick z (F).cast i - r • a) := v
  have p : Ev (|r| ≤ 1) := b.mono (fun b => by simpa [abs_of_nonneg b.1] using b.2)
  have f := s.l.frost_le (s.l.atP e)
  refine ⟨_,filter_all _ => (abs_mul ..).le.trans ((mul_le_of_le_one_left (abs_nonneg _) ¡f).trans ¡p),
    ((cost_clip f).smul_left (((s.lit e).one.smul_left q).add
      ((cost_clip p).smul_left gap))).of_eq (.of_forall ?_)⟩
  intro
  rw [Roll.lit_eq,mul_smul,smul_sub _ _ (_ • a),smul_comm _ r a,
    smul_sub r,sub_add_sub_cancel,smul_sub]

variable [AngleAPI]

lemma balance : Reel.Balanced (F).reel z :=
  (h.stock g).lens.balanced
    ((h.sync g .zero).register.aura_bound (h.scene.balance .zero))
    (h.scene.held.clip h.scene.length
      (scaleOk.strict_rpow (h.band.std.map (0.9 * ·)) (by upar [h.band.epos]))
      (fun _ e => h.frost g e))

lemma seed_limit (e : Ev (i ≤ n)) :
    ‖(F).leading z (F).cast i‖ ≲[yc] 1 := by
  obtain ⟨r,p,q⟩ := h.frost g e
  have u := q.bound.trans_strict
    (scaleOk.strict_rpow (h.band.std.map _) (by upar [h.band.epos]))
  have m' : ‖(F).leading z (F).cast i - r • (D).seeds n z i‖ ≺[yc] 1 := by ugrow [u,level_le_sub]
  refine Budget.Bound.norm_of_le (.of_forall (norm_le_norm_sub_add ..)) (m'.bound.add ?_)
  simp only [norm_smul]
  exact Budget.Bound.mul_left (by ugrow [p]) (h.scene.seed_lim e)

lemma setup : Reel.SetUp (F).reel z :=
  (h.stock g).lens.setUp trivial (.of_forall (P.ray ..)) (h.balance g)
    (fun _ e => h.seed_limit g e)

end Take

namespace Screen
variable (s : Screen P S C a η R)
include s

omit [SketchAPI] [Fact Scale.Ok] [Tempo] [BuiltOK] [ClockOK] [Soundstage] [CartoonCloseAPI] in
lemma light (t : Negative.Here a z) : Day.Light P.o D n z :=
  fun w e => (s.view t w e.mic).scene

variable (g : AllowsAt 0 S.C m S.G)
include g

omit [CartoonCloseAPI] in
lemma loupe (t : Negative.Here a z) : Roll.Loupe True F z :=
  fun w e => ((s.view t w e.mic).stock g).lens

variable [AngleAPI]

lemma clear (t : Negative.Here a z) : Reel.Clear (F).reel z :=
  (s.loupe g t).clear trivial ((s.take t).balance g)

lemma negativePrint [MasterSym] {L : Hy (W → ℝ)} (l : Shutter a L) :
    ∃ B, NegativePrint S C m L B ∧ Reel.Fade (F).reel L B := by
  apply s.mark.toExposed.transfer s.wall.window s.wall.len l
  intro z hz
  obtain ⟨p,q,v⟩ := l.patch_point z hz
  have t : Negative.Here a z :=
    ⟨filter_all _ => (¡p).trans (half_le_self (¡s.pos).le),q,v⟩
  exact ⟨s.clear g t,(s.take t).setup g⟩

end Screen
end

/-! ## Unmasking at a mark -/

open Bichar

lemma sightGap_shift [Scale] [Fact Scale.Ok] {f : Hy Face} {p q : Hy Phase}
    (x : Lim ‖p.1‖) (k : ‖p.2‖ ≐[yc] 1) (s : Speck p q) (a : sightGap f p ≺[yc] 1) :
    sightGap f q ≺[yc] 1 := by
  have w : Warm (· ≠ 0) p.2 := by
    obtain ⟨z,t,_,e⟩ := Warm.of_lim k.1
    have l : ‖p.2 - z‖ ≺[yc] 1 := by simpa only [← dist_eq_norm] using e
    have m : ‖z‖ ≐[yc] ‖p.2‖ := .norm_of_close (l.norm_gap_symm.trans_bound k.2)
    exact ⟨z,t,(k.2.trans m.2 |>.nz (.of_forall one_ne_zero)).mono (by simp),e⟩
  have n : Speck (normed p) (normed q) :=
    s.smaller (s.lip fun z t =>
      (Silk.smooth (d:=False) (((Warm.of_lim x).prodMk w).perturb t.mic.tiny) (.const _)
        (.of_forall (fun _ h => cd_normed h.2))).sharp)
  exact n.mic.tiny.norm_gap_trans a

section
variable {n : ℕ}

def Roll.inbound (F : Roll n) (z : W) (i : ℕ) (x : Patch) : Phase :=
  (Side.y F.N.S (F.track i (z,x)), x.k)

def Roll.outbound (F : Roll n) (z : W) (i : ℕ) (x : Patch) : Phase :=
  (F.ahead i (z,x), Side.p F.N.S (F.track i (z,x)))
end

lemma Speck.of_eq [Scale] {X : Type} [NormedAddCommGroup X] {x y : Hy X} (m : Ev (x = y)) :
    Speck x y := by
  unfold Speck
  ugrow [show Ev (‖y - x‖ = 0) from m.mono fun q => by simp [q]]

namespace Roll.Rig
variable [Scale] [Gait] [Fact Scale.Ok] {n : Hy ℕ} {F : Family (Roll n)}
    {z : Hy W} {o : Hy ℝ} {x : Hy Patch} (h : Rig True o F z)
include h

lemma inbound {i : Hy ℕ} (e : Ev (i ≤ n)) (s : Speck (F.p z i) x) :
    Speck ((F.N.x z (F.center z) i, (F.center z).k i) : Hy Phase) (F.inbound z i x) := by
  have m : Ev (F.inbound z i (F.p z i) =
      (F.N.x z (F.center z) i,(F.center z).k i)) := by
    filter_upwards [e,h.contact.pred] with _ e q
    rw [Roll.inbound,Roll.track,Roll.p,Negative.mix_focus _ _ _ e, ← q _ e]
    rfl
  refine Speck.trans (Speck.of_eq (m.mono Eq.symm)) (s.smaller (s.lip ?_))
  intro y t
  exact ((h.apply t (Side.y_silk (h.S (h.frame e t).ready))).prod
    ((h.id t).snd.map Patch.getK)).restrict.sharp

lemma outbound {i : Hy ℕ} (e : Ev (i ≤ n)) (s : Speck (F.p z i) x) :
    Speck (F.N.x z (F.center z) (i+1), F.N.p z (F.center z) i) (F.outbound z i x) := by
  have m : Ev (F.outbound z i (F.p z i) =
      (F.N.x z (F.center z) (i+1),F.N.p z (F.center z) i)) := by
    filter_upwards [e] with _ e
    rw [Roll.outbound,Roll.track,Roll.p,Roll.ahead, Negative.mix_focus _ _ _ e, Negative.snd_focus _ _ e]
    rfl
  refine Speck.trans (Speck.of_eq (m.mono Eq.symm)) (s.smaller (s.lip ?_))
  intro y t
  exact ((h.ahead t).prod
    (h.apply t (Side.p_silk (h.S (h.frame e t).ready)))).restrict.sharp

lemma in_gap (pose : ‖pose z‖ ≺[yc] 1) (s : Speck (F.p z 0) x) :
    sightGap F.N.src (F.inbound z 0 x) ≺[yc] 1 :=
  sightGap_shift (p := (F.N.x z (F.center z) 0,(F.center z).k 0))
    (rad_lim (h.contact.inner.mono fun q => q _ (Nat.zero_le _)))
    h.contact.first (h.inbound (.of_forall (Nat.zero_le _)) s) (h.contact.enter pose)

lemma out_gap (pose : ‖pose z‖ ≺[yc] 1) (s : Speck (F.p z n) x) :
    sightGap F.N.dst (F.outbound z n x) ≺[yc] 1 :=
  sightGap_shift (p := (F.N.x z (F.center z) (n+1),F.N.p z (F.center z) n))
    (rad_lim (h.contact.inner.mono fun q => q _ le_rfl))
    h.contact.last (h.outbound (.of_forall le_rfl) s) (h.contact.leave pose)

end Roll.Rig

lemma enter_room [Scale] {k₀ k : Hy (V 3)} {R K : Hy ℝ} (r : Std YY R)
    (p : Ev (0 < R)) (b : Ev (0 < K))
    (h : Ev (‖k₀‖ ∈ Set.Icc (R/2)⁻¹ (R/2))) (s : Speck k₀ k) :
    Ev (‖K • k‖ ∈ Set.Icc (K/R) (R*K)) := by
  filter_upwards [h,p,b,
    OnPatch.small_lt s.mic.tiny (r.map (·/2)) (p.mono fun p => half_pos p),
    OnPatch.small_lt s.mic.tiny (r.map Inv.inv) (p.mono fun p => inv_pos.mpr p)]
    with _ h p b u d
  rw [norm_smul,Real.norm_of_nonneg b.le,mul_comm R,div_eq_mul_inv]
  have a := abs_le.mp (abs_norm_sub_norm_le k k₀)
  have l := h.1
  rw [inv_div, div_eq_mul_inv] at l
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) b.le,
    mul_le_mul_of_nonneg_left (by linarith [h.2]) b.le⟩

section

variable [Scale] [Built] [Gait]
variable {P : Hy PassPlan} {S : Hy Scan} {n : Hy ℕ} {C : Family (W → Y n)} {R : Hy ℝ}
  {z : Hy W} {m : Hy Masks} {i : Hy ℕ} {x : Hy Patch}

local notation "F" => P.roll S m C
local notation "G" => S.slots z
local notation "u" => z (Arg.src 0)
local notation "v" => z (Arg.dst 0)
local notation "I" => Image.mk m 0

variable (P S m C z R) in
structure Clearing : Prop where
  rig : Roll.Rig True P.o F z
  pose : ‖Pass.pose z‖ ≺[yc] 1
  len : Ev (S.G.hi = S.G.lo + n + 1)
  room : Ev (‖(C z).k 0‖ ∈ Set.Icc (R/2)⁻¹ (R/2))
  std : Std YY R
  pos : Ev (0 < R)
  plus : Ev (0 < S.K)
  opens : ∃ ε : Hy ℝ, Opens S ε R I u v
  mid : Ev (∀ i, i ≠ S.G.lo → i ≠ S.G.hi-1 → m i = 1)
  one : Ev (S.M = 1)
  cut : Ev (∀ x, rad x ≤ 0.12892 → S.F.χ x = 1)
  y : Ev (∀ s t x k, S.F.S.y s t x (S.K • k) = S.F.S.y s t x k)
  p : Ev (∀ s t x k, S.F.S.p s t x (S.K • k) = S.K • S.F.S.p s t x k)

namespace Clearing
variable [Fact Scale.Ok] (h : Clearing P S C R z m)
include h

lemma head (s : Speck ((F).p z 0) x)
    (g : Ev (S.gate u v S.G.lo ((F).ahead 0 (z,x)) (S.K • x.k))) :
    Ev (S.trim I u v S.G.lo ((F).ahead 0 (z,x)) (S.K • x.k) = 1) := by
  obtain ⟨_,o⟩ := h.opens
  apply o.in_full _ _ g _
    (enter_room h.std h.pos h.plus h.room (h.rig.inbound (.of_forall (by omega)) s).snd)
  refine Budget.Bound.trans_strict (.of_ev_eq ?_) (h.rig.in_gap h.pose s)
  filter_upwards [h.len,h.y,h.plus] with _ e y p
  simp only [Scan.leftGap, y, sightGap_smul p, show S.grid u v = G from rfl]
  rw [show S.G.lo = S.G.lo + 0 from rfl,add_assoc,S.slots_time e,S.slots_time e]
  rfl

lemma tail (s : Speck ((F).p z n) x)
    (g : Ev (S.gate u v (S.G.hi-1) ((F).ahead n (z,x)) (S.K • x.k))) :
    Ev (S.trim I u v (S.G.hi-1) ((F).ahead n (z,x)) (S.K • x.k) = 1) := by
  obtain ⟨_,o⟩ := h.opens
  apply o.out_full _ _ g
  refine Budget.Bound.trans_strict (.of_ev_eq ?_) (h.rig.out_gap h.pose s)
  filter_upwards [h.len,h.p,h.plus] with _ e y p
  simp only [Scan.rightGap, y, sightGap_smul p, show S.grid u v = G from rfl]
  rw [e,Nat.add_sub_cancel, add_assoc, S.slots_time e, S.slots_time e]
  rfl

lemma trim (s : Speck ((F).p z i) x)
    (g : Ev (S.gate u v (S.G.lo+i) ((F).ahead i (z,x)) (S.K • x.k))) :
    Ev (S.trim I u v (S.G.lo+i) ((F).ahead i (z,x)) (S.K • x.k) = 1) := by
  by_cases b : Ev (i = 0)
  · have w := h.head ((Speck.of_eq (filter_all _ => by rw [¡b])).trans s)
      (filter_all _ => by simpa [¡b] using ¡g)
    exact filter_all _ => by rw [¡b]; exact ¡w
  by_cases a : Ev (i = n)
  · have w := h.tail ((Speck.of_eq (filter_all _ => by rw [¡a])).trans s)
      (filter_all _ => by simpa only [¡h.len, Nat.add_sub_cancel, ¡a] using ¡g)
    exact filter_all _ => by simpa only [¡h.len, Nat.add_sub_cancel, ¡a] using ¡w
  · filter_upwards [ev_not.mpr b,ev_not.mpr a,h.len,h.mid] with _ b a d e
    simp [Scan.trim,e (S.G.lo+i) (by omega) (by omega)]

lemma slot (e : Ev (i ≤ n)) (s : Speck ((F).p z i) x) :
    Ev ((F).slot z (F).cast i x = (F).pull i (z,x) •
      (F).cast ((F).pulse i) ((F).track i (z,x))) := by
  change Ev ((F).frost z i x • (F).pull i (z,x) • (F).cast ((F).pulse i) ((F).track i (z,x)) = _)
  by_cases b : Ev ((F).cast ((F).pulse i) ((F).track i (z,x)) = 0)
  · exact b.mono fun k => by rw [k,smul_zero,smul_zero]
  have f := h.rig.frame e s
  have a : Ev (S.F.χ ((F).ahead i (z,x)) = 1) := filter_all _ => (¡h.cut) _ ¡f.ahead
  have g : Ev (S.gate u v (S.G.lo+i) ((F).ahead i (z,x)) (S.K • x.k)) := by
    filter_upwards [ev_not.mpr b,h.len,a] with _ q d a
    rw [Scan.gate,show S.grid u v = G from rfl,add_assoc,S.slots_time d,S.slots_time d]
    refine ⟨?_,one_ne_zero,a.trans_ne one_ne_zero⟩
    have k : S.G.pulse S.imp (S.G.lo+i) = (F).pulse i := by
      change S.G.pulse S.imp _ = (S.imp && i == 0)
      apply Bool.eq_iff_iff.mpr
      simp [Grid.pulse]
    rw [k]
    intro zero
    apply q
    exact (congrArg (_ • ·) zero).trans (smul_zero _)
  filter_upwards [a,f.back,h.cut,h.one,h.len,h.trim s g] with _ a d p M len t
  rw [Scan.trim,show S.grid u v = G from rfl,add_assoc,S.slots_time len,S.slots_time len] at t
  have k : (F).frost z i x = 1 := by
    change S.F.χ ((F).ahead i (z,x)) * S.F.χ ((F).back i (z,x)) *
      onScale S.K ((S.M*m) _) _ = 1
    rw [a,p _ d,one_mul,one_mul,M,one_mul]
    exact t
  rw [k,one_smul]

end Clearing
end

/-! ## Wire accuracy -/

variable [Device] [Built] [Bench] [Scope] [Stock] [Clock] [Annual] [Gait] [Graphite]
variable [Scale] {P : Hy PassPlan} {S : Hy Scan} {n : Hy ℕ} {z : Hy W} {i : Hy ℕ}
local notation "D" => P.day S n
local notation "N" => S.negative n
local notation "N₀" => Day.film D n
variable [Cal.Program] [Master]
variable {C : Family (W → Y n)} {a η R : Hy ℝ} {m : Hy Masks} {x : Hy Patch}
local notation "F" => P.roll S m C

omit [Cal.Program] [Master] in
lemma Exposed.scale (h : Exposed P S) : P.h ≐[sub] hh :=
  ⟨h.h.1.mono level_le_sub,h.h.2.mono level_le_sub⟩

variable [Rain] [Ruler] {p : Hy MarkPlan}

lemma Marked.cost [Drum] [SketchAPI] [ReaderAPI] [ClockOK]
    (b : Marked P S p) (h : Exposed P S) : ReadCost (0.999*A) (p.read P) := by
  have q : ReadCost (nCost-1) (p.read P) := by
    apply cutRead_cost h.ok h.pos h.scale
    intro x e
    exact (b.sketch.showing.valid.2 hh x ⟨(near_readWin h.ok h.pos h.scale b.u b.v e).alive h.alive,
      inner_readWin e⟩).of_le (by upar)
  exact q.mono h.ok (by upar)

lemma Take.range_time (h : Take P S C η z) (b : Marked P S p) (v : ‖pose z‖ ≺[yc] 1) (e : Ev (i ≤ n)) :
    max 0 (p.u - (N).time z i) ≲[yc] 1 ∧ max 0 ((N).time z i - p.v) ≲[yc] 1 := by
  obtain ⟨s,t⟩ := Album.pose_little v
  have m : Ev ((N).time z i ∈ Set.Icc
      (S.src.center 0 + z (.src 0)) (S.dst.center 0 + z (.dst 0))) := by
    filter_upwards [h.order,h.fits,e] with _ d f e
    change (N).time z i ∈ Set.Icc ((N).src.center 0 + _) ((N).dst.center 0 + _)
    rw [← Negative.time_zero, ← Negative.time_last,← S.slots_time d,
      ← S.slots_time d,← S.slots_time d]
    have g : S.G.lo + (n+1) = (S.slots z).hi := ((add_assoc ..).symm.trans d.symm)
    exact ⟨f.mono le_rfl (by omega) (by omega),
      f.mono (show S.G.lo ≤ _ by omega) (by omega) g.le⟩
  constructor
  · refine Budget.Bound.trans (.of_le (.of_forall (le_max_left ..)) ?_) (b.left.add s.bound.abs)
    filter_upwards [m] with _ m
    refine max_le (add_nonneg (le_max_left ..) (abs_nonneg _)) ?_
    linarith only [m.1, neg_le_abs (z (.src 0)),le_max_right (0:ℝ) (p.u-S.src.center 0)]
  · refine Budget.Bound.trans (.of_le (.of_forall (le_max_left ..)) ?_) (b.right.add t.bound.abs)
    filter_upwards [m] with _ m
    refine max_le (add_nonneg (le_max_left ..) (abs_nonneg _)) ?_
    linarith only [m.2, le_abs_self (z (.dst 0)),le_max_right (0:ℝ) (S.dst.center 0-p.v)]

variable [Drum] [SketchAPI] [Fact Scale.Ok] [Tempo] [BuiltOK] [ClockOK] [Soundstage]
variable {L : Hy (W → ℝ)}

lemma Screen.clearing [MasterSym] (s : Screen P S C a η R) (e : ‖z-Pass.mark‖ ≺[yc] 1)
    (b : Marked P S p) (q : KeepCenter S R m L) :
    Clearing P S C R z m := by
  have h := s.take (s.marked e)
  have v : Mic 0 (pose Pass.mark) (pose z) := (Mic.of_zero e).map poseL
  have little : ‖pose z‖ ≺[yc] 1 := by simpa [show pose Pass.mark = 0 by simp [Pass.mark]] using v.tiny
  obtain ⟨a,c⟩ := Album.pose_little little
  obtain ⟨ε,u⟩ := q.opens
  refine ⟨h.rig,little,h.order,s.room e,s.std_R,s.pos_R,h.band.pos,
    ⟨ε,u a c⟩,q.middle,b.masks,?_,?_,?_⟩
  · exact b.sketch.χ.mono fun E x d => by rw [E,PDE.cutRad_one]; all_goals norm_num <;> exact d.trans (by norm_num)
  · exact filter_all _ => by rw [¡s.wall.window.front]; exact fun _ _ _ _ => y_smul ¡h.band.pos
  · exact filter_all _ => by rw [¡s.wall.window.front]; exact fun _ _ _ _ => momentum_smul ¡h.band.pos
local notation "u" => MarkPlan.read p P
local notation "E" => Day.roll D n u

variable [ReaderAPI]

namespace Take
variable (h : Take P S C η z) (b : Marked P S p)
include h b

omit [Fact Scale.Ok] [Tempo] [BuiltOK] [Soundstage] in
lemma read : ReadCost 0 u := (b.cost h.toExposed).mono h.toExposed.ok (by upar)

omit [Soundstage] in
lemma flash (f : Roll.Frame P.o E z i x) :
    Cost (0.999*A) ((E).slot z (E).flash i x) := by
  let s := h.scene
  let j : Hy Bool := (E).pulse i
  let y : Hy Args := (E).track i (z,x)
  have k : PigmentTest P.τ P.h j y.1 y.2.1 y.2.2.1 y.2.2.2 := s.pigment f.ready j
  have v : Cost (0.999*A) ((D).sw u j y - (D).sw 0 j y) := by
    have a' : ReadCost (0.999*A) (u - 0) := by simpa using b.cost h.toExposed
    have r := k.poly.lip scaleOk (fun m e => ((k.jet e).val)) (by upar) .zero a'
    simpa using! r
  have t := s.stocked (h.read b)
  exact (t.frost f).val.smul_left ((t.pull f.speck).val.smul_left v)

variable [CartoonMatchAPI] (k : Clearing P S C R z m)
include k

omit [Tempo] [BuiltOK] [Soundstage] in
lemma slot_gap {y : Hy Patch} (g : Saving (3*A))
    (a : Roll.Aligned P.o (3*A) F E z i x y) :
    Cost (1.997*A) ((F).slot z (F).cast i x -
      ((E).slot z (E).cast i y + (E).slot z (E).flash i y)) := by
  let l : Hy Args := (F).track i (z,x)
  let r : Hy Args := (E).track i (z,y)
  let j : Hy Bool := (E).pulse i
  obtain ⟨lft,rgt⟩ := h.range_time b k.pose a.l.le
  have lr : Match (3*A) ((D).sw u j l) ((D).sw u j r) :=
    a.l.ready.pair g a.r.ready a.track (fun _ e => (h.scene.sw e (h.read b) j).sharp)
  have ll : Cost (1.997*A) ((F).cast j l - (D).sw u j l) := by
    refine Cost.of_eq (h.toExposed.airs.match_wire h.near b.sketch h.pos h.toExposed.scale
      b.u b.v b.order lft rgt (h.stage_slot a.l.le) a.l.ready.asking j).val ?_
    change Ev (aScale S.K _ _ _ - _ = _)
    exact b.freq.mono fun e => by rw [e]; rfl
  have c := Roll.smul_cost_diff a.pull.one lr.two (a.pull.cost.mono (by upar))
    (ll.tri (lr.cost.mono (by upar)))
  refine c.of_eq ?_
  filter_upwards [k.slot a.l.le a.l.speck] with _ q
  have d : (E).frost z i y = 1 := by
    change (1:ℝ)*1*1 = 1
    norm_num
  rw [q,Roll.slot,Roll.slot,d,one_smul,one_smul,← smul_add]
  change _ - _ • ((D).sw 0 j r + ((D).sw u j r - (D).sw 0 j r)) = _
  rw [add_sub_cancel]
  rfl

theorem copy [CartoonCloseAPI] (g : AllowsAt 0 S.C m S.G) :
    Roll.Copy F E z := by
  have sync := h.sync g (h.read b)
  refine ⟨sync.register,.of_forall (P.ray ..),?_,?_⟩
  · exact fun e _ s => h.flash b (sync.patch e (s.perturb .zero)).r
  · exact fun e _ s => h.slot_gap b k sync.rate (sync.patch e (s.perturb .zero))

end Take

attribute [local instance] Album.ink
variable [AngleAPI] [MasterSym] [RulerOK] [CartoonMatchAPI] [CartoonCloseAPI]

theorem Screen.stroke (s : Screen P S C a η R) : Stroke P S a R C := by
  refine ⟨fun v p q => s.resolves ⟨v,p,q⟩, ?_⟩
  intro m g L l
  obtain ⟨B,print,f⟩ := s.negativePrint g l
  refine ⟨B,print,?_⟩
  intro p b q t e
  change ‖B.coeff t - p.target P t‖ ≲[sub] _
  have w := b.target_eq s.wall.len
  refine Budget.Bound.trans (.of_ev_eq (?_)) (f.to_coeff (b := (D).plate n (p.read P)) ?_ t e)
  · exact w.mono fun a => by rw [a]
  intro z hz
  have i := s.marked hz
  have h := s.take i
  have r := h.read b
  exact ⟨q.plateau z hz,(s.light i).plate r,
    (h.copy b (s.clearing hz b q) g).plate (s.clear g i).sharp ((s.light i).grain r)⟩

omit [Scale] [Fact Scale.Ok] in
theorem photoAPI [CartoonAPI] [NegAPI] : PhotoAPI where
  window h := h.frame_window
  stroke h _ d :=
    haveI := Fact.mk h.ok
    let ⟨C,a,_,R,s⟩ := h.screen d
    ⟨a,R,C,s.std,s.pos,s.std_R,s.pos_R,s.stroke⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Pass.photoAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

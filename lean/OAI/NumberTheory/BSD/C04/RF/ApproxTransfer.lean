module

public import OAI.NumberTheory.BSD.C04.RF.Approx
public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
import OAI.NumberTheory.BSD.C03.Transport.PlaceOps
import OAI.NumberTheory.BSD.C03.Transport.PlaceLift
import OAI.NumberTheory.BSD.C04.RF.Map
import OAI.NumberTheory.BSD.C03.Strong.Diag
import OAI.NumberTheory.BSD.C03.Strong.PlaceDiag
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.C04.Slot.Coker
import OAI.NumberTheory.BSD.C03.TorsionStage
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

/-!
# Transfer of approximate restriction families

If quotients (with neutral tapes) with negligible rank loss and
nonnegative, monotone degree loss have a limit in a transport
into another ambient system matching bare places, this limit is pre-full.
Comparing against the diagonal reference then gives fullness and
no limiting degree loss.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

/-! ## Helpers -/

namespace OAI.NumberTheory.BSD.BDiag.Approx

section Square

variable {C : Stage} {M N X Y : C.Obj}
variable {p : M ⟶ₒ X} {q : N ⟶ₒ Y} {f : M ⟶ₒ N} {g : X ⟶ₒ Y}
variable (s : Slice C) [s.Law]
variable (h : q ∘ₒ f = g ∘ₒ p)
include h

private theorem lift_range : f.range ≤ q.comap g.range := by
  apply (q.gc _ _).mp
  rw [← Obj.Hom.range_comp, h, Obj.Hom.range_comp]
  exact g.map_le_range _

private theorem deficit (hq : Surjective q) :
    gap ⊤ g.range ≤ N.vol - len f.range := by
  rw [← Obj.Hom.range_eq_top.mpr hq, ← Obj.Hom.map_top, Obj.Hom.gap_map]
  exact (gap_anti_right _ (lift_range h)).trans_eq (gap_of_ge le_top)

private theorem deficit' (hn : s.ok N) (hq : Surjective q) :
    s.gap ⊤ g.range ≤ s.wt N - s.len f.range := by
  rw [← Obj.Hom.range_eq_top.mpr hq, ← Obj.Hom.map_top, s.gap_map hn, ← s.len_top hn]
  exact (s.gap_anti_right hn _ (lift_range h)).trans_eq (s.gap_of_ge le_top)

private theorem ker_lower (hm : s.ok M) (hx : s.ok X) :
    s.len f.ker ≤ s.len g.ker + s.len p.ker := by
  rw [← s.rank hm p f.ker]
  refine add_le_add (s.len_mono hx ((p.gc _ _).mpr ?_)) (s.len_mono hm inf_le_right)
  rw [← Obj.Hom.ker_comp, ← h, Obj.Hom.ker_comp]
  exact f.ker_le_comap _

private theorem cross_error {N' Y' : C.Obj}
    {q' : N' ⟶ₒ Y'} {f' : M ⟶ₒ N'} {g' : X ⟶ₒ Y'}
    (h' : q' ∘ₒ f' = g' ∘ₒ p) (hm : s.ok M) (hn : s.ok N)
    (hp : Surjective p) (hker : f.ker ≤ f'.ker) :
    s.gap g.ker g'.ker ≤ s.len q.ker := by
  rw [← s.gap_comap_of_surjective hm _ hp, ← Obj.Hom.ker_comp, ← h, ← Obj.Hom.ker_comp,
    ← h', Obj.Hom.ker_comp, Obj.Hom.ker_comp]
  refine (s.gap_anti_right hm _ (hker.trans (f'.ker_le_comap _))).trans ?_
  rw [← f.comap_bot]
  exact (s.gap_comap_le hm hn f _ _).trans_eq (by rw [s.gap_of_ge bot_le,s.len_bot,sub_zero])

end Square

section Desc
variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}
variable {l : P.Link X x} {m : P.Link Y y} {n : P.Link Z z}

private theorem rel_desc {f : ∀ i, X i ⟶ₒ Z i} {a : x ⟶ₒ z} (ha : l.relHom n f a)
    {g : ∀ i, Y i ⟶ₒ Z i} {b : y ⟶ₒ z} (hb : m.relHom n g b) :
    (l.prod m).relHom n (fun i => (f i).desc (g i)) (a.desc b) :=
  (ha.comp (l.rel_fst m)).add (hb.comp (l.rel_snd m))

end Desc

open AC

section Link

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {D : AC}
variable [∀ i, (A i).Tensor] [D.Tensor] {P : AC.Transport u A D}

private theorem pass_neutral {X : ∀ i, (A i).Bundle} {x : D.Bundle}
    (l : P.Link X x) (h : ∀ i, (X i).Neutral) : x.Neutral :=
  Bundle.neutral_iff_law.mpr (tendsto_nhds_unique l.tendsto_law
    ((Law.continuous_amp.tendsto _ |>.comp (tendsto_const_nhds.prodMk_nhds l.tendsto_rank)).congr
      (fun i => (Bundle.neutral_iff_law.mp (h i)).symm)))

private theorem rel_path {I : Type} {E : I → I → Type}
    {X : ∀ i, BDiag (A i) E} {x : BDiag D E} (l : P.DLink X x)
    {j k} (p : Path E j k) :
    (l.app j).relHom (l.app k) (fun i => (X i).path p) (x.path p) := by
  induction p with
  | id j => exact (l.app j).rel_id
  | edge e => exact l.arrow e
  | comp _ _ ha hb => exact ha.comp hb

private theorem tle {X : ∀ i, (A i).C.Obj} {x : D.C.Obj}
    {l : P.T.Link X x} {U V : ∀ i, (X i).Cut} {a b : x.Cut}
    (ha : l.relCut U a) (hb : l.relCut V b)
    {e : ι → ℝ} (he : Tendsto e u (𝓝 0))
    (h : ∀ i, (A i).torSlice.gap (U i) (V i) ≤ e i) : a ≤ b := by
  rw [← ha.eq, ← hb.eq, P.T_cut_le]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun i => (A i).torSlice.gap_nonneg (l.adm.2 i) (U i) (V i)) h

private theorem gle {X : ∀ i, (A i).G.Obj} {x : D.G.Obj}
    {l : P.G.Link X x} {U V : ∀ i, (X i).Cut} {a b : x.Cut}
    (ha : l.relCut U a) (hb : l.relCut V b)
    {e : ι → ℝ} (he : Tendsto e u (𝓝 0))
    (h : ∀ i, gap (U i) (V i) ≤ e i) : a ≤ b := by
  apply (P.limit.le_iff ha hb).mpr
  simp only [Pi.one_apply, one_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun i => gap_nonneg (U i) (V i)) h

end Link

/-! ## Transfer -/

variable {ι : Type*} {u : Ultrafilter ι}
variable {A D : AC} [A.Tensor] [D.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv D pr}
variable {X Y : ι → RDiag A pr} {x : RDiag A pr} {r : ℝ} {y : RDiag D pr}
variable {f : ∀ i, X i ⟶ᴰ Y i} {P : AC.Transport u (fun _ => A) D}
variable (h : Approx u V X x r) (k : TrimTail u f)
variable (l : P.DLink Y y)
variable (hv : ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p))

include k

section
omit [A.Tensor]

private theorem fiber_surj (i j) : Surjective ((f i).app j).fiber :=
  Bundle.Hom.surjective_fiber _ (k.surj i j)

private theorem red_surj (v : A.BarePlace) (t : ℝ) (i j) :
    Surjective (((f i).app j).red v t) :=
  (v.red t).map_surjective (k.surj i j)

private theorem red_loss (v : A.BarePlace) (t : ℝ) (j) :
    Tendsto (fun i => A.dlen (((f i).app j).red v t).ker) u (𝓝 0) := by
  have h' := (k.rank j).const_mul (v.n * max t 0)
  rw [mul_zero] at h'
  refine h'.congr fun i => ?_
  have he := A.dlen_range_add_ker (((f i).app j).red v t)
  rw [Obj.Hom.range_eq_top.mpr (red_surj k v t i j), A.dlen_top, v.degree_R, v.degree_R] at he
  rw [mul_sub, ← he]
  abel

end

include h l

private theorem pass_rank (j) : (y.obj j).rank = r * (x.obj j).rank :=
  (sub_eq_zero.mp (tendsto_nhds_unique ((h.rank j).sub (l.app j).tendsto_rank) (k.rank j))).symm

public theorem pass_rho : y.rho = r * x.rho :=
  h.pass_rank k l _

public theorem pass_mass_le (j) : (y.obj j).mass ≤ r * (x.obj j).mass :=
  le_of_tendsto_of_tendsto' (l.app j).tendsto_mass (h.mass j) (fun i => k.loss i j)

private theorem pass_law : y.RLaw :=
  RLaw.of_paths fun p q e =>
    (rel_path l p).congr_eq (rel_path l q) fun i =>
      (f i).paths_of_epi (fiber_surj k i) (e (h.law i))

private theorem scaled_rank (j) : (y.obj j).rank = y.rho * j.mass := by
  rw [h.pass_rho k l, h.pass_rank k l, h.full.toPre.rank, mul_assoc]

private theorem pass_tape : y.tapeRad.IsTape := by
  refine tapeCriterion (h.pass_law k l)
    (fun w => pass_neutral (l.tape w) (fun i => k.neutral i w))
    (fun w => h.scaled_rank k l (.tape w)) ?_
  intro p q hpq a b w ha hb he
  have haw : a ≤ w := he ▸ le_add_of_nonneg_right hb
  have hbw : b ≤ w := he ▸ le_add_of_nonneg_left ha
  have hr := rel_desc (l.rel_trad p haw).fiber (l.rel_trad q hbw).fiber
  exact .inr (Obj.Hom.range_eq_top.mp (top_unique
    (gle (P := P) (l.tape w).fiber.rel_top hr.range (h.split hpq ha hb he)
      (fun i => deficit ((f i).natural_trad_desc_fiber p q haw hbw) (fiber_surj k i _)))))

private theorem shift_bij (B : Box) (p : pr) {a b : ℝ} (hab : a ≤ b) :
    Bijective (y.srad B p hab).fiber := by
  refine WeakBij.bij (.inr ((l.rel_srad B p hab).fiber.surjective ?_))
    ((h.scaled_rank k l (.slot B a)).trans (h.scaled_rank k l (.slot B b)).symm)
  intro i z
  obtain ⟨z,rfl⟩ := fiber_surj k i (.slot B b) z
  obtain ⟨z,rfl⟩ := (h.depth i B p hab).bijective.surjective z
  exact ⟨_, DFunLike.congr_fun ((f i).natural_srad_fiber B p hab).symm z⟩

include hv

private theorem pass_cross (p : pr) {t : ℝ} {B C : Box} (hc : CrossSpec p t B C) (w : ℝ) :
    y.CanCross (V'.place p) t B C w :=
  tle (P := P) ((l.rel_eval B w).red (hv p) t).ker ((l.rel_eval C w).red (hv p) t).ker
    (red_loss k (V.place p) t (.slot B w)) fun i =>
      cross_error A.torSlice ((f i).natural_eval_red _ _ B w)
        ((f i).natural_eval_red _ _ C w)
        ((V.place p).vol_R t _) ((V.place p).vol_R t _)
        (red_surj k _ _ i _) (h.crossing i p hc w)

private theorem pass_period (p : pr) {s : Finset Band} {a : ℝ} (hs : Band.Parts s a (a + logp p))
    {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Bijective (y.jointRed (V'.place p) t (fun i : s => ⟨i,d,hd⟩) (d * logp p)) := by
  apply periodCriterion _
    (fun w => h.scaled_rank k l (.tape w)) (fun B w => h.scaled_rank k l (.slot B w)) p hs hd
  refine .inr (Obj.Hom.range_eq_top.mp (top_unique ?_))
  let B (b : s) : Box := ⟨b,d,hd⟩
  let w := d * logp p
  let m := Stage.Transport.Link.pi fun b => (l.slot (B b) w).red (hv p) t
  have hr := Stage.Transport.Link.rel_pi (fun b => (l.rel_eval (B b) w).red (hv p) t)
  refine tle (P := P) m.rel_top hr.range (h.period p hs hd t) (fun i => ?_)
  apply deficit' A.torSlice ((f i).natural_jointRed (V.place p) t B w)
  · exact A.torSlice.ok_pi (fun b => (V.place p).vol_R t _)
  · intro z
    choose x hx using (fun b => red_surj k (V.place p) t i (.slot (B b) w) (z b))
    exact ⟨x, funext hx⟩

private theorem pass_lower (B : Box) (p : pr) {a b : ℝ} (hab : a ≤ b) :
    (y.srad B p hab).red (V'.place p) (B.depthLo p (b-a)) = 0 := by
  let t := B.depthLo p (b-a)
  apply ((l.rel_srad B p hab).red (hv p) t).congr_eq (Stage.Transport.Link.rel_zero _ _)
  intro i
  apply (Obj.Hom.cancel_right (red_surj k (V.place p) t i (.slot B a))).mp
  rw [← (f i).natural_srad_red (V.place p) t B p hab, (h.depth i B p hab).lo_zero]
  simp

private theorem pass_sharp (B : Box) (p : pr) {a b : ℝ} (hab : a ≤ b) :
    (y.srad B p hab).Sharp (V'.place p) := by
  let t := B.depthHi p (b-a)
  have hb := h.shift_bij k l B p hab
  apply SlotProof.sharp_of_drop _ _ hb ((SlotProof.drop_le _ _ hb t).antisymm _)
  -- Mass difference can only decrease on removing high tail; drop
  -- can only increase (up to a vanishing rank loss).
  have hr := ((l.rel_srad B p hab).red (hv p) t).ker
  have hd : Tendsto (fun i => ((Y i).srad B p hab).drop (V.place p) t) u
      (𝓝 ((y.srad B p hab).drop (V'.place p) t)) := by
    unfold Bundle.Hom.drop
    rw [← hr.eq]
    exact P.tendsto_dlen _ _
  rw [← add_zero ((y.srad B p hab).drop _ _)]
  apply le_of_tendsto_of_tendsto'
    ((l.slot B b).tendsto_mass.sub (l.slot B a).tendsto_mass)
    (hd.add (red_loss k (V.place p) t (.slot B a)))
  intro i
  refine le_trans (b := ((X i).slot B b).mass - ((X i).slot B a).mass)
    (by linarith only [k.mono i B hab]) ?_
  rw [← (h.depth i B p hab).drop_hi]
  exact ker_lower A.torSlice ((f i).natural_srad_red (V.place p) t B p hab)
    ((V.place p).vol_R t _) ((V.place p).vol_R t _)

public theorem pass_pre : y.Pre V' where
  toRLaw := h.pass_law k l
  tape_ok := h.pass_tape k l
  slot_rank B w := h.scaled_rank k l _
  sharp B p _ _ := h.pass_sharp k l hv B p
  lower B p _ _ := h.pass_lower k l hv B p
  period := h.pass_period k l hv
  crossing p _ _ _ hc := Eventually.of_forall (h.pass_cross k l hv p hc)
  degree_bound := by
    obtain ⟨C,hC⟩ := h.full.degree_bound
    refine ⟨C, fun B w => ?_⟩
    rw [h.pass_rho k l, mul_assoc]
    exact (h.pass_mass_le k l _).trans (mul_le_mul_of_nonneg_left (hC B w) h.nonneg)

end OAI.NumberTheory.BSD.BDiag.Approx

/-! ## Comparison with a reference -/

public section

namespace OAI.NumberTheory.BSD.BDiag
open AC

universe v
variable {ι : Type v} {u : Ultrafilter ι}
variable {A D : AC} [A.Tensor] [D.Tensor] [D.Ambient]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv D pr}
variable {X Y : ι → RDiag A pr} {x : RDiag A pr} {r : ℝ} {y : RDiag D pr}
variable {f : ∀ i, X i ⟶ᴰ Y i} {P : AC.Transport u (fun _ => A) D}
variable [SlotAPI] [RFUnique]

theorem Pre.full_of_noworse {z : RDiag D pr} (hy : y.Pre V') (hz : z.Full V')
    (hr : y.rho = r * z.rho) (hm : ∀ j, (y.obj j).mass ≤ r * (z.obj j).mass) :
    y.Full V' ∧ ∀ j, (y.obj j).mass = r * (z.obj j).mass := by
  have hf : y.Full V' := by
    rcases z.rho_nonneg.eq_or_lt with h|h
    · exact hy.full_of_zero (by rw [hr, ← h, mul_zero])
    refine hy.full_of_le hz h fun B => ⟨0, ?_⟩
    rw [hr, ← mul_assoc, mul_comm _ r]
    exact mul_le_mul_of_nonneg_right (hm _) h.le
  exact ⟨hf, fun j => by rw [hf.mass_tariff, hz.mass_tariff, hr, mul_left_comm]⟩

namespace Approx

variable (h : Approx u V X x r) (k : TrimTail u f)
variable (hv : ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p))
include h k hv

theorem pass_full (l : P.DLink Y y) :
    y.Full V' ∧ ∀ j, (y.obj j).mass = r * (x.obj j).mass := by
  let F := P.diagId
  have hp : F.RFProps V V' 1 :=
    F.rfProps fun p => P.diagIdAccompanies.barePlaceLink
      (fun _ => (AC.Map.RFProps.id V).place p) (hv p)
  let m := F.droot x
  have hc := (h.pass_pre k l hv).full_of_noworse (h.full.map m hp)
    ((h.pass_rho k l).trans (congrArg (r * ·) m.rho_eq.symm))
    (fun j => by rw [(m.app j).mass_eq]; exact h.pass_mass_le k l j)
  exact ⟨hc.1, fun j => by rw [hc.2, (m.app j).mass_eq]⟩

theorem no_loss (l : P.DLink Y y) (j) :
    Tendsto (fun i => ((X i).obj j).mass - ((Y i).obj j).mass) u (𝓝 0) := by
  have ht := (h.mass j).sub (l.app j).tendsto_mass
  rwa [(h.pass_full k hv l).2, sub_self] at ht

omit k in
theorem transfer (l : P.DLink X y) : y.Full V' :=
  (h.pass_full h.trimTail_id hv l).1

end Approx

/-! ## RFUI given existence of limits -/

@[expose] def HasTransport : Prop :=
  ∀ {ι : Type v} (u : Ultrafilter ι) [UFree u] {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} (V : PlaceEnv A pr),
    ∃ (D : AC) (_ : D.Tensor) (_ : D.Ambient)
      (P : AC.Transport u (fun _ => A) D) (V' : PlaceEnv D pr),
      ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p)

namespace HasTransport

variable [A.Ambient]
variable (H : HasTransport.{v})
include H

theorem approx_ui (h : Approx u V X x r) : BDiag.UI u X := by
  apply h.ui_of_no_loss
  intro σ t _ X' Y f h' k ui
  obtain ⟨D, _, _, P, V', hv⟩ := H t V
  exact h'.no_loss k hv (P.droot ui)

variable [SharpAPI]

theorem full_ui (hx : ∀ i, (X i).Full V)
    (hb : ∃ r, ∀ᶠ i in (u : Filter ι), (X i).rho ≤ r) :
    BDiag.UI u X := by
  obtain ⟨_,_,h⟩ := exists_approx hx hb
  exact H.approx_ui h

theorem rfProps (P : AC.Transport u (fun _ => A) D)
    (V : PlaceEnv A pr) (V' : PlaceEnv D pr)
    (hv : ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p)) :
    P.RFProps (fun _ => V) V' where
  ui := H.full_ui
  full l hx := by
    obtain ⟨_,_,h⟩ := exists_approx hx
      ⟨_, l.tendsto_rho.eventually (ge_mem_nhds (lt_add_one _))⟩
    exact h.transfer hv l

end HasTransport

theorem rfUI_of_transport [SharpAPI] (H : HasTransport.{0}) (K : HasTransport.{1}) : RFUI where
  approx_ui := H.approx_ui
  approx_transport h _ hv l := h.transfer hv l
  full_ui := H.full_ui
  rfProps := H.rfProps
  approx_ui_one := K.approx_ui
  approx_transport_one h _ hv l := h.transfer hv l
  full_ui_one := K.full_ui
  rfProps_one := K.rfProps

end OAI.NumberTheory.BSD.BDiag

/-! ## Filling RFUI -/

namespace OAI.NumberTheory.BSD
open AC

private theorem liftEnv {ι : Type*} {u : Ultrafilter ι} {A D : AC}
    [A.Tensor] [D.Tensor]
    (P : AC.Transport u (fun _ => A) D) [P.IsOnto]
    {pr : Set Nat.Primes} (V : PlaceEnv A pr) :
    ∃ W : PlaceEnv D pr, ∀ p, P.BarePlaceLink (fun _ => V.place p) (W.place p) := by
  choose w hn hl using fun p => P.exists_place (fun _ => V.place p) zero_lt_one
    (tendsto_const_nhds.congr (fun _ => (V.wt_one p).symm))
  exact ⟨{
    place := w
    wt_one := hn
    coprime {p q} hpq :=
      (hl p).bare.coprime (hl q).bare (Eventually.of_forall fun _ => V.coprime hpq)
    cofinite := V.cofinite
  }, fun p => (hl p).bare⟩

theorem rfUI [SlotAPI] [SharpAPI] [RFUnique]
    [AC.Transport.LimitAPI] [AC.LimitCompleteAPI] :
    RFUI := by
  apply BDiag.rfUI_of_transport
  · intro ι u _ A _ _ pr V
    obtain ⟨D, _, P, hP⟩ := AC.Transport.exists_limit u (fun _ => A)
    have hD : D.Ambient := {
      toTorsionComplete := (AC.LimitCompleteAPI.get P).1
      toTilted := AC.Transport.tilted P
    }
    exact ⟨D, inferInstance, hD, P, liftEnv P V⟩
  · intro ι u _ A _ _ pr V
    obtain ⟨D, _, P, hP⟩ := AC.Transport.exists_limit_one u (fun _ => A)
    have hD : D.Ambient := {
      toTorsionComplete := (AC.LimitCompleteAPI.get_one P).1
      toTilted := AC.Transport.tilted_one P
    }
    exact ⟨D, inferInstance, hD, P, liftEnv P V⟩

end OAI.NumberTheory.BSD

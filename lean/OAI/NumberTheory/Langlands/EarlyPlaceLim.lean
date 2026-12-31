module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Early
public import OAI.NumberTheory.Langlands.UFrame.Scale
public import OAI.NumberTheory.Langlands.ULPlan.BundleWin
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Ultralimits of early local diagrams

Transfer in the measured ultralimit, rescaling length by a constant `k`.
All the morphism, incidence and exactness conditions are closed;
in particular we can choose witnesses such as tilted cuts in the
prelimit for each test (coherently across tests as needed, in the
sense made precise in `WeightMonodromy.Restr.Early`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]

namespace ULPlan

variable [Serre.Available.{0}] (P : ULPlan U C)

variable {X Y Z : ∀ i, Win (C i)}

lemma winMap_aid_ae {hx} {f : ∀ i, Mor (X i) (X i)}
    (h : ∀ᶠ i in U.f, f i = aid _) :
    P.winMap hx hx f = aid _ :=
  Mor.seg_ext fun a b =>
    (P.map_congr_ae _ _ (h.mono fun _ e => congrArg (·.seg a b) e)).trans (P.map_aid _)

lemma winMap_seq_ae {hx hy hz}
    {f : ∀ i, Mor (X i) (Y i)} {g : ∀ i, Mor (Y i) (Z i)} {r : ∀ i, Mor (X i) (Z i)}
    (h : ∀ᶠ i in U.f, f i ≫ₐ g i = r i) :
    P.winMap hx hy f ≫ₐ P.winMap hy hz g = P.winMap hx hz r :=
  Mor.seg_ext fun a b =>
    (P.map_seq (P.win X hx a b) (P.win Y hy a b) (P.win Z hz a b)
       (fun i => (f i).seg a b) (fun i => (g i).seg a b)).symm.trans
      (P.map_congr_ae _ _ (h.mono fun _ e => congrArg (·.seg a b) e))

lemma sub_finsetSup (X : P.cat) {J : Type} (s : Finset J) (f : J → ∀ i, Sb (X.rep i)) :
    P.sub X (fun i => s.sup (fun j => f j i)) = s.sup (fun j => P.sub X (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp only [Finset.sup_insert, sub_sup, ih]

end ULPlan

variable [∀ i, Measured (C i)] {k : ℝ} (hk : 0 < k)

local notation "ℒ" => U.rankScale (fun _ => k) (fun _ => hk) C

lemma UFrame.scale_okWin {r : ℝ} {X : ∀ i, Win (C i)}
    (h : ∀ᶠ i in U.f, Win.Law (X i) r) (a b : ℝ) :
    (ℒ).ok (fun i => X i a b) :=
  ⟨k * (max (b-a) 0 * r), h.mono (fun _ hi => le_of_eq (congrArg (k * ·) (hi.len_all a b)))⟩

variable [Serre.Available.{0}]

lemma UFrame.scale_law {r : ℝ} {X : ∀ i, Win (C i)} {hx}
    (h : ∀ᶠ i in U.f, Win.Law (X i) r) :
    Win.Law ((ℒ).win X hx) (k * r) where
  cut hab hbc := (ℒ).map_short _ _ _ (h.mono fun i hi => hi.cut hab hbc)
  zero hab := by
    rw [← (ℒ).map_aid, ← (ℒ).map_zero]
    exact (ℒ).map_congr_ae _ _ (h.mono fun _ hi => hi.zero hab)
  len {a b} hab := by
    rw [mul_left_comm]
    exact tendsto_nhds_unique (U.rankScale_len _ _ _ _) (tendsto_const_nhds.congr'
      (h.mono fun _ hi => congrArg (k * ·) (hi.len hab).symm))

namespace WeightMonodromy.Restr.PlaceDiagram.EarlyBasic

variable {V A G : Type} [Fintype A]
  {p : ∀ i, PlaceDiagram (C i) A G} {W : World V A G} {v : V} {n : ℝ}
  (h : EarlyBasic U.f p W v n)

@[implicit_reducible]
def ultra : PlaceDiagram (ℒ).cat A G where
  slab x := (ℒ).win _ (UFrame.scale_okWin hk (h.slab x))
  shrink x y := (ℒ).winMap _ _ (fun i => (p i).shrink x y)
  jet r w J := (ℒ).win _ (UFrame.scale_okWin hk (h.jet r w J))
  send r w J s u K := (ℒ).winMap _ _ (fun i => (p i).send r w J s u K)
  emit r w J x := (ℒ).winMap _ _ (fun i => (p i).emit r w J x)

local notation "q" => h.ultra hk

theorem shrink_seg x y l t :
    ((q).shrink x y).seg l t = (ℒ).map _ _ (fun i => ((p i).shrink x y).seg l t) := rfl

theorem send_seg r w J s u K l t :
    ((q).send r w J s u K).seg l t =
      (ℒ).map _ _ (fun i => ((p i).send r w J s u K).seg l t) := rfl

theorem emit_seg r w J x l t :
    ((q).emit r w J x).seg l t = (ℒ).map _ _ (fun i => ((p i).emit r w J x).seg l t) := rfl

theorem slab_ch x a b c d :
    ((q).slab x).ch a b c d = (ℒ).map _ _ (fun i => ((p i).slab x).ch a b c d) := rfl

theorem jet_ch r w J a b c d :
    ((q).jet r w J).ch a b c d =
      (ℒ).map _ _ (fun i => ((p i).jet r w J).ch a b c d) := rfl

theorem basic : (q).Basic W v (k*n) where
  slab {x} hx := by
    rw [mul_assoc]
    apply UFrame.scale_law
    simpa [hx] using h.slab x
  shrink_self hx := (ℒ).winMap_aid_ae (h.shrink_self hx)
  shrink_trans h1 h2 h3 := (ℒ).winMap_seq_ae (h.shrink_trans h1 h2 h3)
  shrink_epi h1 h2 l t := (ℒ).map_epic _ _ (h.shrink_epi h1 h2 l t)
  crt h1 h2 l t := by
    simp only [shrink_seg, ← ULPlan.sub_ker, ← ULPlan.sub_inf]
    rw [← (ℒ).sub_bot]
    exact (ℒ).sub_congr_ae _ (h.crt h1 h2 l t)
  jet r {w J} hw _ := by
    rw [mul_assoc]
    apply UFrame.scale_law
    simpa [hw] using h.jet r w J
  send_self r _ _ _ _ := (ℒ).winMap_aid_ae (h.send_self ..)
  send_trans h1 h2 _ h3 h4 h5 h6 _ := (ℒ).winMap_seq_ae (h.send_trans h1 h2 h3 h4 h5 h6)
  send_mono r _ _ _ _ _ h1 h2 _ l t := (ℒ).map_monic _ _ (h.send_mono r h1 h2 l t)
  send_emit hx h1 h2 _ h3 h4 _ := (ℒ).winMap_seq_ae (h.send_emit hx h1 h2 h3 h4)
  emit_shrink h1 h2 h3 _ _ := (ℒ).winMap_seq_ae (h.emit_shrink h1 h2 h3 ..)

theorem joint {ι : Type} [Fintype ι] r w (J : ι → Band G) x l t :
    (q).joint r w J x l t = (ℒ).sub _ (fun i => (p i).joint r w J x l t) := by
  simp only [PlaceDiagram.joint, emit_seg, ← ULPlan.sub_range, ← ULPlan.sub_finsetSup]

theorem group r w X l t Y :
    (q).group r w X l t Y = (ℒ).sub _ (fun i => (p i).group r w X l t Y) := by
  simp only [PlaceDiagram.group, send_seg, ← ULPlan.sub_range]

theorem forward {r w J u K l t} (he : EarlyForward U.f p W v r w J u K l t) :
    ∃ f : Mor ((q).jet r w J l t) ((q).jet r u K l t), f.Monic ∧
      ∀ ⦃x⦄, 0 ≤ width x → W.hub v x ≤ r →
        f ≫ₐ ((q).emit r u K x).seg l t = ((q).emit r w J x).seg l t := by
  obtain ⟨f, hm, he⟩ := he
  refine ⟨(ℒ).map _ _ f, (ℒ).map_monic _ _ hm, fun x hx hr => ?_⟩
  rw [emit_seg, emit_seg, ← ULPlan.map_seq]
  exact (ℒ).map_congr_ae _ _ (he hx hr)

theorem sheet {ι : Type} [Fintype ι] {r w} {J : ι → Band G} {x l t} {a : ℝ}
    (he : ∀ᶠ i in U.f, (len _).sb ((p i).joint r w J x l t) = n * (t-l) * a) :
    (len _).sb ((q).joint r w J x l t) = k*n * (t-l) * a := by
  rw [joint, mul_assoc k, mul_assoc k]
  exact tendsto_nhds_unique (U.rankScale_sb _ _ _ _ _) (tendsto_const_nhds.congr'
    (he.mono fun _ e => congrArg (k * ·) e.symm))

theorem ordinary (ho : EarlyOrdinary U.f p W v n) : (q).Ordinary W v (k*n) where
  cover r _ _ hw hJ K e l t := by
    simp only [send_seg, ← ULPlan.sub_range, ← ULPlan.sub_finsetSup]
    rw [← (ℒ).sub_top]
    exact (ℒ).sub_congr_ae _ (ho.cover r hw hJ K e l t)
  sheet hx _ hr _ hw J hJ hs _ _ hlt := h.sheet hk (ho.sheet hx hr hw J hJ hs hlt)
  forward r _ _ _ _ hw hwu hJ hK hp _ _ hlt :=
    h.forward hk (ho.forward r hw hwu hJ hK hp hlt)
  reverse hx _ hr _ _ _ _ _ hu' hu hw hJ hK hp _ _ _ hst hls hlt := by
    simp only [emit_seg, slab_ch, ← ULPlan.map_seq, ← ULPlan.sub_range, ← ULPlan.sub_sup]
    exact (ℒ).sub_mono_ae _ (ho.reverse hx hr hu' hu hw hJ hK hp hst hls hlt)

variable {P : PhaseData G}

theorem tiltLaw {r w X l t z} (ht : EarlyTiltLaw U.f p P n r w X l t z) :
    (q).TiltLaw P (k*n) r w X l t (fun d => (ℒ).sub _ (z d)) where
  mono h1 h2 h3 := (ℒ).sub_mono_ae _ (ht.mono h1 h2 h3)
  len_group h1 h2 h3 _ hY := by
    rw [group, ← ULPlan.sub_inf, ← ULPlan.sub_inf, mul_assoc k, mul_assoc k]
    refine tendsto_nhds_unique ((U.rankScale_sb _ _ _ _ _).sub (U.rankScale_sb _ _ _ _ _))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [ht.len_group h1 h2 h3 hY] with i hi
    rw [← hi, mul_sub]
  split h1 h2 _ _ hs := by
    simp only [group, ← ULPlan.sub_sup, ← ULPlan.sub_inf]
    exact (ℒ).sub_congr_ae _ (ht.split h1 h2 hs)
  sandwich h1 h2 _ hs := by
    simp only [send_seg, jet_ch, ← ULPlan.sub_range, ← ULPlan.sub_inf, ← ULPlan.sub_sup]
    exact ⟨(ℒ).sub_mono_ae _ ((ht.sandwich h1 h2 hs).mono fun _ hi => hi.1),
      (ℒ).sub_mono_ae _ ((ht.sandwich h1 h2 hs).mono fun _ hi => hi.2)⟩

theorem tilt {r l t} (ht : EarlyHasTilt U.f p W v P n r l t) :
    (q).HasTilt W v P (k*n) r l t := by
  obtain ⟨z, hl, hm⟩ := ht
  refine ⟨fun w X d => (ℒ).sub _ (z w X d), fun _ _ hw hX => h.tiltLaw hk (hl hw hX), ?_⟩
  intro w u X Y hw hu hX hY hs he x hx hr d h1 h2
  simp only [slab_ch, emit_seg, ← ULPlan.sub_range, ← ULPlan.sub_push, ← ULPlan.sub_sup]
  exact (ℒ).sub_congr_ae _ (hm hw hu hX hY hs he hx hr h1 h2)

theorem wild (ha : EarlyWild U.f p W v P n) : (q).Wild W v P (k*n) where
  sheet hx _ hr w J hw hJ hd hu _ _ hlt := h.sheet hk (ha.sheet hx hr w J hw hJ hd hu hlt)
  reset hp _ _ h1 h2 hy _ hr w J hw hJ hd _ hb hf _ hc _ _ hlt := by
    simp only [shrink_seg, ← ULPlan.sub_ker, joint]
    have e := ha.reset hp h1 h2 hy hr w J hw hJ hd hb hf hc hlt
    exact ⟨fun g => (ℒ).sub_mono_ae _ (e.mono fun _ hi => hi.1 g),
      fun g => (ℒ).sub_mono_ae _ (e.mono fun _ hi => hi.2 g)⟩
  coincide r _ _ hw hu _ _ hX hY _ hs he _ _ hlt hd :=
    h.forward hk (ha.coincide r hw hu hX hY hs he hlt hd)
  defect r _ hw _ _ _ hX _ hs _ _ hlt := by
    rw [group, group, ← ULPlan.sub_inf]
    repeat rw [mul_assoc k]
    exact le_of_tendsto (U.rankScale_sb _ _ _ _ _) ((ha.defect r hw hX hs hlt).mono
      fun _ e => mul_le_mul_of_nonneg_left e hk.le)
  tilt r l t := h.tilt hk (ha.tilt r l t)

end WeightMonodromy.Restr.PlaceDiagram.EarlyBasic

end OAI.NumberTheory.Langlands

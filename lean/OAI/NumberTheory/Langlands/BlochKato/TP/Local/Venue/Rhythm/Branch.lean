module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vista.VistaPay

/-!
# Windows on pure-color branches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


private lemma reverse {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {A : Fabric R₀ D} {a b : D} (h : A.Monic {a} b) (ha : 0 ≤ a) :
    A.Monic {b} a := by
  have hb := h.nonneg
  rw [A.monic_iff hb] at h
  rw [A.monic_iff ha]
  intro d
  specialize h d
  rw [A.den_singleton hb, A.den_singleton hb, sub_right_comm d, inf_comm]
  rwa [A.den_singleton ha, A.den_singleton ha] at h

variable (F : GField) (σ : F.G)

include g

lemma pc_nonneg : 0 ≤ V.pc F σ := seam_nonneg (Seam.piece_nonneg g.nn _ _)

lemma pc_reg (n) : (W.F n).RadReg V.tx {V.pc F σ} := by
  rw [Fabric.radReg_iff]
  intro t ht
  exact reverse
    ((reverse ((g.lxReg n).monic ht) (seam_nonneg g.nn)).of_le (g.pc_nonneg ..)
      (seam_mono _ _ (Seam.piece_le g.nn _ _))) (map_nonneg _ ht)

lemma pc_over (n d) {t : ℝ} (ht : 0 ≤ t) :
    V.Over n {V.tx t, V.pc F σ} d := by
  have cov := V.piece_cover g.nn F σ n
  exact ⟨(cov.insert _).guard (g.X.view n d ht).guard,
    (W.F _).seen_insert _ ht, ((g.xy n).restrict cov).cap_seen d _ ht⟩

abbrev twig (n : ℕ) (d : Paint K) {t : ℝ} (ht : 0 ≤ t) : V.Box :=
  (g.pc_over F σ n d ht).box

abbrev sprout (n : ℕ) (t : ℝ) (d : Paint K) :
    (W.F n).To (g.X.cuts t) d {V.tx t, V.pc F σ} d :=
  ((V.piece_cover g.nn F σ n).insert _).to d

lemma twig_tag (n d) {t : ℝ} (ht : 0 ≤ t) :
    V.Tagged n (g.twig F σ n d ht).s F σ :=
  (W.F _).guard_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (g.pc_nonneg ..)

variable {I J : Gap p}


lemma pay_move {n s d s' d'} (u : V.Over n s d) (u' : V.Over n s' d')
    (le : d ≤ d') (k : (W.F n).To s d s' d') (a : g.vault I J) (z) :
    k.map.f ((g.pay I J u.box a).f z) =
      (g.pay I J u'.box a).f (k.map.f z) :=
  g.pay_natural (Straight.move u u' le k) a z

lemma run_move {n s d s' d'} (u : V.Over n s d) (u' : V.Over n s' d')
    (le : d ≤ d') (k : (W.F n).To s d s' d') (a) (z) :
    k.map.f ((g.run u.box a).f z) =
      (g.run u'.box a).f (k.map.f z) :=
  g.run_natural (Straight.move u u' le k) a z

lemma through_tag
    (a : g.vault I J) (i : V.Box) (tag : V.Tagged i.n i.s F σ)
    (h : ∀ {t} (ht : 0 ≤ t), g.pay I J (g.twig F σ i.n i.d ht) a = 0) :
    g.pay I J i a = 0 := by
  obtain ⟨t,ht,k⟩ := i.over.left
  have c : (W.F i.n).To {V.tx t, V.pc F σ} i.d i.s i.d := by
    refine ⟨le_rfl, (W.F _).den_le ?_⟩
    rintro _ (rfl | rfl) _
    · exact k
    · simpa using tag.le (i.d - V.pc F σ)
  ext z
  obtain ⟨z,rfl⟩ := c.same_surj z
  exact ((g.pay_move (g.pc_over F σ _ _ ht) i.over le_rfl c a z).symm.trans
    (congrArg (fun b => c.map.f (Hom.f b z)) (h ht))).trans (map_zero c.map.f)

lemma through_cancel
    {b : TiltO p} (hb : b ≠ 0) (a : g.vault I J) (n : ℕ)
    (h : ∀ i : V.Box, i.n = n → V.Tagged i.n i.s F σ →
      g.pay I J i (g.deposit I J (g.X.copy (Light.teich b)) * a) = 0)
    (i : V.Box) (hn : i.n = n) (tag : V.Tagged i.n i.s F σ) :
    g.pay I J i a = 0 := by
  subst n
  apply g.through_tag F σ a i tag
  intro s hs
  let t := s + tv b
  have le : s ≤ t := le_add_of_nonneg_right (tv_nonneg b)
  have ht := hs.trans le
  have eqn := h (g.twig F σ i.n i.d ht) rfl (g.twig_tag F σ i.n i.d ht)
  rw [pay_dep_mul, g.X.run_copy] at eqn
  ext z
  let k := (W.F i.n).shortenTo V.tx {V.pc F σ} i.d hs le
  obtain ⟨z,rfl⟩ := k.same_surj z
  have hi := (g.lxSpeed i.n).sat_ker (g.pc_reg F σ i.n) ⊤ b hb hs le
    (fun x _ => by simpa [t] using mul_le_of_le_one_left (tv_nonneg b) x.h_le_one)
    ((g.pay I J (g.twig F σ i.n i.d ht) a).f z)
    (DFunLike.congr_fun (congrArg Hom.f eqn) z)
  rw [Sector.ind_top,map_one,Hom.one_f,LinearMap.id_apply] at hi
  exact (g.pay_move (g.pc_over F σ i.n i.d ht) (g.pc_over F σ i.n i.d hs) le_rfl k a z).symm.trans hi

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

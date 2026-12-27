module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Cure.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.ArchUnique
public import OAI.NumberTheory.BirchSwinnertonDyer.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Rise

/-!
# Arch rigidity via literal matrices and heat feeds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Spec.Cure

open _root_.CategoryTheory CategoryTheory Limits BSDSpec Laurent Ports

open Thermo Preadditive Armor Grain.Map
variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

variable {X Y : Reel C D} {p : Nat.Primes} {n : ℕ}

variable (m : ∀ p n, X.tape p n ⟶ Y.tape p n)

lemma forced {g} (hg : Arch.Integral m g) (i j) :
    cell (m p n) i j = (g i j).red p n := by
  obtain ⟨s,hs,he⟩ := hg.literal p n _ _ j (deep_one i)
  rw [cell, he, Finset.sum_eq_single i]
  · rw [same_assoc]
  · intro t _ h
    rw [diff_assoc h.symm, zero_comp]
  · intro h
    rw [hs, Set.mem_Icc] at h
    rw [show g i j = 0 from arch_ext (hg.lower i j (by omega)), same_assoc]
    rfl

lemma lift (hf : ∀ p n k, Sends (m p n) k k)
    (cells : ∀ i j, ∃ g : (X.slot i).Map (Y.slot j), ∀ p n, cell (m p n) i j = g.red p n) :
    ∃! g, Arch.Integral m g := by
  choose g hg using cells
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i j h
    rw [show g i j = 0 from red_ext two (fun n =>
      (hg i j two n).symm.trans ((hf _ _ _).cell_eq_zero le_rfl h))]
    rfl
  · intro p n k U x j hx
    refine ⟨window X k (Y.d j + 1), fun i => ?_, ?_⟩
    · rw [mem_window, Set.mem_Icc, Set.mem_Ico]; omega
    · simpa only [hg] using (hf p n (Y.d j + 1)).sum hx (j := j) (by omega)
  · intro y hy
    funext i j
    exact red_ext two (fun n => (forced m hy i j).symm.trans (hg i j two n))

end BSD.P4.Spec.Cure

namespace BSD.P4.Spec.Cure

open _root_.CategoryTheory CategoryTheory Limits BSDSpec Laurent Ports

open Thermo Preadditive Armor Grain.Map
variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

variable {N : Lookout L} {d} {X Y : Reel C D} {ι : Type} [Fintype ι] {k l : ℤ}
    (H : Hearth N d X ι k l) (K : Hearth N d Y ι k l)

def align : H.Ω.Map K.Ω :=
  (display H.displays K.displays (H.wire.inv ≫ K.wire.hom) (by simp)).choose

lemma align_disc :
    (align H K).disc = H.wire.inv ≫ K.wire.hom :=
  (display H.displays K.displays _ (by simp)).choose_spec.1

lemma align_ball (U r) (hr : 0 ≤ r) (x : Sec L (C.R.draw.obj H.Ω.arch) U) :
    C.R.ball H.Ω.arch r x →
    C.R.ball K.Ω.arch r (readout L (C.R.draw.map (align H K).arch) x) :=
  (display H.displays K.displays _ (by simp)).choose_spec.2 U r hr x

def stitch (i j) : (X.slot i).Map (Y.slot j) :=
  ∑ u, H.row u i ≫₉ align H K ≫₉ K.column u j

lemma feed_cell (m : ∀ p n, X.tape p n ⟶ Y.tape p n)
    (hf : ∀ p n k, Sends (m p n) k k)
    (i j) (hi : X.d i ∈ Set.Ico k l) (hj : Y.d j ∈ Set.Ico k l)
    (feeds : ∀ p n u, ∃ w : (N.rig.W d).obj Z ⟶ X.tape p n,
      (∀ t, X.d t < k → w ≫ X.read p n t = 0) ∧
      (∀ t, X.d t ∈ Set.Ico k l →
        w ≫ X.read p n t = H.wire.hom ≫ (H.column u t).disc ≫ (X.slot t).reduce p n) ∧
      w ≫ m p n ≫ Y.read p n j = K.wire.hom ≫ (K.column u j).disc ≫ (Y.slot j).reduce p n) :
    ∀ p n, cell (m p n) i j = (stitch H K i j).red p n := by
  intro p n
  choose w h₁ h₂ h₃ using feeds p n
  let y := ∑ u, (H.row u i).disc ≫ H.wire.inv ≫ w u
  rw [←cancel_epi ((X.slot i).reduce p n), ←(stitch H K i j).natural, cell, ←Category.assoc,
    (hf p n l).agree (y := y) _ hj.2]
  · simp only [y, sum_comp, Category.assoc, h₃, stitch, disc_sum,
      disc_chain, align_disc]
  intro t ht
  simp only [y, sum_comp, Category.assoc]
  by_cases h : X.d t < k
  · have ne : i ≠ t := fun eq => h.not_ge (eq ▸ hi.1)
    simp only [h₁ _ t h, comp_zero, diff ne, Finset.sum_const_zero]
  have ht' : X.d t ∈ Set.Ico k l := ⟨le_of_not_gt h,ht⟩
  simp_rw [h₂ _ t ht', Iso.inv_hom_id_assoc, ←Category.assoc]
  rw [←sum_comp, H.split i hi t ht']
  split_ifs with eq
  · subst t
    rw [Category.assoc,same,Category.comp_id,eqToHom_refl,Category.id_comp]
  · rw [Category.assoc,diff eq,comp_zero,zero_comp]

end BSD.P4.Spec.Cure

namespace BSD.P4.Spec.Cure

open _root_.CategoryTheory CategoryTheory Limits BSDSpec Laurent Ports

open Thermo Preadditive Armor Grain.Map
variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

open BSD.P3.Spec.Rigidity Chronicle

variable {M : Menu} {S : Finset Nat.Primes}
  {N : Lookout L} {s : Scene M S}
  {A B : Chronicle N.rig s.W} {I J : Inventory M S C D s.W.V}
  {h : Entry N s A I} {h' : Entry N s B J}
  {a : Shape N.I}

lemma boosts {d e : Chart N.w N.I} (h : Rise a {u | u ≠ s.arch} d e) :
    Relation.ReflTransGen (Boost a s.arch) d e := by
  induction h with
  | refl => exact .refl
  | pin hi hv hk hp =>
    exact .single ⟨le_pin hk hp, _,hi,_,Ne.symm hv,_,hk,hp⟩
  | trans _ _ h k => exact h.trans k

lemma laur_iso (hB : B.Rules) {t : Set s.W.V} {d e} (h : Rise a t d e) (v : s.W.V) (U) :
    IsIso (B.rise (.laur v) h.le a U) := by
  induction h with
  | refl => rw [rise_refl hB]; infer_instance
  | pin hi _ hk hp => exact (hB.inversion _ _ hi _ _ hk _ _ hp _ U).1 _
  | trans h k ih ik => rw [rise_trans hB _ h.le k.le]; infer_instance

lemma both_heated (hB : B.Rules) (a : Shape N.I) {k : ℝ} (hk : k ≤ 0) (r r' : ℝ) :
    ∃ d, Rise a (Set.univ : Set s.W.V) N.base d ∧
      Heated a s.arch k r N.base d ∧ Heated a s.arch k r' N.base d := by
  have hn := neg_nonneg.mpr hk
  obtain ⟨e,hp⟩ := exists_pin hB N.base a.root s.arch ⊤ hn
  obtain ⟨d,h,w⟩ := exists_broad hB a (away_ne hB s.arch) (max r r') e
  exact ⟨d,
    .trans (.pin a.root_mem trivial hn hp) (h.subset (Set.subset_univ _)),
    ⟨⟨e,le_pin hn hp,hp,boosts h⟩,w.weaken (le_max_left ..)⟩,
    ⟨⟨e,le_pin hn hp,hp,boosts h⟩,w.weaken (le_max_right ..)⟩⟩

lemma rosy {X p n i f g} (hf : Rosy s a X p n i f) (hg : Rosy s a X p n i g) :
    f = g := by
  funext x
  ext y
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
  rw [←zsmul_one, map_zsmul, map_zsmul, hf.2, hg.2]

lemma no_p (p) : ¬s.range s.arch p := by
  rw [Scene.range, ←s.W.base_ref]
  intro hp
  have h := hp.2 (↑(2:ℕ))
  rw [SAC.base,s.arch_j,map_ratCast] at h
  have le : padicNorm p.val (↑(2:ℕ)) ≤ 1 := padicNorm.of_nat ..
  have bad : ‖((↑(2:ℕ):ℚ):ℂ)‖ ≤ (↑(1:ℚ):ℝ) := by
    rw [h]
    exact Rat.cast_le.mpr le
  norm_num at bad

variable (hh : Fits N s A I h) (hk : Fits N s B J h')
    {f : Maps A B} (hf : Compares f)

include hh

lemma depth (X a' ha r p n) (k : ℤ) :
    ((I.L X a' r s.arch).depth p n k).pull (h.enter X a' ha r s.arch p n) =
      A.depth s.arch N.base (N.shape a' ha) (snow X p n) k := by
  have g := hh.depth X p n
  exact le_antisymm
    ((g a' ha r s.arch k).2 k le_rfl (fun hp => (no_p p hp).elim))
    (g a' ha r s.arch k).1

lemma square (X a' ha r r' p n) :
    h.enter X a' ha r s.arch p n ≫ Arch.compare hh h' f X a' ha r r' p n =
      f _ _ _ _ ≫ h'.enter X a' ha r' s.arch p n := by
  have := hh.iso X a' ha r s.arch p n
  rw [Arch.compare, IsIso.hom_inv_id_assoc]

include hk hf

lemma preserves (X a' ha r r' p n) :
    ∀ k, Sends (Arch.compare hh h' f X a' ha r r' p n) k k := by
  have := hh.iso X a' ha r s.arch p n
  intro k
  rw [sends_iff, ←Subobject.pull_le_pull_iff (h.enter X a' ha r s.arch p n),
    depth hh, ←Subobject.pull_comp, square, Subobject.pull_comp, depth hk]
  exact (hf.depth ..).ge

lemma compare_cell (hB : B.Rules) (X a' ha r r') {d} {k l : ℤ}
    (hd : Rise (N.shape a' ha) (Set.univ : Set s.W.V) N.base d)
    {H K}
    (hH : Lit N s A (N.shape a' ha) (M.systemOf X) (I.L X a' r s.arch)
      (h.enter X a' ha r s.arch) k l d hd.le H)
    (hK : Lit N s B (N.shape a' ha) (M.systemOf X) (J.L X a' r' s.arch)
      (h'.enter X a' ha r' s.arch) k l d hd.le K)
    (i j) (hi : (I.L X a' r s.arch).d i ∈ Set.Ico k l)
    (hj : (J.L X a' r' s.arch).d j ∈ Set.Ico k l) :
    ∀ p n, cell (Arch.compare hh h' f X a' ha r r' p n) i j = (stitch H K i j).red p n := by
  have pres := preserves hh hk hf X a' ha r r'
  refine feed_cell H K _ pres i j hi hj (fun p n index => ?_)
  obtain ⟨u,hu,c⟩ := hH p n
  obtain ⟨u',hu',c'⟩ := hK p n
  obtain ⟨z,hz,below,window⟩ := c index
  obtain ⟨z',hz',_,window'⟩ := c' index
  obtain rfl := rosy hz hz'
  refine ⟨_, below, window, ?_⟩
  have eq : u ≫ f _ _ _ _ = u' := by
    have := laur_iso hB hd s.arch (salt p n)
    rw [←cancel_mono (B.rise (.laur s.arch) hd.le (N.shape a' ha) (salt p n)), hu',
      Category.assoc]
    unfold rise at hu ⊢
    rw [hf.move, ←Category.assoc, hu, Category.assoc, hf.tap]
  rw [←window' j hj, ←Category.assoc, Category.assoc u,
    Category.assoc (A.act ..), square,
    ←Category.assoc (A.act ..), ←hf.act, Category.assoc (f ..), ←Category.assoc u,
    eq]
  exact hz.1

lemma result (hB : B.Rules) (X a' ha r r') :
    ∃! g, Arch.Integral (Arch.compare hh h' f X a' ha r r') g := by
  have pres := preserves hh hk hf X a' ha r r'
  refine lift _ pres (fun i j => ?_)
  obtain ⟨k,l,kn,hi,hj⟩ :
      ∃ k l : ℤ, k ≤ 0 ∧
      (I.L X a' r s.arch).d i ∈ Set.Ico k l ∧
      (J.L X a' r' s.arch).d j ∈ Set.Ico k l := by
    generalize Reel.d _ i = i', Reel.d _ j = j'
    exact ⟨min 0 (min i' j'), max i' j' + 1, by simp only [Set.mem_Ico]; omega⟩
  obtain ⟨b,hb⟩ := hh.heat X a' ha r k l kn
  obtain ⟨b',hb'⟩ := hk.heat X a' ha r' k l kn
  obtain ⟨d,hd,h₁,h₂⟩ := both_heated hB (N.shape a' ha)
    (by exact_mod_cast kn : (k:ℝ) ≤ 0) b b'
  obtain ⟨H,hH⟩ := hb d h₁ hd.le
  obtain ⟨K,hK⟩ := hb' d h₂ hd.le
  exact ⟨_, compare_cell hh hk hf hB X a' ha r r' hd hH hK i j hi hj⟩

end BSD.P4.Spec.Cure

namespace BSD.P4.Spec

theorem archUnique : BSDSpec.Ports.ArchUnique :=
  fun hh hk _ hB _ hf => Cure.result hh hk hf hB

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer

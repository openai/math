module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Shuttle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Correspondence.Travel
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Inverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

namespace BSD.P4.Masks

open P3.Jets

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {P : ProCompletion C}

/-- Local jet table on a run. -/
structure Chart (R : Run P) (I : Type) where
  jet : I → R.Jet
  dep : I → ℝ

namespace Chart

variable {R : Run P} {I : Type} (T : Chart R I)

def Pos : Prop := ∀ i, 0 < T.dep i

/-- Vanishing with common multiplier t. -/
def vane (h : ℝ) (S : Set I) (t : ℝ) : Subobject (R.L h) :=
  ⨅ i ∈ S, (T.jet i).van h (T.dep i * t)

/-- Joint kernel at prescribed depths. -/
def K (h : ℝ) (S : Set I) : Subobject (R.L h) :=
  ⨅ i ∈ S, (T.jet i).van h (T.dep i)

/-- Thickened kernel vanishing via modified jets of duration d. -/
def modif (h : ℝ) (S : Set I) (t d : ℝ) : Subobject (R.L h) :=
  ⨅ i ∈ S, (T.jet i).modJet h (T.dep i * t) d

def Detects : Prop := ∀ h, T.K h Set.univ = ⊥

def Split (S : Set I) (c : ℝ) : Prop :=
  ∀ h, R.tail h c ≤ T.K h S ⊔ T.K h Sᶜ

variable {h h' : ℝ}

@[simp] lemma K_empty (h) : T.K h ∅ = ⊤ := by simp [K]

@[simp] lemma K_singleton (h i) : T.K h {i} = (T.jet i).van h (T.dep i) := by simp [K]

lemma K_anti (h) : Antitone (T.K h) :=
  fun _ _ sub => le_iInf₂ fun _ hi => iInf₂_le _ (sub hi)

lemma K_le {i} {S : Set I} (hi : i ∈ S) :
    T.K h S ≤ (T.jet i).van h (T.dep i) := iInf₂_le _ hi

lemma K_union (h S V) : T.K h (S ∪ V) = T.K h S ⊓ T.K h V := by
  apply le_antisymm (le_inf (T.K_anti h Set.subset_union_left)
    (T.K_anti h Set.subset_union_right))
  apply le_iInf₂
  rintro i (hi | hi)
  · exact inf_le_left.trans (T.K_le hi)
  · exact inf_le_right.trans (T.K_le hi)

lemma pull_K (le : h ≤ h') (S) :
    (T.K h' S).pull (R.incl le) = T.K h S := by
  simp [K, Subobject.pull_iInf, Run.Jet.pull_van]

lemma modif_anti (hT : T.Pos) (h S) {t d t' d'} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (ht' : t ≤ t') (hd' : d ≤ d') :
    T.modif h S t' d' ≤ T.modif h S t d :=
  iInf₂_mono fun i _ => (T.jet i).mod_anti h (mul_nonneg (hT i).le ht) hd
    (mul_le_mul_of_nonneg_left ht' (hT i).le) hd'

lemma tail_modif (hT : T.Pos) (h S) {t d} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    R.tail h d ≤ T.modif h S t d :=
  le_iInf₂ fun i _ => (T.jet i).tail_le_mod h _ (mul_nonneg (hT i).le ht) hd

lemma K_modif (hT : T.Pos) (h S) {d} (hd : 0 ≤ d) :
    T.K h S ≤ T.modif h S 1 d := by
  simp only [K, modif, mul_one]
  exact iInf₂_mono fun i _ => (T.jet i).van_le_mod h _ (hT i).le hd

lemma iInf_modif (hT : T.Pos) (h S) :
    (⨅ d : Set.Ioi (0:ℝ), T.modif h S 1 d) = T.K h S := by
  apply le_antisymm _ (le_iInf fun d => T.K_modif hT h S d.prop.le)
  refine le_iInf₂ fun i hi => ?_
  rw [← (T.jet i).iInf_mod h (hT i)]
  refine le_iInf₂ fun d hd => iInf_le_of_le ⟨d,hd⟩ ?_
  simp only [modif, mul_one]
  exact iInf₂_le i hi

variable {T} {c d : ℝ} {S V : Set I}

lemma Detects.inf_compl (hT : T.Detects) (h S) : T.K h S ⊓ T.K h Sᶜ = ⊥ := by
  rw [← K_union, Set.union_compl_self, hT]

open Subobject

@[instance_reducible] def tower (T : Chart R I) : Shuttle P.D ℝ I where
  obj := R.L
  up := R.incl
  comp := R.incl_incl
  probe h i := (T.jet i).van h (T.dep i)
  push_probe le i := push_le_iff_le_pull.mpr ((T.jet i).pull_van le _).ge

lemma detects_tower (h : T.Detects) : T.tower.Detects :=
  fun p S => disjoint_iff.mpr (h.inf_compl p S)

/-- The spectator is a jet kernel. -/
def spectator (T : Chart R I) (j : R.Jet) (s : ℝ) : T.tower.Leaf where
  obj h := j.van h s
  push le := push_le_iff_le_pull.mpr (j.pull_van le s).ge

def Selector (T : Chart R I) (B : T.tower.Leaf) (S : Set I) (c : ℝ) : Prop :=
  ∀ h (t : ℝ), |t| < 1 →
    R.tail h c ⊓ B.obj h ≤ T.vane h S (1+t) ⊔ (T.vane h Sᶜ (1-t) ⊓ B.obj h)

lemma can_split (h : T.tower.Can T.tower.all S c) : T.Split S c := by
  intro q
  let l := sub_le_self q h.nonneg
  rw [← R.image_incl l (by ring)]
  exact h.cover l (by simp)

/-! ## Transfer -/

variable {C' : Type*} [Category* C'] [Abelian C'] [Length C']
variable {P' : ProCompletion C'} {R' : Run P'}

structure Pair (W : Comparison R R') (T : Chart R I) (T' : Chart R' I) : Prop where
  jet : ∀ i, W.MatchJet (T.jet i) (T'.jet i)
  dep : ∀ i, T.dep i = T'.dep i

namespace Pair

variable [Finite I] {W : Comparison R R'} {T' : Chart R' I}
variable (p : Pair W T T')
include p

lemma pair_K (h S) : (W.cuts h).pair (T.K h S) (T'.K h S) := by
  apply (W.cuts h).iInf
  intro i
  apply (W.cuts h).iInf
  intro _
  rw [p.dep i]
  exact (p.jet i).pair ..

lemma detect (h : T.Detects) : T'.Detects :=
  fun l => (W.cuts l).eq (p.pair_K l _) (W.cuts l).bot (h l)

lemma pair_modif (h S) (pos : T.Pos) {t d} (ht : 0 < t) (hd : 0 < d) :
    (W.cuts h).pair (T.modif h S t d) (T'.modif h S t d) := by
  apply (W.cuts h).iInf
  intro i
  apply (W.cuts h).iInf
  intro _
  rw [← p.dep i]
  exact (p.jet i).modJet h (mul_pos (pos i) ht) hd

lemma can {B : T.tower.Leaf} {B' : T'.tower.Leaf}
    (pos : T.Pos) (det : T'.Detects)
    (pair : ∀ h, ∃ z z', ∃ s : ℝ, (W.cuts h).flags z z' ∧ z s = B.obj h ∧ z' s = B'.obj h)
    (hc : 0 ≤ c) (sel : T.Selector B S c) : T'.tower.Can B' S c := by
  refine .of_cover (detects_tower det) hc fun h => ?_
  have le := sub_le_self h hc
  suffices R'.tail h c ⊓ B'.obj h ≤ T'.K h S ⊔ (T'.K h Sᶜ ⊓ B'.obj h) by
    refine le_trans (le_inf ?_ (B'.push le)) this
    rw [← R'.image_incl le (by ring), ← push_top]
    exact push_mono _ le_top
  obtain ⟨z,z',s,hz,e,e'⟩ := pair h
  unfold K
  simp_rw [← p.dep, ← e']
  exact (W.cuts h).perturb (fun x => sup_iInf_of_directed x) pos
    (fun i => (p.jet i).flags h) (fun i => (T.jet i).van_top h le_rfl)
    hz ((W.cuts h).inf ((W.cuts h).level (W.depth h) c) ((W.cuts h).level hz s))
    inf_le_right S (fun t ht => by rw [e]; exact sel h t ht)

end Pair

/-! ## Obstruction transfer

For the colength of a binary sum, using modularity requires an intersection
of slot images. Approximate one kernel by modified kernels, which decrease
to it and each contain a tail; at the corresponding depth slot, this
intersection commutes with taking image and all lengths transfer. Since
the *sum* contains a fixed tail by splitting, its colength can equivalently
be computed on that fixed slot, hence passes to the limit.
-/

open Filter Topology

private lemma colength_stable (X : Subobject (R.L h))
    (hc : R.tail h c ≤ X) (hd : R.tail h d ≤ X) :
    len (R.slot h c) - size (R.image c X) = len (R.slot h d) - size (R.image d X) := by
  wlog hle : c ≤ d generalizing c d
  · exact (this hd hc (le_of_not_ge hle)).symm
  have e := R.image_cyl_longer hle (R.image c X)
  rw [R.cyl_image_of_le hc] at e
  have f : dirDist ⊤ (R.image c X) = dirDist ⊤ (R.image d X) := by
    rw [← dirDist_pull_of_epi (R.short h hle), Subobject.pull_top, e]
  simpa [dirDist] using f

lemma modif_limit [Length.Complete C] (pos : T.Pos) (h S c) :
    Tendsto (fun d : Set.Ioi (0:ℝ) => R.image c (T.modif h S 1 d)) atTop
      (𝓝 (R.image c (T.K h S))) := by
  have ha : Antitone (fun d : Set.Ioi (0:ℝ) => T.modif h S 1 d) :=
    fun d _ le => T.modif_anti pos h S zero_le_one d.prop.le le_rfl le
  rw [← T.iInf_modif pos, R.image_iInf c ha.directed_ge]
  exact tendsto_atTop_iInf ((R.image_mono c).comp_antitone ha)

namespace Pair

private lemma size_join_aux {W : Comparison R R'}
    {X Y : Subobject (R.L h)} {X' Y' : Subobject (R'.L h)}
    (pX : (W.cuts h).pair X X') (pY : (W.cuts h).pair Y Y')
    (hd : R.tail h d ≤ Y) (hd' : R'.tail h d ≤ Y')
    (hc : R.tail h c ≤ X ⊔ Y) (hc' : R'.tail h c ≤ X' ⊔ Y') :
    size (R'.image c (X' ⊔ Y')) = W.scale * size (R.image c (X ⊔ Y)) := by
  have h₁ := size_inf_add_size_sup (R.image d X) (R.image d Y)
  rw [← R.image_sup, ← R.image_inf_of_le X hd] at h₁
  have h₂ := size_inf_add_size_sup (R'.image d X') (R'.image d Y')
  rw [← R'.image_sup, ← R'.image_inf_of_le X' hd', W.size_image pX,
    W.size_image pY, W.size_image ((W.cuts h).inf pX pY)] at h₂
  have h₃ := colength_stable _ hc (hd.trans le_sup_right)
  rw [R.len_slot, R.len_slot] at h₃
  have h₄ := colength_stable _ hc' (hd'.trans le_sup_right)
  rw [R'.len_slot, R'.len_slot, W.weight_eq] at h₄
  linarith [congrArg (W.scale * ·) h₁, congrArg (W.scale * ·) h₃]

lemma size_join [Length.Complete C] [Length.Complete C'] [Finite I]
    {W : Comparison R R'} {T' : Chart R' I} (p : Pair W T T')
    (pos : T.Pos) (hs : T.Split S c) (hs' : T'.Split S c) (h) :
    size (R'.image c (T'.K h S ⊔ T'.K h Sᶜ)) =
      W.scale * size (R.image c (T.K h S ⊔ T.K h Sᶜ)) := by
  have pos' : T'.Pos := fun i => by rw [← p.dep i]; exact pos i
  rw [R.image_sup, R'.image_sup]
  refine tendsto_nhds_unique
    (continuous_size.tendsto' _ _ rfl |>.comp
      (tendsto_const_nhds.sup_nhds (modif_limit pos' h Sᶜ c)))
    (((continuous_size.tendsto' _ _ rfl |>.comp
      (tendsto_const_nhds.sup_nhds (modif_limit pos h Sᶜ c))).const_mul W.scale).congr ?_)
  intro d
  simp only [Function.comp_apply, ← R.image_sup, ← R'.image_sup]
  exact (size_join_aux (p.pair_K h S) (p.pair_modif h Sᶜ pos zero_lt_one d.prop)
    (T.tail_modif pos _ _ zero_le_one d.prop.le) (T'.tail_modif pos' _ _ zero_le_one d.prop.le)
    ((hs h).trans (sup_le_sup le_rfl (T.K_modif pos _ _ d.prop.le)))
    ((hs' h).trans (sup_le_sup le_rfl (T'.K_modif pos' _ _ d.prop.le)))).symm

end Pair
end Chart
end BSD.P4.Masks

end OAI.NumberTheory.BirchSwinnertonDyer

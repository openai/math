module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Patches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Ground.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks.TracksAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

variable {P Q : Box I p} {D D' : T I p} {i j k : I}
  {W V : Coloring} {X Y Z : Tile p W} {K L : Set (Phase p)}
  {E F : Cut Seam} {r t a b : ℝ}

open WeilGroup Topology

@[expose] def Tile.stop (X : Tile p W) {a : ℝ} (ha : 0 ≤ a) : Stop p :=
  ⟨a • X.mark, smul_nonneg ha X.mark_nonneg⟩

lemma Tile.mass_stop (ha : 0 ≤ a) :
    mass (X.stop ha).1 = a * X.cost := Duration.mass_smul ..

namespace Ledger
variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C]
  (B : Ledger I p (Stop p) C)

/-- Radial kernel on a finite box. -/
def rad (P) (D) (i j : I) (X Y : Tile p W) (r : ℝ) : Subobject (B.obj P D) :=
  sSup {S | ∃ K L, ∃ E : Cut Seam, IsClosed K ∧ IsClosed L ∧ E.1.Compact ∧
    Thick X Y K L r E.1 ∧
    S = B.ideal P D (off P i K + off P j L + seamCut i j E)}

lemma rad_le {S : Subobject (B.obj P D)}
    (h : ∀ K L (E : Cut Seam), IsClosed K → IsClosed L → E.1.Compact →
      Thick X Y K L r E.1 →
      B.ideal P D (off P i K + off P j L + seamCut i j E) ≤ S) :
    B.rad P D i j X Y r ≤ S := by
  apply sSup_le; rintro _ ⟨_,_,_,hk,hl,hc,ht,rfl⟩
  exact h _ _ _ hk hl hc ht

lemma gen (hk : IsClosed K) (hl : IsClosed L) (hc : E.1.Compact)
    (ht : Thick X Y K L r E.1) :
    B.ideal P D (off P i K + off P j L + seamCut i j E) ≤ B.rad P D i j X Y r :=
  le_sSup (show _ ∈ _ from ⟨_,_,_,hk,hl,hc,ht,rfl⟩)

lemma thick (hc : E.1.Compact) (ht : Thick X Y univ univ r E.1) :
    B.ideal P D (seamCut i j E) ≤ B.rad P D i j X Y r := by
  simpa using B.gen (P := P) (D := D) (i := i) (j := j) isClosed_univ isClosed_univ hc ht

lemma rad_mono (h : t ≤ r) : B.rad P D i j X Y r ≤ B.rad P D i j X Y t :=
  B.rad_le fun _ _ _ hk hl hc ht => B.gen hk hl hc (ht.mono h)

lemma rad_pull (f : W.Push V) :
    B.rad P D i j (X.push f) (Y.push f) r ≤ B.rad P D i j X Y r :=
  B.rad_le fun _ _ _ hk hl hc ht => B.gen hk hl hc ht.pull

lemma rad_swap_le : B.rad P D i j X Y r ≤ B.rad P D j i Y X r := by
  apply B.rad_le
  intro K L E hk hl hc ht
  rw [add_comm (off ..) _, ← seamCut_rev]
  exact B.gen hl hk (EdgeOK.transpose ⟨E.2,hc⟩).compact ht.transpose

lemma rad_swap : B.rad P D i j X Y r = B.rad P D j i Y X r :=
  B.rad_swap_le.antisymm B.rad_swap_le

lemma rad_shift_le (w : WeilGroup p) :
    B.rad P D i j X Y r ≤ B.rad P D i j (X.shift w) (Y.shift w) ((deck w).R * r) :=
  B.rad_le fun _ _ _ hk hl hc ht => B.gen hk hl hc (ht.shift w)

lemma rad_shift (w : WeilGroup p) :
    B.rad P D i j (X.shift w) (Y.shift w) ((deck w).R * r) = B.rad P D i j X Y r := by
  refine le_antisymm ((B.rad_shift_le w⁻¹).trans ?_) (B.rad_shift_le w)
  simp

lemma rad_of_push (B' : Ledger I p (Stop p) C)
    (h : P ≤ Q) (hi : i ∈ P.active) (hj : j ∈ P.active)
    (f : B.obj P D ⟶ B'.obj Q D')
    (hf : ∀ e, Internal P.active e → (B.ideal P D e).push f ≤ B'.ideal Q D' e) :
    (B.rad P D i j X Y r).push f ≤ B'.rad Q D' i j X Y r := by
  rw [Subobject.push_le_iff_le_pull]
  apply B.rad_le
  intro K L E hk hl hc ht
  rw [← Subobject.push_le_iff_le_pull]
  refine (hf _ (.add (.add (.off hi) (.off hj)) (.edge hi hj))).trans ?_
  exact (B'.anti (add_le_add_left (add_le_add (off_anti h hi) (off_anti h hj)) _)).trans
    (B'.gen hk hl hc ht)

lemma rad_forward (h : P ≤ Q) (d : D ≤ D') (hi : i ∈ P.active) (hj : j ∈ P.active) :
    (B.rad P D i j X Y r).push (B.tr h d) ≤ B.rad Q D' i j X Y r :=
  B.rad_of_push B h hi hj _ (fun _ _ => B.forward ..)

end Ledger

namespace Sound
variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C]
variable [Fintype I] {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
include s

lemma swap_off (hd : Good Q.active D) (hi : i ∈ Q.active)
    {e} (he : Internal Q.active e) (hk : IsClosed K) :
    B.ideal Q D (off Q i K + e) ≤ B.ideal Q D (off P i K + e) := by
  refine (s.harmless_out hd hi (.add (.off hi) he) hk.measurableSet le_self_add
    (portion_on (f := P.d i))).trans (B.anti ?_)
  change _ ≤ _ + off P i K
  rw [add_comm (_+_), ← add_assoc]
  exact add_le_add_left le_self_add _

lemma rad_lift (h : P ≤ Q) (hd : Good Q.active D')
    (hi : i ∈ P.active) (hj : j ∈ P.active)
    (f : B.obj P D ⟶ B.obj Q D') (U : Subobject (B.obj Q D'))
    (hue : ∀ e, Internal P.active e → B.ideal Q D' e ≤ (B.ideal P D e).push f ⊔ U) :
    B.rad Q D' i j X Y r ≤ (B.rad P D i j X Y r).push f ⊔ U := by
  have i' := h.1 hi
  have j' := h.1 hj
  apply B.rad_le
  intro K L E hk hl hc ht
  rw [add_assoc]
  refine (s.swap_off (P := P) hd i' (.add (.off j') (.edge i' j')) hk).trans ?_
  rw [add_left_comm]
  refine (s.swap_off (P := P) hd j' (.add (.off i') (.edge i' j')) hl).trans ?_
  rw [add_left_comm, ← add_assoc]
  refine (hue _ (.add (.add (.off hi) (.off hj)) (.edge hi hj))).trans ?_
  exact sup_le_sup_right (Subobject.push_mono _ (B.gen hk hl hc ht)) _

lemma rad_onto (h : P ≤ Q) (d : D ≤ D') (hd : Good Q.active D')
    (hi : i ∈ P.active) (hj : j ∈ P.active)
    (hf : ∀ e, Internal P.active e → Epi (B.tr h (sub_le_sub_right d e.1))) :
    (B.rad P D i j X Y r).push (B.tr h d) = B.rad Q D' i j X Y r := by
  refine le_antisymm (B.rad_forward h d hi hj)
    ((s.rad_lift h hd hi hj _ ⊥ ?_).trans (sup_le le_rfl bot_le))
  intro e he; rw [B.onto h d e (hf e he),sup_bot_eq]

lemma rad_press (h : Press P Q) (hd : Good P.active D) (hi : i ∈ P.active) (hj : j ∈ P.active) :
    (B.rad P D i j X Y r).push (B.res h.le D) = B.rad Q D i j X Y r :=
  s.rad_onto _ _ (hd.move h.le) hi hj (fun _ he => s.press_epi h (hd.lower he))

lemma rad_pad (d : D ≤ D') (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (hk : k ∈ P.active)
    (ht : 0 ≤ t) (h : D' = D + pad k t) :
    (B.rad P D i j X Y r).push (B.up P d) = B.rad P D' i j X Y r := by
  subst D'
  refine s.rad_onto _ _ (hd.pad (by simp [hk])) hi hj (fun e he => ?_)
  have := s.iso_pad (hd.lower he) hk (sub_le_sub_right d _) ht (add_sub_right_comm ..)
  exact inferInstanceAs (Epi (B.up _ _))

end Sound

lemma Miss.guard {f : Stop p} (hm : Miss K L E.1)
    (hc : E.1.Compact) (hk : IsClosed K) (hl : IsClosed L) (hs : On f L) :
    ∃ g : Stop p, On g Kᶜ ∧ SideF E.1 f.1 g.1 := by
  obtain ⟨g,hg,hg',hs'⟩ := Tracks.mismatch f.2 hl hs hc hk hm
  exact ⟨⟨g,hg⟩,hg',hs'⟩

lemma exists_side (p : Nat.Primes) (hc : E.1.Compact) (f : Stop p) :
    ∃ g : Stop p, SideF E.1 f.1 g.1 := by
  have hm : Miss ∅ (univ : Set (Phase p)) E.1 := fun _ _ _ _ => id
  obtain ⟨g,-,h⟩ := hm.guard hc isClosed_empty isClosed_univ (On.univ (f := f))
  exact ⟨g,h⟩

namespace Sound
variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C]
variable [Fintype I] {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
include s

lemma harmless_miss (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (n : i ≠ j)
    {e} (he : Internal P.active e)
    (hk : MeasurableSet K) (hl : MeasurableSet L)
    (hu : off P i K ≤ e) (hv : off P j L ≤ e)
    {M N : Set (Phase p)} (hm : IsClosed M) (hn : IsClosed N)
    (hx : On (portion (P.d i) K) M) (hy : On (portion (P.d j) L) N)
    (hc : E.1.Compact) (hdj : Miss M N E.1) :
    B.ideal P D e ≤ B.ideal P D (e + seamCut i j E) := by
  obtain ⟨g,hg,k⟩ := hdj.guard hc hm hn hy
  have hs := (s.side n hi hj hc k).add he hd
  rw [s.killed hd hj (off_hit hv hl),sup_bot_eq] at hs
  exact le_trans (s.harmless hd hi he hk hu (hg.apart hx disjoint_compl_left)) hs

lemma miss (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (n : i ≠ j)
    (hk : IsClosed K) (hl : IsClosed L)
    (hx : On (P.d i) K) (hy : On (P.d j) L)
    (hc : E.1.Compact) (hdj : Miss K L E.1) :
    B.ideal P D (seamCut i j E) = ⊤ := by
  rw [← top_le_iff]
  simpa using s.harmless_miss hd hi hj n .zero .univ .univ (by simp) (by simp) hk hl
    (by simpa) (by simpa) hc hdj

lemma thin (hd : Good P.active D) (hi : i ∈ P.active) (hj : j ∈ P.active) (n : i ≠ j)
    (hx : On (P.d i) X.hull) (hL : IsClosed L)
    (hy : On (P.d j) (Y.hull ∩ L))
    (hf : F.1.Compact) (ht : Thin X Y L r F.1) :
    B.rad P D i j X Y r ≤ B.ideal P D (seamCut i j F) := by
  apply B.rad_le
  intro K L' E hk hl hc he
  have hm := X.closed_hull.inter hk
  have hn := Y.closed_hull.inter (hL.inter hl)
  obtain ⟨G,hG,hmiss,hge⟩ := Ground.discrepancy ⟨E.2,hc⟩ ⟨F.2,hf⟩ hm hn
    ((ht.restrict inter_subset_left).on_incidence (he.restrict Subset.rfl inter_subset_right))
  have x : On (portion (P.d i) K) (X.hull ∩ K) :=
    (hx.smaller portion_le).inter portion_on
  have y : On (portion (P.d j) L') (Y.hull ∩ (L∩L')) := by
    rw [← inter_assoc]; exact (hy.smaller portion_le).inter portion_on
  refine (s.harmless_miss (E := ⟨G,hG.nn⟩) hd hi hj n
          (.add (.add (.off hi) (.off hj)) (.edge hi hj))
          hk.measurableSet hl.measurableSet
          (by rw [add_assoc]; exact le_self_add)
          (le_add_self.trans le_self_add) hm hn x y hG.compact hmiss).trans ?_
  apply B.anti
  rw [add_assoc]
  refine le_trans ?_ le_add_self
  change (Twist.pair i j F.1 : T I p) ≤ Twist.pair i j E.1 + Twist.pair i j G
  rw [← Twist.pair_add]
  exact Twist.pair_mono _ _ hge

lemma rad_mark (hd : Good P.active D) (hi : i ∈ P.active) (hj : j ∈ P.active) (n : i ≠ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B.rad P D i j X Y (a+b) ≤ B.ideal P D (pin i (X.stop ha)) ⊔ B.ideal P D (pin j (Y.stop hb)) := by
  apply B.rad_le
  intro K L E hk hl hc he
  have hv : TriangleF (portion (X.stop ha) K).1 (portion (Y.stop hb) L).1 E.1 :=
    Ground.guard_marks hk hl ha hb he
  have h : Internal P.active (off P i K + off P j L) := .add (.off hi) (.off hj)
  refine ((s.triangle n hi hj hc hv).add h hd).trans (sup_le_sup ?_ ?_)
  · exact s.extend_portion hd hi (h.add (.pin hi)) hk.measurableSet
      (le_self_add.trans le_self_add) le_add_self
  · exact s.extend_portion hd hj (h.add (.pin hj)) hl.measurableSet
      (le_add_self.trans le_self_add) le_add_self

lemma rad_triangle (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (hk : k ∈ P.active)
    (nij : i ≠ j) (nik : i ≠ k) (njk : j ≠ k)
    (hz : On (P.d k) Z.hull) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B.rad P D i j X Y (a+b) ≤ B.rad P D i k X Z a ⊔ B.rad P D j k Y Z b := by
  apply B.rad_le
  intro K L E hK hL hc he
  apply s.patch hd hk (.add (.add (.off hi) (.off hj)) (.edge hi hj)) Z.closed_hull hz
  intro q hq
  obtain ⟨N,hn,hN,F,G,hf,hg,x,y,h⟩ := Ground.guard_pair hK hL ha hb he hq
  refine ⟨_,hn,hN,?_⟩
  rw [add_right_comm]
  have hu : Internal P.active (off P i K + off P j L + off P k N) :=
    .add (.add (.off hi) (.off hj)) (.off hk)
  refine ((s.edge (F := ⟨F,hf.nn⟩) (G := ⟨G,hg.nn⟩) nij nik njk hi hj hk hc
    hf.compact hg.compact h).add hu hd).trans (sup_le_sup ?_ ?_)
  · exact le_trans (B.anti (add_le_add_left (add_le_add_left le_self_add _) _))
      (B.gen hK hN hf.compact x)
  · exact le_trans (B.anti (add_le_add_left (add_le_add_left le_add_self _) _))
      (B.gen hL hN hg.compact y)

end Sound

private theorem stake_aux (X Y : Tile p W) (r : ℝ) (d : Stop p) :
    ∃ f, On f X.sector ∧
      ∃ E : Cut Seam, E.1.Compact ∧ Thick X Y univ univ r E.1 ∧
      ∃ g : Stop p, f = portion g X.sector ∧ SideF E.1 d.1 g.1 := by
  obtain ⟨E,hE,ht⟩ := Ground.exists_thick X Y r
  obtain ⟨g,hg⟩ := exists_side (E := ⟨_,hE.nn⟩) p hE.compact d
  exact ⟨_,portion_on,⟨_,hE.nn⟩,hE.compact,ht,g,rfl,hg⟩

/-- One depth sufficient for propagation from all shallower second depths,
via a single thick generator. -/
def stake (X Y : Tile p W) (r : ℝ) (d : Stop p) : Stop p := (stake_aux X Y r d).choose

lemma stake_on {d} : On (stake X Y r d) X.sector := (stake_aux ..).choose_spec.1

namespace Sound
variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C]
variable [Fintype I] {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
include s

lemma funded (hd : Good P.active D) (hi : i ∈ P.active) (hj : j ∈ P.active) (n : i ≠ j)
    (hx : On (P.d i) X.sector) {d} (hj' : P.d j ≤ d) :
    B.ideal P D (pin i (stake X Y r d)) ≤ B.rad P D i j X Y r := by
  obtain ⟨E,hc,ht,g,he,hg⟩ := (stake_aux X Y r d).choose_spec.2
  change stake X Y r d = _ at he
  rw [he]
  have hv := s.side n hi hj hc hg hd
  rw [s.killed hd hj (pin_mono hj'),sup_bot_eq] at hv
  have hu : off P i X.sector ≤ pin i (portion g X.sector) := by
    rw [off_zero hx X.measurable_sector]; exact zero_le
  exact le_trans (s.extend_portion hd hi (.pin hi) X.measurable_sector hu le_rfl)
    (hv.trans (B.thick hc ht))

lemma rad_back (h : Narrow i P Q) (hd : Good P.active D) (hj : j ∈ P.active) (n : i ≠ j)
    (hx : On (P.d i) X.sector) {d} (hj' : P.d j ≤ d) (hs : stake X Y r d ≤ Q.d i) :
    (B.rad Q D i j X Y r).pull (B.res h.le D) = B.rad P D i j X Y r := by
  rw [← s.rad_press h.toPress hd h.here hj, Subobject.pull_push_of_le]
  rw [s.narrow_kernel h hd]
  exact le_trans (B.anti (pin_mono hs)) (s.funded hd h.here hj n hx hj')

end Sound


private lemma thick_mono {R S : Seam} (h : R ≤ S) (x y : TimeAxis) :
    R.thick x y ≤ S.thick x y := mul_le_mul_of_nonneg_left (h _) x.R_pos.le

private lemma upper (hr : 0 ≤ r) (ht : r * X.cost < t) {q} (hq : q ∈ Y.hull) :
    ∃ L ∈ 𝓝 q, IsClosed L ∧ ∃ E : Cut Seam,
      E.1.Compact ∧ t = E.1.mu ∧ Thick X Y univ L r E.1 := by
  obtain ⟨L,hn,hl,S,hS,hb,h⟩ := Ground.trial_upper hr ht hq
  have hp : 0 < S.mu := by
    refine Profile.mu_pos (lt_of_le_of_ne hS.nn ?_) S.smooth.continuous
    intro hz
    obtain ⟨y,hy,rfl⟩ := hq
    obtain ⟨x,hx⟩ := X.heart_nonempty
    have k := hr.trans_lt (h x ⟨X.body_sub (X.heart_sub hx),trivial⟩ y
      ⟨hy,show Phase.of p y ∈ L from mem_of_mem_nhds hn⟩)
    rw [← hz] at k
    simp [Profile.thick] at k
  have hr' : 1 ≤ t / S.mu := (one_le_div hp).mpr hb.le
  have he := hS.smul (zero_le_one.trans hr')
  refine ⟨L,hn,hl,⟨_,he.nn⟩,he.compact,?_,fun x hx y hy => ?_⟩
  · change t = (_ • S).mu
    simp [hp.ne']
  · exact (h _ hx _ hy).trans_le (thick_mono (le_smul_of_one_le_left hS.nn hr') ..)

private lemma lower (hr : 0 < r) (ht : 0 < t) (h : t < r * X.cost)
    {q} (hq : q ∈ Y.hull) :
    ∃ L ∈ 𝓝 q, IsClosed L ∧ ∃ E : Cut Seam,
      E.1.Compact ∧ t = E.1.mu ∧ Thin X Y L r E.1 ∧ Miss X.vividᶜ (Y.hull ∩ L) E.1 := by
  obtain ⟨L,hn,hl,S,hS,hb,hthin,hm⟩ := Ground.trial_lower hr h hq
  have hp := ht.trans hb
  let R := (t / S.mu) • S
  have he : EdgeOK R := hS.smul (div_pos ht hp).le
  have hs : tsupport R ⊆ tsupport S := by
    apply closure_mono
    intro z hz k
    exact hz (show _ * S z = 0 by rw [k,mul_zero])
  refine ⟨L,hn,hl,⟨_,he.nn⟩,he.compact,?_,?_,fun z hz => hm z (hs hz)⟩
  · change t = R.mu; simp [R,hp.ne']
  · intro z hz y hy hx
    obtain ⟨h₁,h₂⟩ := hthin z (hs hz) y hy hx
    have hk : R ≤ S := smul_le_of_le_one_left hS.nn ((div_le_one hp).mpr hb.le)
    exact ⟨h₁,(thick_mono hk ..).trans h₂⟩

namespace Sound
variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C]
variable [Fintype I] {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
include s

lemma edge_cover (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hc : E.1.Compact) (hw : wid D i = E.1.mu) :
    ⊤ ≤ imageSubobject (B.res h.le D) ⊔ B.ideal Q D (seamCut i j E) := by
  obtain ⟨g,hg⟩ := exists_side (E := E) p hc (P.d j)
  have k := h.set (Q.d i + g)
  have hn := Row.narrow_from h.mem (show Q.d i ≤ Q.d i + g from le_self_add)
  exact s.press_cover hn.toPress (hd.move k.le)
    (s.wake_edge k hj hd hc hw hg (by simp)).covers (B.forward ..)

lemma high (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hr : 0 ≤ r) (hy : On (P.d j) Y.hull) (hw : r * X.cost < wid D i) :
    ⊤ ≤ imageSubobject (B.res h.le D) ⊔ B.rad Q D i j X Y r := by
  have hj' := h.le.1 hj
  apply s.patch_top (hd.move h.le) hj' Y.closed_hull (by rwa [h.old hj])
  intro q hq
  obtain ⟨L,hn,hl,E,hc,he,ht⟩ := upper hr hw hq
  have hu : Internal P.active (off Q j L) := .off hj
  refine ⟨L,hn,hl,(lift_cover h.le _ (s.edge_cover h hj (hd.lower hu) hc
    ((hu.wid_sub h.fresh).trans he))).trans (sup_le_sup (Subobject.push_le_image ..) ?_)⟩
  rw [B.push_inc]
  simpa using B.gen (P := Q) (D := D) (i := i) (j := j) isClosed_univ hl hc ht

private lemma low_local (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hx : On (Q.d i) X.sector)
    {d} (hj' : P.d j ≤ d) (hs : stake X Y r d ≤ Q.d i)
    (hl : IsClosed L) (hy : On (P.d j) (Y.hull ∩ L))
    (hc : E.1.Compact) (he : wid D i = E.1.mu)
    (ht : Thin X Y L r E.1) (hm : Miss X.vividᶜ (Y.hull ∩ L) E.1) :
    (B.rad Q D i j X Y r).pull (B.res h.le D) = ⊥ := by
  obtain ⟨g,hg,hf⟩ := hm.guard hc X.open_vivid.isClosed_compl (Y.closed_hull.inter hl) hy
  rw [compl_compl] at hg
  have k := h.set (Q.d i + g)
  have hn := Row.narrow_from h.mem (show Q.d i ≤ Q.d i + g from le_self_add)
  have hi : On ((Q.set i (Q.d i+g)).d i) X.sector := by
    rw [Row.set_d]
    exact hx.add (hg.weaken X.vivid_sub)
  rw [B.res_trans k.le hn.le, Subobject.pull_comp,
      s.rad_back hn (hd.move k.le) (k.le.1 hj) (h.ne hj) hi (by rwa [k.old hj]) hs]
  have iso := s.wake_edge k hj hd hc he hf (by simp)
  have kk := s.thin (hd.move k.le) k.mem (k.le.1 hj) (h.ne hj) (hi.weaken X.sector_sub)
    hl (by rwa [k.old hj]) hc ht
  exact le_bot_iff.mp ((Subobject.pull_mono _ kk).trans iso.injects.le)

lemma low (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hr : 0 < r) (hx : On (Q.d i) X.sector) (hy : On (P.d j) Y.hull)
    (hs : stake X Y r (P.d j) ≤ Q.d i)
    (hw : 0 < wid D i) (hw' : wid D i < r * X.cost) :
    (B.rad Q D i j X Y r).pull (B.res h.le D) = ⊥ := by
  apply s.detect hd hj Y.closed_hull hy
  intro q hq
  obtain ⟨L,hn,hl,E,hc,he,ht,hm⟩ := lower hr hw hw' hq
  refine ⟨_,hn,hl,?_⟩
  let d := portion (P.d j) L
  have k := h.set₂ j d
  have v := s.low_local k hj hd (by rwa [Row.set_ne (h.ne hj)])
    (d := P.d j) (by rw [Row.set_d]; exact portion_le)
    (by rwa [Row.set_ne (h.ne hj)]) hl (by
      rw [Row.set_d]; exact (hy.smaller portion_le).inter portion_on) hc he ht hm
  rw [← s.smaller_kernel hj portion_le hd, ← Subobject.pull_bot, ← v, ← Subobject.pull_comp]
  have hj' := h.le.1 hj
  have qn := Row.narrow_to hj' (show d ≤ Q.d j by rw [h.old hj]; exact portion_le)
  rw [← B.res_trans, B.res_trans h.le qn.le, Subobject.pull_comp]
  exact Subobject.pull_mono _ (Subobject.push_le_iff_le_pull.mp
    (B.rad_forward qn.le le_rfl h.mem hj'))

/-- The finite-box assertion of interpolation on a tile at equality. -/
theorem radial_deep (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hr : 0 < r) (hx : On (Q.d i) X.sector) (hy : On (P.d j) Y.hull)
    (hw : wid D i = r * X.cost)
    (hs : stake X Y r (P.d j) ≤ Q.d i) :
    Interpolates (B.res h.le D) (B.rad Q D i j X Y r) :=
  s.interpolate h (fun T => B.rad Q T i j X Y r)
    (fun d he => s.rad_pad d he h.mem (h.le.1 hj) h.mem)
    (fun _ he => s.low h hj he hr hx hy hs)
    (fun _ he => s.high h hj he hr.le hy) hd (mul_pos hr X.cost_pos) hw

theorem radial_cover (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hr : 0 < r) (hx : On (Q.d i) X.sector) (hy : On (P.d j) Y.hull)
    (hw : wid D i = r * X.cost) :
    ⊤ ≤ imageSubobject (B.res h.le D) ⊔ B.rad Q D i j X Y r := by
  have k := h.set (Q.d i + stake X Y r (P.d j))
  have hn := Row.narrow_from h.mem
    (show Q.d i ≤ Q.d i + stake X Y r (P.d j) from le_self_add)
  exact s.press_cover hn.toPress (hd.move k.le)
    (s.radial_deep k hj hd hr (by rw [Row.set_d]; exact hx.add stake_on) hy hw (by simp)).covers
    (B.rad_forward hn.le le_rfl k.mem (k.le.1 hj))

variable {l : I} {Z' : Tile p W}

/-- Lifting modulo a radial kernel respects old radial kernels. -/
theorem lift_radial (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hr : 0 < r) (hx : On (Q.d i) X.sector) (hy : On (P.d j) Y.hull)
    (hw : wid D i = r * X.cost) (hk : k ∈ P.active) (hl : l ∈ P.active) :
    B.rad Q D k l Z Z' t ≤ (B.rad P D k l Z Z' t).push (B.res h.le D) ⊔ B.rad Q D i j X Y r := by
  apply s.rad_lift h.le (hd.move h.le) hk hl
  intro e he
  have g := s.radial_cover h hj (hd.lower he) hr hx hy ((he.wid_sub h.fresh).trans hw)
  exact (lift_cover h.le e g).trans (sup_le_sup_left (B.rad_forward le_rfl _
    h.mem (h.le.1 hj)) _)

/-- Lifting modulo a pin ideal respects old radial kernels. -/
theorem lift_pin (h : Wake i P Q) (hd : Good P.active D)
    {f : Stop p} (hw : wid D i = mass f.1) (hk : k ∈ P.active) (hl : l ∈ P.active) :
    B.rad Q D k l Z Z' t ≤ (B.rad P D k l Z Z' t).push (B.res h.le D) ⊔ B.ideal Q D (pin i f) := by
  apply s.rad_lift h.le (hd.move h.le) hk hl
  intro e he
  have g := s.pin_cover h (hd.lower he) ((he.wid_sub h.fresh).trans hw)
  exact (lift_cover h.le e g).trans (sup_le_sup_left (B.forward ..) _)

end Sound
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
